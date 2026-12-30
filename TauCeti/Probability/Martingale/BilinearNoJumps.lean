/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.Topology.Order.HasNoJumps
import Mathlib.Dynamics.HittingTime
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.QuadraticSums.DenseGrid
import TauCeti.MeasureTheory.Function.BoundedVariation
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.DenseGrid

/-!
# The product of a martingale without jumps and a martingale of finite variation

Let `p` and `q` be conjugate exponents in `(1, ∞)`, and let `X` and `Y` be martingales with values
in Banach spaces, in `Lᵖ` and `L^q` respectively at every time. If the paths of `X` have no jumps
and those of `Y` have bounded variation on every compact interval, then `B(X, Y)` is a martingale
for every continuous bilinear map `B` with values in a Banach space
(`MeasureTheory.Martingale.bilin_of_hasNoJumps_of_boundedVariationOn`). In other words, `X` and `Y`
have zero covariation. In general, the martingale property of `B(X, Y)` fails because of the
products of the increments of `X` and `Y`; here their sums along finer and finer grids tend to zero.

The times form a separable linear order with its order topology and compact closed intervals, such
as `ℝ≥0`, `[0, T]` or `ℕ`. The measure is arbitrary and no condition is imposed on the filtration:
if the measure is not σ-finite on `𝓕 s`, then `X s` and `Y s` vanish almost everywhere. Jumps are
understood in the sense of `TauCeti.HasNoJumps`: at a time with an immediate predecessor, the jump
is the increment from it. The paths of `Y` need not be right-continuous, and their variation is not
assumed to be integrable.

## Proof

Fix `s ≤ t` such that the measure is σ-finite on `𝓕 s`, and grids of `[s, t]` which become dense. On
an event of time `s` and of finite measure, the increment of `B(X, Y)` from `s` to `t` has the same
integral as the sum of the products of the increments of `X` and `Y` along the grid. That sum tends
to zero almost surely, but it need not be dominated, since the variation of `Y` need not be in
`L^q`. Both sums are therefore stopped at the first point `σ` of the grid where the variation of `Y`
along the grid exceeds a level `n`: the sum of the increments of `B(X, Y)`, which telescopes to
`B(X_σ, Y_σ) - B(X_s, Y_s)`, and the sum of the products of the increments. The two stopped sums
still have the same integral.

* The stopped sum of the products is at most `2 ‖B‖ (n + 2 sup ‖Y‖) sup ‖X‖`, with suprema over the
  points of the grids. This bound is integrable on the event, which has finite measure, by Doob's
  `Lᵖ` and `L^q` inequalities, so for fixed `n` the integral of the stopped sum tends to zero.
* The error made by stopping is estimated on the telescoping side: it is
  `B(X_t, Y_t) - B(X_σ, Y_σ)`, which is at most `2 ‖B‖ sup ‖X‖ sup ‖Y‖` and vanishes unless the
  variation of `Y` along the grid exceeds `n`. Up to a null set, the latter event is contained in
  one which does not depend on the grid and decreases to the empty set as `n` tends to infinity.

## References

* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.
* J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition, Springer,
  2003, Chapter I, §4.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti

/-! ### Sums stopped when the variation exceeds a level -/

section Discrete

variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {b : ℕ → F} {c C : ℝ}

/-- The indicator that the variation of the sequence `b` up to the index `i` is at most `c`. -/
private noncomputable def variationGate (b : ℕ → F) (c : ℝ) (i : ℕ) : ℝ :=
  if ∑ j ∈ range i, ‖b (j + 1) - b j‖ ≤ c then 1 else 0

private theorem variationGate_nonneg (b : ℕ → F) (c : ℝ) (i : ℕ) : 0 ≤ variationGate b c i := by
  unfold variationGate; split_ifs <;> simp

private theorem variationGate_le_one (b : ℕ → F) (c : ℝ) (i : ℕ) : variationGate b c i ≤ 1 := by
  unfold variationGate; split_ifs <;> simp

/-- If `‖b i‖ ≤ C` for `i ≤ m`, the variation of `b` stopped when it exceeds `c` is at most
`c + 2 * C`. -/
private theorem sum_variationGate_mul_le (hc : 0 ≤ c) {m : ℕ} (hC : ∀ i ≤ m, ‖b i‖ ≤ C) :
    ∑ i ∈ range m, variationGate b c i * ‖b (i + 1) - b i‖ ≤ c + 2 * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 m.zero_le)
  refine (sum_le_sum fun i hi ↦ ?_).trans <| sum_range_ite_sum_le_le
    (p := fun j ↦ ‖b (j + 1) - b j‖) (δ := c + 2 * C) (fun _ ↦ norm_nonneg _) (by positivity) m
  have hi := Finset.mem_range.1 hi
  by_cases h : ∑ j ∈ range i, ‖b (j + 1) - b j‖ ≤ c
  · have h' : ∑ j ∈ range (i + 1), ‖b (j + 1) - b j‖ ≤ c + 2 * C := by
      rw [sum_range_succ]
      linarith [norm_sub_le (b (i + 1)) (b i), hC i hi.le, hC (i + 1) hi]
    simp [variationGate, h, h']
  · simp only [variationGate, h, ite_false, zero_mul]
    split_ifs <;> positivity

/-- Summing the increments of `x` while the variation of `b` is at most `c` amounts to stopping `x`
at some index, which is the last one if the variation never exceeds `c`. -/
private theorem exists_sum_variationGate_smul_sub (b : ℕ → F) (c : ℝ) (x : ℕ → G) (m : ℕ) :
    ∃ σ ≤ m, ∑ i ∈ range m, variationGate b c i • (x (i + 1) - x i) = x σ - x 0 ∧
      (∑ j ∈ range m, ‖b (j + 1) - b j‖ ≤ c → σ = m) := by
  let v (i : ℕ) : ℝ := ∑ j ∈ range i, ‖b (j + 1) - b j‖
  have hv : Monotone v := monotone_nat_of_le_succ fun i ↦ by simp [v, sum_range_succ]
  -- The index is the first one at which the variation exceeds `c`.
  let σ : ℕ := Function.hittingBtwn v (Set.Ioi c) 0 m
  have hσ : σ ≤ m := Function.hittingBtwn_le _ _ _ _
  have hgate (i : ℕ) (hi : i < m) : v i ≤ c ↔ i < σ := by
    rw [← not_iff_not, not_le, not_lt, Function.hittingBtwn_le_iff_of_lt hi]
    exact ⟨fun h ↦ ⟨i, ⟨i.zero_le, le_rfl⟩, h⟩, fun ⟨_, hj, h⟩ ↦ h.trans_le (hv hj.2)⟩
  refine ⟨σ, hσ, ?_, fun h ↦ hσ.antisymm <| Function.le_hittingBtwn le_rfl fun i hi hci ↦
    absurd ((hv hi.2).trans h) (not_le.2 hci)⟩
  rw [← sum_range_sub, ← sum_range_ite_lt _ hσ]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [variationGate, ← hgate i (Finset.mem_range.1 hi), v, ite_smul, one_smul, zero_smul]

/-- The gate of the variation of an adapted sequence is measurable with respect to the past. -/
private theorem stronglyMeasurable_variationGate {ι Ω : Type*} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {Y : ι → Ω → F}
    (hY : StronglyAdapted 𝓕 Y) {u : ℕ → ι} (hu : Monotone u) (c : ℝ) (i : ℕ) :
    StronglyMeasurable[𝓕 (u i)] fun ω ↦ variationGate (fun j ↦ Y (u j) ω) c i := by
  let : MeasurableSpace Ω := 𝓕 (u i)
  have hw : Measurable fun ω ↦ eVariationOn (Y · ω) (u '' Set.Iic i) :=
    ((Set.finite_Iic i).image u).countable.measurable_eVariationOn <|
      Set.forall_mem_image.2 fun _ hj ↦ hY.stronglyMeasurable_le (hu hj)
  have hsum (ω : Ω) : ∑ j ∈ range i, ‖Y (u (j + 1)) ω - Y (u j) ω‖ =
      (eVariationOn (Y · ω) (u '' Set.Iic i)).toReal := by
    rw [eVariationOn.image_range_of_monotone _ hu, ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _]
    simp only [← dist_edist, dist_eq_norm']
  simp only [variationGate, hsum]
  exact .ite (measurableSet_le hw.ennreal_toReal measurable_const) stronglyMeasurable_const
    stronglyMeasurable_const

end Discrete

/-! ### The product of a martingale without jumps and a martingale of finite variation -/

section Bilinear

variable {ι Ω E F G : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : ι → Ω → E} {Y : ι → Ω → F} {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- Along a grid, and stopping when the variation of `Y` along the grid exceeds `c`, the sum of the
increments of `B (X t) (Y t)` and the sum of the products of the increments of `X` and `Y` have the
same integral against a bounded weight known at the initial time. -/
private theorem integral_smul_sub_eq (hX : Martingale X 𝓕 P) (hY : Martingale Y 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) {u : ℕ → ι} (hu : Monotone u) (m : ℕ)
    (hXp : ∀ t, MemLp (X t) p P) (hYq : ∀ t, MemLp (Y t) q P)
    {h : Ω → ℝ} (hh : StronglyMeasurable[𝓕 (u 0)] h) (hh1 : ∀ ω, ‖h ω‖ ≤ 1) (c : ℝ) :
    ∫ ω, h ω • ∑ i ∈ range m, variationGate (fun j ↦ Y (u j) ω) c i •
        (B (X (u (i + 1)) ω) (Y (u (i + 1)) ω) - B (X (u i) ω) (Y (u i) ω)) ∂P =
      ∫ ω, h ω • ∑ i ∈ range m, variationGate (fun j ↦ Y (u j) ω) c i •
        B (X (u (i + 1)) ω - X (u i) ω) (Y (u (i + 1)) ω - Y (u i) ω) ∂P := by
  have hgm (i : ℕ) : StronglyMeasurable[𝓕 (u i)] fun ω ↦
      h ω * variationGate (fun j ↦ Y (u j) ω) c i :=
    (hh.mono (𝓕.mono (hu i.zero_le))).mul
      (stronglyMeasurable_variationGate hY.stronglyAdapted hu c i)
  have hg1 (i : ℕ) (ω : Ω) : ‖h ω * variationGate (fun j ↦ Y (u j) ω) c i‖ ≤ 1 := by
    rw [norm_mul, Real.norm_of_nonneg (variationGate_nonneg _ c i)]
    exact (mul_le_of_le_one_left (variationGate_nonneg _ c i) (hh1 ω)).trans
      (variationGate_le_one _ c i)
  have hsmul (i : ℕ) {f : Ω → G} (hf : Integrable f P) :
      Integrable (fun ω ↦ (h ω * variationGate (fun j ↦ Y (u j) ω) c i) • f ω) P :=
    hf.bdd_smul 1 ((hgm i).mono (𝓕.le _)).aestronglyMeasurable (ae_of_all _ (hg1 i))
  have hBi {f : Ω → E} {g : Ω → F} (hf : MemLp f p P) (hg : MemLp g q P) :
      Integrable (fun ω ↦ B (f ω) (g ω)) P :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hf hg)
  simp_rw [smul_sum, smul_smul]
  rw [integral_finsetSum _ fun i _ ↦ hsmul i
      (f := fun ω ↦ B (X (u (i + 1)) ω) (Y (u (i + 1)) ω) - B (X (u i) ω) (Y (u i) ω))
      ((hBi (hXp _) (hYq _)).sub (hBi (hXp _) (hYq _))),
    integral_finsetSum _ fun i _ ↦ hsmul i
      (hBi (f := fun ω ↦ X (u (i + 1)) ω - X (u i) ω)
        (g := fun ω ↦ Y (u (i + 1)) ω - Y (u i) ω)
        ((hXp _).sub (hXp _)) ((hYq _).sub (hYq _)))]
  exact sum_congr rfl fun i _ ↦ (hX.integral_smul_bilin_sub_sub hY B (hu i.le_succ) (hXp _)
    (hYq _) (hgm i).aestronglyMeasurable (ae_of_all _ (hg1 i))).symm

/-- Along a grid, the integral of an increment of `B (X t) (Y t)` against an initial weight `h`
is at most an error on the event that the variation of `Y` along the grid exceeds `c`, plus the
integral of the norm of `h` times a stopped sum of products of increments. -/
private theorem norm_integral_smul_sub_le (hX : Martingale X 𝓕 P) (hY : Martingale Y 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) {u : ℕ → ι} {m : ℕ} (hu : Monotone u)
    (hXp : ∀ t, MemLp (X t) p P) (hYq : ∀ t, MemLp (Y t) q P)
    {h : Ω → ℝ} (hh : StronglyMeasurable[𝓕 (u 0)] h) (hh1 : ∀ ω, ‖h ω‖ ≤ 1)
    {S R : Ω → ℝ} (hS : MemLp S p P) (hR : MemLp R q P)
    (hXS : ∀ᵐ ω ∂P, ∀ i ≤ m, ‖X (u i) ω‖ ≤ S ω) (hYR : ∀ᵐ ω ∂P, ∀ i ≤ m, ‖Y (u i) ω‖ ≤ R ω)
    {A : Set Ω} (hA : MeasurableSet A) {c : ℝ}
    (hAc : ∀ᵐ ω ∂P, ω ∉ A → ∑ j ∈ range m, ‖Y (u (j + 1)) ω - Y (u j) ω‖ ≤ c) :
    ‖∫ ω, h ω • (B (X (u m) ω) (Y (u m) ω) - B (X (u 0) ω) (Y (u 0) ω)) ∂P‖ ≤
      ∫ ω, A.indicator (fun ω ↦ 2 * ‖B‖ * (S ω * R ω)) ω ∂P +
      ∫ ω, ‖h ω • ∑ i ∈ range m, variationGate (fun j ↦ Y (u j) ω) c i •
        B (X (u (i + 1)) ω - X (u i) ω) (Y (u (i + 1)) ω - Y (u i) ω)‖ ∂P := by
  let g (i : ℕ) (ω : Ω) : ℝ := variationGate (fun j ↦ Y (u j) ω) c i
  let x (i : ℕ) (ω : Ω) : G := B (X (u i) ω) (Y (u i) ω)
  let Q (ω : Ω) : G := ∑ i ∈ range m, g i ω • (x (i + 1) ω - x i ω)
  let N (ω : Ω) : G := ∑ i ∈ range m, g i ω •
    B (X (u (i + 1)) ω - X (u i) ω) (Y (u (i + 1)) ω - Y (u i) ω)
  have hx (i : ℕ) : Integrable (x i) P :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hXp _) (hYq _))
  have hsmul {k : Ω → ℝ} (hk : StronglyMeasurable k) (hk1 : ∀ ω, ‖k ω‖ ≤ 1) {f : Ω → G}
      (hf : Integrable f P) : Integrable (fun ω ↦ k ω • f ω) P :=
    hf.bdd_smul 1 hk.aestronglyMeasurable (ae_of_all _ hk1)
  have hg (i : ℕ) {f : Ω → G} (hf : Integrable f P) : Integrable (fun ω ↦ g i ω • f ω) P :=
    hsmul ((stronglyMeasurable_variationGate hY.stronglyAdapted hu c i).mono (𝓕.le _))
      (fun ω ↦ by simpa only [Real.norm_of_nonneg (variationGate_nonneg _ c i)] using
        variationGate_le_one _ c i) hf
  have hQ : Integrable Q P := integrable_finsetSum _ fun i _ ↦ hg i ((hx (i + 1)).sub (hx i))
  have hh' : StronglyMeasurable h := hh.mono (𝓕.le _)
  have hsplit : ∫ ω, h ω • (x m ω - x 0 ω) ∂P =
      ∫ ω, h ω • (x m ω - x 0 ω - Q ω) ∂P + ∫ ω, h ω • N ω ∂P := by
    rw [← integral_smul_sub_eq hX hY B hu m hXp hYq hh hh1 c,
      ← integral_add (hsmul hh' hh1 (f := fun ω ↦ x m ω - x 0 ω - Q ω)
        (((hx m).sub (hx 0)).sub hQ)) (hsmul hh' hh1 hQ)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [← smul_add, sub_add_cancel])
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (norm_integral_le_of_norm_le ?_ ?_)
    (norm_integral_le_integral_norm _))
  · exact ((hS.integrable_mul hR).const_mul _).indicator hA
  filter_upwards [hXS, hYR, hAc] with ω hS hR hAc
  refine (norm_smul_le_of_norm_le_one (hh1 ω) _).trans ?_
  obtain ⟨σ, hσ, hsum, hσm⟩ :=
    exists_sum_variationGate_smul_sub (fun j ↦ Y (u j) ω) c (fun i ↦ x i ω) m
  have hD : x m ω - x 0 ω - Q ω = x m ω - x σ ω := by
    unfold Q g
    rw [hsum, sub_sub_sub_cancel_right]
  have hbound (i : ℕ) (hi : i ≤ m) : ‖x i ω‖ ≤ ‖B‖ * (S ω * R ω) := by
    refine (B.le_opNorm₂ _ _).trans ?_
    rw [mul_assoc]
    gcongr
    exacts [(norm_nonneg _).trans (hS i hi), hS i hi, hR i hi]
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, hD]
    linarith [norm_sub_le (x m ω) (x σ ω), hbound m le_rfl, hbound σ hσ]
  · rw [Set.indicator_of_notMem hω, hD, hσm (hAc hω), sub_self, norm_zero]

/-- If the measure is σ-finite on `𝓕 s` and `X t ∈ Lᵖ`, the values of a martingale `X` at the times
of a countable subset of `[s, t]` are almost surely bounded by one random variable in `Lᵖ`. -/
private theorem exists_memLp_forall_mem_norm_le (hX : Martingale X 𝓕 P) {s t : ι} (hst : s ≤ t)
    [SigmaFinite (P.trim (𝓕.le s))] {D : Set ι} (hD : D.Countable) (hDst : D ⊆ Set.Icc s t)
    (hp : 1 < p) (hXt : MemLp (X t) p P) :
    ∃ S : Ω → ℝ, MemLp S p P ∧ ∀ᵐ ω ∂P, ∀ r ∈ D, ‖X r ω‖ ≤ S ω := by
  -- The filtration is σ-finite from time `s` on.
  have hτ : Monotone ((↑) : Set.Ici s → ι) := fun _ _ h ↦ h
  have : SigmaFiniteFiltration P (𝓕.comp hτ) :=
    Filtration.sigmaFiniteFiltration_comp_of_le hτ (n := s) Subtype.property
  obtain ⟨S, hS, hXS⟩ := (hX.comp hτ).martingaleOnCover.exists_memLp_forall_mem_norm_le
    (n := ⟨t, hst⟩) (hD.preimage Subtype.val_injective) (fun _ hr ↦ (hDst hr).2) hp hXt
  exact ⟨S, hS, hXS.mono fun ω h r hr ↦ h ⟨r, (hDst hr).1⟩ hr⟩

variable [TopologicalSpace ι] [OrderTopology ι]

omit [CompleteSpace E] [CompleteSpace F] in
/-- For a finite measure, along grids of `[s, t]` which become dense, the sums of the products of
the increments of a path without jumps and of a path of bounded variation, stopped when the
variation along the grid exceeds a level, have norms whose integrals tend to `0`. The two processes
need no measurability, only a domination on the grids; when the stopped sums are a.e. strongly
measurable, this is convergence to `0` in `L¹`. -/
private theorem tendsto_integral_norm_sum_variationGate [IsFiniteMeasure P] [CompactIccSpace ι]
    (B : E →L[ℝ] F →L[ℝ] G) (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) {s t : ι}
    (hYv : ∀ᵐ ω ∂P, BoundedVariationOn (Y · ω) (Set.Icc s t))
    {u : ℕ → ℕ → ι} (hu : ∀ k, Monotone (u k)) (hmem : ∀ k i, u k i ∈ Set.Icc s t)
    (hdense : ∀ a ∈ Set.Icc s t, ∀ b ∈ Set.Icc s t, (Set.Ioo a b).Nonempty →
      ∃ d ∈ Set.Ioo a b, ∀ᶠ k in atTop, ∃ i ≤ k + 1, u k i = d)
    {S R : Ω → ℝ} (hS : MemLp S p P) (hR : MemLp R q P)
    (hXS : ∀ᵐ ω ∂P, ∀ k i, ‖X (u k i) ω‖ ≤ S ω) (hYR : ∀ᵐ ω ∂P, ∀ k i, ‖Y (u k i) ω‖ ≤ R ω)
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k ↦ ∫ ω, ‖∑ i ∈ range (k + 1), variationGate (fun j ↦ Y (u k j) ω) c i •
      B (X (u k (i + 1)) ω - X (u k i) ω) (Y (u k (i + 1)) ω - Y (u k i) ω)‖ ∂P) atTop (𝓝 0) := by
  have hterm (k i : ℕ) (ω : Ω) : ‖variationGate (fun j ↦ Y (u k j) ω) c i •
      B (X (u k (i + 1)) ω - X (u k i) ω) (Y (u k (i + 1)) ω - Y (u k i) ω)‖ ≤
      ‖B‖ * (‖X (u k (i + 1)) ω - X (u k i) ω‖ *
        (variationGate (fun j ↦ Y (u k j) ω) c i * ‖Y (u k (i + 1)) ω - Y (u k i) ω‖)) := by
    rw [norm_smul, Real.norm_of_nonneg (variationGate_nonneg _ c i)]
    refine (mul_le_mul_of_nonneg_left (B.le_opNorm₂ _ _) (variationGate_nonneg _ c i)).trans_eq ?_
    ring
  have hint : Integrable (fun ω ↦ ‖B‖ * (2 * S ω * (c + 2 * R ω))) P :=
    ((hS.const_mul 2).integrable_mul ((memLp_const c).add (hR.const_mul 2))).const_mul ‖B‖
  refine tendsto_integral_zero_of_dominated_convergence hint (.of_forall fun k ↦ ?_) ?_
  · filter_upwards [hXS, hYR] with ω hXω hYω
    have hY' := sum_variationGate_mul_le (b := fun j ↦ Y (u k j) ω) (C := R ω) hc (m := k + 1)
      fun i _ ↦ hYω k i
    rw [norm_norm]
    refine (norm_sum_le_of_le _ fun i _ ↦ hterm k i ω).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hY'
      (mul_nonneg zero_le_two ((norm_nonneg _).trans (hXω k 0))))) (norm_nonneg B)
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (variationGate_nonneg _ c i) (norm_nonneg _))
    linarith [norm_sub_le (X (u k (i + 1)) ω) (X (u k i) ω), hXω k (i + 1), hXω k i]
  · filter_upwards [hXj, hYv] with ω hXω hYω
    have hlim := (hXω.continuous.continuousOn.tendsto_sum_dist_mul_dist_of_grid
      (fun a _ b _ hab ↦ (hXω.eq_of_covBy hab).symm) hYω (fun k ↦ (hu k).monotoneOn _)
      (fun k i _ ↦ hmem k i) fun a ha b hb hab ↦
        have ⟨_, hd, hk⟩ := hdense a ha b hb hab
        hk.mono fun _ ⟨i, hi, h⟩ ↦ ⟨i, hi, h ▸ hd⟩).const_mul ‖B‖
    rw [mul_zero] at hlim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    refine (norm_sum_le_of_le _ fun i _ ↦ hterm k i ω).trans ?_
    rw [← mul_sum]
    simp only [dist_eq_norm]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (variationGate_le_one _ c _)

variable [TopologicalSpace.SeparableSpace ι] [CompactIccSpace ι]

/-- On an event known at time `s` and of finite measure, the integral of `B (X t) (Y t)` has the
same value at `t ≥ s` as at `s`, for `X` without jumps and `Y` of bounded variation on `[s, t]`, if
the measure is σ-finite on `𝓕 s`. -/
private theorem setIntegral_bilin_sub_eq_zero (hX : Martingale X 𝓕 P) (hY : Martingale Y 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) (hp : 1 < p) (hq : 1 < q)
    (hXp : ∀ t, MemLp (X t) p P) (hYq : ∀ t, MemLp (Y t) q P)
    (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) {s t : ι} (hst : s ≤ t)
    (hYv : ∀ᵐ ω ∂P, BoundedVariationOn (Y · ω) (Set.Icc s t)) [SigmaFinite (P.trim (𝓕.le s))]
    {H : Set Ω} (hH : MeasurableSet[𝓕 s] H) (hPH : P H < ∞) :
    ∫ ω in H, (B (X t ω) (Y t ω) - B (X s ω) (Y s ω)) ∂P = 0 := by
  have : IsFiniteMeasure (P.restrict H) := isFiniteMeasure_restrict.2 hPH.ne
  obtain ⟨u, hu, hu₀, hut, hmem, hdense⟩ := exists_seq_monotone_grid_mem_Ioo hst
  -- Both processes are dominated on the set `D` of all the points of the grids, a countable set.
  let D : Set ι := Set.range fun a : ℕ × ℕ ↦ u a.1 a.2
  have hD : D ⊆ Set.Icc s t := Set.range_subset_iff.2 fun a ↦ hmem a.1 a.2
  obtain ⟨S, hS, hXS⟩ :=
    exists_memLp_forall_mem_norm_le hX hst (Set.countable_range _) hD hp (hXp t)
  obtain ⟨R, hR, hYR⟩ :=
    exists_memLp_forall_mem_norm_le hY hst (Set.countable_range _) hD hq (hYq t)
  replace hXS : ∀ᵐ ω ∂P, ∀ k i, ‖X (u k i) ω‖ ≤ S ω := hXS.mono fun ω h k i ↦ h _ ⟨(k, i), rfl⟩
  replace hYR : ∀ᵐ ω ∂P, ∀ k i, ‖Y (u k i) ω‖ ≤ R ω := hYR.mono fun ω h k i ↦ h _ ⟨(k, i), rfl⟩
  -- The variation of `Y` over all the points of the grids bounds the variation along each grid.
  let W (ω : Ω) : ℝ := (eVariationOn (Y · ω) D).toReal
  let N (n k : ℕ) (ω : Ω) : G := ∑ i ∈ range (k + 1), variationGate (fun j ↦ Y (u k j) ω) n i •
    B (X (u k (i + 1)) ω - X (u k i) ω) (Y (u k (i + 1)) ω - Y (u k i) ω)
  have hSR : Integrable (fun ω ↦ 2 * ‖B‖ * (S ω * R ω)) P :=
    (hS.integrable_mul hR).const_mul _
  have hWm : Measurable W := ((Set.countable_range _).measurable_eVariationOn fun r _ ↦
    (hY.stronglyAdapted r).mono (𝓕.le r)).ennreal_toReal
  have hWsum : ∀ᵐ ω ∂P, ∀ k, ∑ j ∈ range (k + 1), ‖Y (u k (j + 1)) ω - Y (u k j) ω‖ ≤ W ω := by
    filter_upwards [hYv] with ω hω k
    simpa only [dist_eq_norm] using
      (hω.mono hD).sum_dist_le ((hu k).monotoneOn _) fun i _ ↦ ⟨(k, i), rfl⟩
  -- For a fixed level `n`, the stopped sums of products of increments tend to `0` in `L¹(H)`.
  have hN (n : ℕ) : Tendsto (fun k ↦ ∫ ω in H, ‖N n k ω‖ ∂P) atTop (𝓝 0) :=
    tendsto_integral_norm_sum_variationGate B (ae_restrict_of_ae hXj) (ae_restrict_of_ae hYv) hu
      hmem hdense (hS.restrict H) (hR.restrict H) (ae_restrict_of_ae hXS) (ae_restrict_of_ae hYR)
      n.cast_nonneg
  have hAm (n : ℕ) : MeasurableSet {ω | (n : ℝ) ≤ W ω} := measurableSet_le measurable_const hWm
  have hle (n : ℕ) : ‖∫ ω in H, (B (X t ω) (Y t ω) - B (X s ω) (Y s ω)) ∂P‖ ≤
      ∫ ω in {ω | (n : ℝ) ≤ W ω}, 2 * ‖B‖ * (S ω * R ω) ∂P := by
    rw [← integral_indicator (hAm n), ← integral_indicator_one_smul (𝕜 := ℝ) (𝓕.le s H hH)]
    refine ge_of_tendsto' (by simpa using (hN n).const_add _) fun k ↦ ?_
    have := norm_integral_smul_sub_le hX hY B (m := k + 1) (hu k) hXp hYq
      (h := H.indicator fun _ ↦ 1) ((hu₀ k).symm ▸ stronglyMeasurable_const.indicator hH)
      (fun ω ↦ (norm_indicator_le_norm_self _ _).trans (by simp)) hS hR
      (hXS.mono fun ω hω i _ ↦ hω k i) (hYR.mono fun ω hω i _ ↦ hω k i) (hAm n)
      (c := n) (hWsum.mono fun ω hω hωA ↦ (hω k).trans (not_le.1 hωA).le)
    rw [← integral_indicator_one_smul (𝕜 := ℝ) (𝓕.le s H hH) (f := fun ω ↦ ‖N n k ω‖)]
    simpa only [hu₀, hut, norm_smul, norm_indicator_eq_indicator_norm, norm_one, smul_eq_mul]
      using this
  exact norm_le_zero_iff.1 (ge_of_tendsto'
    ((tendsto_setIntegral_setOf_le hSR hWm).comp tendsto_natCast_atTop_atTop) hle)

/-- **The product of a martingale without jumps and a martingale of finite variation is a
martingale.** Let `X` and `Y` be martingales with values in Banach spaces, in `Lᵖ` and `L^q`
respectively at every time, where `p` and `q` are conjugate exponents in `(1, ∞)`. If the paths of
`X` almost surely have no jumps and those of `Y` almost surely have bounded variation on every
compact interval, then `B(X, Y)` is a martingale for every continuous bilinear map `B` with values
in a Banach space. The paths of `Y` need not be right-continuous, and the measure is arbitrary. -/
theorem _root_.MeasureTheory.Martingale.bilin_of_hasNoJumps_of_boundedVariationOn
    [CompleteSpace G] (hX : Martingale X 𝓕 P) (hY : Martingale Y 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) (hp : 1 < p) (hq : 1 < q)
    (hXp : ∀ t, MemLp (X t) p P) (hYq : ∀ t, MemLp (Y t) q P)
    (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω))
    (hYv : ∀ s t, ∀ᵐ ω ∂P, BoundedVariationOn (Y · ω) (Set.Icc s t)) :
    Martingale (fun t ω ↦ B (X t ω) (Y t ω)) 𝓕 P := by
  have hint (t : ι) : Integrable (fun ω ↦ B (X t ω) (Y t ω)) P :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hXp t) (hYq t))
  have hadapted : StronglyAdapted 𝓕 fun t ω ↦ B (X t ω) (Y t ω) := fun t ↦
    B.continuous₂.comp_stronglyMeasurable ((hX.stronglyAdapted t).prodMk (hY.stronglyAdapted t))
  refine ⟨hadapted, fun {s t} hst ↦ ?_⟩
  by_cases hσ : SigmaFinite (P.trim (𝓕.le s))
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hint t)
      (fun _ _ _ ↦ (hint s).integrableOn) (fun H hH hPH ↦ ?_)
      (hadapted s).aestronglyMeasurable).symm
    have h := setIntegral_bilin_sub_eq_zero hX hY B hp hq hXp hYq hXj hst (hYv s t) hH hPH
    rw [integral_sub (hint t).integrableOn (hint s).integrableOn] at h
    exact (sub_eq_zero.1 h).symm
  · rw [condExp_of_not_sigmaFinite (𝓕.le s) hσ]
    filter_upwards [hX.ae_eq_zero_of_not_sigmaFinite hσ] with ω h
    simp [h]

end Bilinear

end TauCeti
