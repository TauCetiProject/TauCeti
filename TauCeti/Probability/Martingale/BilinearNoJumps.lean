/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.Basic
public import TauCeti.Topology.Order.HasNoJumps
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.QuadraticSums.DenseGrid
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Martingale.MaximalInequality.Lp
import TauCeti.Probability.Martingale.SecondMoment
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.DenseGrid

/-!
# The product of a martingale without jumps and a martingale of finite variation

Let `X` and `Y` be martingales with values in Banach spaces and in `L²` at every time. If the paths
of `X` have no jumps and those of `Y` are right-continuous and of bounded variation on every compact
interval, then `B(X, Y)` is a martingale for every continuous bilinear map `B`
(`MeasureTheory.Martingale.bilin_of_hasNoJumps_of_boundedVariationOn`). In other words, `X` and `Y`
have zero covariation. In general, the martingale property of `B(X, Y)` fails because of the
products of the increments of `X` and `Y`; here their sums along finer and finer grids tend to zero.

The times form a second-countable linear order with its order topology and compact closed intervals,
such as `ℝ≥0`, `[0, T]` or `ℕ`. The measure is finite and no condition is imposed on the filtration.
Jumps are understood in the sense of `TauCeti.HasNoJumps`: at a time with an immediate predecessor,
the jump is the increment from it. The variation of `Y` is not assumed to be integrable.

## Proof

Fix `s ≤ t` and grids of `[s, t]` which become dense. The integral of the increment of `B(X, Y)`
from `s` to `t` on an event of time `s` is that of the sum of the products of the increments along
the grid. This sum tends to zero almost surely, but it need not be dominated, since the variation of
`Y` need not be in `L²`. It is therefore stopped at the first point of the grid where the variation
of `Y` along the grid exceeds a level `n`. The stopped sum is at most
`2 ‖B‖ (n + 2 sup ‖Y‖) sup ‖X‖`, which is integrable by Doob's `L²` inequality. The error made by
stopping is at most `2 ‖B‖ sup ‖X‖ sup ‖Y‖`, on an event which decreases to a null set as `n` tends
to infinity.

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
  induction m with
  | zero => simpa using add_nonneg hc (mul_nonneg zero_le_two ((norm_nonneg _).trans (hC 0 le_rfl)))
  | succ m ih =>
    rw [sum_range_succ]
    by_cases h : ∑ j ∈ range m, ‖b (j + 1) - b j‖ ≤ c
    · have h₁ : ∑ i ∈ range m, variationGate b c i * ‖b (i + 1) - b i‖ ≤
          ∑ j ∈ range m, ‖b (j + 1) - b j‖ := sum_le_sum fun i _ ↦
        mul_le_of_le_one_left (norm_nonneg _) (variationGate_le_one b c i)
      have h₂ := mul_le_of_le_one_left (norm_nonneg (b (m + 1) - b m)) (variationGate_le_one b c m)
      linarith [norm_sub_le (b (m + 1)) (b m), hC m (by omega), hC (m + 1) le_rfl]
    · simpa [variationGate, h] using ih fun i hi ↦ hC i (by omega)

/-- Summing the increments of `x` while the variation of `b` is at most `c` amounts to stopping `x`
at some index, which is the last one if the variation never exceeds `c`. -/
private theorem exists_sum_variationGate_smul_sub (b : ℕ → F) (c : ℝ) (x : ℕ → G) (m : ℕ) :
    ∃ σ ≤ m, ∑ i ∈ range m, variationGate b c i • (x (i + 1) - x i) = x σ - x 0 ∧
      (∑ j ∈ range m, ‖b (j + 1) - b j‖ ≤ c → σ = m) := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simp, fun _ ↦ rfl⟩
  | succ m ih =>
    obtain ⟨σ, hσ, hsum, hσm⟩ := ih
    by_cases h : ∑ j ∈ range m, ‖b (j + 1) - b j‖ ≤ c
    · refine ⟨m + 1, le_rfl, ?_, fun _ ↦ rfl⟩
      rw [sum_range_succ, hsum, hσm h]
      simp [variationGate, h]
    · refine ⟨σ, by omega, by simpa [sum_range_succ, variationGate, h] using hsum, fun h' ↦ ?_⟩
      rw [sum_range_succ] at h'
      exact absurd (by linarith [norm_nonneg (b (m + 1) - b m)]) h

/-- The gate of the variation of an adapted sequence is measurable with respect to the past. -/
private theorem stronglyMeasurable_variationGate {ι Ω : Type*} [Preorder ι]
    {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {Y : ι → Ω → F}
    (hY : StronglyAdapted 𝓕 Y) {u : ℕ → ι} (hu : Monotone u) (c : ℝ) (i : ℕ) :
    StronglyMeasurable[𝓕 (u i)] fun ω ↦ variationGate (fun j ↦ Y (u j) ω) c i := by
  have hw : StronglyMeasurable[𝓕 (u i)] fun ω ↦
      ∑ j ∈ range i, ‖Y (u (j + 1)) ω - Y (u j) ω‖ :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      ((hY.stronglyMeasurable_le (hu (Finset.mem_range.1 hj))).sub
        (hY.stronglyMeasurable_le (hu (Finset.mem_range.1 hj).le))).norm
  exact .ite (hw.measurableSet_le stronglyMeasurable_const) stronglyMeasurable_const
    stronglyMeasurable_const

end Discrete

/-! ### The product of a martingale without jumps and a martingale of finite variation -/

section Bilinear

variable {ι Ω E F G : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {X : ι → Ω → E} {Y : ι → Ω → F}

/-- Along a grid, and stopping when the variation of `Y` along the grid exceeds `c`, the sum of the
increments of `B (X t) (Y t)` and the sum of the products of the increments of `X` and `Y` have the
same integral against a bounded weight known at the initial time. -/
private theorem integral_smul_sub_eq (hX : Martingale X 𝓕 P) (hY : Martingale Y 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) {u : ℕ → ι} (hu : Monotone u) (m : ℕ)
    (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 P)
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
  have hBi {f : Ω → E} {g : Ω → F} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
      Integrable (fun ω ↦ B (f ω) (g ω)) P :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hf hg)
  simp_rw [smul_sum, smul_smul]
  rw [integral_finsetSum _ fun i _ ↦ hsmul i
      (f := fun ω ↦ B (X (u (i + 1)) ω) (Y (u (i + 1)) ω) - B (X (u i) ω) (Y (u i) ω))
      ((hBi (hX2 _) (hY2 _)).sub (hBi (hX2 _) (hY2 _))),
    integral_finsetSum _ fun i _ ↦ hsmul i
      (hBi (f := fun ω ↦ X (u (i + 1)) ω - X (u i) ω)
        (g := fun ω ↦ Y (u (i + 1)) ω - Y (u i) ω)
        ((hX2 _).sub (hX2 _)) ((hY2 _).sub (hY2 _)))]
  exact sum_congr rfl fun i _ ↦ (hX.integral_smul_bilin_sub_sub hY B (hu i.le_succ) (hX2 _)
    (hY2 _) (hgm i).aestronglyMeasurable (ae_of_all _ (hg1 i))).symm

/-- Along a grid, the integral of an increment of `B (X t) (Y t)` against an initial weight `h`
is at most an error on the event that the variation of `Y` along the grid exceeds `c`, plus the
integral of a stopped sum of products of increments. -/
private theorem norm_integral_smul_sub_le (hX : Martingale X 𝓕 P) (hY : Martingale Y 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) {u : ℕ → ι} {m : ℕ} (hu : Monotone u)
    (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 P)
    {h : Ω → ℝ} (hh : StronglyMeasurable[𝓕 (u 0)] h) (hh1 : ∀ ω, ‖h ω‖ ≤ 1)
    {S R : Ω → ℝ} (hS : MemLp S 2 P) (hR : MemLp R 2 P)
    (hXS : ∀ᵐ ω ∂P, ∀ i ≤ m, ‖X (u i) ω‖ ≤ S ω) (hYR : ∀ᵐ ω ∂P, ∀ i ≤ m, ‖Y (u i) ω‖ ≤ R ω)
    {A : Set Ω} (hA : MeasurableSet A) {c : ℝ}
    (hAc : ∀ ω ∉ A, ∑ j ∈ range m, ‖Y (u (j + 1)) ω - Y (u j) ω‖ ≤ c) :
    ‖∫ ω, h ω • (B (X (u m) ω) (Y (u m) ω) - B (X (u 0) ω) (Y (u 0) ω)) ∂P‖ ≤
      ∫ ω, A.indicator (fun ω ↦ 2 * ‖B‖ * (S ω * R ω)) ω ∂P +
      ∫ ω, ‖∑ i ∈ range m, variationGate (fun j ↦ Y (u j) ω) c i •
        B (X (u (i + 1)) ω - X (u i) ω) (Y (u (i + 1)) ω - Y (u i) ω)‖ ∂P := by
  let g (i : ℕ) (ω : Ω) : ℝ := variationGate (fun j ↦ Y (u j) ω) c i
  let x (i : ℕ) (ω : Ω) : G := B (X (u i) ω) (Y (u i) ω)
  let Q (ω : Ω) : G := ∑ i ∈ range m, g i ω • (x (i + 1) ω - x i ω)
  let N (ω : Ω) : G := ∑ i ∈ range m, g i ω •
    B (X (u (i + 1)) ω - X (u i) ω) (Y (u (i + 1)) ω - Y (u i) ω)
  have hx (i : ℕ) : Integrable (x i) P :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hX2 _) (hY2 _))
  have hsmul {k : Ω → ℝ} (hk : StronglyMeasurable k) (hk1 : ∀ ω, ‖k ω‖ ≤ 1) {f : Ω → G}
      (hf : Integrable f P) : Integrable (fun ω ↦ k ω • f ω) P :=
    hf.bdd_smul 1 hk.aestronglyMeasurable (ae_of_all _ hk1)
  have hg (i : ℕ) {f : Ω → G} (hf : Integrable f P) : Integrable (fun ω ↦ g i ω • f ω) P :=
    hsmul ((stronglyMeasurable_variationGate hY.stronglyAdapted hu c i).mono (𝓕.le _))
      (fun ω ↦ by simpa only [Real.norm_of_nonneg (variationGate_nonneg _ c i)] using
        variationGate_le_one _ c i) hf
  have hQ : Integrable Q P := integrable_finsetSum _ fun i _ ↦ hg i ((hx (i + 1)).sub (hx i))
  have hN : Integrable N P := integrable_finsetSum _ fun i _ ↦ hg i <|
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 ((hX2 _).sub (hX2 _)) ((hY2 _).sub (hY2 _)))
  have hh' : StronglyMeasurable h := hh.mono (𝓕.le _)
  have hsplit : ∫ ω, h ω • (x m ω - x 0 ω) ∂P =
      ∫ ω, h ω • (x m ω - x 0 ω - Q ω) ∂P + ∫ ω, h ω • N ω ∂P := by
    rw [← integral_smul_sub_eq hX hY B hu m hX2 hY2 hh hh1 c,
      ← integral_add (hsmul hh' hh1 (f := fun ω ↦ x m ω - x 0 ω - Q ω)
        (((hx m).sub (hx 0)).sub hQ)) (hsmul hh' hh1 hQ)]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [← smul_add, sub_add_cancel])
  have hle {k : Ω → G} (ω : Ω) : ‖h ω • k ω‖ ≤ ‖k ω‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hh1 ω)
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (norm_integral_le_of_norm_le ?_ ?_)
    (norm_integral_le_of_norm_le hN.norm (ae_of_all _ hle)))
  · exact ((memLp_one_iff_integrable.1 (hS.mul (r := 1) hR)).const_mul _).indicator hA
  filter_upwards [hXS, hYR] with ω hS hR
  refine (hle (k := fun ω ↦ x m ω - x 0 ω - Q ω) ω).trans ?_
  obtain ⟨σ, hσ, hsum, hσm⟩ :=
    exists_sum_variationGate_smul_sub (fun j ↦ Y (u j) ω) c (fun i ↦ x i ω) m
  have hD : x m ω - x 0 ω - Q ω = x m ω - x σ ω := by
    rw [show Q ω = x σ ω - x 0 ω from hsum, sub_sub_sub_cancel_right]
  have hbound (i : ℕ) (hi : i ≤ m) : ‖x i ω‖ ≤ ‖B‖ * (S ω * R ω) := by
    refine (B.le_opNorm₂ _ _).trans ?_
    rw [mul_assoc]
    gcongr
    exacts [(norm_nonneg _).trans (hS i hi), hS i hi, hR i hi]
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, hD]
    linarith [norm_sub_le (x m ω) (x σ ω), hbound m le_rfl, hbound σ hσ]
  · rw [Set.indicator_of_notMem hω, hD, hσm (hAc ω hω), sub_self, norm_zero]

variable [TopologicalSpace ι] [OrderTopology ι] [IsFiniteMeasure P]

/-- Along grids of `[s, t]` which become dense, the sums of the products of the increments of a path
without jumps and of a path of bounded variation, stopped when the variation along the grid exceeds
a level, tend to `0` in `L¹`. -/
private theorem tendsto_integral_norm_sum_variationGate [CompactIccSpace ι]
    (hX : Martingale X 𝓕 P) (hY : Martingale Y 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G)
    (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) {s t : ι}
    (hYv : ∀ᵐ ω ∂P, BoundedVariationOn (Y · ω) (Set.Icc s t))
    {u : ℕ → ℕ → ι} (hu : ∀ k, Monotone (u k)) (hmem : ∀ k i, u k i ∈ Set.Icc s t)
    (hdense : ∀ a ∈ Set.Icc s t, ∀ b ∈ Set.Icc s t, (Set.Ioo a b).Nonempty →
      ∃ d ∈ Set.Ioo a b, ∀ᶠ k in atTop, ∃ i ≤ k + 1, u k i = d)
    {S R : Ω → ℝ} (hS : MemLp S 2 P) (hR : MemLp R 2 P) (hS0 : ∀ ω, 0 ≤ S ω)
    (hXS : ∀ᵐ ω ∂P, ∀ r ≤ t, ‖X r ω‖ ≤ S ω) (hYR : ∀ᵐ ω ∂P, ∀ r ≤ t, ‖Y r ω‖ ≤ R ω)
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
  have hint : Integrable (fun ω ↦ ‖B‖ * (2 * S ω * (c + 2 * R ω))) P := by
    have h₁ := (hS.integrable one_le_two).const_mul (2 * c)
    have h₂ := (memLp_one_iff_integrable.1 (hS.mul (r := 1) hR)).const_mul 4
    refine ((h₁.add h₂).const_mul ‖B‖).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have hm (r : ι) : AEStronglyMeasurable (X r) P := (hX.integrable r).aestronglyMeasurable
  have hm' (r : ι) : AEStronglyMeasurable (Y r) P := (hY.integrable r).aestronglyMeasurable
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence _ (fun k ↦ (Finset.aestronglyMeasurable_fun_sum _
    fun i _ ↦ (((stronglyMeasurable_variationGate hY.stronglyAdapted (hu k) c i).mono
      (𝓕.le _)).aestronglyMeasurable.smul (B.aestronglyMeasurable_comp₂ ((hm _).sub (hm _))
        ((hm' _).sub (hm' _))))).norm) hint (fun k ↦ ?_) ?_
  · filter_upwards [hXS, hYR] with ω hXω hYω
    have hY' := sum_variationGate_mul_le (b := fun j ↦ Y (u k j) ω) (C := R ω) hc (m := k + 1)
      fun i _ ↦ hYω _ (hmem k i).2
    rw [norm_norm]
    refine (norm_sum_le_of_le _ fun i _ ↦ hterm k i ω).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hY'
      (mul_nonneg zero_le_two (hS0 ω)))) (norm_nonneg B)
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (variationGate_nonneg _ c i) (norm_nonneg _))
    linarith [norm_sub_le (X (u k (i + 1)) ω) (X (u k i) ω), hXω _ (hmem k (i + 1)).2,
      hXω _ (hmem k i).2]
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

variable [SecondCountableTopology ι]

/-- The running supremum of a right-continuous martingale in `L²` is bounded by a random variable
in `L²`. -/
private theorem exists_memLp_two_forall_norm_le (hX : Martingale X 𝓕 P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {T : ι} (hT : MemLp (X T) 2 P) :
    ∃ S : Ω → ℝ, MemLp S 2 P ∧ (∀ ω, 0 ≤ S ω) ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω‖ ≤ S ω := by
  have hc' : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t :=
    hc.mono fun _ h t _ ↦ h t
  refine ⟨_, hX.memLp_toReal_iSup_eNorm hc' ENNReal.one_lt_two ENNReal.ofNat_ne_top hT,
    fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNorm (fun ω ↦ ⨆ t ≤ T, ‖X t ω‖ₑ) 2 P ≠ ∞ :=
    ((hX.eLpNorm_iSup_eNorm_le hc' ENNReal.one_lt_two ENNReal.ofNat_ne_top).trans_lt
      (ENNReal.mul_lt_top (ENNReal.div_lt_top (by simp)
        (tsub_pos_of_lt ENNReal.one_lt_two).ne') hT.eLpNorm_lt_top)).ne
  filter_upwards [ae_lt_top_of_eLpNorm_ne_top two_ne_zero hfin] with ω hω t ht
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hω.ne (le_iSup₂ (f := fun t _ ↦ ‖X t ω‖ₑ) t ht)

/-- The integral of `B (X t) (Y t)` against a bounded weight known at time `s` has the same value at
`t ≥ s` as at `s`, for `X` without jumps and `Y` of bounded variation on `[s, t]`. -/
private theorem integral_smul_bilin_sub_eq_zero [CompactIccSpace ι] (hX : Martingale X 𝓕 P)
    (hY : Martingale Y 𝓕 P) (B : E →L[ℝ] F →L[ℝ] G)
    (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 P)
    (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) (hYc : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω)) {s t : ι}
    (hst : s ≤ t) (hYv : ∀ᵐ ω ∂P, BoundedVariationOn (Y · ω) (Set.Icc s t))
    {h : Ω → ℝ} (hh : StronglyMeasurable[𝓕 s] h) (hh1 : ∀ ω, ‖h ω‖ ≤ 1) :
    ∫ ω, h ω • (B (X t ω) (Y t ω) - B (X s ω) (Y s ω)) ∂P = 0 := by
  obtain ⟨u, hu, hu₀, hut, hmem, hdense⟩ := exists_seq_monotone_grid_mem_Ioo hst
  obtain ⟨S, hS, hS0, hXS⟩ := exists_memLp_two_forall_norm_le hX
    (hXj.mono fun _ h ↦ h.continuous.isRightContinuous) (hX2 t)
  obtain ⟨R, hR, -, hYR⟩ := exists_memLp_two_forall_norm_le hY hYc (hY2 t)
  let w (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range (k + 1), ‖Y (u k (j + 1)) ω - Y (u k j) ω‖
  let W (ω : Ω) : ℝ≥0∞ := ⨆ k, ENNReal.ofReal (w k ω)
  let N (n k : ℕ) (ω : Ω) : G := ∑ i ∈ range (k + 1), variationGate (fun j ↦ Y (u k j) ω) n i •
    B (X (u k (i + 1)) ω - X (u k i) ω) (Y (u k (i + 1)) ω - Y (u k i) ω)
  have hD : Integrable (fun ω ↦ 2 * ‖B‖ * (S ω * R ω)) P :=
    (memLp_one_iff_integrable.1 (hS.mul (r := 1) hR)).const_mul _
  have hYm (r : ι) : StronglyMeasurable (Y r) := (hY.stronglyAdapted r).mono (𝓕.le r)
  have hWm : Measurable W := .iSup fun k ↦ ENNReal.measurable_ofReal.comp <|
    (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ((hYm _).sub (hYm _)).norm).measurable
  have hWfin : ∀ᵐ ω ∂P, W ω < ∞ := hYv.mono fun ω hω ↦ (iSup_le fun k ↦ by
    simpa only [w, dist_eq_norm] using ENNReal.ofReal_le_ofReal
      (hω.sum_dist_le ((hu k).monotoneOn _) fun i _ ↦ hmem k i)).trans_lt ENNReal.ofReal_lt_top
  -- For a fixed level `n`, the stopped sums of products of increments tend to `0` in `L¹`.
  have hN (n : ℕ) : Tendsto (fun k ↦ ∫ ω, ‖N n k ω‖ ∂P) atTop (𝓝 0) :=
    tendsto_integral_norm_sum_variationGate hX hY B hXj hYv hu hmem hdense hS hR hS0 hXS hYR
      n.cast_nonneg
  have hle (n : ℕ) : ‖∫ ω, h ω • (B (X t ω) (Y t ω) - B (X s ω) (Y s ω)) ∂P‖ ≤
      ∫ ω, {ω | (n : ℝ≥0∞) < W ω}.indicator (fun ω ↦ 2 * ‖B‖ * (S ω * R ω)) ω ∂P := by
    refine ge_of_tendsto' (by simpa using (hN n).const_add _) fun k ↦ ?_
    have := norm_integral_smul_sub_le hX hY B (m := k + 1) (hu k) hX2 hY2
      ((hu₀ k).symm ▸ hh) hh1 hS hR (hXS.mono fun ω hω i _ ↦ hω _ (hmem k i).2)
      (hYR.mono fun ω hω i _ ↦ hω _ (hmem k i).2) (measurableSet_lt measurable_const hWm)
      (c := n) fun ω hω ↦ ENNReal.ofReal_le_natCast.1 <|
        (le_iSup (fun k ↦ ENNReal.ofReal (w k ω)) k).trans (not_lt.1 hω)
    simpa only [hu₀, hut] using this
  refine norm_le_zero_iff.1 (ge_of_tendsto' (x := atTop) ?_ hle)
  -- The levels `n` are eventually above the variation of almost every path.
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (hD.indicator (measurableSet_lt measurable_const hWm)).aestronglyMeasurable) hD.norm
    (fun n ↦ ae_of_all _ fun ω ↦ norm_indicator_le_norm_self _ _) ?_
  filter_upwards [hWfin] with ω hω
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω.ne
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (Set.indicator_of_notMem (not_lt.2 (hn.le.trans (by exact_mod_cast hm))) _).symm

/-- **The product of a martingale without jumps and a martingale of finite variation is a
martingale.** Let `X` and `Y` be right-continuous martingales with values in `L²`, for a finite
measure. If the paths of `X` almost surely have no jumps and those of `Y` almost surely have bounded
variation on every compact interval, then `B(X, Y)` is a martingale for every continuous bilinear
map `B`. -/
theorem _root_.MeasureTheory.Martingale.bilin_of_hasNoJumps_of_boundedVariationOn
    [CompactIccSpace ι] [CompleteSpace G] (hX : Martingale X 𝓕 P) (hY : Martingale Y 𝓕 P)
    (B : E →L[ℝ] F →L[ℝ] G) (hX2 : ∀ t, MemLp (X t) 2 P) (hY2 : ∀ t, MemLp (Y t) 2 P)
    (hXj : ∀ᵐ ω ∂P, HasNoJumps (X · ω)) (hYc : ∀ᵐ ω ∂P, IsRightContinuous (Y · ω))
    (hYv : ∀ s t, ∀ᵐ ω ∂P, BoundedVariationOn (Y · ω) (Set.Icc s t)) :
    Martingale (fun t ω ↦ B (X t ω) (Y t ω)) 𝓕 P := by
  have hint (t : ι) : Integrable (fun ω ↦ B (X t ω) (Y t ω)) P :=
    memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hX2 t) (hY2 t))
  have hadapted : StronglyAdapted 𝓕 fun t ω ↦ B (X t ω) (Y t ω) := fun t ↦
    B.continuous₂.comp_stronglyMeasurable ((hX.stronglyAdapted t).prodMk (hY.stronglyAdapted t))
  refine (hadapted.martingale_iff_setIntegral_eq hint).2 fun s t hst A hA ↦ ?_
  have h := integral_smul_bilin_sub_eq_zero hX hY B hX2 hY2 hXj hYc hst (hYv s t)
    (h := A.indicator 1) (stronglyMeasurable_one.indicator hA) fun ω ↦
      (norm_indicator_le_norm_self _ _).trans (by simp)
  have hind (f : Ω → G) : (fun ω ↦ A.indicator (1 : Ω → ℝ) ω • f ω) = A.indicator f := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [hind fun ω ↦ B (X t ω) (Y t ω) - B (X s ω) (Y s ω), integral_indicator (𝓕.le s A hA),
    integral_sub (hint t).integrableOn (hint s).integrableOn] at h
  exact (sub_eq_zero.1 h).symm

end Bilinear

end TauCeti
