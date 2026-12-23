/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.WeaklyUnconditionallyCauchy
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.Probability.RandomSums.Symmetry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.HasLawExists
import TauCeti.Analysis.InnerProductSpace.Orthonormal.WeakSpace
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.BoundedInProbability
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.IndependentSeries.BoundedPartialSums
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Random sign series and copies of `c₀`

Let `r₀, r₁, …` be independent Rademacher signs and let `x₀, x₁, …` be vectors in a real or
complex Banach space `X`. In `c₀` the coordinate vectors have signed partial sums of norm one,
so the sign series `∑ rⱼ xⱼ` has bounded partial sums at every outcome although its terms do not
tend to zero. This file proves that this is the only obstruction (Kwapień):

* `TauCeti.Probability.tendsto_zero_of_ae_bounded_rademacher_partialSum`: if `X` contains no copy
  of `c₀`, that is admits no bounded-below continuous linear map `C₀(ℕ, 𝕜) →L[𝕜] X`, and the
  partial sums of `∑ rⱼ xⱼ` are almost surely bounded, then `xⱼ → 0`;
* `forall_tendsto_zero_of_ae_bounded_rademacher_partialSum_iff_forall_not_antilipschitzWith`:
  on any probability space carrying an independent Rademacher sequence, this property of
  deterministic sequences characterizes the Banach spaces containing no copy of `c₀`;
* `TauCeti.Probability.tendsto_zero_of_bddAbove_rademacherMoment`: the moment form of the test, in
  which uniformly bounded Rademacher `q`-th moments of the initial segments `x₀, …, xₙ₋₁`, for some
  `0 < q`, force `xⱼ → 0` when `X` contains no copy of `c₀`.

The signs are real, and act through real scalars also on a complex space. The same test works
with any independent scalar coefficients `uᵢ` whose laws are invariant under negation:

* `TauCeti.Probability.ae_tendsto_smul_zero_of_ae_bounded_partialSum`: if `X` contains no copy of
  `c₀` and the partial sums of `∑ uᵢ xᵢ` are almost surely bounded, then `uᵢ xᵢ → 0` almost
  surely;
* `forall_tendsto_zero_of_ae_bounded_unit_partialSum_iff_forall_not_antilipschitzWith`: for
  coefficients of modulus one, such as independent Haar phases on a complex space, the unit test
  characterizes the Banach spaces containing no copy of `c₀`;
* `TauCeti.Probability.forall_not_antilipschitzWith_of_forall_tendsto_zero_of_ae_bounded`: a copy
  of `c₀` violates the test for any coefficients of modulus at most one.

The proof works with the law of the sign sequence on `ℕ → ℝ`, which is invariant under
negation of any finite set of coordinates. Choose `M` such that the event `A` that every partial
sum has norm at most `M` has probability greater than `1/2`. Reflecting the signs outside a
finite set `F` of indices preserves the law and fixes each sign cylinder on `F`; if `A` occupies
more than half of the cylinder of a sign pattern `ε` on `F`, the two events meet there, and the
average of the two corresponding sums bounds `‖∑_{j ∈ F} εⱼ xⱼ‖` by `M`. The signs form an
orthonormal family in `L²`, so by Bessel's inequality the correlation of each fixed event with
`rⱼ` tends to zero. Inductively one can therefore choose indices along which `xⱼ` stays away from
zero such that `A` keeps more than half of every sign cylinder. The resulting subsequence has
uniformly bounded finite subsums, so the Bessaga–Pełczyński criterion
`TauCeti.summable_of_forall_not_antilipschitzWith` makes it summable, which is impossible.

For sign-symmetric coefficients, independent Rademacher signs `σᵢ` on an auxiliary product
space do not change the joint law of `(σᵢ uᵢ)ᵢ`. By Fubini's theorem, almost every realization
`zᵢ = uᵢ(ω)` is then a deterministic coefficient sequence for which `∑ σᵢ zᵢ xᵢ` has almost
surely bounded partial sums, and the sign test applies to the vectors `zᵢ xᵢ`.

## References

* S. Kwapień, *On Banach spaces containing c₀*, Studia Math. 52 (1974), 187–188.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Section 6.4, pp. 40–43.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Function ZeroAtInftyContinuousMap
open scoped NNReal Topology ZeroAtInfty InnerProductSpace

namespace TauCeti.Probability

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

section SignLaw

/-! ### Laws of sign sequences invariant under finite reflections -/

/-- Negation of the coordinates in `T`. -/
private def reflect (T : Finset ℕ) (σ : ℕ → ℝ) : ℕ → ℝ :=
  fun i ↦ if i ∈ T then -σ i else σ i

private theorem measurable_reflect (T : Finset ℕ) : Measurable (reflect T) :=
  measurable_pi_iff.2 fun i ↦ by unfold reflect; split_ifs <;> fun_prop

/-- The sign pattern equal to `1` on `S` and to `-1` off `S`. -/
private def signPattern (S : Finset ℕ) (i : ℕ) : ℝ :=
  if i ∈ S then 1 else -1

private theorem signPattern_eq_one_or (S : Finset ℕ) (i : ℕ) :
    signPattern S i = 1 ∨ signPattern S i = -1 := by
  unfold signPattern; split_ifs <;> simp

/-- The sign sequences following the pattern of `S` at the coordinates in `F`. -/
private def cyl (F S : Finset ℕ) : Set (ℕ → ℝ) :=
  ⋂ i ∈ F, {σ | σ i = signPattern S i}

private theorem mem_cyl {F S : Finset ℕ} {σ : ℕ → ℝ} :
    σ ∈ cyl F S ↔ ∀ i ∈ F, σ i = signPattern S i := by
  simp [cyl]

private theorem measurableSet_cyl (F S : Finset ℕ) : MeasurableSet (cyl F S) :=
  F.measurableSet_biInter fun i _ ↦ measurableSet_eq_fun (measurable_pi_apply i) measurable_const

private theorem cyl_empty (S : Finset ℕ) : cyl ∅ S = Set.univ := by
  simp [cyl]

private theorem cyl_inter (F S : Finset ℕ) : cyl F (S ∩ F) = cyl F S := by
  ext σ
  simp only [mem_cyl, signPattern]
  exact forall₂_congr fun i hi ↦ by simp [hi]

private theorem cyl_insert (j : ℕ) (F S : Finset ℕ) :
    cyl (insert j F) S = cyl F S ∩ {σ | σ j = signPattern S j} := by
  ext σ
  simp only [mem_cyl, forall_mem_insert, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_comm

variable (𝕜) in
/-- The sign sequences whose partial sums against `x` all have norm at most `M`. -/
private def boundedEvent (x : ℕ → X) (M : ℝ) : Set (ℕ → ℝ) :=
  {σ | ∀ n, ‖∑ i ∈ range n, (σ i : 𝕜) • x i‖ ≤ M}

private theorem continuous_norm_sum_smul (x : ℕ → X) (s : Finset ℕ) :
    Continuous fun σ : ℕ → ℝ ↦ ‖∑ i ∈ s, (σ i : 𝕜) • x i‖ := by
  fun_prop

private theorem measurableSet_boundedEvent (x : ℕ → X) (M : ℝ) :
    MeasurableSet (boundedEvent 𝕜 x M) := by
  rw [boundedEvent, Set.ofPred_forall]
  exact (isClosed_iInter fun n ↦
    isClosed_le (continuous_norm_sum_smul x (range n)) continuous_const).measurableSet

variable {ν : Measure (ℕ → ℝ)}

/-- If the event of bounded partial sums occupies more than half of a sign cylinder on `F`, the
sign pattern on `F` has a bounded sum: reflecting the signs outside `F` preserves the law and the
cylinder, and the two sums at a common outcome average to the sum over `F`. -/
private theorem norm_sum_signPattern_smul_le [IsFiniteMeasure ν]
    (hrefl : ∀ T : Finset ℕ, ν.map (reflect T) = ν) {x : ℕ → X} {M : ℝ} {F S : Finset ℕ}
    (h : ν.real (cyl F S) < 2 * ν.real (boundedEvent 𝕜 x M ∩ cyl F S)) :
    ‖∑ i ∈ F, (signPattern S i : 𝕜) • x i‖ ≤ M := by
  classical
  obtain ⟨N, hN⟩ := F.exists_nat_subset_range
  set T := range N \ F
  set E : Set (ℕ → ℝ) := {σ | ‖∑ i ∈ range N, (σ i : 𝕜) • x i‖ ≤ M}
  have hE : MeasurableSet E :=
    (isClosed_le (continuous_norm_sum_smul x (range N)) continuous_const).measurableSet
  have hC := measurableSet_cyl F S
  have hpre : reflect T ⁻¹' cyl F S = cyl F S := by
    ext σ
    simp only [Set.mem_preimage, mem_cyl, reflect]
    exact forall₂_congr fun i hi ↦ by simp [T, hi]
  have hrefl_meas : ν.real (reflect T ⁻¹' E ∩ cyl F S) = ν.real (E ∩ cyl F S) := by
    rw [← hpre, ← Set.preimage_inter, measureReal_def, measureReal_def,
      ← Measure.map_apply (measurable_reflect T) (hE.inter hC), hrefl, hpre]
  -- The event and its reflection must meet inside the cylinder.
  obtain ⟨σ, ⟨hσE, hσC⟩, hσE'⟩ : ((E ∩ cyl F S) ∩ reflect T ⁻¹' E).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint (E ∩ cyl F S) (reflect T ⁻¹' E ∩ cyl F S) := by
      rw [Set.disjoint_left]
      exact fun σ hσ hσ' ↦ hempty ⟨σ, hσ, hσ'.1⟩
    have hunion := measureReal_union (μ := ν) hdisj ((measurable_reflect T hE).inter hC)
    have hle : ν.real ((E ∩ cyl F S) ∪ (reflect T ⁻¹' E ∩ cyl F S)) ≤ ν.real (cyl F S) :=
      measureReal_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
    have hA : ν.real (boundedEvent 𝕜 x M ∩ cyl F S) ≤ ν.real (E ∩ cyl F S) :=
      measureReal_mono (Set.inter_subset_inter_left _ fun σ hσ ↦ hσ N)
    linarith
  -- Adding the sum at `σ` and at its reflection cancels the coordinates outside `F`.
  have hsum : ∑ i ∈ range N, (σ i : 𝕜) • x i + ∑ i ∈ range N, (reflect T σ i : 𝕜) • x i =
      (2 : 𝕜) • ∑ i ∈ F, (signPattern S i : 𝕜) • x i := by
    rw [← sum_add_distrib, smul_sum, ← sum_subset hN fun i hi hiF ↦ ?_]
    · refine sum_congr rfl fun i hi ↦ ?_
      rw [mem_cyl] at hσC
      simp [reflect, T, hi, hσC i hi, ← add_smul, smul_smul, two_mul]
    · simp [reflect, T, hi, hiF]
  have hnorm : ‖(2 : 𝕜) • ∑ i ∈ F, (signPattern S i : 𝕜) • x i‖ ≤ M + M :=
    hsum ▸ (norm_add_le _ _).trans (add_le_add hσE hσE')
  rw [norm_smul, RCLike.norm_ofNat] at hnorm
  linarith

/-- The coordinates of a law of pairwise independent signs are orthonormal in `L²`, so by
Bessel's inequality their integrals over a fixed event tend to zero. -/
private theorem tendsto_setIntegral_coord (hν : HasKWiseIndepSigns ν (fun σ ↦ σ) 2)
    {D : Set (ℕ → ℝ)} (hD : MeasurableSet D) :
    Tendsto (fun j ↦ ∫ σ in D, σ j ∂ν) atTop (𝓝 0) := by
  classical
  have := (hν.hasLaw 0).isProbabilityMeasure
  have hL (j : ℕ) := (hν.hasLaw j).memLp_rademacherMeasure 2
  let v (j : ℕ) : Lp ℝ 2 ν := (hL j).toLp _
  have hv : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    rw [L2.inner_def, ← hν.integral_mul le_rfl i j]
    refine integral_congr_ae ?_
    filter_upwards [(hL i).coeFn_toLp, (hL j).coeFn_toLp] with σ hi hj
    simp [v, hi, hj, mul_comm]
  have hlim := hv.tendsto_inner_cofinite
    (indicatorConstLp 2 hD.nullMeasurableSet (measure_ne_top ν D) (1 : ℝ))
  rw [Nat.cofinite_eq_atTop] at hlim
  refine hlim.congr fun j ↦ ?_
  rw [real_inner_comm, L2.inner_indicatorConstLp_one]
  refine setIntegral_congr_ae hD ?_
  filter_upwards [(hL j).coeFn_toLp] with σ h _
  exact h

/-- Splitting an event by the value of the sign `σ j`. -/
private theorem two_mul_measureReal_inter_coord (hν : HasKWiseIndepSigns ν (fun σ ↦ σ) 2)
    {j : ℕ} {D : Set (ℕ → ℝ)} (hD : MeasurableSet D) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    2 * ν.real (D ∩ {σ | σ j = s}) = ν.real D + s * ∫ σ in D, σ j ∂ν := by
  have := (hν.hasLaw j).isProbabilityMeasure
  set S := {σ : ℕ → ℝ | σ j = 1}
  have hS : MeasurableSet S := measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hmeas : ν.real (D ∩ S) + ν.real (D ∩ {σ | σ j = -1}) = ν.real D := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      (hν.hasLaw j).measure_inter_add_measure_inter_neg_of_rademacherMeasure hD (Or.inl rfl)]
  -- Almost surely `σ j = 2 · 𝟙_S(σ) - 1`.
  have hint : ∫ σ in D, σ j ∂ν = 2 * ν.real (D ∩ S) - ν.real D := by
    rw [setIntegral_congr_ae hD (g := fun σ ↦ S.indicator (fun _ ↦ (2 : ℝ)) σ - 1) ?_,
      integral_sub ((integrable_const _).indicator hS) (integrable_const _),
      setIntegral_indicator hS, setIntegral_const, setIntegral_const]
    · simp [mul_comm]
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hν.hasLaw j).map_eq]
      with σ hσ _
    rcases hσ with h | h <;> norm_num [S, Set.indicator_apply, h]
  rcases hs with rfl | rfl <;> linarith

/-- If `D'` occupies more than half of `D`, then for all large `j` it occupies more than half of
both halves of `D` cut out by the sign `σ j`. -/
private theorem eventually_lt_two_mul_measureReal_inter
    (hν : HasKWiseIndepSigns ν (fun σ ↦ σ) 2)
    {D D' : Set (ℕ → ℝ)} (hD : MeasurableSet D) (hD' : MeasurableSet D')
    (h : ν.real D < 2 * ν.real D') :
    ∀ᶠ j in atTop, ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ν.real (D ∩ {σ | σ j = s}) < 2 * ν.real (D' ∩ {σ | σ j = s}) := by
  have hlim : Tendsto (fun j ↦ 2 * ∫ σ in D', σ j ∂ν - ∫ σ in D, σ j ∂ν) atTop (𝓝 0) := by
    simpa using ((tendsto_setIntegral_coord hν hD').const_mul 2).sub
      (tendsto_setIntegral_coord hν hD)
  filter_upwards [(Metric.tendsto_nhds.1 hlim) _ (sub_pos.2 h)] with j hj s hs
  rw [Real.dist_0_eq_abs, abs_lt] at hj
  have e₁ := two_mul_measureReal_inter_coord (j := j) hν hD hs
  have e₂ := two_mul_measureReal_inter_coord (j := j) hν hD' hs
  rcases hs with rfl | rfl <;> linarith

/-- If `A` occupies more than half of every sign cylinder on `F`, then for all large `j` it
occupies more than half of every sign cylinder on `insert j F`. -/
private theorem eventually_forall_lt_two_mul_measureReal_cyl_insert
    (hν : HasKWiseIndepSigns ν (fun σ ↦ σ) 2)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) {F : Finset ℕ}
    (hF : ∀ S, ν.real (cyl F S) < 2 * ν.real (A ∩ cyl F S)) :
    ∀ᶠ j in atTop, ∀ S, ν.real (cyl (insert j F) S) < 2 * ν.real (A ∩ cyl (insert j F) S) := by
  have h := (eventually_all_finset F.powerset).2 fun S _ ↦
    eventually_lt_two_mul_measureReal_inter hν (measurableSet_cyl F S)
      (hA.inter (measurableSet_cyl F S)) (hF S)
  filter_upwards [h] with j hj S
  have := hj (S ∩ F) (mem_powerset.2 inter_subset_right) (signPattern S j)
    (signPattern_eq_one_or S j)
  rw [cyl_inter] at this
  rwa [cyl_insert, ← Set.inter_assoc]

/-- If the event of bounded partial sums occupies more than half of every sign cylinder on `F`,
then every finite subsum over a subset of `F` is bounded: it is the average of the all-plus sum
and the sum with signs `+1` on the subset and `-1` off it. -/
private theorem norm_sum_le_of_forall_lt_two_mul_measureReal_cyl [IsFiniteMeasure ν]
    (hrefl : ∀ T : Finset ℕ, ν.map (reflect T) = ν) {x : ℕ → X} {M : ℝ} {F : Finset ℕ}
    (hF : ∀ S, ν.real (cyl F S) < 2 * ν.real (boundedEvent 𝕜 x M ∩ cyl F S)) {S : Finset ℕ}
    (hS : S ⊆ F) : ‖∑ i ∈ S, x i‖ ≤ M := by
  classical
  have key : ∑ i ∈ F, (signPattern F i : 𝕜) • x i + ∑ i ∈ F, (signPattern S i : 𝕜) • x i =
      (2 : 𝕜) • ∑ i ∈ S, x i := by
    rw [← sum_add_distrib]
    calc ∑ i ∈ F, ((signPattern F i : 𝕜) • x i + (signPattern S i : 𝕜) • x i)
        = ∑ i ∈ F, if i ∈ S then (2 : 𝕜) • x i else 0 := sum_congr rfl fun i hi ↦ by
          by_cases his : i ∈ S <;> simp [signPattern, hi, his, two_smul]
      _ = (2 : 𝕜) • ∑ i ∈ S, x i := by rw [sum_ite_mem, inter_eq_right.2 hS, smul_sum]
  have hnorm : ‖(2 : 𝕜) • ∑ i ∈ S, x i‖ ≤ M + M :=
    key ▸ (norm_add_le _ _).trans (add_le_add (norm_sum_signPattern_smul_le hrefl (hF F))
      (norm_sum_signPattern_smul_le hrefl (hF S)))
  rw [norm_smul, RCLike.norm_ofNat] at hnorm
  linarith

/-- **Kwapień's sign test on the law of the signs.** In a Banach space without a copy of `c₀`,
if the partial sums of `∑ σⱼ xⱼ` are bounded by `M` with probability greater than `1/2` under a
law of pairwise independent signs invariant under finite reflections, then `xⱼ → 0`. -/
private theorem tendsto_zero_of_lt_two_mul_measureReal_boundedEvent [CompleteSpace X]
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (hν : HasKWiseIndepSigns ν (fun σ ↦ σ) 2) (hrefl : ∀ T : Finset ℕ, ν.map (reflect T) = ν)
    {x : ℕ → X} {M : ℝ} (hM : 1 < 2 * ν.real (boundedEvent 𝕜 x M)) :
    Tendsto x atTop (𝓝 0) := by
  classical
  have := (hν.hasLaw 0).isProbabilityMeasure
  set A := boundedEvent 𝕜 x M
  have hA : MeasurableSet A := measurableSet_boundedEvent x M
  set G : Finset ℕ → Prop := fun F ↦ ∀ S, ν.real (cyl F S) < 2 * ν.real (A ∩ cyl F S)
  have hG₀ : G ∅ := fun S ↦ by simpa [cyl_empty] using hM
  by_contra hx
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∃ᶠ j in atTop, δ ≤ ‖x j‖ := by
    simpa [Metric.tendsto_nhds, not_eventually, dist_zero_right, frequently_atTop] using hx
  -- Choose indices along which `x` stays away from zero, keeping the cylinder property.
  have hstep (F : Finset ℕ) (hF : G F) :
      ∃ j, δ ≤ ‖x j‖ ∧ (∀ i ∈ F, i < j) ∧ G (insert j F) :=
    (hfreq.and_eventually (((eventually_all_finset F).2 fun i _ ↦ eventually_gt_atTop i).and
      (eventually_forall_lt_two_mul_measureReal_cyl_insert hν hA hF))).exists
  choose! next hnext using hstep
  set F : ℕ → Finset ℕ := fun k ↦ (fun F ↦ insert (next F) F)^[k] ∅
  have hF_succ (k : ℕ) : F (k + 1) = insert (next (F k)) (F k) :=
    iterate_succ_apply' _ _ _
  have hGF (k : ℕ) : G (F k) := by
    induction k with
    | zero => exact hG₀
    | succ k ih => rw [hF_succ]; exact (hnext _ ih).2.2
  have hmono : Monotone F := monotone_nat_of_le_succ fun k ↦ by
    rw [hF_succ]; exact subset_insert _ _
  have hmem (k : ℕ) : next (F k) ∈ F (k + 1) := by rw [hF_succ]; exact mem_insert_self _ _
  have hinj : StrictMono fun k ↦ next (F k) := strictMono_nat_of_lt_succ fun k ↦
    (hnext _ (hGF (k + 1))).2.1 _ (hmem k)
  -- The chosen subsequence has bounded finite subsums, hence is summable.
  have hbdd (s : Finset ℕ) : ‖∑ k ∈ s, x (next (F k))‖ ≤ M := by
    rw [← sum_image (f := x) hinj.injective.injOn]
    refine norm_sum_le_of_forall_lt_two_mul_measureReal_cyl hrefl (hGF (s.sup id + 1))
      fun i hi ↦ ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
    exact hmono (Nat.succ_le_succ (le_sup (f := id) hk)) (hmem k)
  have hsum := summable_of_forall_not_antilipschitzWith hX ⟨M, hbdd⟩
  obtain ⟨k, hk⟩ :=
    (hsum.tendsto_atTop_zero.norm.eventually (gt_mem_nhds (by simpa using hδ))).exists
  exact (hnext _ (hGF k)).1.not_gt (by simpa using hk)

end SignLaw

/-! ### Independent Rademacher sequences -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → ℝ}

/-- Reflecting finitely many independent Rademacher signs preserves the law of the sequence. -/
private theorem map_reflect_map_eq (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) (T : Finset ℕ) :
    (μ.map fun ω i ↦ r i ω).map (reflect T) = μ.map fun ω i ↦ r i ω := by
  have hsym (i : ℕ) : SymmetricLaw ℝ (r i) μ :=
    symmetricLaw_real_iff.2 ⟨(hr i).aemeasurable, by rw [(hr i).map_eq]; infer_instance⟩
  have ha : reflect T = fun σ i ↦ (if i ∈ T then -1 else 1 : ℝ) • σ i := by
    funext σ i; unfold reflect; split_ifs <;> simp
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_reflect T).aemeasurable
    (AEMeasurable.of_eval fun i ↦ (hr i).aemeasurable), ha]
  exact (hi.identDistrib_smul_of_symmetricLaw hsym _ fun i ↦ by split_ifs <;> simp).map_eq

/-- If the partial sums are almost surely bounded, then for some bound they are bounded with
probability greater than `1/2`. -/
private theorem exists_one_lt_two_mul_measureReal_boundedEvent {ν : Measure (ℕ → ℝ)}
    [IsProbabilityMeasure ν] {x : ℕ → X}
    (hx : ∀ᵐ σ ∂ν, σ ∈ ⋃ M : ℕ, boundedEvent 𝕜 x M) :
    ∃ M : ℝ, 1 < 2 * ν.real (boundedEvent 𝕜 x M) := by
  have hmono : Monotone fun M : ℕ ↦ boundedEvent 𝕜 x M :=
    fun M M' h σ hσ n ↦ (hσ n).trans (Nat.cast_le.2 h)
  have hone : ν (⋃ M : ℕ, boundedEvent 𝕜 x M) = 1 := by
    rw [← measure_univ (μ := ν)]
    exact (ae_iff_measure_eq (MeasurableSet.iUnion fun M : ℕ ↦
      measurableSet_boundedEvent x (M : ℝ)).nullMeasurableSet).1 hx
  obtain ⟨M, hM⟩ := ((tendsto_measure_iUnion_atTop hmono).eventually
    (lt_mem_nhds (by rw [hone]; norm_num : (2⁻¹ : ENNReal) < _))).exists
  refine ⟨M, ?_⟩
  have h2 : (2⁻¹ : ℝ) < ν.real (boundedEvent 𝕜 x M) := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).2
      (by simpa [ENNReal.ofReal_inv_of_pos] using hM)
  linarith

/-- **Kwapień's sign test.** In a real or complex Banach space containing no copy of `c₀`, that
is admitting no bounded-below continuous linear map from `C₀(ℕ, 𝕜)`, a deterministic sequence
whose series with independent Rademacher signs has almost surely bounded partial sums tends to
zero. -/
theorem tendsto_zero_of_ae_bounded_rademacher_partialSum [CompleteSpace X]
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (hi : iIndepFun r μ) (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) {x : ℕ → X}
    (hx : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum (fun i ω ↦ (r i ω : 𝕜) • x i) n ω‖ ≤ M) :
    Tendsto x atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  -- Pass to the law of the sign sequence.
  set R : Ω → ℕ → ℝ := fun ω i ↦ r i ω
  have hR : AEMeasurable R μ := AEMeasurable.of_eval fun i ↦ (hr i).aemeasurable
  -- Under the law, the coordinates are again independent Rademacher signs.
  have hlaw (j : ℕ) : HasLaw (fun σ : ℕ → ℝ ↦ σ j) rademacherMeasure (μ.map R) :=
    ⟨(measurable_pi_apply j).aemeasurable, by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable hR]
      exact (hr j).map_eq⟩
  have hind : iIndepFun (fun j (σ : ℕ → ℝ) ↦ σ j) (μ.map R) := by
    rw [hi.map_fun_eq_infinitePi_map₀ hR, funext fun i ↦ (hr i).map_eq]
    exact iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hν := HasKWiseIndepSigns.of_iIndepFun hind hlaw 2
  -- With probability greater than `1/2` all partial sums are bounded by one constant.
  have hU : ∀ᵐ σ ∂μ.map R, σ ∈ ⋃ M : ℕ, boundedEvent 𝕜 x M := by
    refine (ae_map_iff hR (MeasurableSet.iUnion fun M : ℕ ↦
      measurableSet_boundedEvent x (M : ℝ))).2 ?_
    filter_upwards [hx] with ω ⟨M, hM⟩
    refine Set.mem_iUnion.2 ⟨⌈M⌉₊, fun n ↦ ?_⟩
    simpa [R, partialSum_apply] using (hM n).trans (Nat.le_ceil M)
  obtain ⟨M, hM⟩ := exists_one_lt_two_mul_measureReal_boundedEvent hU
  exact tendsto_zero_of_lt_two_mul_measureReal_boundedEvent hX hν
    (map_reflect_map_eq hi hr) hM

/-- **A copy of `c₀` violates the coefficient test.** Suppose the random coefficients `uᵢ` have
modulus at most one almost surely, and that every deterministic sequence `x` for which `∑ uᵢ xᵢ` has
almost surely bounded partial sums tends to zero. Then `X` admits no bounded-below continuous linear
map from `C₀(ℕ, 𝕜)`: the images of the unit vectors would be such a sequence. -/
theorem forall_not_antilipschitzWith_of_forall_tendsto_zero_of_ae_bounded {u : ℕ → Ω → 𝕜}
    (hu : ∀ i, ∀ᵐ ω ∂μ, ‖u i ω‖ ≤ 1)
    (h : ∀ x : ℕ → X,
      (∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum (fun i ω ↦ u i ω • x i) n ω‖ ≤ M) →
        Tendsto x atTop (𝓝 0))
    (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0) : ¬AntilipschitzWith K T := by
  intro hK
  -- The images of the coordinate vectors have partial sums of norm at most `‖T‖`.
  have hlim := h (fun n ↦ T (single n 1)) <| by
    filter_upwards [ae_all_iff.2 hu] with ω hω
    refine ⟨‖T‖, fun n ↦ ?_⟩
    have hsum : partialSum (fun i ω ↦ u i ω • T (single i 1)) n ω =
        T (∑ i ∈ range n, single i (u i ω)) := by
      rw [partialSum_apply, map_sum]
      exact sum_congr rfl fun i _ ↦ by rw [← smul_single_one i (u i ω), map_smul]
    rw [hsum]
    refine (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    rw [← coe_nnNorm, nnnorm_sum_single, NNReal.coe_le_one]
    exact Finset.sup_le fun i _ ↦ hω i
  -- They do not tend to zero, since `T` is bounded below and the unit vectors do not.
  refine not_tendsto_single_cofinite (I := ℕ) (one_ne_zero (α := 𝕜)) ?_
  rw [(hK.isInducing T.continuous).tendsto_nhds_iff, comp_def, map_zero, Nat.cofinite_eq_atTop]
  exact hlim

/-- **Kwapień's sign test for copies of `c₀`.** On a probability space carrying an independent
Rademacher sequence `r`, a real or complex Banach space contains no copy of `c₀`, that is admits
no bounded-below continuous linear map from `C₀(ℕ, 𝕜)`, exactly when every deterministic
sequence `x` for which `∑ rⱼ xⱼ` has almost surely bounded partial sums tends to zero. -/
theorem forall_tendsto_zero_of_ae_bounded_rademacher_partialSum_iff_forall_not_antilipschitzWith
    [CompleteSpace X] (hi : iIndepFun r μ) (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) :
    (∀ x : ℕ → X,
      (∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum (fun i ω ↦ (r i ω : 𝕜) • x i) n ω‖ ≤ M) →
        Tendsto x atTop (𝓝 0)) ↔
      ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T := by
  refine ⟨forall_not_antilipschitzWith_of_forall_tendsto_zero_of_ae_bounded fun i ↦ ?_,
    fun hX x hx ↦ tendsto_zero_of_ae_bounded_rademacher_partialSum hX hi hr hx⟩
  filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hr i).map_eq] with ω hω
  rcases hω with h | h <;> simp [h]

/-! ### Sign-symmetric and unit coefficients -/

variable {u : ℕ → Ω → 𝕜}

/-- **Kwapień's test with sign-symmetric coefficients.** In a real or complex Banach space
containing no copy of `c₀`, let `uᵢ` be independent scalar coefficients whose laws are invariant
under negation. If the partial sums of `∑ uᵢ xᵢ` are almost surely bounded, then almost surely
`uᵢ xᵢ → 0`. -/
theorem ae_tendsto_smul_zero_of_ae_bounded_partialSum [CompleteSpace X]
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (hi : iIndepFun u μ) (hs : ∀ i, SymmetricLaw ℝ (u i) μ) {x : ℕ → X}
    (hx : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum (fun i ω ↦ u i ω • x i) n ω‖ ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun i ↦ u i ω • x i) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  -- Pass to the law `ρ` of the coefficient sequence on `ℕ → 𝕜`.
  set U : Ω → ℕ → 𝕜 := fun ω i ↦ u i ω
  have hU : AEMeasurable U μ := .of_eval fun i ↦ (hs i).aemeasurable
  set ρ := μ.map U
  -- An auxiliary independent Rademacher sequence on `ℕ → ℝ`.
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ rademacherMeasure
  have hlaw (i : ℕ) : HasLaw (fun σ : ℕ → ℝ ↦ σ i) rademacherMeasure ν :=
    (measurePreserving_eval_infinitePi (fun _ ↦ rademacherMeasure) i).hasLaw
  have hind : iIndepFun (fun i (σ : ℕ → ℝ) ↦ σ i) ν :=
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  -- The coefficient sequences with bounded partial sums form an event of full `ρ`-measure.
  let B : Set (ℕ → 𝕜) := ⋃ M : ℕ, ⋂ n, {z | ‖∑ i ∈ range n, z i • x i‖ ≤ M}
  have hB : MeasurableSet B := .iUnion fun M ↦ .iInter fun n ↦
    measurableSet_le (by fun_prop : Continuous fun z : ℕ → 𝕜 ↦
      ‖∑ i ∈ range n, z i • x i‖).measurable measurable_const
  have hUB : ∀ᵐ z ∂ρ, z ∈ B := by
    refine (ae_map_iff hU hB).2 ?_
    filter_upwards [hx] with ω ⟨M, hM⟩
    exact Set.mem_iUnion.2 ⟨⌈M⌉₊, Set.mem_iInter.2 fun n ↦
      (by simpa only [partialSum_apply] using hM n : _ ≤ M).trans (Nat.le_ceil M)⟩
  -- Multiplying the coefficients by a fixed sign sequence preserves `ρ`.
  let R (σ : ℕ → ℝ) (z : ℕ → 𝕜) (i : ℕ) : 𝕜 := σ i • z i
  have hR : Measurable fun q : (ℕ → 𝕜) × (ℕ → ℝ) ↦ R q.2 q.1 :=
    measurable_pi_iff.2 fun i ↦ by unfold R; fun_prop
  have hfix : ∀ᵐ σ ∂ν, ∀ᵐ z ∂ρ, R σ z ∈ B := by
    filter_upwards [ae_all_iff.2 fun i ↦
      ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hlaw i).map_eq] with σ hσ
    have hRσ : Measurable (R σ) := hR.comp measurable_prodMk_right
    have hmap : ρ.map (R σ) = ρ := by
      rw [AEMeasurable.map_map_of_aemeasurable hRσ.aemeasurable hU]
      exact (hi.identDistrib_smul_of_symmetricLaw hs σ fun i ↦ by
        rcases hσ i with h | h <;> simp [h]).map_eq
    exact ae_of_ae_map hRσ.aemeasurable (by rw [hmap]; exact hUB)
  -- By Fubini, for `ρ`-almost every coefficient sequence `z` the series `∑ σᵢ zᵢ xᵢ` with
  -- random signs `σᵢ` has almost surely bounded partial sums, so Kwapień's sign test applies.
  have hz : ∀ᵐ z ∂ρ, ∀ᵐ σ ∂ν, R σ z ∈ B := (Measure.ae_ae_comm (hR hB)).2 hfix
  refine ae_of_ae_map hU (p := fun z ↦ Tendsto (fun i ↦ z i • x i) atTop (𝓝 0)) ?_
  filter_upwards [hz] with z hz
  refine tendsto_zero_of_ae_bounded_rademacher_partialSum hX hind hlaw ?_
  filter_upwards [hz] with σ hσ
  obtain ⟨M, hM⟩ := Set.mem_iUnion.1 hσ
  refine ⟨M, fun n ↦ ?_⟩
  simpa only [partialSum_apply, R, Set.mem_ofPred_eq, RCLike.real_smul_eq_coe_mul, mul_smul] using
    Set.mem_iInter.1 hM n

/-- **Kwapień's test with unit coefficients.** In a real or complex Banach space containing no
copy of `c₀`, let `uᵢ` be independent sign-symmetric scalar coefficients of modulus one, such as
real Rademacher signs or independent Haar phases. A deterministic sequence `x` for which
`∑ uᵢ xᵢ` has almost surely bounded partial sums tends to zero. -/
theorem tendsto_zero_of_ae_bounded_unit_partialSum [CompleteSpace X]
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T)
    (hi : iIndepFun u μ) (hs : ∀ i, SymmetricLaw ℝ (u i) μ) (hu : ∀ i, ∀ᵐ ω ∂μ, ‖u i ω‖ = 1)
    {x : ℕ → X}
    (hx : ∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum (fun i ω ↦ u i ω • x i) n ω‖ ≤ M) :
    Tendsto x atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  obtain ⟨ω, hω, hu⟩ :=
    ((ae_tendsto_smul_zero_of_ae_bounded_partialSum hX hi hs hx).and (ae_all_iff.2 hu)).exists
  rw [tendsto_zero_iff_norm_tendsto_zero] at hω ⊢
  simpa only [norm_smul, hu, one_mul] using hω

/-- **Kwapień's unit test for copies of `c₀`.** On a probability space carrying independent
sign-symmetric scalar coefficients `uᵢ` of modulus one, such as real Rademacher signs or
independent Haar phases, a real or complex Banach space contains no copy of `c₀` exactly when
every deterministic sequence `x` for which `∑ uᵢ xᵢ` has almost surely bounded partial sums tends
to zero. Field-symmetric coefficients are sign-symmetric by
`TauCeti.SymmetricLaw.restrictScalars`. -/
theorem forall_tendsto_zero_of_ae_bounded_unit_partialSum_iff_forall_not_antilipschitzWith
    [CompleteSpace X] (hi : iIndepFun u μ) (hs : ∀ i, SymmetricLaw ℝ (u i) μ)
    (hu : ∀ i, ∀ᵐ ω ∂μ, ‖u i ω‖ = 1) :
    (∀ x : ℕ → X,
      (∀ᵐ ω ∂μ, ∃ M : ℝ, ∀ n, ‖partialSum (fun i ω ↦ u i ω • x i) n ω‖ ≤ M) →
        Tendsto x atTop (𝓝 0)) ↔
      ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T :=
  ⟨forall_not_antilipschitzWith_of_forall_tendsto_zero_of_ae_bounded fun i ↦
      (hu i).mono fun _ h ↦ h.le,
    fun hX _ hx ↦ tendsto_zero_of_ae_bounded_unit_partialSum hX hi hs hu hx⟩

/-- **Kwapień's sign test with moments.** In a real or complex Banach space containing no copy of
`c₀`, that is admitting no bounded-below continuous linear map from `C₀(ℕ, 𝕜)`, a sequence whose
initial segments `x₀, …, xₙ₋₁` have uniformly bounded Rademacher `q`-th moments for some `0 < q`
tends to zero. -/
theorem tendsto_zero_of_bddAbove_rademacherMoment [CompleteSpace X]
    (hX : ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] X) (K : ℝ≥0), ¬AntilipschitzWith K T) {q : ℝ} (hq : 0 < q)
    {x : ℕ → X} (hx : BddAbove (Set.range fun n ↦ rademacherMoment q fun i : range n ↦ x i)) :
    Tendsto x atTop (𝓝 0) := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  -- Realize independent signs with the prescribed Rademacher law.
  obtain ⟨Ω, m, P, r, hm, hr, hi, _⟩ := exists_iid ℕ rademacherMeasure
  -- The `q`-th moments of the partial sums are the Rademacher moments of the initial segments.
  obtain ⟨C, hC⟩ := hx
  have hmom (n : ℕ) : eLpNorm (partialSum (fun i σ ↦ (r i σ : 𝕜) • x i) n) (.ofReal q) P ≤
      ENNReal.ofReal C := by
    have h := (hi.precomp (g := ((↑) : range n → ℕ)) Subtype.val_injective
      ).eLpNorm_sum_smul_eq_ofReal_rademacherMoment (fun i ↦ hr i) hq fun i : range n ↦ x i
    calc _ = eLpNorm (fun σ ↦ ∑ i : range n, r i σ • x i) (.ofReal q) P := by
          congr 1
          ext σ
          rw [partialSum_apply, ← Finset.sum_coe_sort]
          simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      _ = _ := h
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hC ⟨n, rfl⟩)
  have hY : iIndepFun (fun i σ ↦ (r i σ : 𝕜) • x i) P :=
    hi.comp (fun i (c : ℝ) ↦ (c : 𝕜) • x i) fun _ ↦ by fun_prop
  refine tendsto_zero_of_ae_bounded_rademacher_partialSum hX hi hr ?_
  exact hY.ae_exists_forall_norm_partialSum_le_of_isBoundedInProbabilityAlong
    (fun i ↦ (RCLike.continuous_ofReal.smul continuous_const).comp_aestronglyMeasurable
      (hm i).aestronglyMeasurable) le_rfl <|
    TauCeti.isBoundedInProbabilityAlong_of_eLpNorm_le (ENNReal.ofReal_pos.2 hq).ne'
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (Eventually.of_forall hmom)

end TauCeti.Probability
