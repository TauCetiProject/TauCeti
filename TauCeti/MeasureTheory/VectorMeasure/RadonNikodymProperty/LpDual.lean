/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.StronglyMeasurable.DominatedApproximation

/-!
# Functionals on Bochner spaces under the Radon–Nikodým property

Let `1 ≤ p < ∞` and let `q` be the Hölder conjugate exponent. For a normed space `X` over `ℝ` or
`ℂ`, integration `g ↦ (f ↦ ∫ g(s) (f(s)) dμ(s))` maps `L^q(μ; X⋆)` into the dual of `Lᵖ(μ; X)`;
this is Mathlib's `ContinuousLinearMap.lpPairing` for the evaluation pairing. This file proves that
on a σ-finite measure space every functional on `Lᵖ(μ; X)` arises in this way, with a density of
`L^q` norm at most the norm of the functional, as soon as the dual `X⋆` has the Radon–Nikodým
property with respect to `μ`.

Fix a functional `Φ` on `Lᵖ(μ; X)` and a measurable set `T` of finite measure. The sets
`A ↦ (x ↦ Φ(𝟙_{A ∩ T} x))` form an `X⋆`-valued vector measure. It is countably additive in norm
because `‖Φ(𝟙_B ·)‖ ≤ ‖Φ‖ μ(B) ^ (1 / p)` and `p < ∞`. Testing `Φ` on the functions
`∑ᵢ 𝟙_{Aᵢ ∩ T} xᵢ`, with `Aᵢ` disjoint and `‖xᵢ‖ ≤ 1` chosen to almost norm the values of the
vector measure, bounds its total variation by `‖Φ‖ μ(T) ^ (1 / p)`. Its variation vanishes on null
sets, so the Radon–Nikodým property gives an integrable density `G_T` with
`Φ(𝟙_A x) = ∫_A G_T(s) x dμ(s)` for measurable `A ⊆ T`. Two such densities agree almost
everywhere on the intersection of their sets, because their set integrals agree there, so the
densities on the spanning sets of `μ` glue to one a.e. strongly measurable function `G`.

The `L^q` bound on `G` comes from testing `Φ` on `φ • u`, where `φ ≥ 0` is a scalar simple
function vanishing off `T` and `u` is a simple function of norm at most one that almost norms
`G_T` pointwise; `u` is obtained by selecting norming vectors for the values of simple
approximations of `G_T`. Dominated convergence gives `∫ φ ‖G‖ dμ ≤ ‖Φ‖ ‖φ‖_p`, and the scalar
norming lemmas for `L^q` turn this into `‖G‖_q ≤ ‖Φ‖`. Both sides of
`Φ(f) = ∫ G(s) (f(s)) dμ(s)` are then continuous in `f`, and they agree on the indicator classes,
whose span is dense.

## Main results

* `TauCeti.HasRNPWith.exists_lpPairing_eq`: on a σ-finite measure space, if `X⋆` has the
  Radon–Nikodým property with respect to `μ`, every functional `Φ` on `Lᵖ(μ; X)` is the pairing
  with some `g ∈ L^q(μ; X⋆)` with `‖g‖ ≤ ‖Φ‖`.
* `TauCeti.HasRNPWith.lpPairing_surjective`: the integral pairing
  `L^q(μ; X⋆) → (Lᵖ(μ; X))⋆` is onto under the same hypotheses.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Theorem 1.3.10.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American Mathematical
  Society, 1977, Chapter IV, §1.
-/

public section

open MeasureTheory Filter Set RCLike
open scoped ENNReal NNReal Topology symmDiff

namespace TauCeti

variable {S 𝕜 X : Type*} [MeasurableSpace S] {μ : Measure S} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Below the norm of a functional, its real part exceeds any given value at a point of the
closed unit ball. -/
private theorem exists_norm_le_one_lt_re_apply (y : StrongDual 𝕜 X) {r : ℝ} (hr : r < ‖y‖) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ r < re (y x) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, by simp, by simpa using hr0⟩
  obtain ⟨x, hx⟩ := (y.exists_mul_norm_lt_re_apply_iff hr0).2 hr
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hx
  refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, ?_, ?_⟩
  · rw [norm_smul, norm_ofReal, abs_of_pos (inv_pos.2 hxpos), inv_mul_cancel₀ hxpos.ne']
  · rw [map_smul, smul_eq_mul, re_ofReal_mul, lt_inv_mul_iff₀ hxpos, mul_comm]
    exact hx

/-- The indicator maps `c ↦ 𝟙_s c` of two sets of finite measure differ in operator norm by at
most `μ(s ∆ t) ^ (1 / p)`. -/
private theorem norm_indicatorConstLpL_sub_le {s t : Set S} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞) :
    ‖(indicatorConstLpL 𝕜 p hs hμs - indicatorConstLpL 𝕜 p ht hμt : X →L[𝕜] Lp X p μ)‖ ≤
      μ.real (s ∆ t) ^ (1 / p.toReal) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg measureReal_nonneg _) fun c ↦ ?_
  rw [sub_apply, indicatorConstLpL_apply, indicatorConstLpL_apply,
    ← dist_eq_norm, dist_indicatorConstLp_eq_norm, mul_comm]
  exact norm_indicatorConstLp_le

/-- Indicator maps of equal sets are equal; this transports the measurability and finiteness
proofs. -/
private theorem indicatorConstLpL_congr {s t : Set S} (hst : s = t) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞) :
    (indicatorConstLpL 𝕜 p hs hμs : X →L[𝕜] Lp X p μ) = indicatorConstLpL 𝕜 p ht hμt := by
  subst hst
  rfl

/-- For a finite exponent, the indicator maps `c ↦ 𝟙_{sᵢ} c` of pairwise disjoint measurable sets
whose union has finite measure sum in operator norm to the indicator map of their union. -/
private theorem hasSum_indicatorConstLpL (hp : p ≠ ∞) {s : ℕ → Set S}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s))
    (hμ : μ (⋃ i, s i) ≠ ∞) :
    HasSum (fun i ↦ (indicatorConstLpL 𝕜 p (hs i)
        (ne_top_of_le_ne_top hμ (measure_mono (subset_iUnion s i))) : X →L[𝕜] Lp X p μ))
      (indicatorConstLpL 𝕜 p (MeasurableSet.iUnion hs) hμ) := by
  have hsub (t : Finset ℕ) : ⋃ i ∈ t, s i ⊆ ⋃ i, s i := iUnion₂_subset fun i _ ↦ subset_iUnion s i
  have hμt (t : Finset ℕ) : μ (⋃ i ∈ t, s i) ≠ ∞ := ne_top_of_le_ne_top hμ (measure_mono (hsub t))
  have hsum (t : Finset ℕ) : ∑ i ∈ t, (indicatorConstLpL 𝕜 p (hs i)
      (ne_top_of_le_ne_top hμ (measure_mono (subset_iUnion s i))) : X →L[𝕜] Lp X p μ) =
        indicatorConstLpL 𝕜 p (t.measurableSet_biUnion fun i _ ↦ hs i) (hμt t) := by
    ext1 c
    rw [sum_apply]
    simp only [indicatorConstLpL_apply]
    exact sum_indicatorConstLp t hs _ (hd.set_pairwise _) c
  simp_rw [HasSum, hsum, SummationFilter.unconditional_filter]
  -- The measures of the symmetric differences with the union tend to zero.
  have hmono : Monotone fun t : Finset ℕ ↦ ⋃ i ∈ t, s i :=
    fun t t' h ↦ biUnion_subset_biUnion_left h
  have hlim : Tendsto (fun t : Finset ℕ ↦ μ ((⋃ i ∈ t, s i) ∆ ⋃ i, s i)) atTop (𝓝 0) := by
    have hdiff (t : Finset ℕ) :
        μ ((⋃ i ∈ t, s i) ∆ ⋃ i, s i) = μ (⋃ i, s i) - μ (⋃ i ∈ t, s i) := by
      rw [symmDiff_of_le (hsub t), measure_sdiff (hsub t)
        (t.measurableSet_biUnion fun i _ ↦ hs i).nullMeasurableSet (hμt t)]
    simp_rw [hdiff]
    have hU : ⋃ t : Finset ℕ, ⋃ i ∈ t, s i = ⋃ i, s i := (iUnion_eq_iUnion_finset s).symm
    have := ENNReal.Tendsto.sub tendsto_const_nhds
      (hU ▸ tendsto_measure_iUnion_atTop (μ := μ) hmono) (.inl hμ)
    rwa [tsub_self] at this
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hlim' : Tendsto (fun t : Finset ℕ ↦ μ.real ((⋃ i ∈ t, s i) ∆ ⋃ i, s i) ^ (1 / p.toReal))
      atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).rpow_const
      (p := 1 / p.toReal) (.inr (by positivity))
    rwa [Function.comp_def, ENNReal.toReal_zero, Real.zero_rpow (by positivity)] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    hlim')
  exact norm_indicatorConstLpL_sub_le _ _ _ _

variable (μ) in
/-- The vector measure `A ↦ (x ↦ Φ (𝟙_{A ∩ T} x))` with values in `X⋆` of a functional `Φ` on
`Lᵖ(μ; X)`, localized to a measurable set `T` of finite measure, for a finite exponent `p`. -/
private noncomputable def lpDualVectorMeasure (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ))
    {T : Set S} (hT : MeasurableSet T) (hμT : μ T ≠ ∞) :
    -- The additive structure is the one induced by the norm, as for the vector measures in
    -- `HasRNPWith` and `VectorMeasure.variation`; elaborating `VectorMeasure S (StrongDual 𝕜 X)`
    -- directly picks `ContinuousLinearMap.addCommMonoid`, which these do not unify with.
    @VectorMeasure S _ (StrongDual 𝕜 X)
      (inferInstance : ENormedAddCommMonoid (StrongDual 𝕜 X)).toAddCommMonoid _ where
  measureOf' A := by
    classical
    exact if hA : MeasurableSet A then Φ.comp (indicatorConstLpL 𝕜 p (hA.inter hT)
      (ne_top_of_le_ne_top hμT (measure_mono inter_subset_right))) else 0
  empty' := by
    ext x
    simp only [MeasurableSet.empty, ↓reduceDIte, ContinuousLinearMap.comp_apply,
      indicatorConstLpL_apply, zero_apply]
    rw [(indicatorConstLp_eq_zero_iff).2 (.inl (by simp)), map_zero]
  not_measurable' _ hA := by simp [hA]
  m_iUnion' s hs hd := by
    simp only [hs, MeasurableSet.iUnion hs, ↓reduceDIte]
    have h := hasSum_indicatorConstLpL (𝕜 := 𝕜) (X := X) hp (fun i ↦ (hs i).inter hT)
      (fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left)
      (ne_top_of_le_ne_top hμT (measure_mono (iUnion_subset fun i ↦ inter_subset_right)))
    rw [← indicatorConstLpL_congr (iUnion_inter T s) ((MeasurableSet.iUnion hs).inter hT)] at h
    exact h.mapL (ContinuousLinearMap.compL 𝕜 X (Lp X p μ) 𝕜 Φ)

/-- The localized vector measure of `Φ` takes the value `x ↦ Φ (𝟙_{A ∩ T} x)` on a measurable
set `A`. -/
private theorem lpDualVectorMeasure_apply (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ))
    {T : Set S} (hT : MeasurableSet T) (hμT : μ T ≠ ∞) {A : Set S} (hA : MeasurableSet A)
    (x : X) :
    lpDualVectorMeasure μ hp Φ hT hμT A x = Φ (indicatorConstLp p (hA.inter hT)
      (ne_top_of_le_ne_top hμT (measure_mono inter_subset_right)) x) := by
  simp [lpDualVectorMeasure, VectorMeasure.coe_mk, hA]

/-- On a measurable subset `A` of `T`, the localized vector measure of `Φ` takes the value
`x ↦ Φ (𝟙_A x)`. -/
private theorem lpDualVectorMeasure_apply_of_subset (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ))
    {T : Set S} (hT : MeasurableSet T) (hμT : μ T ≠ ∞) {A : Set S} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) (hAT : A ⊆ T) (x : X) :
    lpDualVectorMeasure μ hp Φ hT hμT A x = Φ (indicatorConstLp p hA hμA x) := by
  rw [lpDualVectorMeasure_apply hp Φ hT hμT hA, ← indicatorConstLpL_apply (𝕜 := 𝕜),
    indicatorConstLpL_congr (inter_eq_left.2 hAT) _ hA _ hμA, indicatorConstLpL_apply]

/-- Testing a functional on `∑ᵢ 𝟙_{Aᵢ ∩ T} xᵢ` bounds the sum of the norms of its localized vector
measure on finitely many disjoint measurable sets. -/
private theorem sum_norm_lpDualVectorMeasure_le (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ))
    {T : Set S} (hT : MeasurableSet T) (hμT : μ T ≠ ∞) {P : Finset (Set S)}
    (hPm : ∀ A ∈ P, MeasurableSet A) (hPd : (P : Set (Set S)).PairwiseDisjoint id) :
    ∑ A ∈ P, ‖lpDualVectorMeasure μ hp Φ hT hμT A‖ ≤ ‖Φ‖ * μ.real T ^ (1 / p.toReal) := by
  classical
  set m := lpDualVectorMeasure μ hp Φ hT hμT
  have hμAT (A : Set S) : μ (A ∩ T) ≠ ∞ := ne_top_of_le_ne_top hμT (measure_mono inter_subset_right)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ : 0 < ε / (P.card + 1) := by positivity
  have hsel (A : Set S) : ∃ x : X, ‖x‖ ≤ 1 ∧ ‖m A‖ - ε / (P.card + 1) < re (m A x) :=
    exists_norm_le_one_lt_re_apply _ (by linarith)
  choose x hx1 hx2 using hsel
  let v : Lp X p μ :=
    ∑ A ∈ P.attach, indicatorConstLp p ((hPm A A.property).inter hT) (hμAT A) (x A)
  -- The test function `v` is bounded in norm by the indicator of `T`.
  have hv : ∀ᵐ s ∂μ, ‖v s‖ ≤ ‖indicatorConstLp p hT hμT (1 : ℝ) s‖ := by
    filter_upwards [Lp.coeFn_fun_finsetSum P.attach
        fun A ↦ indicatorConstLp p ((hPm A A.property).inter hT) (hμAT A) (x A),
      ae_all_iff.2 fun A : P ↦ indicatorConstLp_coeFn (p := p)
        (hs := (hPm A A.property).inter hT) (hμs := hμAT A) (c := x A),
      indicatorConstLp_coeFn (p := p) (hs := hT) (hμs := hμT) (c := (1 : ℝ))] with s h₁ h₂ h₃
    rw [h₁, h₃]
    simp only [h₂]
    by_cases hs : ∃ A ∈ P, s ∈ A ∩ T
    · obtain ⟨A₀, hA₀, hsA₀⟩ := hs
      rw [Finset.sum_eq_single ⟨A₀, hA₀⟩]
      · simpa [hsA₀, hsA₀.2] using hx1 A₀
      · intro B _ hB
        have hsB : s ∉ (B : Set S) ∩ T := fun hsB ↦
          Set.disjoint_left.1 (hPd B.property hA₀ fun h ↦ hB (Subtype.ext h)) hsB.1 hsA₀.1
        simp [hsB]
      · simp
    · push Not at hs
      simp [fun A : P ↦ hs A A.property]
  have hre : ∑ A ∈ P, re (m A (x A)) = re (Φ v) := by
    rw [← Finset.sum_attach, map_sum, map_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by
      rw [lpDualVectorMeasure_apply hp Φ hT hμT (hPm A A.property)]
  have hvT : ‖v‖ ≤ μ.real T ^ (1 / p.toReal) :=
    (Lp.norm_le_norm_of_ae_le hv).trans (norm_indicatorConstLp_le.trans_eq (by simp))
  have hΦv : re (Φ v) ≤ ‖Φ‖ * μ.real T ^ (1 / p.toReal) :=
    (re_le_norm _).trans ((Φ.le_opNorm v).trans (mul_le_mul_of_nonneg_left hvT (norm_nonneg _)))
  calc ∑ A ∈ P, ‖m A‖
      ≤ ∑ A ∈ P, (re (m A (x A)) + ε / (P.card + 1)) :=
        Finset.sum_le_sum fun A _ ↦ by linarith [hx2 A]
    _ = re (Φ v) + P.card * (ε / (P.card + 1)) := by
        rw [Finset.sum_add_distrib, hre, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ‖Φ‖ * μ.real T ^ (1 / p.toReal) + ε := by
        gcongr
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- The localized vector measure of a functional on `Lᵖ(μ; X)` has finite total variation. -/
private theorem isFiniteMeasure_variation_lpDualVectorMeasure (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) {T : Set S} (hT : MeasurableSet T) (hμT : μ T ≠ ∞) :
    IsFiniteMeasure (lpDualVectorMeasure μ hp Φ hT hμT).variation := by
  refine ⟨lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ‖Φ‖ * μ.real T ^ (1 / p.toReal)))⟩
  by_contra! h
  obtain ⟨P, -, hPd, hPm, hlt⟩ := VectorMeasure.exists_lt_sum_of_lt_variation _ .univ h
  have hsum : ∑ A ∈ P, ‖lpDualVectorMeasure μ hp Φ hT hμT A‖ₑ =
      ENNReal.ofReal (∑ A ∈ P, ‖lpDualVectorMeasure μ hp Φ hT hμT A‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    simp [ofReal_norm]
  rw [hsum] at hlt
  exact (ENNReal.ofReal_le_ofReal (sum_norm_lpDualVectorMeasure_le hp Φ hT hμT hPm hPd)).not_gt
    hlt

/-- The variation of the localized vector measure of a functional on `Lᵖ(μ; X)` vanishes on
`μ`-null sets. -/
private theorem variation_lpDualVectorMeasure_absolutelyContinuous (hp : p ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp X p μ)) {T : Set S} (hT : MeasurableSet T) (hμT : μ T ≠ ∞) :
    (lpDualVectorMeasure μ hp Φ hT hμT).variation ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ le_antisymm ?_ bot_le
  refine (VectorMeasure.variation_apply_le_of_forall_eNorm_le (m := 0) hA
    fun E hE hEA ↦ ?_).trans_eq (by simp)
  have hμE : μ (E ∩ T) = 0 := measure_mono_null (inter_subset_left.trans hEA) hμA
  have : lpDualVectorMeasure μ hp Φ hT hμT E = 0 := by
    ext x
    rw [lpDualVectorMeasure_apply hp Φ hT hμT hE, indicatorConstLp_eq_zero_iff.2 (.inl hμE),
      map_zero, zero_apply]
  simp [this]

/-- If `X⋆` has the Radon–Nikodým property with respect to `μ`, then on every measurable set `T` of
finite measure a functional `Φ` on `Lᵖ(μ; X)` has an integrable density: `Φ (𝟙_A x) = ∫_A G x dμ`
for all measurable `A ⊆ T` and all `x`. -/
private theorem HasRNPWith.exists_integrable_apply_indicatorConstLp_eq
    (h : HasRNPWith (StrongDual 𝕜 X) μ) (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ)) {T : Set S}
    (hT : MeasurableSet T) (hμT : μ T ≠ ∞) :
    ∃ G : S → StrongDual 𝕜 X, Integrable G μ ∧ ∀ A (hA : MeasurableSet A) (hμA : μ A ≠ ∞),
      A ⊆ T → ∀ x, Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G s x ∂μ := by
  have := isFiniteMeasure_variation_lpDualVectorMeasure hp Φ hT hμT
  obtain ⟨G, hG, hFG⟩ := h.exists_density (lpDualVectorMeasure μ hp Φ hT hμT)
    (variation_lpDualVectorMeasure_absolutelyContinuous hp Φ hT hμT)
  refine ⟨G, hG, fun A hA hμA hAT x ↦ ?_⟩
  rw [← lpDualVectorMeasure_apply_of_subset hp Φ hT hμT hA hμA hAT, hFG,
    withDensityᵥ_apply hG hA, ContinuousLinearMap.integral_apply hG.integrableOn]

/-- If `Φ (𝟙_A x) = ∫_A G s x dμ` for all measurable `A ⊆ T` and all `x`, then
`Φ f = ∫ G s (f s) dμ` for every simple function `f` vanishing off `T`. -/
private theorem apply_toLp_simpleFunc_eq_integral {Φ : StrongDual 𝕜 (Lp X p μ)}
    {G : S → StrongDual 𝕜 X} (hG : Integrable G μ) {T : Set S}
    (hΦG : ∀ A (hA : MeasurableSet A) (hμA : μ A ≠ ∞), A ⊆ T → ∀ x,
      Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G s x ∂μ)
    (hμT : μ T ≠ ∞) (f : SimpleFunc S X) (hfT : ∀ s ∉ T, f s = 0) (hf : MemLp f p μ) :
    Φ (hf.toLp f) = ∫ s, G s (f s) ∂μ := by
  classical
  -- The nonzero values of `f` are taken on subsets of `T`.
  have hfib (w : X) (hw : w ≠ 0) : f ⁻¹' {w} ⊆ T := fun s hs ↦
    by_contra fun hsT ↦ hw ((Set.mem_singleton_iff.1 hs).symm.trans (hfT s hsT))
  let R := f.range.filter (· ≠ 0)
  have hR (w : R) : w.val ≠ 0 := (Finset.mem_filter.1 w.property).2
  have hμR (w : R) : μ (f ⁻¹' {w.val}) ≠ ∞ :=
    ne_top_of_le_ne_top hμT (measure_mono (hfib _ (hR w)))
  have hdec := eq_sum_indicatorConstLp_fiber (x := hf.toLp f) (φ := id) (S := R)
    (fun a ha ↦ by_contra fun h0 ↦ ha (Finset.mem_filter.2 ⟨f.mem_range_self a, h0⟩)) hμR
    (MemLp.coeFn_toLp _)
  rw [hdec]
  simp only [map_sum, id]
  rw [Finset.sum_congr rfl fun w _ ↦ hΦG _ (f.measurableSet_fiber _) (hμR w) (hfib _ (hR w)) _]
  have h (s : S) : G s (f s) = ∑ w : R, (f ⁻¹' {w.val}).indicator (fun s ↦ G s w) s := by
    by_cases h0 : f s = 0
    · rw [h0, map_zero]
      refine (Finset.sum_eq_zero fun w _ ↦ ?_).symm
      have : s ∉ f ⁻¹' {w.val} := fun h ↦ hR w ((Set.mem_singleton_iff.1 h).symm.trans h0)
      simp [this]
    rw [Finset.sum_eq_single ⟨f s, Finset.mem_filter.2 ⟨f.mem_range_self s, h0⟩⟩]
    · simp
    · intro w _ hw
      have : s ∉ f ⁻¹' {w.val} := fun h ↦ hw (Subtype.ext (Set.mem_singleton_iff.1 h).symm)
      simp [this]
    · simp
  simp_rw [h]
  rw [integral_finsetSum _ fun w _ ↦
    ((ContinuousLinearMap.apply 𝕜 𝕜 w.val).integrable_comp hG).indicator
      (f.measurableSet_fiber _)]
  exact Finset.sum_congr rfl fun w _ ↦ (integral_indicator (f.measurableSet_fiber _)).symm

/-- If `yₙ → y` and each `xₙ` lies in the closed unit ball with
`‖yₙ‖ - 1 / (n + 1) < re (yₙ xₙ)`, then `re (y xₙ) → ‖y‖`. -/
private theorem tendsto_re_apply_of_tendsto {y : StrongDual 𝕜 X} {yn : ℕ → StrongDual 𝕜 X}
    {xn : ℕ → X} (hy : Tendsto yn atTop (𝓝 y)) (hx₁ : ∀ n, ‖xn n‖ ≤ 1)
    (hx₂ : ∀ n, ‖yn n‖ - 1 / (n + 1) < re (yn n (xn n))) :
    Tendsto (fun n ↦ re (y (xn n))) atTop (𝓝 ‖y‖) := by
  have hle (z : StrongDual 𝕜 X) (n : ℕ) : ‖z (xn n)‖ ≤ ‖z‖ :=
    z.le_of_opNorm_le_of_le le_rfl (hx₁ n) |>.trans_eq (mul_one _)
  -- Squeeze `re (y xₙ)` between `‖y‖` and a lower bound tending to `‖y‖`.
  have hlow (n : ℕ) : ‖yn n‖ - 1 / (n + 1) - ‖y - yn n‖ ≤ re (y (xn n)) := by
    have h₁ := hle (y - yn n) n
    have h₂ := abs_re_le_norm ((y - yn n) (xn n))
    rw [sub_apply] at h₁ h₂
    rw [map_sub] at h₂
    linarith [hx₂ n, neg_abs_le (re (y (xn n)) - re (yn n (xn n)))]
  have hup (n : ℕ) : re (y (xn n)) ≤ ‖y‖ := (re_le_norm _).trans (hle y n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
  have h₁ : Tendsto (fun n : ℕ ↦ ‖y - yn n‖) atTop (𝓝 0) := by
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1 hy
  simpa using (hy.norm.sub tendsto_one_div_add_atTop_nhds_zero_nat).sub h₁

/-- If `Φ (𝟙_A x) = ∫_A G s x dμ` for all measurable `A ⊆ T` and all `x`, then testing `Φ` on
`φ • u` gives `∫ φ re (G u) dμ ≤ ‖Φ‖ ‖φ‖_p`, for every nonnegative simple function `φ` vanishing
off `T` and every simple function `u` of norm at most one. -/
private theorem integral_mul_re_apply_le {Φ : StrongDual 𝕜 (Lp X p μ)}
    {G : S → StrongDual 𝕜 X} (hG : Integrable G μ) {T : Set S} (hμT : μ T ≠ ∞)
    (hΦG : ∀ A (hA : MeasurableSet A) (hμA : μ A ≠ ∞), A ⊆ T → ∀ x,
      Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G s x ∂μ)
    (φ : SimpleFunc S ℝ) (hφ : ∀ s, 0 ≤ φ s) (hφT : ∀ s ∉ T, φ s = 0) (u : SimpleFunc S X)
    (hu : ∀ s, ‖u s‖ ≤ 1) :
    ∫ s, φ s * re (G s (u s)) ∂μ ≤ ‖Φ‖ * (eLpNorm φ p μ).toReal := by
  let f : SimpleFunc S X := (φ.pair u).map fun z ↦ ((z.1 : ℝ) : 𝕜) • z.2
  have hf (s : S) : f s = ((φ s : ℝ) : 𝕜) • u s := rfl
  have hfT (s : S) (hs : s ∉ T) : f s = 0 := by simp [hf, hφT s hs]
  -- Simple functions vanishing off `T` lie in `Lᵖ`, since `T` has finite measure.
  have hφp : MemLp φ p μ := SimpleFunc.memLp_of_finite_measure_preimage p fun _ hy ↦
    (measure_mono fun s hs ↦ by_contra fun hsT ↦
      hy ((Set.mem_singleton_iff.1 (Set.mem_preimage.1 hs)).symm.trans (hφT s hsT))).trans_lt
      hμT.lt_top
  have hfp : MemLp f p μ := SimpleFunc.memLp_of_finite_measure_preimage p fun _ hy ↦
    (measure_mono fun s hs ↦ by_contra fun hsT ↦
      hy ((Set.mem_singleton_iff.1 (Set.mem_preimage.1 hs)).symm.trans (hfT s hsT))).trans_lt
      hμT.lt_top
  have hint : Integrable (fun s ↦ G s (f s)) μ := by
    obtain ⟨C, hC⟩ := f.exists_forall_norm_le
    refine (hG.norm.mul_const C).mono' ((ContinuousLinearMap.id 𝕜 _).aestronglyMeasurable_comp₂
      hG.aestronglyMeasurable f.aestronglyMeasurable) (Eventually.of_forall fun s ↦ ?_)
    exact ((G s).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _))
  have hre : ∫ s, φ s * re (G s (u s)) ∂μ = re (Φ (hfp.toLp f)) := by
    rw [apply_toLp_simpleFunc_eq_integral hG hΦG hμT f hfT hfp, ← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp only [hf, map_smul, smul_eq_mul, re_ofReal_mul]
  rw [hre]
  refine (re_le_norm _).trans ((Φ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_mono hφp.eLpNorm_ne_top
    (eLpNorm_mono_real f.aestronglyMeasurable fun s ↦ ?_)
  rw [hf, norm_smul, norm_ofReal, abs_of_nonneg (hφ s)]
  exact mul_le_of_le_one_right (hφ s) (hu s)

/-- **The key estimate.** If `Φ (𝟙_A x) = ∫_A G s x dμ` for all measurable `A ⊆ T` and all `x`,
then `∫ φ ‖G‖ dμ ≤ ‖Φ‖ ‖φ‖_p` for every nonnegative simple function `φ` vanishing off `T`. -/
private theorem integral_mul_norm_le {Φ : StrongDual 𝕜 (Lp X p μ)} {G : S → StrongDual 𝕜 X}
    (hG : Integrable G μ) {T : Set S} (hμT : μ T ≠ ∞)
    (hΦG : ∀ A (hA : MeasurableSet A) (hμA : μ A ≠ ∞), A ⊆ T → ∀ x,
      Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G s x ∂μ)
    (φ : SimpleFunc S ℝ) (hφ : ∀ s, 0 ≤ φ s) (hφT : ∀ s ∉ T, φ s = 0) :
    ∫ s, φ s * ‖G s‖ ∂μ ≤ ‖Φ‖ * (eLpNorm φ p μ).toReal := by
  obtain ⟨Gn, hGn⟩ := hG.aestronglyMeasurable.exists_simpleFunc_norm_le
  have hsel (n : ℕ) (y : StrongDual 𝕜 X) :
      ∃ x : X, ‖x‖ ≤ 1 ∧ ‖y‖ - 1 / (n + 1) < re (y x) :=
    exists_norm_le_one_lt_re_apply y (by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity])
  choose sel hsel1 hsel2 using hsel
  -- Test `Φ` on `φ • u n`, where `u n` almost norms the simple approximation `Gn n` of `G`.
  let u (n : ℕ) : SimpleFunc S X := (Gn n).map (sel n)
  have hlim : Tendsto (fun n ↦ ∫ s, φ s * re (G s (u n s)) ∂μ) atTop
      (𝓝 (∫ s, φ s * ‖G s‖ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun s ↦ φ s * ‖G s‖) (fun n ↦ ?_)
      (hG.norm.simpleFunc_mul φ) (fun n ↦ Eventually.of_forall fun s ↦ ?_) ?_
    · exact φ.aestronglyMeasurable.mul (continuous_re.comp_aestronglyMeasurable
        ((ContinuousLinearMap.id 𝕜 _).aestronglyMeasurable_comp₂ hG.aestronglyMeasurable
          (u n).aestronglyMeasurable))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ s)]
      refine mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans ?_) (hφ s)
      exact (G s).le_of_opNorm_le_of_le le_rfl (hsel1 _ _) |>.trans_eq (mul_one _)
    · filter_upwards [hGn] with s ⟨_, hs⟩
      exact tendsto_const_nhds.mul
        (tendsto_re_apply_of_tendsto hs (fun n ↦ hsel1 n _) fun n ↦ hsel2 n _)
  exact le_of_tendsto' hlim fun n ↦
    integral_mul_re_apply_le hG hμT hΦG φ hφ hφT (u n) fun s ↦ hsel1 n _

/-- Densities of a functional on two sets of finite measure agree almost everywhere on their
intersection. -/
private theorem ae_eq_restrict_inter_of_apply_indicatorConstLp_eq {Φ : StrongDual 𝕜 (Lp X p μ)}
    {G G' : S → StrongDual 𝕜 X} (hG : Integrable G μ) (hG' : Integrable G' μ) {T T' : Set S}
    (hT : MeasurableSet T) (hT' : MeasurableSet T') (hμT : μ T ≠ ∞)
    (hΦG : ∀ A (hA : MeasurableSet A) (hμA : μ A ≠ ∞), A ⊆ T → ∀ x,
      Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G s x ∂μ)
    (hΦG' : ∀ A (hA : MeasurableSet A) (hμA : μ A ≠ ∞), A ⊆ T' → ∀ x,
      Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G' s x ∂μ) :
    G =ᵐ[μ.restrict (T ∩ T')] G' := by
  refine hG.restrict.ae_eq_of_forall_setIntegral_eq _ _ hG'.restrict fun B hB _ ↦ ?_
  have hBT : MeasurableSet (B ∩ (T ∩ T')) := hB.inter (hT.inter hT')
  have hμBT : μ (B ∩ (T ∩ T')) ≠ ∞ :=
    ne_top_of_le_ne_top hμT (measure_mono (inter_subset_right.trans inter_subset_left))
  rw [Measure.restrict_restrict hB]
  ext x
  rw [ContinuousLinearMap.integral_apply hG.integrableOn,
    ContinuousLinearMap.integral_apply hG'.integrableOn,
    ← hΦG _ hBT hμBT (inter_subset_right.trans inter_subset_left),
    ← hΦG' _ hBT hμBT (inter_subset_right.trans inter_subset_right)]

/-- If `X⋆` has the Radon–Nikodým property with respect to a σ-finite measure `μ`, a functional
`Φ` on `Lᵖ(μ; X)` has an a.e. strongly measurable density `G`: on each measurable set `T` of
finite measure, `G` agrees almost everywhere with an integrable `G'` such that
`Φ (𝟙_A x) = ∫_A G' x dμ` for all measurable `A ⊆ T`. -/
private theorem HasRNPWith.exists_aestronglyMeasurable_density [SigmaFinite μ]
    (h : HasRNPWith (StrongDual 𝕜 X) μ) (hp : p ≠ ∞) (Φ : StrongDual 𝕜 (Lp X p μ)) :
    ∃ G : S → StrongDual 𝕜 X, AEStronglyMeasurable G μ ∧
      ∀ T, MeasurableSet T → μ T ≠ ∞ → ∃ G' : S → StrongDual 𝕜 X, Integrable G' μ ∧
        G =ᵐ[μ.restrict T] G' ∧ ∀ A (hA : MeasurableSet A) (hμA : μ A ≠ ∞), A ⊆ T → ∀ x,
          Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G' s x ∂μ := by
  have H (T : Set S) (hT : MeasurableSet T) (hμT : μ T ≠ ∞) :=
    h.exists_integrable_apply_indicatorConstLp_eq hp Φ hT hμT
  choose D hD hΦD using H
  -- Glue the densities on the spanning sets of `μ`.
  let D' (n : ℕ) : S → StrongDual 𝕜 X :=
    D (spanningSets μ n) (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n).ne
  let G : S → StrongDual 𝕜 X := fun s ↦ D' (spanningSetsIndex μ s) s
  have hG (T : Set S) (hT : MeasurableSet T) (hμT : μ T ≠ ∞) :
      G =ᵐ[μ.restrict T] D T hT hμT := by
    have hn (n : ℕ) : ∀ᵐ s ∂μ, s ∈ spanningSets μ n ∩ T → D' n s = D T hT hμT s :=
      (ae_restrict_iff' ((measurableSet_spanningSets μ n).inter hT)).1
        (ae_eq_restrict_inter_of_apply_indicatorConstLp_eq (hD _ _ _) (hD _ _ _)
          (measurableSet_spanningSets μ n) hT (measure_spanningSets_lt_top μ n).ne
          (hΦD _ _ _) (hΦD _ _ _))
    filter_upwards [(ae_restrict_iff' hT).2 (ae_all_iff.2 hn |>.mono fun s hs hsT ↦
      hs _ ⟨mem_spanningSetsIndex μ s, hsT⟩)] with s hs
    exact hs
  refine ⟨G, ?_, fun T hT hμT ↦ ⟨D T hT hμT, hD _ _ _, hG T hT hμT, hΦD _ _ _⟩⟩
  rw [← Measure.restrict_univ (μ := μ), ← iUnion_spanningSets μ, aestronglyMeasurable_iUnion_iff]
  exact fun n ↦ (hD _ _ _).aestronglyMeasurable.restrict.congr
    (hG _ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n).ne).symm

/-- The `L^q` bound for a density of a functional on `Lᵖ(μ; X)`, on a σ-finite measure space. -/
private theorem eLpNorm_le_of_forall_ae_eq [SigmaFinite μ] [p.HolderConjugate q]
    {Φ : StrongDual 𝕜 (Lp X p μ)} {G : S → StrongDual 𝕜 X} (hGm : AEStronglyMeasurable G μ)
    (hG : ∀ T, MeasurableSet T → μ T ≠ ∞ → ∃ G' : S → StrongDual 𝕜 X, Integrable G' μ ∧
      G =ᵐ[μ.restrict T] G' ∧ ∀ A (hA : MeasurableSet A) (hμA : μ A ≠ ∞), A ⊆ T → ∀ x,
        Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G' s x ∂μ) :
    eLpNorm G q μ ≤ ‖Φ‖ₑ := by
  have hkey (g : SimpleFunc S ℝ) (hg : Integrable g μ) :
      ‖∫ s, ‖G s‖ * g s ∂μ‖ₑ ≤ ‖Φ‖ₑ * eLpNorm g p μ := by
    have hμT : μ (Function.support g) ≠ ∞ :=
      (SimpleFunc.finMeasSupp_iff_support.1 (SimpleFunc.integrable_iff_finMeasSupp.1 hg)).ne
    obtain ⟨G', hG', hGG', hΦG'⟩ := hG _ g.measurableSet_support hμT
    have hgT (s : S) (hs : s ∉ Function.support g) : g s = 0 := Function.notMem_support.1 hs
    have h := integral_mul_norm_le hG' hμT hΦG' (g.map abs) (fun s ↦ abs_nonneg _)
      fun s hs ↦ by simp [hgT s hs]
    have hφ : eLpNorm (g.map abs) p μ = eLpNorm g p μ := by
      simpa [Function.comp_def] using eLpNorm_norm (p := p) (μ := μ) g g.aestronglyMeasurable
    rw [hφ] at h
    have hcongr : ∫ s, ‖G s‖ * g s ∂μ = ∫ s, ‖G' s‖ * g s ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' g.measurableSet_support).1 hGG'] with s hs
      by_cases hsT : s ∈ Function.support g
      · rw [hs hsT]
      · simp [hgT s hsT]
    calc ‖∫ s, ‖G s‖ * g s ∂μ‖ₑ
        ≤ ENNReal.ofReal (∫ s, (g.map abs) s * ‖G' s‖ ∂μ) := by
          rw [hcongr, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ((norm_integral_le_integral_norm _).trans_eq ?_)
          refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
          simp [mul_comm]
      _ ≤ ENNReal.ofReal (‖Φ‖ * (eLpNorm g p μ).toReal) := ENNReal.ofReal_le_ofReal h
      _ = ‖Φ‖ₑ * eLpNorm g p μ := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
            ENNReal.ofReal_toReal
              (SimpleFunc.memLp_of_finite_measure_preimage p (SimpleFunc.integrable_iff.1 hg)
                |>.eLpNorm_ne_top)]
  rw [← eLpNorm_norm G hGm]
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
    exact hGm.norm.eLpNorm_top_le_of_forall_enorm_integral_mul_le
      fun g hg ↦ hkey g (memLp_one_iff_integrable.1 hg)
  · exact hGm.norm.eLpNorm_le_of_forall_enorm_integral_inner_simpleFunc_le
      (𝕜 := ℝ) hq fun g hg ↦ by simpa [RCLike.inner_apply', mul_comm] using hkey g hg

/-- A density `G ∈ L^q` of a functional `Φ` on `Lᵖ(μ; X)`, in the sense that
`Φ (𝟙_A x) = ∫_A G x dμ` for all measurable `A` of finite measure and all `x`, represents `Φ`
through the integral pairing. -/
private theorem lpPairing_eq_of_apply_indicatorConstLp_eq (hp : p ≠ ∞) [p.HolderConjugate q]
    {Φ : StrongDual 𝕜 (Lp X p μ)} {G : S → StrongDual 𝕜 X} (hGq : MemLp G q μ)
    (hΦG : ∀ A (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (x : X),
      Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G s x ∂μ) :
    (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)).lpPairing μ q p (hGq.toLp G) = Φ := by
  set Ψ := (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)).lpPairing μ q p (hGq.toLp G)
  have hV : LinearMap.ker ((Ψ - Φ : Lp X p μ →L[𝕜] 𝕜) : Lp X p μ →ₗ[𝕜] 𝕜) = ⊤ :=
    Lp.eq_top_of_forall_indicatorConstLp_mem (𝕜 := 𝕜) hp (D := univ)
    (by rw [Submodule.span_univ]; exact eq_top_iff.2 (Submodule.le_topologicalClosure _))
    (ContinuousLinearMap.isClosed_ker _) fun A hA hμA x _ ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero,
        ContinuousLinearMap.lpPairing_eq_integral, hΦG A hA hμA x, ← integral_indicator hA]
      refine integral_congr_ae ?_
      filter_upwards [hGq.coeFn_toLp, indicatorConstLp_coeFn (p := p) (hs := hA) (hμs := hμA)
        (c := x)] with s h₁ h₂
      rw [h₁, h₂]
      by_cases hs : s ∈ A <;> simp [hs]
  ext1 f
  have hf : f ∈ LinearMap.ker ((Ψ - Φ : Lp X p μ →L[𝕜] 𝕜) : Lp X p μ →ₗ[𝕜] 𝕜) :=
    hV ▸ Submodule.mem_top
  rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero] at hf

/-- **Functionals on Bochner spaces under the Radon–Nikodým property.** Let `μ` be a σ-finite
measure, `1 ≤ p < ∞` and `q` the Hölder conjugate exponent. If the dual `X⋆` has the
Radon–Nikodým property with respect to `μ`, then every functional `Φ` on `Lᵖ(μ; X)` is given by
integration against some `g ∈ L^q(μ; X⋆)`, `Φ f = ∫ g(s) (f(s)) dμ(s)`, with `‖g‖ ≤ ‖Φ‖`. -/
theorem HasRNPWith.exists_lpPairing_eq [SigmaFinite μ] (h : HasRNPWith (StrongDual 𝕜 X) μ)
    (hp : p ≠ ∞) [p.HolderConjugate q] (Φ : StrongDual 𝕜 (Lp X p μ)) :
    ∃ g : Lp (StrongDual 𝕜 X) q μ,
      (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)).lpPairing μ q p g = Φ ∧ ‖g‖ ≤ ‖Φ‖ := by
  obtain ⟨G, hGm, hG⟩ := h.exists_aestronglyMeasurable_density hp Φ
  have hle := eLpNorm_le_of_forall_ae_eq (q := q) hGm hG
  have hGq : MemLp G q μ := hle.trans_lt eNorm_lt_top
  have hΦG (A : Set S) (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (x : X) :
      Φ (indicatorConstLp p hA hμA x) = ∫ s in A, G s x ∂μ := by
    obtain ⟨G', -, hGG', hΦG'⟩ := hG A hA hμA
    rw [hΦG' A hA hμA subset_rfl x]
    exact integral_congr_ae (hGG'.mono fun s hs ↦ by simp only [hs])
  refine ⟨hGq.toLp G, lpPairing_eq_of_apply_indicatorConstLp_eq hp hGq hΦG, ?_⟩
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (hle.trans_eq (ofReal_norm _).symm)

/-- On a σ-finite measure space, if the dual `X⋆` has the Radon–Nikodým property with respect to
`μ`, then for `1 ≤ p < ∞` the integral pairing `L^q(μ; X⋆) → (Lᵖ(μ; X))⋆` is onto. -/
theorem HasRNPWith.lpPairing_surjective [SigmaFinite μ] (h : HasRNPWith (StrongDual 𝕜 X) μ)
    (hp : p ≠ ∞) [p.HolderConjugate q] :
    Function.Surjective ((ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)).lpPairing μ q p) :=
  fun Φ ↦ (h.exists_lpPairing_eq hp Φ).imp fun _ hg ↦ hg.1

end TauCeti
