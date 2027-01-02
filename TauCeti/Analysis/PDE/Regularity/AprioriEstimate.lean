/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.UniformCutoff
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Mollification.Friedrichs
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Interior regularity from an a priori estimate

Let `T : (E →L[ℝ] X) →L[ℝ] Y` be a linear map. It defines the first-order differential operator
with constant coefficients `u ↦ T (∇u)`, from `X`-valued to `Y`-valued functions on `E`: the
divergence, the exterior derivative, or both together, for example. Suppose that it satisfies the
a priori estimate

`‖∇w‖_p ≤ C ‖T (∇w)‖_p` for all smooth compactly supported `w`,

where `1 ≤ p < ∞`. Then the estimate is also a regularity theorem. If `u ∈ Lᵖ(Ω)` and `T (∇u) = g`
in the sense of distributions on an open set `Ω`, with `g ∈ Lᵖ(Ω)`, then `u` has a weak derivative
in `Lᵖ` on every open set `Ω'` whose `δ`-neighbourhood lies in `Ω`, and

`‖∇u‖_{Lᵖ(Ω')} ≤ C (‖g‖_{Lᵖ(Ω)} + (4 / δ) ‖T‖ ‖u‖_{Lᵖ(Ω)})`.

If `Ω` is bounded, the equation is multiplied by a cutoff and mollified. The a priori estimate shows
that the derivatives of the mollifications converge in `Lᵖ`. The constant does not depend on the
size of `Ω`, so the general case follows by exhausting `Ω'` with bounded sets.

The equation may be differentiated first: if `T (∇u) = g` and `u'`, `g'` are iterated weak
derivatives of `u` and `g` in the same directions, then `T (∇u') = g'` in the sense of
distributions. So `u'` has a weak derivative on `Ω'` if `u'` and `g'` are in `Lᵖ(Ω)`. This is how
the a priori estimate gives one more derivative than is known at each step of a bootstrap argument.

## Main statements

* `TauCeti.exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq`: the regularity theorem for a
  distributional solution of `T (∇u) = g`.
* `TauCeti.HasWeakFDerivOn.integral_fderiv_smulRight_eq_neg_integral_smul`: a weakly differentiable
  function with weak derivative `D` solves `T (∇u) = T (D)`.
* `TauCeti.HasWeakIteratedLineDerivOn.integral_fderiv_smulRight_eq_neg_integral_smul`: the
  differentiated equation.
* `TauCeti.HasWeakIteratedLineDerivOn.exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq`: the
  regularity theorem for an iterated weak derivative of a solution.
* `TauCeti.HasWeakDerivBoundsOn.succ_of_eLpNorm_fderiv_le`: if `T (∇u) = g`, bounds for the
  derivatives of `u` and of `g` to order `n` give bounds for the derivatives of `u` to order
  `n + 1`.
* `TauCeti.HasWeakDerivBoundsOn.succ_of_eLpNorm_fderiv_le_of_measure_le`: the case of a set `Ω` of
  finite measure and exponents that decrease in the last step.

## References

* L. C. Evans, *Partial Differential Equations*, Section 5.3.1 (local approximation by
  mollification).
-/

public section

open ContinuousLinearMap Filter LineDeriv MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution ContDiff Distributions ENNReal NNReal Topology

namespace TauCeti

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : Measure E} {p : ℝ≥0∞} {Ω Ω' : Opens E}
  {u : E → X} {g : E → Y}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The value of `T` at `A`, expanded in the basis `finBasis ℝ E` and its coordinate forms. -/
private theorem sum_comp_smulRightL_apply (T : (E →L[ℝ] X) →L[ℝ] Y) (A : E →L[ℝ] X) :
    ∑ i, (T ∘L StrongDual.smulRightL ℝ E X
      (LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i))) (A (finBasis ℝ E i)) = T A := by
  conv_rhs => rw [← (finBasis ℝ E).sum_coord_smulRight A, map_sum]
  simp

omit [FiniteDimensional ℝ E] in
/-- Pairing a locally integrable function with a continuous compactly supported field of linear
forms gives an integrable function. -/
private theorem integrable_apply_smulRight (T : (E →L[ℝ] X) →L[ℝ] Y)
    (hu : LocallyIntegrableOn u Ω μ) {η : E → E →L[ℝ] ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) :
    Integrable (fun x => T ((η x).smulRight (u x))) μ := by
  have hsub : tsupport (fun x => compL ℝ X (E →L[ℝ] X) Y T (StrongDual.smulRightL ℝ E X (η x))) ⊆
      tsupport η := closure_mono fun x hx hx' => hx (by simp [hx'])
  simpa using hu.integrable_clm_apply_of_hasCompactSupport
    ((compL ℝ X (E →L[ℝ] X) Y T).continuous.comp
      ((StrongDual.smulRightL ℝ E X).continuous.comp hη)).continuousOn
    (hηc.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hηΩ)

omit [FiniteDimensional ℝ E] in
/-- **The equation for a product with a cutoff.** If `T (∇u) = g` on `Ω` in the sense of
distributions and the support of `χ` is a subset of `Ω`, then `T (∇(χ u)) = χ g + T (∇χ ⊗ u)` on
the whole space. -/
private theorem integral_fderiv_smulRight_smul_eq
    (T : (E →L[ℝ] X) →L[ℝ] Y) (hu : LocallyIntegrableOn u Ω μ) (hg : LocallyIntegrableOn g Ω μ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • g x ∂μ)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχΩ : tsupport χ ⊆ Ω) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ x, T ((fderiv ℝ ψ x).smulRight (χ x • u x)) ∂μ =
      -∫ x, ψ x • (χ x • g x + T ((fderiv ℝ χ x).smulRight (u x))) ∂μ := by
  have hψχ : ContDiff ℝ ∞ (fun x => ψ x * χ x) := hψ.mul hχ
  have hc : HasCompactSupport (fun x => ψ x * χ x) := hψc.mul_right
  have hs : tsupport (fun x => ψ x * χ x) ⊆ Ω := (tsupport_mul_subset_right).trans hχΩ
  have hfd (x : E) : fderiv ℝ (fun x => ψ x * χ x) x = ψ x • fderiv ℝ χ x + χ x • fderiv ℝ ψ x :=
    fderiv_fun_mul (hψ.differentiable (by simp) x) (hχ.differentiable (by simp) x)
  have hi₁ : Integrable (fun x => T ((fderiv ℝ (fun x => ψ x * χ x) x).smulRight (u x))) μ :=
    integrable_apply_smulRight T hu (hψχ.continuous_fderiv (by simp)) (hc.fderiv (𝕜 := ℝ))
      ((tsupport_fderiv_subset ℝ).trans hs)
  have hi₂ : Integrable (fun x => (ψ x * χ x) • g x) μ :=
    hg.integrable_smul_left_of_hasCompactSupport hψχ.continuous.continuousOn hc hs
  have hi₃ : Integrable (fun x => ψ x • T ((fderiv ℝ χ x).smulRight (u x))) μ := by
    have h := integrable_apply_smulRight T hu (η := fun x => ψ x • fderiv ℝ χ x)
      (hψ.continuous.smul (hχ.continuous_fderiv (by simp))) hψc.smul_right
      ((tsupport_smul_subset_right ψ (fderiv ℝ χ)).trans ((tsupport_fderiv_subset ℝ).trans hχΩ))
    refine h.congr (.of_forall fun x => ?_)
    have : (ψ x • fderiv ℝ χ x).smulRight (u x) = ψ x • (fderiv ℝ χ x).smulRight (u x) := by
      ext v
      simp [mul_smul]
    simp only [this, map_smul]
  have key := h _ hψχ hc hs
  have h₁ (x : E) : T ((fderiv ℝ ψ x).smulRight (χ x • u x)) =
      T ((fderiv ℝ (fun x => ψ x * χ x) x).smulRight (u x)) -
        ψ x • T ((fderiv ℝ χ x).smulRight (u x)) := by
    rw [hfd, ← map_smul, ← map_sub]
    congr 1
    ext v
    simp [smul_smul, add_smul, mul_comm]
  simp_rw [h₁, smul_add, smul_smul]
  rw [integral_sub hi₁ hi₃, integral_add hi₂ hi₃, key]
  abel

/-- The mollifications of a solution `w ∈ Lᵖ` of `T (∇w) = f` on the whole space satisfy
`T (∇(ρₙ ⋆ w)) → f` in `Lᵖ`. This is Friedrichs' theorem for constant coefficients. -/
private theorem tendsto_eLpNorm_apply_fderiv_convolution_sub [μ.IsAddHaarMeasure]
    [CompleteSpace X] [CompleteSpace Y] [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : (E →L[ℝ] X) →L[ℝ] Y)
    {w : E → X} {f : E → Y} (hw : MemLp w p μ) (hf : MemLp f p μ)
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, T ((fderiv ℝ ψ x).smulRight (w x)) ∂μ = -∫ x, ψ x • f x ∂μ) :
    Tendsto (fun n : ℕ => eLpNorm ((fun x => T (fderiv ℝ
      ((ContDiffBump.shrinking one_pos n : ContDiffBump (0 : E)).normed μ ⋆[lsmul ℝ ℝ, μ] w) x)) -
        f) p μ) atTop (𝓝 0) := by
  let b := finBasis ℝ E
  let a (i : Fin (finrank ℝ E)) : X →L[ℝ] Y :=
    T ∘L StrongDual.smulRightL ℝ E X (LinearMap.toContinuousLinearMap (b.coord i))
  have hwl : LocallyIntegrable w μ := hw.locallyIntegrable Fact.out
  have hT (A : E →L[ℝ] X) : ∑ i, a i (A (b i)) = T A := sum_comp_smulRightL_apply T A
  have key := tendsto_eLpNorm_sum_apply_fderiv_convolution_sub (μ := μ) hp Finset.univ
    (a := fun i _ => a i) (K := 0) (fun _ _ => contDiff_const)
    (fun _ _ => LipschitzWith.const _) b hw hf (fun ψ hψ hψc => ?_)
    (φ := fun n : ℕ => (ContDiffBump.shrinking one_pos n : ContDiffBump (0 : E)))
    (ContDiffBump.tendsto_rOut_shrinking one_pos) (R := 2) fun n => ?_
  · simpa only [hT] using key
  · have hi (i) : Integrable (fun y => fderiv ℝ ψ y (b i) • a i (w y)) μ := by
      have h₁ := (hwl.integrable_smul_left_of_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hψc.fderiv (𝕜 := ℝ)).mono fun y hy hy' => hy (by simp [hy']) :
          HasCompactSupport fun y => fderiv ℝ ψ y (b i)))
      simpa only [map_smul] using (a i).integrable_comp h₁
    simp only [fderiv_fun_const, zero_apply, smul_zero, add_zero]
    rw [← integral_finsetSum _ fun i _ => hi i, neg_eq_iff_eq_neg, ← h ψ hψ hψc]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simpa only [smulRight_apply, map_smul] using hT ((fderiv ℝ ψ y).smulRight (w y))
  · rw [ContDiffBump.rOut_shrinking_eq_two_mul_rIn,
      mul_div_cancel_right₀ _ (ContDiffBump.rIn_pos _).ne']

/-- **The regularity theorem for compactly supported solutions.** A compactly supported
`w ∈ Lᵖ` with `T (∇w) = f ∈ Lᵖ` on the whole space has a weak derivative `U ∈ Lᵖ` with
`‖U‖_p ≤ C ‖f‖_p`. -/
private theorem exists_eLpNorm_le_forall_hasWeakFDerivOn [μ.IsAddHaarMeasure]
    [CompleteSpace X] [CompleteSpace Y] [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : (E →L[ℝ] X) →L[ℝ] Y)
    {C : ℝ≥0} (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) p μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) p μ)
    {w : E → X} {f : E → Y} (hw : MemLp w p μ) (hwc : HasCompactSupport w) (hf : MemLp f p μ)
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, T ((fderiv ℝ ψ x).smulRight (w x)) ∂μ = -∫ x, ψ x • f x ∂μ) :
    ∃ U : E → E →L[ℝ] X, eLpNorm U p μ ≤ C * eLpNorm f p μ ∧
      ∀ Ω' : Opens E, Bornology.IsBounded (Ω' : Set E) → HasWeakFDerivOn μ Ω' w U := by
  let φ (n : ℕ) : ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos n
  let W (n : ℕ) : E → X := (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] w
  let e (n : ℕ) : ℝ≥0∞ := eLpNorm ((fun x => T (fderiv ℝ (W n) x)) - f) p μ
  have he : Tendsto e atTop (𝓝 0) := tendsto_eLpNorm_apply_fderiv_convolution_sub hp T hw hf h
  have hW (n) : ContDiff ℝ ∞ (W n) :=
    (φ n).contDiff_normed_convolution (hw.locallyIntegrable Fact.out)
  have hWc (n) : HasCompactSupport (W n) := (φ n).hasCompactSupport_normed.convolution _ hwc
  have hdW (n) : MemLp (fderiv ℝ (W n)) p μ := ((hW n).continuous_fderiv
    (by simp)).memLp_of_hasCompactSupport ((hWc n).fderiv (𝕜 := ℝ))
  -- The a priori estimate for the difference of two mollifications.
  have hdiff (n m : ℕ) : eLpNorm (fderiv ℝ (W n) - fderiv ℝ (W m)) p μ ≤ C * (e n + e m) := by
    have hfd : fderiv ℝ (W n - W m) = fderiv ℝ (W n) - fderiv ℝ (W m) := funext fun x =>
      fderiv_sub ((hW n).differentiable (by simp) x) ((hW m).differentiable (by simp) x)
    rw [← hfd]
    refine (hT _ ((hW n).sub (hW m)) ((hWc n).sub (hWc m))).trans ?_
    gcongr
    refine le_of_eq_of_le ?_ (eLpNorm_sub_le Fact.out)
    have hfd' (x : E) : fderiv ℝ (fun y => W n y - W m y) x =
        fderiv ℝ (W n) x - fderiv ℝ (W m) x := congrFun hfd x
    refine congrArg (eLpNorm · p μ) (funext fun x => ?_)
    simp only [hfd', Pi.sub_apply, map_sub, sub_sub_sub_cancel_right]
  obtain ⟨U, -, hU'⟩ := exists_tendsto_eLpNorm_sub_of_le_mul_add
    (.of_forall fun n => (hdW n).aestronglyMeasurable) he ENNReal.coe_ne_top hdiff
  refine ⟨U, ?_, fun Ω' hΩ' => ?_⟩
  · have hlim : Tendsto (fun n => eLpNorm (fderiv ℝ (W n) - U) p μ + C * (e n + eLpNorm f p μ))
        atTop (𝓝 (C * eLpNorm f p μ)) := by
      simpa using hU'.add (ENNReal.Tendsto.const_mul (he.add_const (eLpNorm f p μ))
        (Or.inr ENNReal.coe_ne_top))
    refine ge_of_tendsto' hlim fun n => ?_
    calc eLpNorm U p μ = eLpNorm (fderiv ℝ (W n) - (fderiv ℝ (W n) - U)) p μ := by simp
      _ ≤ eLpNorm (fderiv ℝ (W n)) p μ + eLpNorm (fderiv ℝ (W n) - U) p μ :=
        eLpNorm_sub_le Fact.out
      _ ≤ C * (e n + eLpNorm f p μ) + eLpNorm (fderiv ℝ (W n) - U) p μ := by
        gcongr
        refine (hT _ (hW n) (hWc n)).trans ?_
        gcongr
        simpa using eLpNorm_add_le (f := (fun x => T (fderiv ℝ (W n) x)) - f) (g := f)
          (μ := μ) (Fact.out : 1 ≤ p)
      _ = _ := add_comm _ _
  · have : IsFiniteMeasure (μ.restrict Ω') := ⟨by simpa using hΩ'.measure_lt_top⟩
    refine hasWeakFDerivOn_of_tendsto_eLpNorm (l := atTop) (p := p) Fact.out (u := W)
      (U := fun n => fderiv ℝ (W n)) (fun n =>
        ((hW n).of_le (by simp)).contDiffOn.hasWeakFDerivOn_fderiv) ?_ ?_
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_eLpNorm_normed_convolution_sub hp (ContDiffBump.tendsto_rOut_shrinking one_pos)
          hw) (fun _ => zero_le) fun _ => eLpNorm_restrict_le _ _ _ _
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU'
        (fun _ => zero_le) fun _ => eLpNorm_restrict_le _ _ _ _

/-- The bound for the term `T (∇χ ⊗ u)` that a cutoff `χ` with `‖∇χ‖ ≤ c` adds to the equation. -/
private theorem eLpNorm_apply_smulRight_le (T : (E →L[ℝ] X) →L[ℝ] Y)
    {η : E → E →L[ℝ] ℝ} (hη : Continuous η) {c : ℝ} (hηc : ∀ x, ‖η x‖ ≤ c)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    eLpNorm (fun x => T ((η x).smulRight (u x))) p (μ.restrict Ω) ≤
      ‖T‖ₑ * ENNReal.ofReal c * eLpNorm u p (μ.restrict Ω) := by
  have hm : AEStronglyMeasurable (fun x => T ((η x).smulRight (u x))) (μ.restrict Ω) :=
    T.continuous.comp_aestronglyMeasurable
      ((StrongDual.smulRightL ℝ E X).aestronglyMeasurable_comp₂ hη.aestronglyMeasurable hu)
  have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ‖T‖ * c) (g := u) hm
    (.of_forall fun x => (T.le_opNorm _).trans (by
      rw [norm_smulRight_apply, mul_assoc]
      gcongr
      exact hηc x)) p
  rwa [ENNReal.ofReal_mul (norm_nonneg T), ofReal_norm] at this

/-- The case of a bounded set `Ω` of
`TauCeti.exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq`. -/
private theorem exists_hasWeakFDerivOn_of_isBounded [μ.IsAddHaarMeasure]
    [CompleteSpace X] [CompleteSpace Y] [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : (E →L[ℝ] X) →L[ℝ] Y)
    {C : ℝ≥0} (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) p μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) p μ)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {δ : ℝ} (hδ : 0 < δ)
    (hΩ' : thickening δ (Ω' : Set E) ⊆ Ω) (hu : MemLp u p (μ.restrict Ω))
    (hg : MemLp g p (μ.restrict Ω))
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • g x ∂μ) :
    ∃ U : E → E →L[ℝ] X, HasWeakFDerivOn μ Ω' u U ∧ eLpNorm U p (μ.restrict Ω') ≤
      C * (eLpNorm g p (μ.restrict Ω) +
        ‖T‖ₑ * ENNReal.ofReal (4 / δ) * eLpNorm u p (μ.restrict Ω)) := by
  obtain ⟨χ, hχ, hχ01, hχ1, hχs, hχd⟩ :=
    (Ω' : Set E).exists_contDiff_cutoff_thickening hδ
  have hχΩ : tsupport χ ⊆ Ω := hχs.trans hΩ'
  have hχc : HasCompactSupport χ :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) (hΩ.subset hχΩ)
  have hΩm : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  have hout {x : E} (hx : x ∉ Ω) : χ x = 0 ∧ fderiv ℝ χ x = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hχΩ h),
      image_eq_zero_of_notMem_tsupport fun h => hx (hχΩ (tsupport_fderiv_subset ℝ h))⟩
  have hnorm (x : E) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hχ01 x).1]
    exact (hχ01 x).2
  -- The localized function and the right-hand side of its equation.
  let w : E → X := fun x => χ x • u x
  let g₁ : E → Y := fun x => χ x • g x
  let g₂ : E → Y := fun x => T ((fderiv ℝ χ x).smulRight (u x))
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ.measure_lt_top⟩
  have hw : MemLp w p (μ.restrict Ω) := hu.of_le
    (hχ.continuous.aestronglyMeasurable.smul hu.aestronglyMeasurable) (.of_forall fun x => by
      simpa [w, norm_smul] using mul_le_of_le_one_left (norm_nonneg (u x)) (hnorm x))
  have hg₁' (x : E) : ‖g₁ x‖ ≤ ‖g x‖ := by
    simpa [g₁, norm_smul] using mul_le_of_le_one_left (norm_nonneg (g x)) (hnorm x)
  have hg₁m : AEStronglyMeasurable g₁ (μ.restrict Ω) :=
    hχ.continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable
  have hg₂ : eLpNorm g₂ p (μ.restrict Ω) ≤
      ‖T‖ₑ * ENNReal.ofReal (4 / δ) * eLpNorm u p (μ.restrict Ω) :=
    eLpNorm_apply_smulRight_le T (hχ.continuous_fderiv (by simp)) hχd hu.aestronglyMeasurable
  have hsum : eLpNorm (g₁ + g₂) p (μ.restrict Ω) ≤ eLpNorm g p (μ.restrict Ω) +
      ‖T‖ₑ * ENNReal.ofReal (4 / δ) * eLpNorm u p (μ.restrict Ω) :=
    (eLpNorm_add_le Fact.out).trans (add_le_add (eLpNorm_mono hg₁m hg₁') hg₂)
  have hwi : (Ω : Set E).indicator w = w :=
    indicator_eq_self.2 fun x hx => by_contra fun hxΩ => hx (by simp [w, hout hxΩ])
  have hgi : (Ω : Set E).indicator (g₁ + g₂) = g₁ + g₂ :=
    indicator_eq_self.2 fun x hx => by_contra fun hxΩ => hx (by simp [g₁, g₂, hout hxΩ])
  have hgp : MemLp (g₁ + g₂) p (μ.restrict Ω) := (hg.of_le hg₁m (.of_forall hg₁')).add
      ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2
        (hg₂.trans_lt (ENNReal.mul_lt_top (by finiteness) hu.eLpNorm_lt_top)))
  obtain ⟨U, hUle, hU⟩ := exists_eLpNorm_le_forall_hasWeakFDerivOn hp T hT
    (w := w) (f := g₁ + g₂) (hwi ▸ (memLp_indicator_iff_restrict hΩm).2 hw) hχc.smul_right
    (hgi ▸ (memLp_indicator_iff_restrict hΩm).2 hgp) fun ψ hψ hψc =>
      integral_fderiv_smulRight_smul_eq T
        (IntegrableOn.locallyIntegrableOn (hu.integrable Fact.out))
        (IntegrableOn.locallyIntegrableOn (hg.integrable Fact.out)) h hχ hχΩ hψ hψc
  have hsub : (Ω' : Set E) ⊆ Ω := (self_subset_thickening hδ _).trans hΩ'
  refine ⟨U, (hU Ω' (hΩ.subset hsub)).congr_ae ?_, ?_⟩
  · refine (ae_restrict_mem Ω'.isOpen.measurableSet).mono fun x hx => ?_
    simp [w, hχ1 hx]
  · rw [← hgi, eLpNorm_indicator_eq_eLpNorm_restrict hΩm] at hUle
    exact (eLpNorm_restrict_le _ _ _ _).trans (hUle.trans (by gcongr))

/-- **Interior regularity from an a priori estimate.** Let `T` be a linear map on `E →L[ℝ] X` such
that `‖∇w‖_p ≤ C ‖T (∇w)‖_p` for all smooth compactly supported `w`, where `1 ≤ p < ∞`. Let
`u, g ∈ Lᵖ(Ω)` satisfy `T (∇u) = g` on the open set `Ω` in the sense of distributions. Then `u` has
a weak derivative on every open set `Ω'` whose `δ`-neighbourhood is in `Ω`, and

`‖∇u‖_{Lᵖ(Ω')} ≤ C (‖g‖_{Lᵖ(Ω)} + ‖T‖ (4 / δ) ‖u‖_{Lᵖ(Ω)})`. -/
theorem exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq [μ.IsAddHaarMeasure]
    [CompleteSpace X] [CompleteSpace Y] [Fact (1 ≤ p)] (hp : p ≠ ⊤) (T : (E →L[ℝ] X) →L[ℝ] Y)
    {C : ℝ≥0} (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) p μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) p μ)
    {δ : ℝ} (hδ : 0 < δ) (hΩ' : thickening δ (Ω' : Set E) ⊆ Ω) (hu : MemLp u p (μ.restrict Ω))
    (hg : MemLp g p (μ.restrict Ω))
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • g x ∂μ) :
    ∃ U : E → E →L[ℝ] X, HasWeakFDerivOn μ Ω' u U ∧ eLpNorm U p (μ.restrict Ω') ≤
      C * (eLpNorm g p (μ.restrict Ω) +
        ‖T‖ₑ * ENNReal.ofReal (4 / δ) * eLpNorm u p (μ.restrict Ω)) := by
  -- Exhaust `Ω'` by the bounded sets `V n`, whose `δ`-neighbourhoods are in the bounded sets `W n`.
  let V (n : ℕ) : Opens E := Ω' ⊓ ⟨ball 0 n, isOpen_ball⟩
  let W (n : ℕ) : Opens E := Ω ⊓ ⟨ball 0 (δ + n), isOpen_ball⟩
  have hWΩ (n : ℕ) : (W n : Set E) ⊆ Ω := inter_subset_left
  have hVW (n : ℕ) : thickening δ (V n : Set E) ⊆ W n := subset_inter
    ((thickening_subset_of_subset δ inter_subset_left).trans hΩ')
    ((thickening_subset_of_subset δ inter_subset_right).trans (Metric.thickening_ball 0 δ n))
  have hμ (n : ℕ) : μ.restrict (W n) ≤ μ.restrict Ω := Measure.restrict_mono_set μ (hWΩ n)
  have key (n : ℕ) := exists_hasWeakFDerivOn_of_isBounded hp T hT
    (isBounded_ball.subset inter_subset_right) hδ (hVW n) (hu.mono_measure (hμ n))
    (hg.mono_measure (hμ n)) fun φ hφ hφc hφs => h φ hφ hφc (hφs.trans (hWΩ n))
  choose U hU hUle using key
  obtain ⟨U₀, hU₀, hae⟩ := exists_hasWeakFDerivOn_iSup V U hU
  have hcover : ⨆ n, V n = Ω' := Opens.ext (by
    simp only [V, Opens.coe_iSup, Opens.coe_inf, Opens.coe_mk, ← inter_iUnion, iUnion_ball_nat,
      inter_univ])
  refine ⟨U₀, hcover ▸ hU₀, eLpNorm_le_of_ae_tendsto_of_frequently_le (u := atTop)
    (Φ := fun n : ℕ => (V n : Set E).indicator U₀) ?_ (.of_forall fun n => ?_)⟩
  · refine (ae_restrict_mem Ω'.isOpen.measurableSet).mono fun x hx => tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxn : ‖x‖ < n := hN.trans_le (mod_cast hn)
    exact (indicator_of_mem (show x ∈ (V n : Set E) from ⟨hx, mem_ball_zero_iff.2 hxn⟩) U₀).symm
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict (V n).isOpen.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict_of_subset (show (V n : Set E) ⊆ Ω' from inter_subset_left),
      eLpNorm_congr_ae (hae n)]
    refine (hUle n).trans ?_
    gcongr <;> exact hWΩ n

/-- The pairing of `u` with the derivative of a test function, expanded in a basis. -/
private theorem integral_fderiv_smulRight_eq_sum [CompleteSpace X] [CompleteSpace Y]
    (T : (E →L[ℝ] X) →L[ℝ] Y) (hu : LocallyIntegrableOn u Ω μ) (ψ : 𝓓(Ω, ℝ)) :
    ∫ x, T ((fderiv ℝ ψ x).smulRight (u x)) ∂μ = ∑ i, (T ∘L StrongDual.smulRightL ℝ E X
      (LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i)))
        (∫ x, (∂_{finBasis ℝ E i} ψ : 𝓓(Ω, ℝ)) x • u x ∂μ) := by
  have hi (i) := (∂_{finBasis ℝ E i} ψ : 𝓓(Ω, ℝ)).integrable_smul hu
  simp_rw [← ContinuousLinearMap.integral_comp_comm _ (hi _)]
  rw [← integral_finsetSum _ fun i _ => ContinuousLinearMap.integrable_comp _ (hi i)]
  simp_rw [TestFunction.lineDerivOp_apply_eq_fderiv, ← smulRight_apply, sum_comp_smulRightL_apply]

/-- **A weakly differentiable function solves its equation in the sense of distributions.** If `D`
is the weak derivative of `u` on `Ω`, then `T (∇u) = T (D)` in the sense of distributions. -/
theorem HasWeakFDerivOn.integral_fderiv_smulRight_eq_neg_integral_smul {D : E → E →L[ℝ] X}
    (hD : HasWeakFDerivOn μ Ω u D) (T : (E →L[ℝ] X) →L[ℝ] Y) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • T (D x) ∂μ := by
  by_cases hY : CompleteSpace Y
  swap
  · simp [integral_of_not_completeSpace hY]
  have := hD.completeSpace
  let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφΩ⟩
  have hi (i) := Φ.integrable_smul
    (hD.hasWeakLineDerivOn (finBasis ℝ E i)).locallyIntegrableOn_deriv
  have key := integral_fderiv_smulRight_eq_sum T hD.locallyIntegrableOn Φ
  simp only [TestFunction.lineDerivOp_apply,
    (hD.hasWeakLineDerivOn _).integral_lineDeriv_smul_eq_neg_integral_smul, map_neg,
    Finset.sum_neg_distrib, ← ContinuousLinearMap.integral_comp_comm _ (hi _)] at key
  rw [← integral_finsetSum _ fun i _ => ContinuousLinearMap.integrable_comp _ (hi i)] at key
  have hΦ : (Φ : E → ℝ) = φ := TestFunction.coe_mk
  simpa only [map_smul, ← Finset.smul_sum, sum_comp_smulRightL_apply, hΦ] using key

/-- **The differentiated equation.** If `T (∇u) = g` on `Ω` in the sense of distributions and `u'`,
`g'` are iterated weak derivatives of `u` and of `g` along the same directions, then `T (∇u') = g'`
in the sense of distributions. -/
theorem HasWeakIteratedLineDerivOn.integral_fderiv_smulRight_eq_neg_integral_smul {n : ℕ}
    {v : Fin n → E} {u' : E → X} {g' : E → Y} (hu' : HasWeakIteratedLineDerivOn μ Ω u u' v)
    (hg' : HasWeakIteratedLineDerivOn μ Ω g g' v) (T : (E →L[ℝ] X) →L[ℝ] Y)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • g x ∂μ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    ∫ x, T ((fderiv ℝ φ x).smulRight (u' x)) ∂μ = -∫ x, φ x • g' x ∂μ := by
  have := hu'.completeSpace
  have := hg'.completeSpace
  let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφΩ⟩
  let Ψ : 𝓓(Ω, ℝ) := ∂^{v} Φ
  have hΨ := h Ψ Ψ.contDiff Ψ.hasCompactSupport Ψ.tsupport_subset
  -- Both sides, multiplied by `(-1) ^ n`, are the two sides of the equation tested against `Ψ`.
  rw [integral_fderiv_smulRight_eq_sum T hu'.locallyIntegrableOn Ψ,
    hg'.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul Φ] at hΨ
  simp only [Ψ, ← TestFunction.iteratedLineDerivOp_lineDerivOp_comm,
    hu'.integral_iteratedLineDerivOp_smul_eq_neg_one_pow_smul, map_smul, ← Finset.smul_sum,
    ← smul_neg] at hΨ
  have hΦ : (Φ : E → ℝ) = φ := TestFunction.coe_mk
  rw [← integral_fderiv_smulRight_eq_sum T hu'.locallyIntegrableOn_deriv Φ, hΦ] at hΨ
  exact smul_right_injective Y (pow_ne_zero n (neg_ne_zero.2 one_ne_zero)) hΨ

/-- **Interior regularity for iterated weak derivatives of a solution.** Let `T` satisfy the
a priori estimate `‖∇w‖_p ≤ C ‖T (∇w)‖_p` for smooth compactly supported `w`, where `1 ≤ p < ∞`.
Let `T (∇u) = g` on the open set `Ω` in the sense of distributions, and let `u'` and `g'` be
iterated weak derivatives of `u` and of `g` along the same directions. If `u', g' ∈ Lᵖ(Ω)`, then
`u'` has a weak derivative on every open set `Ω'` whose `δ`-neighbourhood is in `Ω`, and

`‖∇u'‖_{Lᵖ(Ω')} ≤ C (‖g'‖_{Lᵖ(Ω)} + ‖T‖ (4 / δ) ‖u'‖_{Lᵖ(Ω)})`. -/
theorem HasWeakIteratedLineDerivOn.exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq
    [μ.IsAddHaarMeasure] [Fact (1 ≤ p)] {n : ℕ} {v : Fin n → E} {u' : E → X} {g' : E → Y}
    (hu' : HasWeakIteratedLineDerivOn μ Ω u u' v) (hg' : HasWeakIteratedLineDerivOn μ Ω g g' v)
    (hp : p ≠ ⊤) (T : (E →L[ℝ] X) →L[ℝ] Y)
    {C : ℝ≥0} (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) p μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) p μ)
    {δ : ℝ} (hδ : 0 < δ) (hΩ' : thickening δ (Ω' : Set E) ⊆ Ω)
    (hu'p : MemLp u' p (μ.restrict Ω)) (hg'p : MemLp g' p (μ.restrict Ω))
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • g x ∂μ) :
    ∃ U : E → E →L[ℝ] X, HasWeakFDerivOn μ Ω' u' U ∧ eLpNorm U p (μ.restrict Ω') ≤
      C * (eLpNorm g' p (μ.restrict Ω) +
        ‖T‖ₑ * ENNReal.ofReal (4 / δ) * eLpNorm u' p (μ.restrict Ω)) := by
  have := hu'.completeSpace
  have := hg'.completeSpace
  exact TauCeti.exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq hp T hT hδ hΩ' hu'p hg'p
    fun _ => hu'.integral_fderiv_smulRight_eq_neg_integral_smul hg' T h

/-- **The gain of one derivative, with bounds.** Let `T` satisfy the a priori estimate `‖∇w‖_{q
(n+1)} ≤ C ‖T (∇w)‖_{q (n+1)}` for smooth compactly supported `w`, where `1 ≤ q (n + 1) < ∞`. Let
`T (∇u) = g` in the sense of distributions on an open set `Ω`. Suppose that for `j ≤ n` the weak
derivatives of order `j` of `u` are bounded by `M` in `L^{q j}(Ω)` and those of `g` by `N` in
`L^{q (j+1)}(Ω)`, and that those of `u` of order `n` are also bounded by `M'` in `L^{q (n+1)}(Ω)`.
Then on every open set `Ω'` whose `δ`-neighbourhood is in `Ω` the weak derivatives of `u` of order
`j ≤ n + 1` are bounded in `L^{q j}(Ω')`. If `q (n + 1) = q n`, the last hypothesis holds with
`M' = M`, by `TauCeti.HasWeakDerivBoundsOn.eLpNorm_le_of_hasWeakIteratedLineDerivOn`. -/
theorem HasWeakDerivBoundsOn.succ_of_eLpNorm_fderiv_le [μ.IsAddHaarMeasure]
    {n : ℕ} {q : ℕ → ℝ≥0∞} {M M' N : ℝ≥0} (hu : HasWeakDerivBoundsOn μ Ω n q M u)
    (hun : ∀ (v : Fin n → E) (w : E → X), HasWeakIteratedLineDerivOn μ Ω u w v →
      eLpNorm w (q (n + 1)) (μ.restrict Ω) ≤ (M' * ∏ i, ‖v i‖₊ : ℝ≥0))
    (hq1 : 1 ≤ q (n + 1)) (hq : q (n + 1) ≠ ⊤)
    (T : (E →L[ℝ] X) →L[ℝ] Y) {C : ℝ≥0}
    (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) (q (n + 1)) μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) (q (n + 1)) μ)
    {δ : ℝ} (hδ : 0 < δ) (hΩ' : thickening δ (Ω' : Set E) ⊆ Ω)
    (hg : HasWeakDerivBoundsOn μ Ω n (fun j => q (j + 1)) N g)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • g x ∂μ) :
    HasWeakDerivBoundsOn μ Ω' (n + 1) q
      (M + C * (N + ‖T‖₊ * (4 / δ).toNNReal * M')) u := by
  have hsub : Ω' ≤ Ω := (self_subset_thickening hδ _).trans hΩ'
  have : Fact (1 ≤ q (n + 1)) := ⟨hq1⟩
  have hq0 : 0 < q (n + 1) := zero_lt_one.trans_le hq1
  refine hasWeakDerivBoundsOn_iff.2 fun j hj v => ?_
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · exact hasWeakDerivBoundsOn_iff.1 (hu.mono hsub le_rfl le_self_add) j (by lia) v
  obtain ⟨u', hu', -⟩ := hasWeakDerivBoundsOn_iff.1 hu n le_rfl (Fin.init v)
  obtain ⟨g', hg', hg'N⟩ := hasWeakDerivBoundsOn_iff.1 hg n le_rfl (Fin.init v)
  have hu'q := hun _ _ hu'
  obtain ⟨U, hU, hUle⟩ := hu'.exists_hasWeakFDerivOn_of_integral_fderiv_smulRight_eq hg' hq T hT hδ
    hΩ' ((memLp_iff_eLpNorm_of_pos hq0).2 (hu'q.trans_lt ENNReal.coe_lt_top))
    ((memLp_iff_eLpNorm_of_pos hq0).2 (hg'N.trans_lt ENNReal.coe_lt_top)) h
  refine ⟨fun x => U x (v (Fin.last n)), ?_, ?_⟩
  · simpa using (hu'.mono hsub).snoc (hU.hasWeakLineDerivOn (v (Fin.last n)))
  calc eLpNorm (fun x => U x (v (Fin.last n))) (q (n + 1)) (μ.restrict Ω')
      ≤ ‖v (Fin.last n)‖₊ * (C * (((N * ∏ i, ‖Fin.init v i‖₊ : ℝ≥0) : ℝ≥0∞) +
          ‖T‖ₑ * ENNReal.ofReal (4 / δ) *
            ((M' * ∏ i, ‖Fin.init v i‖₊ : ℝ≥0) : ℝ≥0∞))) := by
        refine (eLpNorm_clm_apply_const_le _).trans ?_
        gcongr
        refine hUle.trans ?_
        gcongr
    _ = ((C * (N + ‖T‖₊ * (4 / δ).toNNReal * M')) * ∏ i, ‖v i‖₊ : ℝ≥0) := by
        rw [Fin.prod_univ_castSucc, ENNReal.ofReal, eNorm_eq_nnNorm T]
        push_cast
        simp only [Fin.init]
        ring
    _ ≤ _ := by
        gcongr
        exact le_add_self

/-- **The gain of one derivative on a set of finite measure.** This is
`TauCeti.HasWeakDerivBoundsOn.succ_of_eLpNorm_fderiv_le` for an open set `Ω` of measure at most `R`
and for `q (n + 1) ≤ q n`, where the bound in `L^{q (n+1)}(Ω)` for the weak derivatives of `u` of
order `n` follows from the one in `L^{q n}(Ω)` by Hölder's inequality. -/
theorem HasWeakDerivBoundsOn.succ_of_eLpNorm_fderiv_le_of_measure_le [μ.IsAddHaarMeasure]
    {n : ℕ} {q : ℕ → ℝ≥0∞} {M N R : ℝ≥0} (hu : HasWeakDerivBoundsOn μ Ω n q M u)
    (hq1 : 1 ≤ q (n + 1)) (hq : q (n + 1) ≠ ⊤) (hqn : q (n + 1) ≤ q n)
    (T : (E →L[ℝ] X) →L[ℝ] Y) {C : ℝ≥0}
    (hT : ∀ w : E → X, ContDiff ℝ ∞ w → HasCompactSupport w →
      eLpNorm (fderiv ℝ w) (q (n + 1)) μ ≤ C * eLpNorm (fun x => T (fderiv ℝ w x)) (q (n + 1)) μ)
    (hR : μ Ω ≤ R) {δ : ℝ} (hδ : 0 < δ) (hΩ' : thickening δ (Ω' : Set E) ⊆ Ω)
    (hg : HasWeakDerivBoundsOn μ Ω n (fun j => q (j + 1)) N g)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, T ((fderiv ℝ φ x).smulRight (u x)) ∂μ = -∫ x, φ x • g x ∂μ) :
    HasWeakDerivBoundsOn μ Ω' (n + 1) q (M + C * (N + ‖T‖₊ * (4 / δ).toNNReal *
      (M * R ^ (1 / (q (n + 1)).toReal - 1 / (q n).toReal)))) u := by
  have hq0 : 0 < q (n + 1) := zero_lt_one.trans_le hq1
  have hs : 0 ≤ 1 / (q (n + 1)).toReal - 1 / (q n).toReal := by
    rcases eq_or_ne (q n) ⊤ with h | h
    · simp [h]
    · exact sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos hq0.ne' hq)
        (ENNReal.toReal_mono h hqn))
  refine hu.succ_of_eLpNorm_fderiv_le (fun v w hw => ?_) hq1 hq T hT hδ hΩ' hg h
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hqn hq0).trans ?_
  rw [Measure.restrict_apply_univ, mul_right_comm, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hs]
  gcongr
  exact hu.eLpNorm_le_of_hasWeakIteratedLineDerivOn le_rfl hw

end TauCeti
