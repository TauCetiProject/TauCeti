/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Slice
public import TauCeti.Analysis.Fourier.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Partial Fourier transforms of Schwartz functions

On the product `WithLp 2 (E × D)` of finite-dimensional real normed spaces, the partial Fourier
transforms `Real.partialFourierSnd` and `Real.partialFourierFst` (the Fourier transform in one of
the two variables, which needs an inner product only on the transformed factor) preserve Schwartz
space. This file packages them as continuous linear maps `SchwartzMap.partialFourierSnd` and
`SchwartzMap.partialFourierFst` of `𝓢(WithLp 2 (E × D), F)` and records, for Schwartz functions,
that when both factors are inner product spaces either composite of the two partial transforms is
the Fourier transform, so they commute, and that for complete `F` each applied twice reflects its
own variable, so it is a continuous linear automorphism.

Both are instances of one construction, the transform in the `D`-variable on a
finite-dimensional space `V` split as `E × D` by a continuous linear equivalence `e`, for any
finite-dimensional real normed space `E`; the two partial transforms on `WithLp 2 (E × D)` take
`e` to be `WithLp.prodContinuousLinearEquiv` and its composite with `Prod.swap`. Write
`P f (x, η) = 𝓕 (f (x, ·)) η`. For a fixed `x` this is the Fourier transform of the slice
`f (x, ·)`, whose Schwartz seminorms decay rapidly in `x` (`SchwartzMap.sliceRightCLM`), so the
continuity of the Fourier transform on `𝓢(D, F)` bounds `‖(x, η)‖ ^ k ‖P f (x, η)‖`.
Differentiating under the integral sign, `P f` has derivative `P g` where `g` is the Schwartz
function `(x, y) ↦ (fderiv f (x, y)) ∘ (fst, 0) - 2πi ⟪y, ·.2⟫ f (x, y)` with values in
continuous linear maps. Evaluating at a basis writes `fderiv (P f)` as a finite combination of
partial transforms of Schwartz functions, and induction on the order of differentiation gives
smoothness and the decay of every derivative. The bounds in this induction are continuous
seminorms of `f`, which gives continuity on Schwartz space.

## Main declarations

* `SchwartzMap.partialFourierSnd`, `SchwartzMap.partialFourierFst`: the partial Fourier
  transforms as continuous linear maps of `𝓢(WithLp 2 (E × D), F)`.
* `SchwartzMap.partialFourierSndCLE`, `SchwartzMap.partialFourierFstCLE`: for complete `F`, the
  partial Fourier transforms as continuous linear equivalences, with inverse the cube.
* `SchwartzMap.fourier_eq_partialFourierFst_partialFourierSnd`: `𝓕 f` is the partial transform in
  the second variable followed by that in the first, and
  `SchwartzMap.partialFourierFst_partialFourierSnd_comm`: the two commute.
* `SchwartzMap.partialFourierSnd_partialFourierSnd`: for complete `F`, applied twice, the partial
  transform in the second variable is `f ↦ f (x, -y)`; `SchwartzMap.partialFourierSnd_bijective`:
  for complete `F`, it is bijective.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §2.2.
-/

public section

noncomputable section

open MeasureTheory Real WithLp
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff NNReal

namespace SchwartzMap

section Core

variable {E D F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The partial Fourier transform in the second variable on the plain product `E × D`:
`(x, η) ↦ 𝓕 (f (x, ·)) η`. -/
private def pf (f : E × D → F) (p : E × D) : F :=
  𝓕 (fun y ↦ f (p.1, y)) p.2

/-- At `(x, η)`, the partial transform of a Schwartz function is the Schwartz Fourier transform of
its slice at `x`, evaluated at `η`. -/
private theorem pf_eq_fourier_slice (f : 𝓢(E × D, F)) (p : E × D) :
    pf f p = 𝓕 (sliceRightCLM ℂ p.1 f) p.2 := by
  rw [pf, fourier_coe, coe_sliceRightCLM]

private theorem pf_add (f g : 𝓢(E × D, F)) : pf ⇑(f + g) = pf f + pf g := by
  ext p
  rw [Pi.add_apply, pf_eq_fourier_slice, pf_eq_fourier_slice, pf_eq_fourier_slice, map_add,
    FourierTransform.fourier_add, add_apply]

private theorem pf_smul (c : ℂ) (f : 𝓢(E × D, F)) : pf ⇑(c • f) = c • pf f := by
  ext p
  rw [Pi.smul_apply, pf_eq_fourier_slice, pf_eq_fourier_slice, map_smul,
    FourierTransform.fourier_smul, smul_apply]

/-- The partial transform in the second variable of a Schwartz function decays rapidly:
`‖p‖ ^ k ‖pf f p‖` is bounded by a continuous seminorm of `f`. -/
private theorem exists_seminorm_bound_pf (k : ℕ) :
    ∃ q : Seminorm ℂ 𝓢(E × D, F), Continuous q ∧
      ∀ (f : 𝓢(E × D, F)) p, ‖p‖ ^ k * ‖pf f p‖ ≤ q f := by
  obtain ⟨s, c, hc, H⟩ := exists_seminorm_fourier_le_sum_seminorm (E := D) (F := F) k
  obtain ⟨s₀, c₀, hc₀, H₀⟩ := exists_seminorm_fourier_le_sum_seminorm (E := D) (F := F) 0
  have hw := schwartz_withSeminorms ℂ (E × D) F
  let q : Seminorm ℂ 𝓢(E × D, F) :=
    c₀.toNNReal • ∑ i ∈ s₀, SchwartzMap.seminorm ℂ (k + i.1) i.2 +
      c.toNNReal • ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2
  refine ⟨q, ?_, fun f p ↦ ?_⟩
  · refine Continuous.add (Continuous.const_smul ?_ _) (Continuous.const_smul ?_ _)
    · exact Seminorm.continuous_finsetSum fun i _ ↦ hw.continuous_seminorm (k + i.1, i.2)
    · exact Seminorm.continuous_finsetSum fun i _ ↦ hw.continuous_seminorm i
  have hq : q f = c₀ * ∑ i ∈ s₀, SchwartzMap.seminorm ℂ (k + i.1) i.2 f +
      c * ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 f := by
    simp [q, NNReal.smul_def, Real.coe_toNNReal _ hc₀, Real.coe_toNNReal _ hc]
  rw [hq, pf_eq_fourier_slice]
  set g := sliceRightCLM ℂ p.1 f
  have hp : ‖p‖ ^ k ≤ ‖p.1‖ ^ k + ‖p.2‖ ^ k := by
    rw [Prod.norm_def]
    rcases le_total ‖p.1‖ ‖p.2‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  have h₁ : ‖p.1‖ ^ k * ‖𝓕 g p.2‖ ≤ c₀ * ∑ i ∈ s₀, SchwartzMap.seminorm ℂ (k + i.1) i.2 f := by
    calc ‖p.1‖ ^ k * ‖𝓕 g p.2‖
        ≤ ‖p.1‖ ^ k * (c₀ * ∑ i ∈ s₀, SchwartzMap.seminorm ℂ i.1 i.2 g) := by
          gcongr
          simpa using ((𝓕 g).norm_le_seminorm ℂ p.2).trans (H₀ g)
      _ = c₀ * ∑ i ∈ s₀, ‖p.1‖ ^ k * SchwartzMap.seminorm ℂ i.1 i.2 g := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ _ := by
          gcongr with i
          exact norm_pow_mul_seminorm_sliceRightCLM_le f k i.1 i.2 p.1
  have h₂ : ‖p.2‖ ^ k * ‖𝓕 g p.2‖ ≤ c * ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 f := by
    calc ‖p.2‖ ^ k * ‖𝓕 g p.2‖ ≤ c * ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 g :=
          ((𝓕 g).norm_pow_mul_le_seminorm ℂ k p.2).trans (H g)
      _ ≤ _ := by
          gcongr with i
          exact seminorm_sliceRightCLM_le f i.1 i.2 p.1
  calc ‖p‖ ^ k * ‖𝓕 g p.2‖ ≤ (‖p.1‖ ^ k + ‖p.2‖ ^ k) * ‖𝓕 g p.2‖ := by gcongr
    _ ≤ _ := by rw [add_mul]; exact add_le_add h₁ h₂

/-! ### The partial transform along a splitting `V ≃ E × D`

The derivatives are taken on a space `V` identified with `E × D` by `e`, rather than on `E × D`
itself: instance synthesis for the normed structure of `E × D →L[ℝ] F` fails in this module when
`D` is an inner product space, while it succeeds for `V →L[ℝ] F`. -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (e : V ≃L[ℝ] E × D)

/-- The partial Fourier transform in the `D`-variable of a function on `V ≃ E × D`. -/
private def pfe {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (f : V → G) (v : V) : G :=
  𝓕 (fun y ↦ f (e.symm ((e v).1, y))) (e v).2

/-- The partial transform along `e` as a parametric integral over `D`. -/
private theorem pfe_eq_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : V → G) : pfe e f = fun v ↦ ∫ y, 𝐞 (-⟪y, (e v).2⟫) • f (e.symm ((e v).1, y)) :=
  funext fun v ↦ fourier_eq _ (e v).2

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The slice `y ↦ f (e⁻¹ (x, y))` of a Schwartz function. -/
private theorem slice_eq (f : 𝓢(V, F)) (x : E) :
    ⇑(sliceRightCLM ℂ x (compCLMOfContinuousLinearEquiv ℂ e.symm f)) =
      fun y ↦ f (e.symm (x, y)) := by
  ext y
  rw [sliceRightCLM_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]

/-- The slices `y ↦ g (e⁻¹ (x, y))` of a Schwartz function are integrable. -/
private theorem integrable_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : 𝓢(V, G)) (x : E) : Integrable fun y : D ↦ g (e.symm (x, y)) := by
  have := (sliceRightCLM ℝ x (compCLMOfContinuousLinearEquiv ℝ e.symm g)).integrable
    (μ := (volume : Measure D))
  simpa only [coe_sliceRightCLM, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    using this

private theorem pfe_eq_pf (f : 𝓢(V, F)) (v : V) :
    pfe e f v = pf (compCLMOfContinuousLinearEquiv ℂ e.symm f) (e v) := by
  simp only [pfe, pf, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]

private theorem pfe_add (f g : 𝓢(V, F)) : pfe e ⇑(f + g) = pfe e f + pfe e g := by
  ext v
  simp only [pfe_eq_pf, map_add, Pi.add_apply]
  exact congrFun (pf_add _ _) (e v)

private theorem pfe_smul (c : ℂ) (f : 𝓢(V, F)) : pfe e ⇑(c • f) = c • pfe e f := by
  ext v
  simp only [pfe_eq_pf, map_smul, Pi.smul_apply]
  exact congrFun (pf_smul _ _) (e v)

/-- The partial transform of a Schwartz function decays rapidly, with `‖v‖ ^ k ‖pfe e f v‖` bounded
by a continuous seminorm of `f`. -/
private theorem exists_seminorm_bound_pfe (k : ℕ) :
    ∃ q : Seminorm ℂ 𝓢(V, F), Continuous q ∧ ∀ (f : 𝓢(V, F)) v, ‖v‖ ^ k * ‖pfe e f v‖ ≤ q f := by
  obtain ⟨q, hq, hC⟩ := exists_seminorm_bound_pf (E := E) (D := D) (F := F) k
  obtain ⟨M, hM₀, hM⟩ := (e.symm : E × D →L[ℝ] V).bound
  set T := compCLMOfContinuousLinearEquiv ℂ (F := F) e.symm
  refine ⟨((M ^ k).toNNReal • q.comp T.toLinearMap : Seminorm ℂ 𝓢(V, F)),
    (hq.comp T.continuous).const_smul _, fun f v ↦ ?_⟩
  have hv : ‖v‖ ≤ M * ‖e v‖ := by simpa using hM (e v)
  rw [pfe_eq_pf]
  calc ‖v‖ ^ k * ‖pf (T f) (e v)‖
      ≤ (M * ‖e v‖) ^ k * ‖pf (T f) (e v)‖ := by gcongr
    _ = M ^ k * (‖e v‖ ^ k * ‖pf (T f) (e v)‖) := by ring
    _ ≤ M ^ k * q (T f) := by gcongr; exact hC (T f) (e v)
    _ = _ := by simp [NNReal.smul_def, Real.coe_toNNReal _ (by positivity : 0 ≤ M ^ k)]

/-- The projection `v ↦ e⁻¹ ((e v).1, 0)` onto the `E`-factor. -/
private def projFst : V →L[ℝ] V :=
  (e.symm : E × D →L[ℝ] V) ∘L ContinuousLinearMap.inl ℝ E D ∘L ContinuousLinearMap.fst ℝ E D ∘L
    (e : V →L[ℝ] E × D)

/-- The Schwartz function `z ↦ fderiv f z ∘ projFst - 2πi ⟪(e z).2, (e ·).2⟫ f z`: the derivative
at `v` of the integrand `𝐞 (-⟪y, (e v).2⟫) • f (e⁻¹ ((e v).1, y))` is `𝐞 (-⟪y, (e v).2⟫)` times its
value at `e⁻¹ ((e v).1, y)`. -/
private def pfeDeriv (f : 𝓢(V, F)) : 𝓢(V, V →L[ℝ] F) :=
  postcompCLM ((ContinuousLinearMap.compL ℝ V V F).flip (projFst e)) (fderivCLM ℝ V F f) +
    (-(2 * π * Complex.I)) • smulRightCLM ℂ F
      ((ContinuousLinearMap.compL ℝ V D ℝ).flip
          (ContinuousLinearMap.snd ℝ E D ∘L (e : V →L[ℝ] E × D)) ∘L
        innerSL ℝ ∘L ContinuousLinearMap.snd ℝ E D ∘L (e : V →L[ℝ] E × D)) f

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
private theorem pfeDeriv_apply_apply (f : 𝓢(V, F)) (z w : V) :
    pfeDeriv e f z w =
      fderiv ℝ f z (e.symm ((e w).1, 0)) + (-(2 * π * Complex.I)) • (⟪(e z).2, (e w).2⟫ • f z) := by
  simp [pfeDeriv, projFst, fderivCLM_apply, smulRightCLM_apply_apply, postcompCLM_apply,
    innerSL_apply_apply ℝ]

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The derivative of the integrand of the partial transform. -/
private theorem hasFDerivAt_integrand (f : 𝓢(V, F)) (y : D) (v : V) :
    HasFDerivAt (fun q : V ↦ 𝐞 (-⟪y, (e q).2⟫) • f (e.symm ((e q).1, y)))
      (𝐞 (-⟪y, (e v).2⟫) • pfeDeriv e f (e.symm ((e v).1, y))) v := by
  have hc := (VectorFourier.hasFDerivAt_fourierChar_smul (innerSL ℝ) (fun _ : D ↦ (1 : ℂ)) y
    (e v).2).comp v (ContinuousLinearMap.snd ℝ E D ∘L (e : V →L[ℝ] E × D)).hasFDerivAt
  have hmap : (fun q : V ↦ e.symm ((e q).1, y)) = fun q ↦ projFst e q + e.symm (0, y) := by
    ext q
    simp [projFst, ← map_add]
  have hp : HasFDerivAt (fun q : V ↦ e.symm ((e q).1, y)) (projFst e) v := by
    rw [hmap]
    exact (projFst e).hasFDerivAt.add_const _
  have hu : HasFDerivAt (fun q : V ↦ f (e.symm ((e q).1, y)))
      ((fderiv ℝ f (e.symm ((e v).1, y))).comp (projFst e)) v :=
    f.differentiableAt.hasFDerivAt.comp v hp
  convert hc.smul hu using 1
  · ext q
    simp [Circle.smul_def, innerSL_apply_apply ℝ]
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [Circle.smul_def, pfeDeriv_apply_apply, projFst, innerSL_apply_apply ℝ,
      VectorFourier.fourierSMulRight_apply, ← Complex.coe_smul, smul_smul, mul_assoc]

/-- The partial transform is differentiable, with derivative the partial transform of
`pfeDeriv e f`. -/
private theorem hasFDerivAt_pfe (f : 𝓢(V, F)) (v : V) :
    HasFDerivAt (pfe e f) (pfe e (pfeDeriv e f) v) v := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_one_add_norm_snd_rpow_neg
    (compCLMOfContinuousLinearEquiv ℝ e.symm (pfeDeriv e f)) (Module.finrank ℝ D + 1)
  have hchar (q : V) : Continuous fun y : D ↦ 𝐞 (-⟪y, (e q).2⟫) :=
    continuous_fourierChar.comp (by fun_prop)
  rw [pfe_eq_integral, pfe_eq_integral]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun y ↦ C * (1 + ‖y‖) ^ (-((Module.finrank ℝ D + 1 : ℕ) : ℝ))) Filter.univ_mem
    (Filter.Eventually.of_forall fun q ↦
      ((hchar q).smul (f.continuous.comp (by fun_prop))).aestronglyMeasurable) ?_
    ((fourierIntegral_convergent_iff (e v).2).mpr
      (integrable_slice e (pfeDeriv e f) (e v).1)).aestronglyMeasurable
    (ae_of_all _ fun y q _ ↦ by simpa [Circle.smul_def, norm_smul] using hC (e q).1 y)
    ((integrable_one_add_norm (by push_cast; linarith)).const_mul C)
    (ae_of_all _ fun y q _ ↦ hasFDerivAt_integrand e f y q)
  exact (fourierIntegral_convergent_iff (e v).2).mpr (integrable_slice e f (e v).1)

variable [FiniteDimensional ℝ V]

/-- The coordinate functionals of the standard basis of `V`, as continuous linear maps. -/
private def coordCLM (i : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ V).coord i)

/-- The map `c ↦ (coordCLM i).smulRight c`. -/
private def coordSMulRight (i : Fin (Module.finrank ℝ V)) : F →L[ℝ] V →L[ℝ] F :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ V F (coordCLM i)

/-- The Schwartz functions whose partial transforms are the partial derivatives of `pfe e f`
along the standard basis. -/
private def pfeDerivBasis (f : 𝓢(V, F)) (i : Fin (Module.finrank ℝ V)) : 𝓢(V, F) :=
  SchwartzMap.evalCLM ℝ V F (Module.finBasis ℝ V i) (pfeDeriv e f)

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
private theorem pfeDerivBasis_add (f g : 𝓢(V, F)) (i : Fin (Module.finrank ℝ V)) :
    pfeDerivBasis e (f + g) i = pfeDerivBasis e f i + pfeDerivBasis e g i := by
  simp only [pfeDerivBasis, pfeDeriv, map_add, smul_add]
  abel

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
private theorem pfeDerivBasis_smul (c : ℂ) (f : 𝓢(V, F)) (i : Fin (Module.finrank ℝ V)) :
    pfeDerivBasis e (c • f) i = c • pfeDerivBasis e f i := by
  ext z
  simp only [pfeDerivBasis, evalCLM_apply_apply, pfeDeriv_apply_apply, smul_apply,
    FunLike.coe_smul, fderiv_const_smul f.differentiableAt, smul_add, smul_comm c]

omit [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
private theorem continuous_pfeDerivBasis (i : Fin (Module.finrank ℝ V)) :
    Continuous fun f : 𝓢(V, F) ↦ pfeDerivBasis e f i := by
  unfold pfeDerivBasis pfeDeriv
  fun_prop

/-- `f ↦ pfeDerivBasis e f i` as a complex-linear map. -/
private def pfeDerivBasisLinear (i : Fin (Module.finrank ℝ V)) : 𝓢(V, F) →ₗ[ℂ] 𝓢(V, F) where
  toFun f := pfeDerivBasis e f i
  map_add' f g := pfeDerivBasis_add e f g i
  map_smul' c f := pfeDerivBasis_smul e c f i

/-- The derivative of the partial transform, expanded in the standard basis. -/
private theorem fderiv_pfe (f : 𝓢(V, F)) :
    fderiv ℝ (pfe e f) = fun v ↦ ∑ i, coordSMulRight i (pfe e (pfeDerivBasis e f i) v) := by
  ext1 v
  rw [(hasFDerivAt_pfe e f v).fderiv]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  set b := Module.finBasis ℝ V
  have hb (i) : pfe e (pfeDerivBasis e f i) v = pfe e (pfeDeriv e f) v (b i) := by
    simp only [pfe, pfeDerivBasis, evalCLM_apply_apply]
    exact (fourier_continuousLinearMap_apply (integrable_slice e (pfeDeriv e f) (e v).1)).symm
  rw [sum_apply]
  conv_lhs => rw [← b.sum_repr w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hb]
  simp [coordSMulRight, coordCLM, b]

/-- The partial transform of a Schwartz function is smooth. -/
private theorem contDiff_pfe (n : ℕ) : ∀ f : 𝓢(V, F), ContDiff ℝ n (pfe e f) := by
  induction n with
  | zero =>
    exact fun f ↦ contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun v ↦ (hasFDerivAt_pfe e f v).continuousAt)
  | succ n ih =>
    intro f
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun v ↦ (hasFDerivAt_pfe e f v).differentiableAt, by simp, ?_⟩
    rw [fderiv_pfe]
    exact ContDiff.sum fun i _ ↦ (coordSMulRight (V := V) (F := F) i).contDiff.comp
      (ih (pfeDerivBasis e f i))

/-- Every derivative of the partial transform of a Schwartz function decays rapidly, with
`‖v‖ ^ k ‖D^n (pfe e f) v‖` bounded by a continuous seminorm of `f`. -/
private theorem exists_seminorm_bound_iteratedFDeriv_pfe (n : ℕ) :
    ∀ k : ℕ, ∃ q : Seminorm ℂ 𝓢(V, F), Continuous q ∧
      ∀ (f : 𝓢(V, F)) v, ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (pfe e f) v‖ ≤ q f := by
  induction n with
  | zero => simpa only [norm_iteratedFDeriv_zero] using exists_seminorm_bound_pfe e
  | succ n ih =>
    intro k
    choose q hq hC using fun _ : Fin (Module.finrank ℝ V) ↦ ih k
    set A := fun i ↦ coordSMulRight (V := V) (F := F) i
    refine ⟨∑ i, ‖A i‖₊ • (q i).comp (pfeDerivBasisLinear e i),
      Seminorm.continuous_finsetSum fun i _ ↦
        ((hq i).comp (continuous_pfeDerivBasis e i)).const_smul _, fun f v ↦ ?_⟩
    have hcd (i) : ContDiff ℝ n fun v ↦ A i (pfe e (pfeDerivBasis e f i) v) :=
      (A i).contDiff.comp (contDiff_pfe e n _)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_pfe, iteratedFDeriv_sum fun i _ ↦ hcd i,
      Finset.sum_apply]
    calc ‖v‖ ^ k * ‖∑ i, iteratedFDeriv ℝ n (fun v ↦ A i (pfe e (pfeDerivBasis e f i) v)) v‖
        ≤ ‖v‖ ^ k * ∑ i, ‖A i‖ * ‖iteratedFDeriv ℝ n (pfe e (pfeDerivBasis e f i)) v‖ := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          exact (A i).norm_iteratedFDeriv_comp_left (contDiff_pfe e n _).contDiffAt le_rfl
      _ = ∑ i, ‖A i‖ * (‖v‖ ^ k * ‖iteratedFDeriv ℝ n (pfe e (pfeDerivBasis e f i)) v‖) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i, ‖A i‖ * q i (pfeDerivBasis e f i) := by
          gcongr with i
          exact hC i _ v
      _ = _ := by simp [NNReal.smul_def, pfeDerivBasisLinear]

/-- The partial transform along `e` of a Schwartz function, as a Schwartz function. -/
private def pfeSchwartz (f : 𝓢(V, F)) : 𝓢(V, F) where
  toFun := pfe e f
  smooth' := contDiff_infty.mpr fun n ↦ contDiff_pfe e n f
  decay' k n := by
    obtain ⟨q, -, hq⟩ := exists_seminorm_bound_iteratedFDeriv_pfe (F := F) e n k
    exact ⟨q f, hq f⟩

/-- The partial transform along `e`, as a linear map of Schwartz space. -/
private def pfeLinear : 𝓢(V, F) →ₗ[ℂ] 𝓢(V, F) where
  toFun := pfeSchwartz e
  map_add' f g := ext fun v ↦ congrFun (pfe_add e f g) v
  map_smul' c f := ext fun v ↦ congrFun (pfe_smul e c f) v

/-- The partial transform along `e`, as a continuous linear map of Schwartz space: each Schwartz
seminorm of `pfe e f` is bounded by a continuous seminorm of `f`. -/
private def pfeCLM : 𝓢(V, F) →L[ℂ] 𝓢(V, F) where
  toLinearMap := pfeLinear e
  cont := by
    refine WithSeminorms.continuous_of_continuous_comp (schwartz_withSeminorms ℂ V F)
      (pfeLinear e) fun m ↦ ?_
    obtain ⟨q, hq, hb⟩ := exists_seminorm_bound_iteratedFDeriv_pfe (F := F) e m.2 m.1
    exact Seminorm.continuous_of_le hq fun f ↦
      seminorm_le_bound ℂ m.1 m.2 (pfeSchwartz e f) (apply_nonneg q f) (hb f)

private theorem pfeCLM_apply (f : 𝓢(V, F)) (v : V) : pfeCLM e f v = pfe e f v :=
  (rfl)

end Core

section PartialSnd

variable {E D F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The partial Fourier transform in the second variable preserves Schwartz space**: the
continuous linear map `f ↦ ((x, η) ↦ 𝓕 (f (x, ·)) η)` of `𝓢(WithLp 2 (E × D), F)`. -/
def partialFourierSnd : 𝓢(WithLp 2 (E × D), F) →L[ℂ] 𝓢(WithLp 2 (E × D), F) :=
  pfeCLM (WithLp.prodContinuousLinearEquiv 2 ℝ E D)

@[simp]
theorem coe_partialFourierSnd (f : 𝓢(WithLp 2 (E × D), F)) :
    ⇑(partialFourierSnd f) = Real.partialFourierSnd ⇑f := by
  ext p
  rw [partialFourierSnd, pfeCLM_apply, pfe, Real.partialFourierSnd_apply]
  simp only [prodContinuousLinearEquiv_apply, prodContinuousLinearEquiv_symm_apply, ofLp_fst,
    ofLp_snd]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D] in
/-- The fibres `y ↦ f (x, y)` of a Schwartz function on `WithLp 2 (E × D)` are Schwartz. -/
private theorem exists_schwartz_eq_fibre_snd (f : 𝓢(WithLp 2 (E × D), F)) (x : E) :
    ∃ g : 𝓢(D, F), ⇑g = fun y ↦ f (WithLp.toLp 2 (x, y)) :=
  ⟨_, by simpa only [prodContinuousLinearEquiv_symm_apply] using
    slice_eq (WithLp.prodContinuousLinearEquiv 2 ℝ E D) f x⟩

variable [CompleteSpace F]

/-- **Fourier inversion for the partial transform in the second variable**: for complete `F`, on
Schwartz space, applying it twice is `f ↦ ((x, y) ↦ f (x, -y))`. -/
theorem partialFourierSnd_partialFourierSnd (f : 𝓢(WithLp 2 (E × D), F))
    (p : WithLp 2 (E × D)) :
    partialFourierSnd (partialFourierSnd f) p = f (WithLp.toLp 2 (p.fst, -p.snd)) := by
  rw [coe_partialFourierSnd, coe_partialFourierSnd]
  obtain ⟨g, hg⟩ := exists_schwartz_eq_fibre_snd f p.fst
  refine Real.partialFourierSnd_partialFourierSnd ?_ ?_ ?_ <;> rw [← hg]
  · exact g.integrable (μ := volume)
  · rw [← fourier_coe]
    exact (𝓕 g).integrable (μ := volume)
  · exact g.continuous.continuousAt

/-- For complete `F`, applying the partial Fourier transform in the second variable four times
gives the original Schwartz function. -/
theorem partialFourierSnd_four (f : 𝓢(WithLp 2 (E × D), F)) :
    partialFourierSnd (partialFourierSnd (partialFourierSnd (partialFourierSnd f))) = f := by
  ext p
  rw [partialFourierSnd_partialFourierSnd, partialFourierSnd_partialFourierSnd]
  simp only [toLp_fst, toLp_snd, neg_neg]
  rw [← ofLp_fst, ← ofLp_snd, Prod.mk.eta, toLp_ofLp]

/-- For complete `F`, the partial Fourier transform in the second variable is a bijection of
Schwartz space. -/
theorem partialFourierSnd_bijective :
    Function.Bijective (partialFourierSnd : 𝓢(WithLp 2 (E × D), F) → 𝓢(WithLp 2 (E × D), F)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun f ↦ partialFourierSnd (partialFourierSnd (partialFourierSnd f)),
      partialFourierSnd_four, partialFourierSnd_four⟩

/-- For complete `F`, the partial Fourier transform in the second variable as a continuous linear
automorphism of `𝓢(WithLp 2 (E × D), F)`; its inverse is its cube. -/
def partialFourierSndCLE : 𝓢(WithLp 2 (E × D), F) ≃L[ℂ] 𝓢(WithLp 2 (E × D), F) :=
  .ofContinuousLinearMap partialFourierSnd
    (partialFourierSnd ∘L partialFourierSnd ∘L partialFourierSnd)
    (ContinuousLinearMap.ext fun f ↦ by
      simp only [ContinuousLinearMap.comp_apply, partialFourierSnd_four,
        ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun f ↦ by
      simp only [ContinuousLinearMap.comp_apply, partialFourierSnd_four,
        ContinuousLinearMap.id_apply])

/-- `partialFourierSndCLE` is the partial transform in the second variable. -/
@[simp]
theorem coe_partialFourierSndCLE :
    ⇑(partialFourierSndCLE : 𝓢(WithLp 2 (E × D), F) ≃L[ℂ] _) = partialFourierSnd :=
  ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _

/-- The inverse of `partialFourierSndCLE` is the cube of the partial transform. -/
@[simp]
theorem partialFourierSndCLE_symm_apply (f : 𝓢(WithLp 2 (E × D), F)) :
    partialFourierSndCLE.symm f = partialFourierSnd (partialFourierSnd (partialFourierSnd f)) := by
  rw [partialFourierSndCLE, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]

end PartialSnd

section PartialFst

variable {E D F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The partial Fourier transform in the first variable preserves Schwartz space**: the
continuous linear map `f ↦ ((ξ, y) ↦ 𝓕 (f (·, y)) ξ)` of `𝓢(WithLp 2 (E × D), F)`. -/
def partialFourierFst : 𝓢(WithLp 2 (E × D), F) →L[ℂ] 𝓢(WithLp 2 (E × D), F) :=
  pfeCLM
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E D).trans (ContinuousLinearEquiv.prodComm ℝ E D))

@[simp]
theorem coe_partialFourierFst (f : 𝓢(WithLp 2 (E × D), F)) :
    ⇑(partialFourierFst f) = Real.partialFourierFst ⇑f := by
  ext p
  rw [partialFourierFst, pfeCLM_apply, pfe, Real.partialFourierFst_apply]
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_trans_apply,
    prodContinuousLinearEquiv_apply, prodContinuousLinearEquiv_symm_apply,
    ContinuousLinearEquiv.prodComm_apply, ContinuousLinearEquiv.prodComm_symm, Prod.swap_prod_mk,
    Prod.fst_swap, Prod.snd_swap, ofLp_fst, ofLp_snd]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ D] in
/-- The fibres `x ↦ f (x, y)` of a Schwartz function on `WithLp 2 (E × D)` are Schwartz. -/
private theorem exists_schwartz_eq_fibre_fst (f : 𝓢(WithLp 2 (E × D), F)) (y : D) :
    ∃ g : 𝓢(E, F), ⇑g = fun x ↦ f (WithLp.toLp 2 (x, y)) :=
  ⟨_, by simpa only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.prodComm_symm,
    ContinuousLinearEquiv.prodComm_apply, Prod.swap_prod_mk,
    prodContinuousLinearEquiv_symm_apply] using
    slice_eq ((WithLp.prodContinuousLinearEquiv 2 ℝ E D).trans
      (ContinuousLinearEquiv.prodComm ℝ E D)) f y⟩

variable [CompleteSpace F]

/-- **Fourier inversion for the partial transform in the first variable**: for complete `F`, on
Schwartz space, applying it twice is `f ↦ ((x, y) ↦ f (-x, y))`. -/
theorem partialFourierFst_partialFourierFst (f : 𝓢(WithLp 2 (E × D), F))
    (p : WithLp 2 (E × D)) :
    partialFourierFst (partialFourierFst f) p = f (WithLp.toLp 2 (-p.fst, p.snd)) := by
  rw [coe_partialFourierFst, coe_partialFourierFst]
  obtain ⟨g, hg⟩ := exists_schwartz_eq_fibre_fst f p.snd
  refine Real.partialFourierFst_partialFourierFst ?_ ?_ ?_ <;> rw [← hg]
  · exact g.integrable (μ := volume)
  · rw [← fourier_coe]
    exact (𝓕 g).integrable (μ := volume)
  · exact g.continuous.continuousAt

/-- For complete `F`, applying the partial Fourier transform in the first variable four times
gives the original Schwartz function. -/
theorem partialFourierFst_four (f : 𝓢(WithLp 2 (E × D), F)) :
    partialFourierFst (partialFourierFst (partialFourierFst (partialFourierFst f))) = f := by
  ext p
  rw [partialFourierFst_partialFourierFst, partialFourierFst_partialFourierFst]
  simp only [toLp_fst, toLp_snd, neg_neg]
  rw [← ofLp_fst, ← ofLp_snd, Prod.mk.eta, toLp_ofLp]

/-- For complete `F`, the partial Fourier transform in the first variable is a bijection of
Schwartz space. -/
theorem partialFourierFst_bijective :
    Function.Bijective (partialFourierFst : 𝓢(WithLp 2 (E × D), F) → 𝓢(WithLp 2 (E × D), F)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun f ↦ partialFourierFst (partialFourierFst (partialFourierFst f)),
      partialFourierFst_four, partialFourierFst_four⟩

/-- For complete `F`, the partial Fourier transform in the first variable as a continuous linear
automorphism of `𝓢(WithLp 2 (E × D), F)`; its inverse is its cube. -/
def partialFourierFstCLE : 𝓢(WithLp 2 (E × D), F) ≃L[ℂ] 𝓢(WithLp 2 (E × D), F) :=
  .ofContinuousLinearMap partialFourierFst
    (partialFourierFst ∘L partialFourierFst ∘L partialFourierFst)
    (ContinuousLinearMap.ext fun f ↦ by
      simp only [ContinuousLinearMap.comp_apply, partialFourierFst_four,
        ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun f ↦ by
      simp only [ContinuousLinearMap.comp_apply, partialFourierFst_four,
        ContinuousLinearMap.id_apply])

/-- `partialFourierFstCLE` is the partial transform in the first variable. -/
@[simp]
theorem coe_partialFourierFstCLE :
    ⇑(partialFourierFstCLE : 𝓢(WithLp 2 (E × D), F) ≃L[ℂ] _) = partialFourierFst :=
  ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _

/-- The inverse of `partialFourierFstCLE` is the cube of the partial transform. -/
@[simp]
theorem partialFourierFstCLE_symm_apply (f : 𝓢(WithLp 2 (E × D), F)) :
    partialFourierFstCLE.symm f = partialFourierFst (partialFourierFst (partialFourierFst f)) := by
  rw [partialFourierFstCLE, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]

end PartialFst

section Partial

variable {E D F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Fourier transform of a Schwartz function on `WithLp 2 (E × D)` is its partial transform
in the second variable followed by the partial transform in the first. -/
theorem fourier_eq_partialFourierFst_partialFourierSnd (f : 𝓢(WithLp 2 (E × D), F)) :
    𝓕 f = partialFourierFst (partialFourierSnd f) := by
  ext1 p
  rw [fourier_coe, coe_partialFourierFst, coe_partialFourierSnd,
    Real.fourier_eq_partialFourierFst_partialFourierSnd f.integrable]

/-- The Fourier transform of a Schwartz function on `WithLp 2 (E × D)` is its partial transform
in the first variable followed by the partial transform in the second. -/
theorem fourier_eq_partialFourierSnd_partialFourierFst (f : 𝓢(WithLp 2 (E × D), F)) :
    𝓕 f = partialFourierSnd (partialFourierFst f) := by
  ext1 p
  rw [fourier_coe, coe_partialFourierSnd, coe_partialFourierFst,
    Real.fourier_eq_partialFourierSnd_partialFourierFst f.integrable]

/-- The partial Fourier transforms in the two variables commute on Schwartz space. -/
theorem partialFourierFst_partialFourierSnd_comm (f : 𝓢(WithLp 2 (E × D), F)) :
    partialFourierFst (partialFourierSnd f) = partialFourierSnd (partialFourierFst f) := by
  rw [← fourier_eq_partialFourierFst_partialFourierSnd,
    fourier_eq_partialFourierSnd_partialFourierFst]

end Partial

end SchwartzMap
