/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Probability.Distributions.Gibbs.Potential

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Exp
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Function.L2Space.RealQuadratic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The generator of the Gibbs law and its integrated Bochner identity

For a potential `V : E → ℝ` on a finite-dimensional real inner product space `E`, the operator
`L u = Δ u - ⟪∇ V, ∇ u⟫` (`TauCeti.gibbsGenerator V u`) is the generator of the reversible diffusion
`dX = -∇ V(X) dt + √2 dB`, whose equilibrium is the Gibbs law `μ = gibbsMeasure V` with density
proportional to `exp (-V)`.

Integration by parts against the density gives the Dirichlet form `∫ w (L u) dμ = -∫ ⟪∇ w, ∇ u⟫ dμ`
when one of the two functions has compact support, so `L` is symmetric and non-positive on test
functions in `L²(μ)`. Applying it twice, and commuting `L` with a directional derivative, gives the
integrated Bochner identity

`∫ (L u)² dμ = ∫ (‖D²u‖_HS² + ⟪D²V ∇ u, ∇ u⟫) dμ`,

the starting point of second-order estimates for `L`. For `V = 0` the operator is the Laplacian, and
the Bochner identity is the weighted counterpart of
`ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_laplacian_sq`.

The integral identities do not assume that `exp (-V)` is integrable: if it is not, the Gibbs law is
the zero measure and both sides vanish.

## Main definitions

* `TauCeti.gibbsGenerator V u`: the function `Δ u - ⟪∇ V, ∇ u⟫`.

## Main results

* `TauCeti.gibbsGenerator_add`, `TauCeti.gibbsGenerator_const_smul`, `TauCeti.gibbsGenerator_neg`,
  `TauCeti.gibbsGenerator_sub`: linearity in the function.
* `TauCeti.gibbsGenerator_fun_mul`: the Leibniz rule `L (f g) = f L g + 2 ⟪∇ f, ∇ g⟫ + g L f`.
* `TauCeti.gibbsGenerator_comp`: the chain rule `L (F ∘ u) = F'(u) L u + F''(u) ‖∇ u‖²`.
* `ContDiff.continuous_gibbsGenerator`: `L u` is continuous for `V` of class `C¹` and `u` of class
  `C²`.
* `TauCeti.integral_fderiv_apply_gibbsMeasure`: integration by parts against the Gibbs law,
  `∫ Du(x) v dμ = ∫ DV(x) v · u dμ` for `u` of compact support.
* `TauCeti.integral_mul_gibbsGenerator_of_hasCompactSupport_left`,
  `TauCeti.integral_mul_gibbsGenerator_of_hasCompactSupport_right`: the Dirichlet form
  `∫ w (L u) dμ = -∫ ⟪∇ w, ∇ u⟫ dμ`, for `w` or `u` of compact support. In
  `TauCeti.integral_mul_gibbsGenerator` the function `u` has compact support and `w` is
  differentiable only near the support of `u`.
* `TauCeti.integral_norm_gradient_sq_mul_sq_eq`: the identity
  `∫ ‖∇ V‖² w² dμ = ∫ (w² Δ V + 2 w ⟪∇ V, ∇ w⟫) dμ`.
* `TauCeti.integral_mul_gibbsGenerator_comm`: the symmetry `∫ w (L u) dμ = ∫ u (L w) dμ`.
* `TauCeti.fderiv_gibbsGenerator_apply`: the commutation
  `∂ᵥ (L u) = L (∂ᵥ u) - ⟪D²V v, ∇ u⟫`.
* `TauCeti.integral_sq_sub_sub_mul_gibbsGenerator`: the energy identity
  `∫ (u - m - t L u)² dμ = ∫ (u - m)² dμ + 2 t ∫ ‖∇ u‖² dμ + t² ∫ (L u)² dμ`.
* `TauCeti.integral_sq_gibbsGenerator`: the integrated Bochner identity.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014.
-/

public section

open MeasureTheory InnerProductSpace
open scoped Gradient Laplacian Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V u w : E → ℝ} {x : E}

/-- The generator `L u = Δ u - ⟪∇ V, ∇ u⟫` of the reversible diffusion in the potential `V`, whose
equilibrium is the Gibbs law `gibbsMeasure V`. -/
noncomputable def gibbsGenerator (V u : E → ℝ) (x : E) : ℝ :=
  Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ

/-- The defining formula of the generator of the Gibbs law. -/
theorem gibbsGenerator_apply (V u : E → ℝ) (x : E) :
    gibbsGenerator V u x = Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ := (rfl)

/-- The generator of the Gibbs law in an orthonormal basis `b`: the sum of the second derivatives of
`u` along `b`, minus the derivative of `u` along `∇ V`. -/
theorem gibbsGenerator_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    gibbsGenerator V u x =
      ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) - fderiv ℝ u x (∇ V x) := by
  rw [gibbsGenerator_apply, laplacian_eq_sum_fderiv_fderiv_apply b hu, real_inner_comm,
    inner_gradient_left]

/-- For a constant potential the generator is the Laplacian. -/
@[simp]
theorem gibbsGenerator_const_left (c : ℝ) (u : E → ℝ) : gibbsGenerator (fun _ ↦ c) u = Δ u := by
  ext x
  simp [gibbsGenerator_apply, gradient]

/-- Adding a constant to a function does not change its image under the generator. -/
@[simp]
theorem gibbsGenerator_add_const (V u : E → ℝ) (c : ℝ) :
    gibbsGenerator V (fun y ↦ u y + c) = gibbsGenerator V u := by
  ext x
  have h : fderiv ℝ (fun y ↦ u y + c) = fderiv ℝ u := funext fun y ↦ fderiv_add_const c
  simp only [gibbsGenerator_apply, laplacian_eq_traceL, h, gradient_add_const]

/-- Subtracting a constant from a function does not change its image under the generator. -/
@[simp]
theorem gibbsGenerator_sub_const (V u : E → ℝ) (c : ℝ) :
    gibbsGenerator V (fun y ↦ u y - c) = gibbsGenerator V u := by
  simpa only [sub_eq_add_neg] using gibbsGenerator_add_const V u (-c)

/-- The generator annihilates constants. -/
@[simp]
theorem gibbsGenerator_const (V : E → ℝ) (c : ℝ) : gibbsGenerator V (fun _ ↦ c) = 0 := by
  ext x
  have h : Δ (fun _ : E ↦ c) = 0 := laplacian_const
  simp [gibbsGenerator_apply, h, gradient]

/-- The generator is additive on functions of class `C²`. -/
theorem gibbsGenerator_add (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    gibbsGenerator V (u + w) x = gibbsGenerator V u x + gibbsGenerator V w x := by
  simp only [gibbsGenerator_apply, hu.laplacian_add hw, inner_add_right,
    gradient_add (hu.differentiableAt two_ne_zero) (hw.differentiableAt two_ne_zero)]
  ring

/-- The generator is homogeneous. No regularity is needed. -/
@[simp]
theorem gibbsGenerator_const_smul (V u : E → ℝ) (c : ℝ) :
    gibbsGenerator V (c • u) = c • gibbsGenerator V u := by
  ext x
  simp only [gibbsGenerator_apply, laplacian_eq_traceL, fderiv_fderiv_const_smul, map_smul,
    gradient_const_smul, conj_trivial, real_inner_smul_right, Pi.smul_apply, smul_eq_mul]
  ring

/-- The generator commutes with negation. No regularity is needed. -/
@[simp]
theorem gibbsGenerator_neg (V u : E → ℝ) : gibbsGenerator V (-u) = -gibbsGenerator V u := by
  simpa using gibbsGenerator_const_smul V u (-1)

/-- The generator commutes with subtraction of functions of class `C²`. -/
theorem gibbsGenerator_sub (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    gibbsGenerator V (u - w) x = gibbsGenerator V u x - gibbsGenerator V w x := by
  have hw' : ContDiffAt ℝ 2 (-w) x := hw.neg
  rw [sub_eq_add_neg, gibbsGenerator_add hu hw', gibbsGenerator_neg, Pi.neg_apply,
    ← sub_eq_add_neg]

/-- **The Leibniz rule for the generator**: `L (f g) = f L g + 2 ⟪∇ f, ∇ g⟫ + g L f` for functions
`f` and `g` of class `C²`. -/
theorem gibbsGenerator_fun_mul {f g : E → ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    gibbsGenerator V (fun y ↦ f y * g y) x =
      f x * gibbsGenerator V g x + 2 * ⟪∇ f x, ∇ g x⟫_ℝ + g x * gibbsGenerator V f x := by
  simp only [gibbsGenerator_apply, hf.laplacian_fun_mul hg, conj_trivial, inner_add_right,
    gradient_fun_mul (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero),
    real_inner_smul_right]
  ring

/-- **The chain rule for the generator**: `L (F ∘ u) = F'(u) L u + F''(u) ‖∇ u‖²` for a function `u`
of class `C²` at `x` and a real function `F` of class `C²` at `u x`. -/
theorem gibbsGenerator_comp {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F (u x)) (hu : ContDiffAt ℝ 2 u x) :
    gibbsGenerator V (F ∘ u) x =
      deriv F (u x) * gibbsGenerator V u x + deriv (deriv F) (u x) * ‖∇ u x‖ ^ 2 := by
  have hd : fderiv ℝ (F ∘ u) x = deriv F (u x) • fderiv ℝ u x :=
    ((hF.differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt x
      (hu.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  simp only [gibbsGenerator_apply, hF.laplacian_comp hu, real_inner_comm _ (∇ V x),
    inner_gradient_left, hd, smul_apply, smul_eq_mul]
  ring

/-- The generator depends only on the germ of the function. -/
theorem gibbsGenerator_congr_of_eventuallyEq (h : u =ᶠ[𝓝 x] w) :
    gibbsGenerator V u x = gibbsGenerator V w x := by
  rw [gibbsGenerator_apply, gibbsGenerator_apply, (laplacian_congr_nhds h).eq_of_nhds,
    h.gradient_eq]

/-- The generator vanishes off the topological support of the function. -/
@[simp]
theorem gibbsGenerator_of_notMem_tsupport (h : x ∉ tsupport u) : gibbsGenerator V u x = 0 := by
  simp [gibbsGenerator_apply, laplacian_of_notMem_tsupport h, gradient_of_notMem_tsupport h]

/-- The generator maps functions of compact support to functions of compact support. -/
theorem _root_.HasCompactSupport.gibbsGenerator (V : E → ℝ) (hu : HasCompactSupport u) :
    HasCompactSupport (gibbsGenerator V u) :=
  hu.mono' fun _ hx ↦ by_contra fun h ↦ hx (gibbsGenerator_of_notMem_tsupport h)

/-- For a potential of class `C¹`, the generator maps functions of class `C²` to continuous
functions. -/
theorem _root_.ContDiff.continuous_gibbsGenerator (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u) :
    Continuous (gibbsGenerator V u) :=
  hu.continuous_laplacian.sub <|
    (hV.continuous_gradient one_ne_zero).inner (hu.continuous_gradient two_ne_zero)

/-- The generator of a `C^{n+1}` potential maps functions of class `C^{n+2}` to functions of class
`Cⁿ`. -/
theorem _root_.ContDiff.gibbsGenerator {n : WithTop ℕ∞} (hV : ContDiff ℝ (n + 1) V)
    (hu : ContDiff ℝ (n + 2) u) : ContDiff ℝ n (gibbsGenerator V u) :=
  (hu.laplacian le_rfl).sub <| (hV.gradient_right le_rfl).inner ℝ <|
    hu.gradient_right (by gcongr; exact one_le_two)

/-- **The generator commutes with a directional derivative up to the Hessian of the potential**:
`∂ᵥ (L u) = L (∂ᵥ u) - ⟪D²V v, ∇ u⟫`. -/
theorem fderiv_gibbsGenerator_apply (hV : ContDiffAt ℝ 2 V x) (hu : ContDiffAt ℝ 3 u x) (v : E) :
    fderiv ℝ (gibbsGenerator V u) x v =
      gibbsGenerator V (fun y ↦ fderiv ℝ u y v) x - ⟪hessianOperator V x v, ∇ u x⟫_ℝ := by
  have hDu : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  have hV' : DifferentiableAt ℝ (∇ V) x :=
    (hV.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu' : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 2) (by norm_num)).differentiableAt two_ne_zero
  have hΔ : DifferentiableAt ℝ (Δ u) x := by
    have h : Δ u = traceL ∘ fderiv ℝ (fderiv ℝ u) := funext (laplacian_eq_traceL u)
    rw [h]
    exact traceL.differentiableAt.comp x
      ((hDu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hcomm : Δ (fun y ↦ fderiv ℝ u y v) x = fderiv ℝ (Δ u) x v := by
    rw [← hu.laplacian_fderiv]
    exact hDu.laplacian_CLM_comp_left (l := ContinuousLinearMap.apply ℝ ℝ v)
  have hfun : gibbsGenerator V u = fun y ↦ Δ u y - ⟪∇ V y, ∇ u y⟫_ℝ :=
    funext (gibbsGenerator_apply V u)
  rw [hfun, fderiv_fun_sub hΔ (hV'.inner ℝ hu'), sub_apply,
    fderiv_inner_apply ℝ hV' hu', fderiv_gradient, fderiv_gradient, gibbsGenerator_apply, hcomm,
    ← (hu.of_le (m := 2) (by norm_num)).fderiv_gradient_apply, fderiv_gradient]
  ring

/-- The commutation `TauCeti.fderiv_gibbsGenerator_apply` summed over an orthonormal basis, paired
with the gradient of the function. -/
private theorem inner_gradient_gibbsGenerator {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hV : ContDiffAt ℝ 2 V x) (hu : ContDiffAt ℝ 3 u x) :
    ⟪∇ (gibbsGenerator V u) x, ∇ u x⟫_ℝ =
      (∑ i, fderiv ℝ u x (b i) * gibbsGenerator V (fun y ↦ fderiv ℝ u y (b i)) x) -
        ⟪hessianOperator V x (∇ u x), ∇ u x⟫_ℝ := by
  have hsum : ∑ i, ⟪hessianOperator V x (b i), ∇ u x⟫_ℝ * ⟪b i, ∇ u x⟫_ℝ =
      ⟪hessianOperator V x (∇ u x), ∇ u x⟫_ℝ := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [real_inner_comm]
    exact (hV.isSelfAdjoint_hessianOperator.isSymmetric (∇ u x) (b i)).symm
  rw [← b.sum_fderiv_mul_inner, ← hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_gibbsGenerator_apply hV hu, sub_mul, ← inner_gradient_left (f := u),
    real_inner_comm (b i), mul_comm (gibbsGenerator V _ x)]

section Integral

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Integration by parts against the Gibbs law** `μ`: for `V` of class `C¹` and `u` of class `C¹`
with compact support, `∫ Du(x) v dμ = ∫ DV(x) v · u dμ` in every direction `v`. -/
theorem integral_fderiv_apply_gibbsMeasure (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (v : E) :
    ∫ x, fderiv ℝ u x v ∂gibbsMeasure V = ∫ x, fderiv ℝ V x v * u x ∂gibbsMeasure V := by
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := volume)
    (ContinuousLinearMap.mul ℝ ℝ) (f := fun x ↦ Real.exp (-V x) / ∫ y, Real.exp (-V y))
    (fun _ _ ↦ (hV.neg.exp.div_const _).contDiffAt) hu huc v
  simp only [ContinuousLinearMap.mul_apply',
    fun x ↦ (hasFDerivAt_gibbsDensity (V := V) (hV.differentiable one_ne_zero x)).fderiv] at h
  simp only [integral_gibbsMeasure, smul_eq_mul, h, neg_smul, neg_apply, smul_apply, neg_mul,
    integral_neg, neg_neg]
  congr 1 with x
  ring

/-- **The Dirichlet form of the generator of the Gibbs law** `μ`: for `u` of compact support and
`w` of class `C¹` near the support of `u`,
`∫ w (Δ u - ⟪∇ V, ∇ u⟫) dμ = -∫ ⟪∇ w, ∇ u⟫ dμ`. -/
theorem integral_mul_gibbsGenerator (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) (hw : ∀ x ∈ tsupport u, ContDiffAt ℝ 1 w x) :
    ∫ x, w x * gibbsGenerator V u x ∂gibbsMeasure V = -∫ x, ⟪∇ w x, ∇ u x⟫_ℝ ∂gibbsMeasure V := by
  -- Integrate by parts for Lebesgue measure with the weight `exp (-V)`.
  have h := integral_mul_inner_gradient_eq_neg_integral_mul (μ := (volume : Measure E))
    (p := fun x ↦ Real.exp (-V x)) (fun _ _ ↦ hV.neg.exp.contDiffAt) hw hu huc
  have hρ (x : E) : ∇ (fun y ↦ Real.exp (-V y)) x = -(Real.exp (-V x) • ∇ V x) := by
    simpa using gradient_exp_const_mul (φ := V) (-1) x
  have hint (x : E) : w x * (⟪∇ (fun y ↦ Real.exp (-V y)) x, ∇ u x⟫_ℝ + Real.exp (-V x) * Δ u x) =
      Real.exp (-V x) * (w x * gibbsGenerator V u x) := by
    rw [hρ, inner_neg_left, real_inner_smul_left, gibbsGenerator_apply]
    ring
  simp only [hint] at h
  simp only [integral_gibbsMeasure, smul_eq_mul, div_mul_eq_mul_div, integral_div, h, neg_div,
    neg_neg]

/-- **The Dirichlet form of the generator of the Gibbs law** `μ`: for `u` of compact support,
`∫ w (Δ u - ⟪∇ V, ∇ u⟫) dμ = -∫ ⟪∇ w, ∇ u⟫ dμ`. No condition is imposed on `w` at infinity. -/
theorem integral_mul_gibbsGenerator_of_hasCompactSupport_right (hV : ContDiff ℝ 1 V)
    (hw : ContDiff ℝ 1 w) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    ∫ x, w x * gibbsGenerator V u x ∂gibbsMeasure V = -∫ x, ⟪∇ w x, ∇ u x⟫_ℝ ∂gibbsMeasure V :=
  integral_mul_gibbsGenerator hV hu huc fun _ _ ↦ hw.contDiffAt

/-- **The Dirichlet form of the generator of the Gibbs law** `μ`: for `w` of compact support,
`∫ w (Δ u - ⟪∇ V, ∇ u⟫) dμ = -∫ ⟪∇ w, ∇ u⟫ dμ`. No condition is imposed on `u` at infinity. -/
theorem integral_mul_gibbsGenerator_of_hasCompactSupport_left (hV : ContDiff ℝ 1 V)
    (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (hu : ContDiff ℝ 2 u) :
    ∫ x, w x * gibbsGenerator V u x ∂gibbsMeasure V = -∫ x, ⟪∇ w x, ∇ u x⟫_ℝ ∂gibbsMeasure V := by
  -- Replace `u` by a function of compact support that agrees with it near the support of `w`.
  obtain ⟨u₁, hu₁, hu₁c, hu₁u⟩ :=
    hwc.isCompact.exists_contDiff_eventuallyEq 2 fun x _ ↦ hu.contDiffAt (x := x)
  convert integral_mul_gibbsGenerator_of_hasCompactSupport_right hV hw hu₁ hu₁c using 3 with x
  · by_cases hx : x ∈ tsupport w
    · rw [gibbsGenerator_congr_of_eventuallyEq (hu₁u x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · ext x
    by_cases hx : x ∈ tsupport w
    · rw [(hu₁u x hx).gradient_eq]
    · simp [gradient_of_notMem_tsupport hx]

/-- **Integration by parts of `‖∇ V‖²` against the Gibbs law** `μ`: for `V` of class `C²` and `w` of
class `C¹` with compact support, `∫ ‖∇ V‖² w² dμ = ∫ (w² Δ V + 2 w ⟪∇ V, ∇ w⟫) dμ`. This is the
Dirichlet form for the pair `w²`, `V`. -/
theorem integral_norm_gradient_sq_mul_sq_eq (hV : ContDiff ℝ 2 V) (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) :
    ∫ x, ‖∇ V x‖ ^ 2 * w x ^ 2 ∂gibbsMeasure V =
      ∫ x, (w x ^ 2 * Δ V x + 2 * w x * ⟪∇ V x, ∇ w x⟫_ℝ) ∂gibbsMeasure V := by
  have hw₂ : ContDiff ℝ 1 fun x ↦ w x ^ 2 := hw.pow 2
  have hw₂c : HasCompactSupport fun x ↦ w x ^ 2 := hwc.comp_left (g := (· ^ 2)) (by simp)
  have hgV := hV.continuous_gradient two_ne_zero
  have hL := (hV.of_le one_le_two).continuous_gibbsGenerator hV
  have hgreen := integral_mul_gibbsGenerator_of_hasCompactSupport_left (hV.of_le one_le_two)
    hw₂ hw₂c hV
  have hgrad (x : E) : ∇ (fun y ↦ w y ^ 2) x = (2 * w x) • ∇ w x := by
    simp only [pow_two]
    rw [gradient_fun_mul (hw.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x),
      conj_trivial, ← add_smul, two_mul]
  have hP : Integrable (fun x ↦ w x ^ 2 * gibbsGenerator V V x) (gibbsMeasure V) :=
    (hw₂.continuous.mul hL).integrable_of_hasCompactSupport hw₂c.mul_right
  have hQ : Integrable (fun x ↦ ⟪∇ (fun y ↦ w y ^ 2) x, ∇ V x⟫_ℝ) (gibbsMeasure V) :=
    (hw₂.continuous_gradient one_ne_zero).integrable_inner_of_hasCompactSupport_left hgV
      hw₂c.gradient
  have hI : Integrable (fun x ↦ ‖∇ V x‖ ^ 2 * w x ^ 2) (gibbsMeasure V) :=
    ((hgV.norm.pow 2).mul hw₂.continuous).integrable_of_hasCompactSupport hw₂c.mul_left
  -- The integrand on the right is that on the left plus one of integral zero.
  have hpt (x : E) : w x ^ 2 * Δ V x + 2 * w x * ⟪∇ V x, ∇ w x⟫_ℝ = ‖∇ V x‖ ^ 2 * w x ^ 2 +
      (w x ^ 2 * gibbsGenerator V V x + ⟪∇ (fun y ↦ w y ^ 2) x, ∇ V x⟫_ℝ) := by
    rw [hgrad, gibbsGenerator_apply, real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_comm (∇ V x)]
    ring
  have hPQ : Integrable (fun x ↦ w x ^ 2 * gibbsGenerator V V x + ⟪∇ (fun y ↦ w y ^ 2) x, ∇ V x⟫_ℝ)
      (gibbsMeasure V) := hP.add hQ
  simp only [hpt]
  rw [integral_add hI hPQ, integral_add hP hQ, hgreen, neg_add_cancel, add_zero]

/-- The image of a test function under the generator has integral zero against the Gibbs law: the
Gibbs law is infinitesimally invariant for `L`. -/
theorem integral_gibbsGenerator_eq_zero (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) : ∫ x, gibbsGenerator V u x ∂gibbsMeasure V = 0 := by
  simpa [gradient] using
    integral_mul_gibbsGenerator_of_hasCompactSupport_right (w := fun _ ↦ 1) hV contDiff_const hu huc

/-- The generator is symmetric in `L²` of the Gibbs law `μ`: if `u` has compact support then
`∫ w (L u) dμ = ∫ u (L w) dμ`. -/
theorem integral_mul_gibbsGenerator_comm (hV : ContDiff ℝ 1 V) (hw : ContDiff ℝ 2 w)
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    ∫ x, w x * gibbsGenerator V u x ∂gibbsMeasure V =
      ∫ x, u x * gibbsGenerator V w x ∂gibbsMeasure V := by
  rw [integral_mul_gibbsGenerator_of_hasCompactSupport_right hV (hw.of_le one_le_two) hu huc,
    integral_mul_gibbsGenerator_of_hasCompactSupport_left hV (hu.of_le one_le_two) huc hw]
  simp only [real_inner_comm]

/-- The generator is non-positive on test functions: `∫ u (L u) dμ = -∫ ‖∇ u‖² dμ`. -/
theorem integral_mul_gibbsGenerator_self (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) :
    ∫ x, u x * gibbsGenerator V u x ∂gibbsMeasure V = -∫ x, ‖∇ u x‖ ^ 2 ∂gibbsMeasure V := by
  simpa only [real_inner_self_eq_norm_sq] using
    integral_mul_gibbsGenerator_of_hasCompactSupport_right hV (hu.of_le one_le_two) hu huc

/-- **The energy identity for the resolvent equation.** If `g = (u - m) - t L u`, with `u` of
compact support and `m` a constant, then
`∫ g² dμ = ∫ (u - m)² dμ + 2 t ∫ ‖∇ u‖² dμ + t² ∫ (L u)² dμ`. For `t ≥ 0`, each term on the right is
bounded by the left side. -/
theorem integral_sq_sub_sub_mul_gibbsGenerator (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u)
    (huc : HasCompactSupport u) (m t : ℝ) :
    ∫ x, (u x - m - t * gibbsGenerator V u x) ^ 2 ∂gibbsMeasure V =
      ∫ x, (u x - m) ^ 2 ∂gibbsMeasure V + 2 * t * ∫ x, ‖∇ u x‖ ^ 2 ∂gibbsMeasure V +
        t ^ 2 * ∫ x, gibbsGenerator V u x ^ 2 ∂gibbsMeasure V := by
  have hu₀ := hu.continuous
  have hL : Continuous (gibbsGenerator V u) := hV.continuous_gibbsGenerator hu
  have hcross : ∫ x, (u x - m) * gibbsGenerator V u x ∂gibbsMeasure V =
      -∫ x, ‖∇ u x‖ ^ 2 ∂gibbsMeasure V := by
    rw [integral_mul_gibbsGenerator_of_hasCompactSupport_right hV
      ((hu.of_le one_le_two).sub contDiff_const) hu huc]
    simp only [sub_eq_add_neg, gradient_add_const, real_inner_self_eq_norm_sq]
  have huLp : MemLp u 2 (gibbsMeasure V) := hu₀.memLp_of_hasCompactSupport huc
  have hLLp : MemLp (gibbsGenerator V u) 2 (gibbsMeasure V) :=
    hL.memLp_of_hasCompactSupport (huc.gibbsGenerator V)
  have h := (huLp.sub (memLp_const m)).integral_add_const_mul_sq hLLp (-t)
  simp only [Pi.sub_apply, neg_mul, ← sub_eq_add_neg, hcross] at h
  rw [h]
  ring

/-- **The integrated Bochner identity.** For a potential `V` of class `C²`, its Gibbs law `μ` and a
function `u` of class `C³` with compact support, the generator `L u = Δ u - ⟪∇ V, ∇ u⟫` satisfies
`∫ (L u)² dμ = ∫ ‖D²u‖_HS² dμ + ∫ ⟪D²V ∇ u, ∇ u⟫ dμ`, with the pointwise Hilbert–Schmidt norm of the
Hessian of `u`. -/
theorem integral_sq_gibbsGenerator (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 3 u)
    (huc : HasCompactSupport u) :
    ∫ x, gibbsGenerator V u x ^ 2 ∂gibbsMeasure V =
      ∫ x, (hessianOperator u x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure V +
        ∫ x, ⟪hessianOperator V x (∇ u x), ∇ u x⟫_ℝ ∂gibbsMeasure V := by
  let b := stdOrthonormalBasis ℝ E
  have hV₁ : ContDiff ℝ 1 V := hV.of_le one_le_two
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hdu (i) : ContDiff ℝ 2 fun y ↦ fderiv ℝ u y (b i) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hduc (i) : HasCompactSupport fun y ↦ fderiv ℝ u y (b i) := huc.fderiv_apply ℝ (b i)
  have hL : ContDiff ℝ 1 (gibbsGenerator V u) :=
    ContDiff.gibbsGenerator (by rwa [one_add_one_eq_two]) (by convert hu using 1; norm_num)
  have hgu := hu₂.continuous_gradient two_ne_zero
  have hi₁ (i) : Integrable (fun x ↦ fderiv ℝ u x (b i) *
      gibbsGenerator V (fun y ↦ fderiv ℝ u y (b i)) x) (gibbsMeasure V) :=
    (hdu i).continuous.integrable_mul_of_continuousOn (hduc i) subset_rfl
      (hV₁.continuous_gibbsGenerator (hdu i)).continuousOn
  have hi₂ : Integrable (fun x ↦ ⟪hessianOperator V x (∇ u x), ∇ u x⟫_ℝ) (gibbsMeasure V) := by
    have hH := (hV.contDiff_hessianOperator (m := 0) (by simp)).continuous
    exact (hH.clm_apply hgu).integrable_inner_of_hasCompactSupport_right hgu huc.gradient
  have hi₃ (i) : Integrable (fun x ↦ ‖∇ (fun y ↦ fderiv ℝ u y (b i)) x‖ ^ 2) (gibbsMeasure V) :=
    ((hdu i).continuous_gradient two_ne_zero).integrable_norm_sq_of_hasCompactSupport
      (hduc i).gradient
  calc
    _ = -∫ x, ⟪∇ (gibbsGenerator V u) x, ∇ u x⟫_ℝ ∂gibbsMeasure V := by
      simp only [pow_two]
      exact integral_mul_gibbsGenerator_of_hasCompactSupport_right hV₁ hL hu₂ huc
    _ = -(∑ i, ∫ x, fderiv ℝ u x (b i) * gibbsGenerator V (fun y ↦ fderiv ℝ u y (b i)) x
          ∂gibbsMeasure V) + ∫ x, ⟪hessianOperator V x (∇ u x), ∇ u x⟫_ℝ ∂gibbsMeasure V := by
      simp only [inner_gradient_gibbsGenerator b hV.contDiffAt hu.contDiffAt]
      rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hi₁ i) hi₂,
        integral_finsetSum _ fun i _ ↦ hi₁ i]
      ring
    _ = _ := by
      simp only [integral_mul_gibbsGenerator_self hV₁ (hdu _) (hduc _), Finset.sum_neg_distrib,
        neg_neg, ← integral_finsetSum _ fun i _ ↦ hi₃ i]
      simp only [← hu₂.contDiffAt.fderiv_gradient_apply, fderiv_gradient,
        ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_sum _ b]

end Integral

end TauCeti
