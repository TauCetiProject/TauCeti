/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.AlmostComplex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The twisted differential of a real function

Given an almost complex structure `J` on a finite-dimensional real normed space, the twisted
differential of a real function `f` is the one-form `d^c_J f = -(1/2) df ∘ J`.

## Main definitions

* `TauCeti.AlmostComplexStructure.twistedDifferential J f`: the one-form `d^c_J f = -(1/2) df ∘ J`.

## Main results

* `TauCeti.AlmostComplexStructure.twistedDifferential_comp`: the chain rule
  `d^c_J (H ∘ f) = H'(f) • d^c_J f`.
* `TauCeti.AlmostComplexStructure.twistedDifferential_add`,
  `TauCeti.AlmostComplexStructure.twistedDifferential_const_smul`: linearity.
* `TauCeti.AlmostComplexStructure.extDeriv_twistedDifferential_apply`: the second-derivative
  formula `d d^c_J f (v, w) = (D²f(w, J v) - D²f(v, J w)) / 2`.
* `TauCeti.AlmostComplexStructure.sum_extDeriv_twistedDifferential_apply_eq_laplacian`: for an
  orthogonal `J` and an orthonormal basis `(eᵢ)`, `∑ᵢ d d^c_J f (eᵢ, J eᵢ) = Δ f`. For the
  standard structure on `ℂ` this is `d d^c f = (Δ f / 2) dx ∧ dy`.
* `TauCeti.AlmostComplexStructure.laplacian_comp_add_re_smul_add_im_smul`: along a `J`-complex line
  `z ↦ y + Re z • n + Im z • J n`, the Laplacian of the restriction of `f` is
  `2 d d^c_J f (n, J n)`.
* `TauCeti.AlmostComplexStructure.abs_le_add_mul_sq_div_two_of_abs_extDeriv_twistedDifferential_le`:
  for orthogonal `J` and a unit vector `n`, a `C²` function with `|d d^c_J f (n, J n)| ≤ C`
  everywhere and `|f| ≤ ε` wherever the component of its argument along `span {n, J n}` has norm
  at least `R` is bounded by `ε + C R² / 2`.
* `TauCeti.AlmostComplexStructure.integral_twistedDifferential_wedge_eq`: integration by parts.
  For a compactly supported form `η` of complementary degree,
  `∫ d^c_J g ∧ η = (det J / 2) ∫ g d((-J)^* η)`, where `((-J)^* η)(x)(v₁, …, vₘ) =
  η(x)(-J v₁, …, -J vₘ)` precomposes each value of `η` with `-J` and keeps the base point fixed.
  Precomposing the integrand with `J` in each fibre moves `J` from `dg` onto `η` at the cost of
  `det J`, and then `g` absorbs the derivative. The right side involves `g` but not its
  derivative.
* `TauCeti.AlmostComplexStructure.exists_abs_integral_twistedDifferential_wedge_le`: the
  resulting bound of `∫ d^c_J g ∧ η` by a constant times `sup ‖Dη‖ ∫_K |g|`.

**A varying almost complex structure.** In a chart adapted to a pseudoholomorphic curve, or after
pulling back by a nonlinear map, the almost complex structure is a `C¹` family `x ↦ J x` rather than
a constant, and the twisted differential is taken at each point for the structure there,
`x ↦ d^c_(J x) g (x)`. Integration by parts holds in the same form, with the determinant of `J`,
which is constant along a continuous family
(`TauCeti.AlmostComplexStructure.det_toLinearMap_eq_of_continuous`).

* `TauCeti.AlmostComplexStructure.integral_twistedDifferential_wedge_eq_of_contDiff`:
  `∫ d^c_(J x) g ∧ η = (det J / 2) ∫ g d((-J)^* η)` with `((-J)^* η)(x) = η(x)(-J(x) ·, …)`.
* `TauCeti.AlmostComplexStructure.exists_abs_integral_twistedDifferential_wedge_le_of_contDiff`:
  the bound of `∫ d^c_(J x) g ∧ η` by a constant depending only on the basis times
  `(M ^ m sup ‖Dη‖ + m M ^ (m - 1) M' sup ‖η‖) ∫_K |g|`, where `M` and `M'` bound `‖J‖` and `‖DJ‖`
  on `K`. The derivative of `J` enters multiplied by `sup ‖η‖`, with no derivative of `η`.

The statements for a constant `J` are the case of a constant family.
-/

public section

noncomputable section

open ContinuousAlternatingMap

namespace TauCeti.AlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E)

/-- The twisted differential `d^c_J f = -(1/2) df ∘ J` of a real function `f`. -/
def twistedDifferential (f : E → ℝ) (x : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingletonLIE (0 : Fin 1)
    ((-2⁻¹ : ℝ) • (fderiv ℝ f x).comp (LinearMap.toContinuousLinearMap J.toLinearMap))

/-- The twisted differential evaluated on a vector. -/
@[simp]
theorem twistedDifferential_apply (f : E → ℝ) (x : E) (v : Fin 1 → E) :
    J.twistedDifferential f x v = -2⁻¹ * fderiv ℝ f x (J (v 0)) := by
  simp [twistedDifferential]

/-- The twisted differential of a constant function vanishes. -/
@[simp]
theorem twistedDifferential_fun_const (c : ℝ) : J.twistedDifferential (fun _ ↦ c) = 0 := by
  ext x v
  simp

/-- The twisted differential of a constant function vanishes. -/
@[simp]
theorem twistedDifferential_const (c : ℝ) : J.twistedDifferential (Function.const E c) = 0 :=
  J.twistedDifferential_fun_const c

/-- The twisted differential of the zero function vanishes. -/
@[simp]
theorem twistedDifferential_zero : J.twistedDifferential (0 : E → ℝ) = 0 :=
  J.twistedDifferential_fun_const 0

/-- **Chain rule for the twisted differential.** If `H` has derivative `h'` at `f x`, then
`d^c_J (H ∘ f) = h' • d^c_J f` at `x`. -/
theorem twistedDifferential_comp {H : ℝ → ℝ} {h' : ℝ} {f : E → ℝ} {x : E}
    (hH : HasDerivAt H h' (f x)) (hf : DifferentiableAt ℝ f x) :
    J.twistedDifferential (H ∘ f) x = h' • J.twistedDifferential f x := by
  ext v
  simp [(hH.comp_hasFDerivAt x hf.hasFDerivAt).fderiv]
  ring

/-- The twisted differential is additive on functions differentiable at the point. -/
theorem twistedDifferential_add {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    J.twistedDifferential (f + g) x = J.twistedDifferential f x + J.twistedDifferential g x := by
  ext v
  simp [fderiv_add hf hg]
  ring

/-- The twisted differential commutes with scalar multiplication. -/
theorem twistedDifferential_const_smul (c : ℝ) (f : E → ℝ) (x : E) :
    J.twistedDifferential (c • f) x = c • J.twistedDifferential f x := by
  ext v
  simp [fderiv_const_smul_field]
  ring

/-- The twisted differential of a function that is `C^m` at a point is `C^n` at that point, for
`n + 1 ≤ m`. -/
theorem contDiffAt_twistedDifferential {m n : WithTop ℕ∞} {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ m f x) (hnm : n + 1 ≤ m) : ContDiffAt ℝ n (J.twistedDifferential f) x := by
  unfold twistedDifferential
  exact (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).contDiff.contDiffAt.comp x
    (((hf.fderiv_right hnm).clm_comp contDiffAt_const).const_smul _)

/-- The twisted differential of a `C^m` function is `C^n`, for `n + 1 ≤ m`. -/
theorem contDiff_twistedDifferential {m n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ m f)
    (hnm : n + 1 ≤ m) : ContDiff ℝ n (J.twistedDifferential f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ J.contDiffAt_twistedDifferential hf.contDiffAt hnm

/-- **The exterior derivative of the twisted differential.**
`d d^c_J f (v, w) = (D²f(w, J v) - D²f(v, J w)) / 2`. -/
theorem extDeriv_twistedDifferential_apply (f : E → ℝ) (x v w : E) :
    extDeriv (J.twistedDifferential f) x ![v, w] =
      2⁻¹ * (fderiv ℝ (fderiv ℝ f) x w (J v) - fderiv ℝ (fderiv ℝ f) x v (J w)) := by
  by_cases hd : DifferentiableAt ℝ (fderiv ℝ f) x
  · have hω : DifferentiableAt ℝ (J.twistedDifferential f) x := by
      unfold twistedDifferential
      exact (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).differentiableAt.comp x
        ((hd.clm_comp (differentiableAt_const
          (LinearMap.toContinuousLinearMap J.toLinearMap))).const_smul (-2⁻¹ : ℝ))
    have hcoef (u : E) : (fun y ↦ J.twistedDifferential f y (fun _ ↦ u)) =
        fun y ↦ -2⁻¹ * fderiv ℝ f y (J u) := by
      funext y
      simp
    rw [extDeriv_apply_pair_of_differentiableAt hω, hcoef, hcoef,
      fderiv_const_mul (hd.clm_apply (differentiableAt_const _)),
      fderiv_const_mul (hd.clm_apply (differentiableAt_const _)),
      fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp
    ring
  · -- `df = 2 (d^c_J f) ∘ J`, so `d^c_J f` is not differentiable at `x` either.
    have hω : ¬DifferentiableAt ℝ (J.twistedDifferential f) x := fun hω ↦ hd <| by
      have hdf : fderiv ℝ f = fun y ↦ (2 : ℝ) • ((ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
          (0 : Fin 1)).symm (J.twistedDifferential f y)).comp
            (LinearMap.toContinuousLinearMap J.toLinearMap) := by
        funext y
        ext u
        simp [twistedDifferential, J.apply_apply]
      rw [hdf]
      exact (((ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.differentiableAt.comp
        x hω).clm_comp (differentiableAt_const
          (LinearMap.toContinuousLinearMap J.toLinearMap))).const_smul (2 : ℝ)
    rw [extDeriv_apply_pair, fderiv_zero_of_not_differentiableAt hω,
      fderiv_zero_of_not_differentiableAt hd]
    simp

/-! ### Integration by parts for a varying almost complex structure -/

/-- The twisted differential of a `C¹` function for a continuous family of almost complex
structures, `x ↦ d^c_(J x) f (x)`, is continuous. -/
theorem continuous_twistedDifferential_of_continuous {J : E → AlmostComplexStructure E}
    (hJ : Continuous fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous fun x ↦ (J x).twistedDifferential f x := by
  simp only [twistedDifferential]
  exact (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).continuous.comp
    (((hf.continuous_fderiv one_ne_zero).clm_comp hJ).const_smul (-2⁻¹ : ℝ))

open MeasureTheory in
/-- **Integration by parts for the twisted differential of a varying almost complex structure.**
Let `J` be a `C¹` family of almost complex structures. For a `C¹` function `g` and a compactly
supported `C¹` form `η` of degree `m` on a space of dimension `1 + m`,
`∫ d^c_(J x) g ∧ η = (det J / 2) ∫ g d((-J)^* η)`, the top-degree coefficients being taken on a
basis `b` and integrated against its Haar measure. Here `(-J)^* η` is the form
`x ↦ η(x)(-J(x) v₁, …, -J(x) vₘ)`, which precomposes each value of `η` with the inverse `-J(x)` of
`J(x)` and keeps the base point fixed, and `det J` is the determinant of `J(x₀)` at any point
`x₀`, which does not depend on `x₀`
(`TauCeti.AlmostComplexStructure.det_toLinearMap_eq_of_continuous`). -/
theorem integral_twistedDifferential_wedge_eq_of_contDiff [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (b : Module.Basis (Fin (1 + m)) ℝ E) {J : E → AlmostComplexStructure E}
    (hJ : ContDiff ℝ 1 fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) {g : E → ℝ}
    {η : E → E [⋀^Fin m]→L[ℝ] ℝ} (hg : ContDiff ℝ 1 g) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (x₀ : E) :
    ∫ x, wedge ((J x).twistedDifferential g x) (η x) b ∂b.addHaar =
      LinearMap.det (J x₀).toLinearMap / 2 * ∫ x, g x * extDeriv
        (fun y ↦ (η y).compContinuousLinearMap
          (-LinearMap.toContinuousLinearMap (J y).toLinearMap)) x
        (b ∘ Fin.cast (by omega)) ∂b.addHaar := by
  set J' := fun y ↦ LinearMap.toContinuousLinearMap (J y).toLinearMap
  set η' := fun y ↦ (η y).compContinuousLinearMap (-J' y)
  -- Pointwise, precomposing with `J x` in the fibre turns `d^c_(J x) g ∧ η` into
  -- `-(det J / 2) dg ∧ η'`.
  have hpt (x : E) : wedge ((J x).twistedDifferential g x) (η x) b =
      -(LinearMap.det (J x₀).toLinearMap / 2) *
        wedge (ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ g x)) (η' x) b := by
    have h₁ : (J x).twistedDifferential g x = (-2⁻¹ : ℝ) •
        (ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ g x)).compContinuousLinearMap (J' x) := by
      ext v
      simp [J']
    have h₂ : η x = (η' x).compContinuousLinearMap (J' x) := by
      ext v
      simp only [η', compContinuousLinearMap_apply]
      congr 1
      funext i
      simp [J', (J x).apply_apply]
    rw [h₁, h₂, wedge_smul_left, wedge_compContinuousLinearMap,
      smul_apply, compContinuousLinearMap_apply_basis,
      ← det_toLinearMap_eq_of_continuous (continuous_iff.2 hJ.continuous) x x₀]
    simp [J']
    ring
  have hη' : ContDiff ℝ 1 η' := by
    have h := ((contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := E) (F := E) (G := ℝ)
      (ι := Fin m) 1).comp hJ.neg).clm_apply hη
    simpa only [Function.comp_def, Pi.neg_apply, compContinuousLinearMapCLM_apply] using h
  have hcη' : HasCompactSupport η' := hc.mono fun x hx h ↦ hx (by ext; simp [η', h])
  have hg' : ContDiff ℝ 1 fun x ↦ constOfIsEmpty ℝ E (Fin 0) (g x) :=
    (constOfIsEmptyLIE ℝ E ℝ (Fin 0)).contDiff.comp hg
  -- Integrate by parts the degree-zero form `g` against `η'`.
  have hibp := b.integral_extDeriv_wedge_eq_integral_wedge_extDeriv (by omega) hg' hη' hcη'
  simp only [extDeriv_constOfIsEmpty, wedge_def, pairedWedge_apply_zero_left] at hibp
  -- The index casts produced by the two wedges are the identity, up to the cast `m + 1 = 1 + m`.
  have e₁ : ⇑b ∘ Fin.cast (show 0 + 1 + m = 1 + m by omega) = ⇑b := rfl
  have e₂ : (⇑b ∘ Fin.cast (show 0 + (m + 1) = 1 + m by omega)) ∘
      Fin.cast (Nat.zero_add (m + 1)).symm = ⇑b ∘ Fin.cast (show m + 1 = 1 + m by omega) := rfl
  rw [e₁, e₂] at hibp
  simp only [ContinuousLinearMap.mul_apply', constOfIsEmpty_apply, pow_zero] at hibp
  simp only [hpt, integral_const_mul]
  simp only [wedge_def, hibp]
  ring

open MeasureTheory in
/-- **Integration by parts for the twisted differential.** For a C1 function `g` and a compactly
supported C1 form `η` of degree `m` on a space of dimension `1 + m`,
`∫ d^c_J g ∧ η = (det J / 2) ∫ g d((-J)^* η)`, the top-degree coefficients being taken on a basis
`b` and integrated against its Haar measure. Here `(-J)^* η` is the form
`x ↦ η(x)(-J v₁, …, -J vₘ)`, which precomposes each value of `η` with the inverse `-J` of `J` and
keeps the base point fixed. This is the case of a constant family in
`TauCeti.AlmostComplexStructure.integral_twistedDifferential_wedge_eq_of_contDiff`. -/
theorem integral_twistedDifferential_wedge_eq [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    (b : Module.Basis (Fin (1 + m)) ℝ E) {g : E → ℝ} {η : E → E [⋀^Fin m]→L[ℝ] ℝ}
    (hg : ContDiff ℝ 1 g) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) :
    ∫ x, wedge (J.twistedDifferential g x) (η x) b ∂b.addHaar =
      LinearMap.det J.toLinearMap / 2 * ∫ x, g x * extDeriv
        (fun y ↦ (η y).compContinuousLinearMap (-LinearMap.toContinuousLinearMap J.toLinearMap)) x
        (b ∘ Fin.cast (by omega)) ∂b.addHaar :=
  integral_twistedDifferential_wedge_eq_of_contDiff b (J := fun _ ↦ J) contDiff_const hg hη hc 0

open MeasureTheory in
/-- **The integral of `d^c_J g ∧ η` for a varying almost complex structure.** There is a constant
`C`, depending only on the basis `b`, with the following property. Let `J` be a `C¹` family of
almost complex structures, `g` a `C¹` function with `|g| ≤ G` on a compact set `K`, and `η` a `C¹`
form of degree `m` supported in `K`, and on `K` let `‖J‖ ≤ M`, `‖DJ‖ ≤ M'`, `‖η‖ ≤ A₀` and
`‖Dη‖ ≤ A`. Then

`|∫ d^c_(J x) g ∧ η| ≤ C (M ^ m A + m M ^ (m - 1) M' A₀) ∫_K G`.

Integration by parts moves the derivative from `g` onto `(-J)^* η`, whose derivative is bounded
by `M ^ m A + m M ^ (m - 1) M' A₀`: the second term comes from the derivative of `J`. -/
theorem exists_abs_integral_twistedDifferential_wedge_le_of_contDiff [MeasurableSpace E]
    [BorelSpace E] {m : ℕ} (b : Module.Basis (Fin (1 + m)) ℝ E) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃J : E → AlmostComplexStructure E⦄ ⦃g : E → ℝ⦄
      ⦃η : E → E [⋀^Fin m]→L[ℝ] ℝ⦄ ⦃K : Set E⦄ ⦃G : E → ℝ⦄ ⦃M M' A₀ A : ℝ⦄,
      ContDiff ℝ 1 (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) →
      ContDiff ℝ 1 g → ContDiff ℝ 1 η → IsCompact K → tsupport η ⊆ K →
      IntegrableOn G K b.addHaar → (∀ x ∈ K, |g x| ≤ G x) →
      (∀ x ∈ K, ‖LinearMap.toContinuousLinearMap (J x).toLinearMap‖ ≤ M) →
      (∀ x ∈ K, ‖fderiv ℝ (fun y ↦ LinearMap.toContinuousLinearMap (J y).toLinearMap) x‖ ≤ M') →
      (∀ x ∈ K, ‖η x‖ ≤ A₀) → (∀ x ∈ K, ‖fderiv ℝ η x‖ ≤ A) →
      |∫ x, wedge ((J x).twistedDifferential g x) (η x) b ∂b.addHaar| ≤
        C * ((M ^ m * A + m * M ^ (m - 1) * M' * A₀) * ∫ x in K, G x ∂b.addHaar) := by
  let b' := ⇑b ∘ Fin.cast (show m + 1 = 1 + m by omega)
  refine ⟨(m + 1) * (∏ i, ‖b' i‖) / 2, by positivity, ?_⟩
  intro J g η K G M M' A₀ A hJ hg hη hK hηK hG hgG hJM hJM' hηA₀ hηA
  set J' := fun y ↦ LinearMap.toContinuousLinearMap (J y).toLinearMap
  set η' := fun y ↦ (η y).compContinuousLinearMap (-J' y)
  have hη0 (x) (hx : x ∉ K) : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hηK h)
  rcases Set.eq_empty_or_nonempty K with rfl | ⟨x₀, hx₀⟩
  · -- With `K` empty the form `η` vanishes, and so does the integrand.
    have hηz : η = 0 := funext fun x ↦ hη0 x (Set.notMem_empty x)
    simp [hηz]
  rw [integral_twistedDifferential_wedge_eq_of_contDiff b hJ hg hη
    (hK.of_isClosed_subset (isClosed_tsupport η) hηK) x₀]
  -- The derivative of `(-J)^* η` has a term from `Dη` and a term from `DJ`.
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hJM x₀ hx₀)
  have hnorm (x) (hx : x ∈ K) :
      ‖extDeriv η' x‖ ≤ (m + 1) * (M ^ m * A + m * M ^ (m - 1) * M' * A₀) := by
    have hD := ContinuousAlternatingMap.norm_fderiv_compContinuousLinearMap_le
      (hη.differentiable one_ne_zero x) (hJ.differentiable one_ne_zero x).neg
    simp only [Fintype.card_fin, Pi.neg_apply, norm_neg, fderiv_neg] at hD
    refine (norm_alternatizeUncurryFin_le _).trans (mul_le_mul_of_nonneg_left (hD.trans ?_)
      (by positivity))
    have hMx := pow_le_pow_left₀ (norm_nonneg _) (hJM x hx)
    have hA₀ : 0 ≤ A₀ := (norm_nonneg _).trans (hηA₀ x hx)
    have hc : 0 ≤ (m : ℝ) * M ^ (m - 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM₀ _)
    refine le_of_le_of_eq (add_le_add
      (mul_le_mul (hMx m) (hηA x hx) (ContinuousLinearMap.opNorm_nonneg _) (pow_nonneg hM₀ m))
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hMx _) (Nat.cast_nonneg _))
        (hηA₀ x hx) (norm_nonneg _) hc) (hJM' x hx) (ContinuousLinearMap.opNorm_nonneg _)
        (mul_nonneg hc hA₀))) ?_
    ring
  have hη'K : tsupport η' ⊆ K := (closure_mono (Function.support_subset_iff'.2 fun x hx ↦ by
    ext v
    simp [η', Function.notMem_support.1 hx])).trans hηK
  have hvan (x : E) (hx : x ∉ K) : g x * extDeriv η' x b' = 0 := by
    have hD0 : fderiv ℝ η' x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hη'K (tsupport_fderiv_subset ℝ h))
    simp [extDeriv, hD0, ← alternatizeUncurryFinCLM_apply]
  set B := M ^ m * A + m * M ^ (m - 1) * M' * A₀
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan, abs_mul, abs_div, abs_two,
    abs_det_toLinearMap]
  calc 1 / 2 * |∫ x in K, g x * extDeriv η' x b' ∂b.addHaar|
      ≤ 1 / 2 * ∫ x in K, (m + 1) * B * (∏ i, ‖b' i‖) * G x ∂b.addHaar := by
        gcongr
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hG.const_mul _)
          (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_)
        have hD : |extDeriv η' x b'| ≤ (m + 1) * B * ∏ i, ‖b' i‖ := by
          rw [← Real.norm_eq_abs]
          exact ((extDeriv η' x).le_opNorm b').trans (by gcongr; exact hnorm x hx)
        rw [Real.norm_eq_abs, abs_mul, mul_comm _ (G x)]
        exact mul_le_mul (hgG x hx) hD (abs_nonneg _) ((abs_nonneg _).trans (hgG x hx))
    _ = _ := by
        rw [integral_const_mul]
        ring

open MeasureTheory in
/-- The integral of `d^c_J g ∧ η`, for a C1 function `g` with `|g| ≤ G` on a compact set `K` and
a C1 form `η` supported in `K` with `‖Dη‖ ≤ A`, is at most a constant depending only on `J` and
the basis `b` times `A ∫_K G`. Integration by parts moves the derivative from `g` onto `η`. This
is the case of a constant family in
`TauCeti.AlmostComplexStructure.exists_abs_integral_twistedDifferential_wedge_le_of_contDiff`. -/
theorem exists_abs_integral_twistedDifferential_wedge_le [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (b : Module.Basis (Fin (1 + m)) ℝ E) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃g : E → ℝ⦄ ⦃η : E → E [⋀^Fin m]→L[ℝ] ℝ⦄ ⦃K : Set E⦄ ⦃G : E → ℝ⦄
      ⦃A : ℝ⦄, ContDiff ℝ 1 g → ContDiff ℝ 1 η → IsCompact K → tsupport η ⊆ K →
      IntegrableOn G K b.addHaar → (∀ x ∈ K, |g x| ≤ G x) → (∀ x, ‖fderiv ℝ η x‖ ≤ A) →
      |∫ x, wedge (J.twistedDifferential g x) (η x) b ∂b.addHaar| ≤
        C * (A * ∫ x in K, G x ∂b.addHaar) := by
  obtain ⟨C, hC, h⟩ := exists_abs_integral_twistedDifferential_wedge_le_of_contDiff b
  set J' := LinearMap.toContinuousLinearMap J.toLinearMap
  refine ⟨C * ‖J'‖ ^ m, by positivity, ?_⟩
  intro g η K G A hg hη hK hηK hG hgG hηA
  obtain ⟨A₀, hA₀⟩ := hη.continuous.bounded_above_of_compact_support
    (hK.of_isClosed_subset (isClosed_tsupport η) hηK)
  calc _ ≤ C * ((‖J'‖ ^ m * A + m * ‖J'‖ ^ (m - 1) * 0 * A₀) * ∫ x in K, G x ∂b.addHaar) :=
        h (J := fun _ ↦ J) contDiff_const hg hη hK hηK hG hgG (fun _ _ ↦ le_rfl)
          (fun _ _ ↦ by simp) (fun x _ ↦ hA₀ x) (fun x _ ↦ hηA x)
    _ = _ := by ring

/-! ### The Laplacian as the `J`-trace of `d d^c_J` -/

section Laplacian

open InnerProductSpace Laplacian
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The `J`-trace of `d d^c_J f` is the Laplacian of `f`.** For an orthogonal almost complex
structure `J` and an orthonormal basis `(eᵢ)`, `∑ᵢ d d^c_J f (eᵢ, J eᵢ) = Δ f`. Each term is
`(D²f(eᵢ, eᵢ) + D²f(J eᵢ, J eᵢ)) / 2`, and `(J eᵢ)` is again an orthonormal basis. -/
theorem sum_extDeriv_twistedDifferential_apply_eq_laplacian (J : AlmostComplexStructure V)
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) (f : V → ℝ) (x : V)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) :
    ∑ i, extDeriv (J.twistedDifferential f) x ![e i, J (e i)] = Δ f x := by
  have hΔ := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f e) x
  have hΔJ := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (e.map (J.linearEquiv.isometryOfInner hJ))) x
  simp only [iteratedFDeriv_two_apply, OrthonormalBasis.map_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hΔ hΔJ
  have hJe (v : V) : J.linearEquiv.isometryOfInner hJ v = J v :=
    congrFun (LinearEquiv.coe_isometryOfInner J.linearEquiv hJ) v
  simp only [hJe] at hΔJ
  simp only [J.extDeriv_twistedDifferential_apply, J.apply_apply, map_neg]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hΔJ, hΔ]
  simp only [Finset.sum_neg_distrib]
  ring

/-- **The Laplacian along a `J`-complex line.** For a `C²` function `f`, a point `y` and a vector
`n`, the restriction `z ↦ f (y + Re z • n + Im z • J n)` of `f` to the complex line through `y`
spanned by `n` has Laplacian `2 d d^c_J f (n, J n)`. No metric on `E` is needed. -/
theorem laplacian_comp_add_re_smul_add_im_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : AlmostComplexStructure E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (y n : E) (z : ℂ) :
    Δ (fun z : ℂ ↦ f (y + z.re • n + z.im • J n)) z =
      2 * extDeriv (J.twistedDifferential f) (y + z.re • n + z.im • J n) ![n, J n] := by
  -- The line is `y + L z` for the real-linear `L z = Re z • n + Im z • J n`.
  set L : ℂ →L[ℝ] E := Complex.reCLM.smulRight n + Complex.imCLM.smulRight (J n) with hL
  have hLz (w : ℂ) : L w = w.re • n + w.im • J n := by simp [hL]
  have hfun : (fun z : ℂ ↦ f (y + z.re • n + z.im • J n)) = (fun v ↦ f (y + v)) ∘ L := by
    funext w
    simp [hLz, add_assoc]
  have hfy : ContDiff ℝ 2 fun v ↦ f (y + v) := hf.comp (contDiff_const.add contDiff_id)
  have hD (w : ℂ) : iteratedFDeriv ℝ 2 (fun z : ℂ ↦ f (y + z.re • n + z.im • J n)) z ![w, w] =
      fderiv ℝ (fderiv ℝ f) (y + z.re • n + z.im • J n) (L w) (L w) := by
    rw [hfun, L.iteratedFDeriv_comp_right hfy z le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
      iteratedFDeriv_two_apply, hLz z, add_assoc]
    simp
  simp [laplacian_eq_iteratedFDeriv_complexPlane, hD, J.extDeriv_twistedDifferential_apply, hLz,
    add_comm]

/-- **A bound along complex lines.** Let `J` be orthogonal, `n` a unit vector and `K` the complex
line spanned by `n` and `J n`. If a `C²` function `f` has `|d d^c_J f (n, J n)| ≤ C` everywhere
and `|f| ≤ ε` wherever its argument has component along `K` of norm at least `R ≥ 0`, then
`|f| ≤ ε + C R² / 2` everywhere. No bound along the directions complementary to `K` is
assumed. -/
theorem abs_le_add_mul_sq_div_two_of_abs_extDeriv_twistedDifferential_le
    (J : AlmostComplexStructure V) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) {n : V} (hn : ‖n‖ = 1)
    {f : V → ℝ} (hf : ContDiff ℝ 2 f) {C ε R : ℝ} (hR : 0 ≤ R)
    (hC : ∀ y, |extDeriv (J.twistedDifferential f) y ![n, J n]| ≤ C)
    (hout : ∀ y, R ≤ ‖(Submodule.span ℝ {n, J n}).starProjection y‖ → |f y| ≤ ε) (p : V) :
    |f p| ≤ ε + C * R ^ 2 / 2 := by
  set K := Submodule.span ℝ {n, J n}
  -- `p` lies on the translate `z ↦ y₀ + Re z • n + Im z • J n` of `K` through `y₀ ∈ Kᗮ`.
  obtain ⟨a, c, hac⟩ := Submodule.mem_span_pair.1 (K.starProjection_apply_mem p)
  set y₀ := p - K.starProjection p
  have hproj (z : ℂ) : ‖K.starProjection (y₀ + z.re • n + z.im • J n)‖ = ‖z‖ := by
    simp [y₀, add_assoc,
      K.starProjection_eq_self_iff.2 (Submodule.mem_span_pair.2 ⟨z.re, z.im, rfl⟩),
      K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem p),
      J.norm_re_smul_add_im_smul hJ hn]
  have hu : ContDiff ℝ 2 fun z : ℂ ↦ f (y₀ + z.re • n + z.im • J n) :=
    hf.comp ((contDiff_const.add (Complex.reCLM.contDiff.smul contDiff_const)).add
      (Complex.imCLM.contDiff.smul contDiff_const))
  have hΔ (z : ℂ) : |Δ (fun z : ℂ ↦ f (y₀ + z.re • n + z.im • J n)) z| ≤ 2 * C := by
    rw [J.laplacian_comp_add_re_smul_add_im_smul hf, abs_mul, abs_two]
    linarith [hC (y₀ + z.re • n + z.im • J n)]
  have hmax := TauCeti.abs_le_add_mul_sq_div_of_abs_laplacian_le hR hu.continuous.continuousOn
    (fun z _ ↦ hu.contDiffAt) (fun z _ ↦ hΔ z) (fun z hz ↦ hout _ (by rwa [hproj])) ⟨a, c⟩
  have hp : y₀ + (⟨a, c⟩ : ℂ).re • n + (⟨a, c⟩ : ℂ).im • J n = p := by
    simp only [y₀, add_assoc, hac, sub_add_cancel]
  rw [hp, Complex.finrank_real_complex] at hmax
  convert hmax using 1
  push_cast
  ring

end Laplacian

end TauCeti.AlmostComplexStructure
