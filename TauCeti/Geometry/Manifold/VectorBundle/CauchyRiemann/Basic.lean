/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import TauCeti.Topology.VectorBundle.Complex.Structure
import Mathlib.Geometry.Manifold.Notation
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Real Cauchy–Riemann operators

Let `M` be a real manifold with an almost complex structure `j`, and let `V` be a complex vector
bundle over `M`, smooth as a real vector bundle. A `(0,1)`-form with values in `V` at `x` is a real
linear map `η : T_x M → V x` which is complex antilinear for `j`: `η (j v) = -(i • η v)`, that is
`TauCeti.IsComplexAntilinear` for `j` and multiplication by `i`.

A *real Cauchy–Riemann operator* on `V` (McDuff–Salamon, Definition C.1.5) is an operator `D`
from sections of `V` to `V`-valued `(0,1)`-forms which is additive and satisfies the Leibniz rule
`D (g • ξ) = g • D ξ + (∂bar g) ⊗ ξ` for real valued functions `g`, where
`((∂bar g) ⊗ ξ) v = ½ (dg v • ξ + dg (j v) • i • ξ)`.
As for Mathlib's `IsCovariantDerivativeOn`, the operator is a map on all sections, and its
additivity and Leibniz laws are imposed at points where the sections and functions involved are
differentiable.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.zeroOnePart`: the `(0,1)`-part of a `V`-valued one-form,
  its complex antilinear part (`TauCeti.SmoothAlmostComplexStructure.toLinearMap_zeroOnePart`), a
  projection onto the `(0,1)`-forms
  (`TauCeti.SmoothAlmostComplexStructure.zeroOnePart_eq_self_iff`).
* `TauCeti.SmoothAlmostComplexStructure.inCoordinates_zeroOnePart`,
  `TauCeti.SmoothAlmostComplexStructure.isZeroOneForm_iff_inCoordinates`: where `j` reads as
  multiplication by `i` in tangent coordinates, the `(0,1)`-part of a one-form is read as the
  complex antilinear part `ContinuousLinearMap.complexAntilinearPartL` of its reading, and a
  `(0,1)`-form is a one-form whose reading is complex antilinear.
* `TauCeti.SmoothAlmostComplexStructure.zeroOnePart_smulRight_eq_zero_iff`: for `w ≠ 0`, the
  `(0,1)`-part of `η ⊗ w` vanishes exactly when the complex valued one-form `η` is complex linear.
* `TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_mul`: on a complex curve, a
  `(0,1)`-form on a tangent plane `ℂ` is conjugate linear, so it is `w ↦ conj w • η 1`
  (`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_eq_conj_smul`) and a nonzero one
  vanishes only at `0` (`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_ne_zero`).
  Read in a chart it is `w ↦ conj w • η (∂/∂x)`
  (`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_mfderivWithin_extChartAt_symm`).
* `TauCeti.IsRealCauchyRiemannOperator.apply_eq_of_eventuallyEq`: locality, a real Cauchy–Riemann
  operator at `x` only sees the germ at `x` of a section differentiable at `x`, and
  `TauCeti.IsRealCauchyRiemannOperator.apply_eq_zero_of_notMem_closure`: it vanishes off the
  closure of the nonzero locus of the section.
* `TauCeti.IsRealCauchyRiemannOperator.leibniz_complex`: the Leibniz rule
  `D (f • ξ) = f • D ξ + (∂bar f) ⊗ ξ` of a complex linear real Cauchy–Riemann operator for
  complex valued `f`.
* `TauCeti.IsRealCauchyRiemannOperator.difference`: two real Cauchy–Riemann operators differ by a
  zeroth-order term, a `(0,1)`-form with values in the real endomorphisms of `V`
  (`TauCeti.IsRealCauchyRiemannOperator.isZeroOneForm_difference`).
* `TauCeti.IsRealCauchyRiemannOperator.add_zeroOrder`: conversely, adding such a term to a real
  Cauchy–Riemann operator gives a real Cauchy–Riemann operator.
* `TauCeti.IsRealCauchyRiemannOperator.isRealCauchyRiemannOperator_sectionComplexLinearPart` and
  `TauCeti.IsRealCauchyRiemannOperator.isComplexLinearOperator_sectionComplexLinearPart`: the
  complex linear part `D^ℂ ξ = ½ (D ξ - i • D (i • ξ))` of a real Cauchy–Riemann operator is a
  complex linear real Cauchy–Riemann operator.
* `TauCeti.IsRealCauchyRiemannOperator.antilinearPart`: the remainder `D - D^ℂ` is a zeroth-order
  term, complex antilinear on `V`, with `D ξ = D^ℂ ξ + A (ξ x)`
  (`TauCeti.IsRealCauchyRiemannOperator.sectionComplexLinearPart_add_antilinearPart`).
* `TauCeti.IsRealCauchyRiemannOperator.isComplexLinearOperator_of_contMDiffAt`: a real
  Cauchy–Riemann operator commuting with multiplication by `i` on `C¹` sections is complex linear.
* `TauCeti.sectionComplexLinearPart_eq_of_eq_add` and
  `TauCeti.IsRealCauchyRiemannOperator.antilinearPart_eq_of_eq_add`: the decomposition into a
  complex linear real Cauchy–Riemann operator and a complex antilinear zeroth-order term is unique
  (McDuff–Salamon, Exercise C.1.7).

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, Definition C.1.5 and Exercise C.1.7.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)]

/-! ### Complex linear operators and the complex linear part of an operator -/

section ComplexPart

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

variable (F) in
/-- An operator from sections of a complex vector bundle `V` to `V`-valued one-forms is *complex
linear* if, on sections differentiable at a point, it is real linear and commutes with
multiplication by `i`. -/
structure IsComplexLinearOperator (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x) :
    Prop where
  add {σ σ' : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x) :
    D (σ + σ') x = D σ x + D σ' x
  smul_const (a : ℝ) {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    D (a • σ) x = a • D σ x
  complex_I_smul {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    D (Complex.I • σ) x = Complex.I • D σ x

/-- The complex linear part `D^ℂ ξ = ½ (D ξ - i • D (i • ξ))` of an operator on sections of a
complex vector bundle. -/
def sectionComplexLinearPart (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x)
    (σ : Π x : M, V x) (x : M) : TangentSpace I x →L[ℝ] V x :=
  (2⁻¹ : ℝ) • (D σ x - Complex.I • D (Complex.I • σ) x)

theorem sectionComplexLinearPart_apply (σ : Π x : M, V x) (x : M) :
    sectionComplexLinearPart D σ x = (2⁻¹ : ℝ) • (D σ x - Complex.I • D (Complex.I • σ) x) :=
  (rfl)

/-- The complex linear part of a complex linear operator is the operator itself. -/
theorem IsComplexLinearOperator.sectionComplexLinearPart_eq (hD : IsComplexLinearOperator F D)
    {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    sectionComplexLinearPart D σ x = D σ x := by
  rw [sectionComplexLinearPart_apply, hD.complex_I_smul hσ, Complex.I_smul_I_smul]
  module

/-- On sections differentiable at a point, a complex linear operator commutes with multiplication by
every complex number. -/
theorem IsComplexLinearOperator.map_smul [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [VectorBundle ℂ F V] (hD : IsComplexLinearOperator F D) (c : ℂ) {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) : D (c • σ) x = c • D σ x := by
  have hI := hσ.const_smul_section Complex.I
  have hre := hσ.const_smul_section (algebraMap ℝ ℂ c.re)
  have him := hI.const_smul_section (algebraMap ℝ ℂ c.im)
  rw [algebraMap_smul] at hre him
  have hsplit : c • σ = c.re • σ + c.im • (Complex.I • σ) :=
    funext fun y ↦ (Complex.re_smul_add_im_smul c (σ y)).symm
  rw [hsplit, hD.add hre him, hD.smul_const _ hσ, hD.smul_const _ hI, hD.complex_I_smul hσ,
    Complex.re_smul_add_im_smul]

/-- Uniqueness of the complex linear part (McDuff–Salamon, Exercise C.1.7): if an operator is the
sum of a complex linear operator and a complex antilinear zeroth-order term, then the complex
linear operator is its complex linear part. -/
theorem sectionComplexLinearPart_eq_of_eq_add [NormedSpace ℂ F] [VectorBundle ℂ F V]
    {D₀ : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
    (hD₀ : IsComplexLinearOperator F D₀) (α : Π x : M, V x →L[ℝ] TangentSpace I x →L[ℝ] V x)
    (hα : ∀ x e, α x (Complex.I • e) = -(Complex.I • α x e))
    (hDeq : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → D σ x = D₀ σ x + α x (σ x))
    {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    sectionComplexLinearPart D σ x = D₀ σ x := by
  have hIσ := hσ.const_smul_section Complex.I
  rw [sectionComplexLinearPart_apply, hDeq hσ, hDeq hIσ, hD₀.complex_I_smul hσ, Pi.smul_apply, hα]
  simp only [smul_add, smul_neg, Complex.I_smul_I_smul]
  module

end ComplexPart

namespace SmoothAlmostComplexStructure

section OneForms

variable [IsManifold I ∞ M] {j : SmoothAlmostComplexStructure I M}

/-! ### The antilinearity condition -/

section Antilinearity

omit [∀ x, IsTopologicalAddGroup (V x)]

variable (j) in
/-- A real linear map `η : T_x M → V x` is a `(0,1)`-form at `x` if it is complex antilinear for
the almost complex structure `j`: `η (j v) = -(i • η v)`. -/
def IsZeroOneForm {x : M} (η : TangentSpace I x →L[ℝ] V x) : Prop :=
  ∀ v, η (j x v) = -(Complex.I • η v)

/-- The defining condition of a `(0,1)`-form: `η (j v) = -(i • η v)` for all `v`. -/
theorem isZeroOneForm_iff {x : M} {η : TangentSpace I x →L[ℝ] V x} :
    j.IsZeroOneForm η ↔ ∀ v, η (j x v) = -(Complex.I • η v) :=
  Iff.rfl

variable [∀ x, IsScalarTower ℝ ℂ (V x)]

/-- A `(0,1)`-form is a real linear map which is complex antilinear for `j` and multiplication by
`i`, in the sense of `TauCeti.IsComplexAntilinear`. -/
theorem isZeroOneForm_iff_isComplexAntilinear {x : M} (η : TangentSpace I x →L[ℝ] V x) :
    j.IsZeroOneForm η ↔ IsComplexAntilinear (j.toEndomorphism x).toLinearMap
      (DistribSMul.toLinearMap ℝ (V x) Complex.I) η.toLinearMap :=
  ⟨fun h ↦ isComplexAntilinear_of_apply h, fun h v ↦ h.apply v⟩

end Antilinearity

/-! ### The `(0,1)`-part of a one-form -/

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]

variable (j) in
/-- The `(0,1)`-part `η^{0,1} v = ½ (η v + i • η (j v))` of a `V`-valued one-form `η`. -/
def zeroOnePart {x : M} (η : TangentSpace I x →L[ℝ] V x) : TangentSpace I x →L[ℝ] V x :=
  (2⁻¹ : ℝ) • (η + Complex.I • η.comp (j.toEndomorphism x))

theorem zeroOnePart_apply {x : M} (η : TangentSpace I x →L[ℝ] V x) (v : TangentSpace I x) :
    j.zeroOnePart η v = (2⁻¹ : ℝ) • (η v + Complex.I • η (j x v)) :=
  (rfl)

/-- A `V`-valued one-form is determined along `j v` by its value along `v` and its `(0,1)`-part:
`η (j v) = i • η v - 2 • i • η^{0,1} v`. -/
theorem apply_almostComplex_eq_sub_zeroOnePart {x : M} (η : TangentSpace I x →L[ℝ] V x)
    (v : TangentSpace I x) :
    η (j x v) = Complex.I • η v - (2 : ℝ) • Complex.I • j.zeroOnePart η v := by
  rw [zeroOnePart_apply, smul_comm Complex.I (2⁻¹ : ℝ), smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul, smul_add, Complex.I_smul_I_smul]
  abel

/-- The `(0,1)`-part of a one-form is its complex antilinear part
`TauCeti.complexAntilinearPart` for `j` and multiplication by `i`. -/
theorem toLinearMap_zeroOnePart {x : M} (η : TangentSpace I x →L[ℝ] V x) :
    (j.zeroOnePart η).toLinearMap = complexAntilinearPart (j.toEndomorphism x).toLinearMap
      (DistribSMul.toLinearMap ℝ (V x) Complex.I) η.toLinearMap := by
  ext v
  simp [zeroOnePart_apply, complexAntilinearPart_apply]

/-- The `(0,1)`-part of a one-form is a `(0,1)`-form. -/
theorem isZeroOneForm_zeroOnePart {x : M} (η : TangentSpace I x →L[ℝ] V x) :
    j.IsZeroOneForm (j.zeroOnePart η) := by
  rw [isZeroOneForm_iff_isComplexAntilinear, toLinearMap_zeroOnePart]
  rw [← almostComplexStructureAt_toLinearMap]
  exact isComplexAntilinear_complexAntilinearPart (j.almostComplexStructureAt x).square_neg
    Complex.toLinearMap_I_comp_toLinearMap_I _

/-- A one-form is a `(0,1)`-form exactly when it is fixed by the `(0,1)`-projection. -/
theorem zeroOnePart_eq_self_iff {x : M} {η : TangentSpace I x →L[ℝ] V x} :
    j.zeroOnePart η = η ↔ j.IsZeroOneForm η := by
  refine ⟨fun h ↦ h ▸ isZeroOneForm_zeroOnePart η, fun h ↦ ContinuousLinearMap.coe_injective ?_⟩
  rw [toLinearMap_zeroOnePart]
  exact ((isZeroOneForm_iff_isComplexAntilinear η).1 h).complexAntilinearPart_eq
    Complex.toLinearMap_I_comp_toLinearMap_I

/-- The `(0,1)`-projection fixes `(0,1)`-forms. -/
@[simp]
theorem IsZeroOneForm.zeroOnePart_eq {x : M} {η : TangentSpace I x →L[ℝ] V x}
    (h : j.IsZeroOneForm η) : j.zeroOnePart η = η :=
  zeroOnePart_eq_self_iff.2 h

/-- The `(0,1)`-projection is idempotent. -/
@[simp]
theorem zeroOnePart_zeroOnePart {x : M} (η : TangentSpace I x →L[ℝ] V x) :
    j.zeroOnePart (j.zeroOnePart η) = j.zeroOnePart η :=
  (isZeroOneForm_zeroOnePart η).zeroOnePart_eq

/-- The `(0,1)`-projection is additive. -/
theorem zeroOnePart_add {x : M} (η η' : TangentSpace I x →L[ℝ] V x) :
    j.zeroOnePart (η + η') = j.zeroOnePart η + j.zeroOnePart η' := by
  ext v
  simp only [zeroOnePart_apply, add_apply, smul_add]
  abel

/-- The `(0,1)`-part of the zero one-form is zero. -/
@[simp]
theorem zeroOnePart_zero {x : M} : j.zeroOnePart (0 : TangentSpace I x →L[ℝ] V x) = 0 := by
  ext v
  simp [zeroOnePart_apply]

/-- The `(0,1)`-projection commutes with finite sums. -/
theorem zeroOnePart_sum {κ : Type*} (s : Finset κ) {x : M}
    (η : κ → TangentSpace I x →L[ℝ] V x) :
    j.zeroOnePart (∑ i ∈ s, η i) = ∑ i ∈ s, j.zeroOnePart (η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, zeroOnePart_add, ih, Finset.sum_insert hi]

/-- The `(0,1)`-projection commutes with real scalars. -/
theorem zeroOnePart_smul (c : ℝ) {x : M} (η : TangentSpace I x →L[ℝ] V x) :
    j.zeroOnePart (c • η) = c • j.zeroOnePart η := by
  ext v
  simp only [zeroOnePart_apply, smul_apply, smul_add, smul_comm Complex.I c,
    smul_comm (2⁻¹ : ℝ) c]

/-- The `(0,1)`-projection commutes with complex scalars. -/
theorem zeroOnePart_complex_smul (c : ℂ) {x : M} (η : TangentSpace I x →L[ℝ] V x) :
    j.zeroOnePart (c • η) = c • j.zeroOnePart η := by
  ext v
  simp only [zeroOnePart_apply, smul_apply, smul_add, smul_comm Complex.I c,
    smul_comm (2⁻¹ : ℝ) c]

/-- For a nonzero vector `w`, the `(0,1)`-part of `η ⊗ w` vanishes exactly when the complex valued
one-form `η` is complex linear for `j`. -/
theorem zeroOnePart_smulRight_eq_zero_iff {x : M} (η : TangentSpace I x →L[ℝ] ℂ)
    {w : V x} (hw : w ≠ 0) :
    j.zeroOnePart (η.smulRight w) = 0 ↔ ∀ v, η (j x v) = Complex.I * η v := by
  rw [← ContinuousLinearMap.coe_injective.eq_iff, toLinearMap_zeroOnePart,
    ContinuousLinearMap.toLinearMap_zero, ← isComplexLinear_iff_complexAntilinearPart_eq_zero
      Complex.toLinearMap_I_comp_toLinearMap_I]
  constructor
  · intro h v
    apply smul_left_injective ℂ hw
    exact (h.apply v).trans (mul_smul Complex.I (η v) w).symm
  · intro h
    exact isComplexLinear_of_apply fun v ↦ by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        DistribSMul.toLinearMap_apply, h, mul_smul]

/-! ### `(0,1)`-forms in coordinates -/

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Outside the chart at `x₀` a reading in the tangent coordinates at `x₀` vanishes, so it can
only be multiplication by `i` if the model space is trivial. -/
private theorem subsingleton_of_inTangentCoordinates_eq {x₀ x : M}
    (hj : inTangentCoordinates I I id id (fun x ↦ j.toEndomorphism x) x₀ x =
      Complex.I • ContinuousLinearMap.id ℝ E)
    (hx : x ∉ (chartAt H x₀).source) : Subsingleton E := by
  have hx' : x ∉ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have h (v : E) : v = 0 := by
    have h := DFunLike.congr_fun hj v
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
      ContinuousLinearMap.comp_apply, Trivialization.symmL_apply_of_notMem _ hx', map_zero,
      smul_apply, ContinuousLinearMap.id_apply] at h
    exact (smul_eq_zero.1 h.symm).resolve_left Complex.I_ne_zero
  exact ⟨fun v w ↦ (h v).trans (h w).symm⟩

/-- Where `j` reads as multiplication by `i` in the tangent coordinates at `x₀`, it maps the
inverse tangent coordinates of `v` to those of `i • v`. -/
private theorem toEndomorphism_symmL_of_inTangentCoordinates_eq {x₀ x : M}
    (hj : inTangentCoordinates I I id id (fun x ↦ j.toEndomorphism x) x₀ x =
      Complex.I • ContinuousLinearMap.id ℝ E)
    (hx : x ∈ (chartAt H x₀).source) (v : E) :
    j.toEndomorphism x ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v) =
      (trivializationAt E (TangentSpace I) x₀).symmL ℝ x (Complex.I • v) := by
  have h := DFunLike.congr_fun hj v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at h
  rw [← h, Trivialization.symmL_continuousLinearMapAt]
  rwa [TangentBundle.trivializationAt_baseSet]

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F V] [VectorBundle ℂ F V]

/-- At a point `x` where `j` reads as multiplication by `i` in the tangent coordinates at `x₀`, the
`(0,1)`-part of a one-form read in these coordinates and the trivialization of `V` at `y₀` is the
complex antilinear part of its reading. -/
theorem inCoordinates_zeroOnePart {x₀ x : M} (y₀ : M)
    (hj : inTangentCoordinates I I id id (fun x ↦ j.toEndomorphism x) x₀ x =
      Complex.I • ContinuousLinearMap.id ℝ E)
    (η : TangentSpace I x →L[ℝ] V x) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) F V x₀ x y₀ x (j.zeroOnePart η) =
      ContinuousLinearMap.complexAntilinearPartL
        (ContinuousLinearMap.inCoordinates E (TangentSpace I) F V x₀ x y₀ x η) := by
  by_cases hx : x ∈ (chartAt H x₀).source
  · ext v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.complexAntilinearPartL_apply_apply, zeroOnePart_apply]
    rw [toEndomorphism_symmL_of_inTangentCoordinates_eq hj hx, map_smul, map_add,
      Trivialization.coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt ℝ ℂ, map_smul]
  · have := subsingleton_of_inTangentCoordinates_eq hj hx
    exact Subsingleton.elim _ _

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [IsScalarTower ℝ ℂ F] in
/-- At a point `x` of the base set of the trivialization of `V` at `y₀`, where `j` reads as
multiplication by `i` in the tangent coordinates at `x₀`, a one-form is a `(0,1)`-form exactly when
its reading in these coordinates is complex antilinear. -/
theorem isZeroOneForm_iff_inCoordinates {x₀ x y₀ : M}
    (hj : inTangentCoordinates I I id id (fun x ↦ j.toEndomorphism x) x₀ x =
      Complex.I • ContinuousLinearMap.id ℝ E)
    (hy : x ∈ (trivializationAt F V y₀).baseSet) {η : TangentSpace I x →L[ℝ] V x} :
    j.IsZeroOneForm η ↔ ∀ v,
      ContinuousLinearMap.inCoordinates E (TangentSpace I) F V x₀ x y₀ x η (Complex.I • v) =
        -(Complex.I • ContinuousLinearMap.inCoordinates E (TangentSpace I) F V x₀ x y₀ x η v) := by
  by_cases hx : x ∈ (chartAt H x₀).source
  · have hx' : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    -- The tangent coordinates at `x` are onto and the trivialization of `V` is injective at `x`.
    have hS : Function.Surjective ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x) :=
      fun w ↦ ⟨_, Trivialization.symmL_continuousLinearMapAt _ hx' w⟩
    have hT : Function.Injective ((trivializationAt F V y₀).continuousLinearMapAt ℝ x) :=
      Function.LeftInverse.injective (g := (trivializationAt F V y₀).symmL ℝ x)
        (Trivialization.symmL_continuousLinearMapAt _ hy)
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
    rw [isZeroOneForm_iff, hS.forall]
    refine forall_congr' fun v ↦ ?_
    have hTI (u : V x) : -(Complex.I • (trivializationAt F V y₀).continuousLinearMapAt ℝ x u) =
        (trivializationAt F V y₀).continuousLinearMapAt ℝ x (-(Complex.I • u)) := by
      rw [Trivialization.coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt ℝ ℂ, map_neg,
        map_smul]
    rw [← toEndomorphism_symmL_of_inTangentCoordinates_eq hj hx, hTI, hT.eq_iff]
  · have := subsingleton_of_inTangentCoordinates_eq hj hx
    have : Subsingleton (TangentSpace I x) :=
      (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).injective.subsingleton
    have h0 (w : TangentSpace I x) : w = 0 := Subsingleton.elim w 0
    refine iff_of_true (fun v ↦ ?_) fun v ↦ ?_
    · rw [h0 (j x v), h0 v, map_zero, smul_zero, neg_zero]
    · rw [Subsingleton.elim v 0, smul_zero, map_zero, smul_zero, neg_zero]

end OneForms

end SmoothAlmostComplexStructure

variable [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I ∞ M] (j : SmoothAlmostComplexStructure I M)

/-! ### The term `(∂bar g) ⊗ ξ` in the Leibniz rule -/

namespace SmoothAlmostComplexStructure

/-- The `(0,1)`-part `(∂bar g) ⊗ ξ` of `dg ⊗ ξ`, for a real valued function `g` and a section `ξ` of
a complex vector bundle: `v ↦ ½ (dg v • ξ + dg (j v) • i • ξ)`. -/
def dbarSMulRight (g : M → ℝ) (σ : Π x : M, V x) (x : M) : TangentSpace I x →L[ℝ] V x :=
  (2⁻¹ : ℝ) • ((d% g x).smulRight (σ x) +
    ((d% g x).comp (j.toEndomorphism x)).smulRight (Complex.I • σ x))

variable {j}

theorem dbarSMulRight_apply (g : M → ℝ) (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    j.dbarSMulRight g σ x v =
      (2⁻¹ : ℝ) • (d% g x v • σ x + d% g x (j x v) • Complex.I • σ x) :=
  (rfl)

/-- The term `(∂bar g) ⊗ ξ` vanishes for constant `g`. -/
@[simp]
theorem dbarSMulRight_const (c : ℝ) (σ : Π x : M, V x) (x : M) :
    j.dbarSMulRight (fun _ ↦ c) σ x = 0 := by
  ext v
  simp [dbarSMulRight_apply, mvfderiv_const]

/-- For the complex vector bundle given by a continuous complex structure `K` on a real vector
bundle `W`, the term `(∂bar g) ⊗ ξ` read in `W` is `½ (dg v • ξ + dg (j v) • K ξ)`. -/
theorem _root_.TauCeti.Bundle.ContinuousComplexStructure.fiberEquiv_dbarSMulRight_apply
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {W : M → Type*}
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
    [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
    (K : Bundle.ContinuousComplexStructure F' W) (g : M → ℝ) (ξ : Π x : M, K.Fiber x) (x : M)
    (v : TangentSpace I x) :
    K.fiberEquiv x (j.dbarSMulRight g ξ x v) =
      (2⁻¹ : ℝ) • (d% g x v • K.fiberEquiv x (ξ x) +
        d% g x (j x v) • K x (K.fiberEquiv x (ξ x))) := by
  rw [dbarSMulRight_apply, map_smul, map_add, map_smul, map_smul, K.fiberEquiv_I_smul]

variable [∀ x, IsScalarTower ℝ ℂ (V x)]

/-- The term `(∂bar g) ⊗ ξ` is a `(0,1)`-form: it is the complex antilinear part of `dg ⊗ ξ`. -/
theorem isZeroOneForm_dbarSMulRight (g : M → ℝ) (σ : Π x : M, V x) (x : M) :
    j.IsZeroOneForm (j.dbarSMulRight g σ x) := by
  have h : (j.dbarSMulRight g σ x).toLinearMap = complexAntilinearPart
      (j.toEndomorphism x).toLinearMap (DistribSMul.toLinearMap ℝ (V x) Complex.I)
      ((d% g x).smulRight (σ x)).toLinearMap := by
    ext v
    simp [dbarSMulRight_apply, complexAntilinearPart_apply]
  rw [isZeroOneForm_iff_isComplexAntilinear, h]
  rw [← almostComplexStructureAt_toLinearMap]
  exact isComplexAntilinear_complexAntilinearPart (j.almostComplexStructureAt x).square_neg
    Complex.toLinearMap_I_comp_toLinearMap_I _

variable [∀ x, ContinuousSMul ℂ (V x)]

/-- The key identity of McDuff–Salamon, Exercise C.1.7:
`(∂bar g) ⊗ (i • ξ) = i • ((∂bar g) ⊗ ξ)`. -/
theorem dbarSMulRight_complex_I_smul (g : M → ℝ) (σ : Π x : M, V x) (x : M) :
    j.dbarSMulRight g (Complex.I • σ) x = Complex.I • j.dbarSMulRight g σ x := by
  ext v
  simp only [dbarSMulRight_apply, Pi.smul_apply, smul_apply, smul_add,
    smul_comm Complex.I (_ : ℝ), Complex.I_smul_I_smul, smul_neg]

/-- The `(0,1)`-part of `dg ⊗ ξ` is `(∂bar g) ⊗ ξ`. -/
theorem zeroOnePart_smulRight (g : M → ℝ) (σ : Π x : M, V x) (x : M) :
    j.zeroOnePart ((d% g x).smulRight (σ x)) = j.dbarSMulRight g σ x := by
  ext v
  simp only [zeroOnePart_apply, dbarSMulRight_apply, ContinuousLinearMap.smulRight_apply,
    smul_comm Complex.I (_ : ℝ)]

end SmoothAlmostComplexStructure

open SmoothAlmostComplexStructure

/-! ### Real Cauchy–Riemann operators -/

variable (F) in
/-- An operator `D` from sections of a complex vector bundle `V` to `V`-valued one-forms is a *real
Cauchy–Riemann operator* for the almost complex structure `j` if its values are `(0,1)`-forms, it
is additive on sections differentiable at a point, and it satisfies the Leibniz rule
`D (g • ξ) = g • D ξ + (∂bar g) ⊗ ξ` for real valued `g` differentiable at that point
(McDuff–Salamon, Definition C.1.5). -/
structure IsRealCauchyRiemannOperator
    (D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x) : Prop where
  isZeroOneForm (σ : Π x : M, V x) (x : M) : j.IsZeroOneForm (D σ x)
  add {σ σ' : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x) :
    D (σ + σ') x = D σ x + D σ' x
  leibniz {σ : Π x : M, V x} {g : M → ℝ} {x : M} (hσ : MDiffAt (T% σ) x) (hg : MDiffAt g x) :
    D (g • σ) x = g x • D σ x + j.dbarSMulRight g σ x

namespace IsRealCauchyRiemannOperator

variable {j} {D D' : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

/-- A real Cauchy–Riemann operator is real linear on sections differentiable at a point. -/
theorem smul_const (hD : IsRealCauchyRiemannOperator F j D) (a : ℝ) {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) : D (a • σ) x = a • D σ x := by
  have h := hD.leibniz (g := fun _ ↦ a) hσ mdifferentiableAt_const
  rw [dbarSMulRight_const, add_zero] at h
  exact h

theorem neg (hD : IsRealCauchyRiemannOperator F j D) {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) : D (-σ) x = -D σ x := by
  simpa using hD.smul_const (-1) hσ

theorem sub [VectorBundle ℝ F V] (hD : IsRealCauchyRiemannOperator F j D)
    {σ σ' : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x) :
    D (σ - σ') x = D σ x - D σ' x := by
  rw [sub_eq_add_neg, hD.add hσ (mdifferentiableAt_neg_section hσ'), hD.neg hσ', sub_eq_add_neg]

/-- A real Cauchy–Riemann operator which commutes with multiplication by `i` is complex linear. -/
theorem isComplexLinearOperator [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    (hD : IsRealCauchyRiemannOperator F j D)
    (hI : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x →
      D (Complex.I • σ) x = Complex.I • D σ x) :
    IsComplexLinearOperator F D where
  add := hD.add
  smul_const := hD.smul_const
  complex_I_smul := @hI

/-! ### Locality -/

/-- **Locality.** At `x`, a real Cauchy–Riemann operator only sees the germ of a section
differentiable at `x`. -/
theorem apply_eq_of_eventuallyEq (hD : IsRealCauchyRiemannOperator F j D)
    {σ σ' : Π x : M, V x} {x : M} (hσ' : MDiffAt (T% σ') x) (h : ∀ᶠ y in 𝓝 x, σ y = σ' y) :
    D σ x = D σ' x := by
  -- As in Mathlib's `IsCovariantDerivativeOn.congr_of_eqOn` and Tau Ceti's
  -- `IsCovariantDerivativeOn.congr_of_eventuallyEq_of_mem`, multiplying both sections by
  -- the same indicator makes them agree everywhere.
  -- Their Leibniz correction terms agree because the sections agree at `x`.
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp h
  let g : M → ℝ := U.indicator 1
  have hg : g =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hUo.mem_nhds hxU] with y hy
    simp [g, hy]
  have hgx : MDiffAt g x := mdifferentiableAt_const.congr_of_eventuallyEq hg
  have hσ : MDiffAt (T% σ) x :=
    hσ'.congr_of_eventuallyEq (h.mono fun y hy ↦ by simp [hy])
  have hmul : g • σ = g • σ' := by
    ext y
    by_cases hy : y ∈ U
    · simp [hU y hy]
    · simp [g, hy]
  have hterm : j.dbarSMulRight g σ x = j.dbarSMulRight g σ' x := by
    ext v
    rw [dbarSMulRight_apply, dbarSMulRight_apply, hU x hxU]
  have heq := congrArg (fun τ ↦ D τ x) hmul
  simpa only [hD.leibniz hσ hgx, hD.leibniz hσ' hgx, hg.self_of_nhds, one_smul, hterm,
    add_left_inj] using heq

/-- **Locality.** A real Cauchy–Riemann operator vanishes off the closure of the nonzero locus of
the section. -/
theorem apply_eq_zero_of_notMem_closure [VectorBundle ℝ F V]
    (hD : IsRealCauchyRiemannOperator F j D) {σ : Π x : M, V x} {x : M}
    (hx : x ∉ closure {y | σ y ≠ 0}) : D σ x = 0 := by
  have hev : ∀ᶠ y in 𝓝 x, σ y = (0 : Π y : M, V y) y := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact Bundle.apply_eq_zero_of_notMem_closure hy
  have h0 : MDiffAt (T% (0 : Π y : M, V y)) x := mdifferentiableAt_zeroSection ..
  rw [hD.apply_eq_of_eventuallyEq h0 hev]
  simpa using hD.smul_const 0 h0

/-! ### Zeroth-order terms -/

/-- Adding a zeroth-order term `α`, a `(0,1)`-form with values in the real endomorphisms of `V`, to
a real Cauchy–Riemann operator gives a real Cauchy–Riemann operator. -/
theorem add_zeroOrder (hD : IsRealCauchyRiemannOperator F j D)
    (α : Π x : M, V x →L[ℝ] TangentSpace I x →L[ℝ] V x)
    (hα : ∀ x e, j.IsZeroOneForm (α x e)) :
    IsRealCauchyRiemannOperator F j fun σ x ↦ D σ x + α x (σ x) where
  isZeroOneForm σ x v := by
    simp only [add_apply, hD.isZeroOneForm σ x v, hα x (σ x) v, smul_add, neg_add]
  add hσ hσ' := by
    simp only [hD.add hσ hσ', Pi.add_apply, map_add]
    abel
  leibniz hσ hg := by
    simp only [hD.leibniz hσ hg, Pi.smul_apply', map_smul, smul_add]
    abel

/-- The difference of two real Cauchy–Riemann operators is tensorial. -/
theorem tensorialAt_sub (hD : IsRealCauchyRiemannOperator F j D)
    (hD' : IsRealCauchyRiemannOperator F j D') (x : M) :
    TensorialAt I F (fun σ ↦ D σ x - D' σ x) x where
  smul hg hσ := by
    simp only [hD.leibniz hσ hg, hD'.leibniz hσ hg, smul_sub]
    abel
  add hσ hσ' := by
    simp only [hD.add hσ hσ', hD'.add hσ hσ']
    abel

section Difference

variable [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

/-- The difference of two real Cauchy–Riemann operators, a zeroth-order term: a one-form with
values in the real endomorphisms of `V`, with `D ξ - D' ξ = α (ξ x)`
(`TauCeti.IsRealCauchyRiemannOperator.difference_apply`). -/
def difference (hD : IsRealCauchyRiemannOperator F j D) (hD' : IsRealCauchyRiemannOperator F j D')
    (x : M) : V x →L[ℝ] TangentSpace I x →L[ℝ] V x :=
  TensorialAt.mkHom _ x (tensorialAt_sub hD hD' x)

/-- Two real Cauchy–Riemann operators differ by the zeroth-order term `difference`. -/
theorem difference_apply (hD : IsRealCauchyRiemannOperator F j D)
    (hD' : IsRealCauchyRiemannOperator F j D') {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) : hD.difference hD' x (σ x) = D σ x - D' σ x :=
  TensorialAt.mkHom_apply (tensorialAt_sub hD hD' x) hσ

/-- The difference of two real Cauchy–Riemann operators takes values in `(0,1)`-forms. -/
theorem isZeroOneForm_difference (hD : IsRealCauchyRiemannOperator F j D)
    (hD' : IsRealCauchyRiemannOperator F j D') (x : M) (e : V x) :
    j.IsZeroOneForm (hD.difference hD' x e) := by
  intro v
  rw [difference, TensorialAt.mkHom_apply_eq_extend]
  simp only [sub_apply, hD.isZeroOneForm _ x v, hD'.isZeroOneForm _ x v, smul_sub, neg_sub_neg,
    neg_sub]

/-- A real Cauchy–Riemann operator is the sum of another one and their difference. -/
theorem eq_add_difference (hD : IsRealCauchyRiemannOperator F j D)
    (hD' : IsRealCauchyRiemannOperator F j D') {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) : D σ x = D' σ x + hD.difference hD' x (σ x) := by
  rw [hD.difference_apply hD' hσ, add_sub_cancel]

end Difference

/-! ### The complex linear and antilinear parts (McDuff–Salamon, Exercise C.1.7) -/

section ComplexPart

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [NormedSpace ℂ F] [VectorBundle ℂ F V]

/-- **Complex Leibniz rule.** A complex linear real Cauchy–Riemann operator satisfies
`D (f • ξ) = f • D ξ + (∂bar f) ⊗ ξ` for complex valued `f`, where `(∂bar f) ⊗ ξ` is the
`(0,1)`-part of `df ⊗ ξ`. -/
theorem leibniz_complex (hD : IsRealCauchyRiemannOperator F j D)
    (hDℂ : IsComplexLinearOperator F D) {σ : Π x : M, V x} {f : M → ℂ} {x : M}
    (hσ : MDiffAt (T% σ) x) (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) :
    D (f • σ) x = f x • D σ x + j.zeroOnePart ((d% f x).smulRight (σ x)) := by
  have : VectorBundle ℝ F V := VectorBundle.restrictScalars ℝ ℂ F V
  set a : M → ℝ := Complex.reCLM ∘ f
  set b : M → ℝ := Complex.imCLM ∘ f
  have ha : MDiffAt a x := Complex.reCLM.differentiableAt.comp_mdifferentiableAt hf
  have hb : MDiffAt b x := Complex.imCLM.differentiableAt.comp_mdifferentiableAt hf
  have hda (v : TangentSpace I x) : d% a x v = (d% f x v).re :=
    Complex.reCLM.mvfderiv_comp_apply hf v
  have hdb (v : TangentSpace I x) : d% b x v = (d% f x v).im :=
    Complex.imCLM.mvfderiv_comp_apply hf v
  have hIσ := hσ.const_smul_section Complex.I
  have hsplit : f • σ = a • σ + b • (Complex.I • σ) :=
    Complex.smul_eq_reCLM_comp_smul_add_imCLM_comp_smul_I_smul f σ
  have hdf : (d% f x).smulRight (σ x) =
      (d% a x).smulRight (σ x) + Complex.I • (d% b x).smulRight (σ x) := by
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hda, hdb,
      smul_comm Complex.I (_ : ℝ), Complex.re_smul_add_im_smul]
  rw [hsplit, hdf]
  simp only [hD.add (ha.smul_section hσ) (hb.smul_section hIσ), hD.leibniz hσ ha,
    hD.leibniz hIσ hb, hDℂ.complex_I_smul hσ, dbarSMulRight_complex_I_smul,
    zeroOnePart_add, zeroOnePart_complex_smul, zeroOnePart_smulRight]
  rw [add_add_add_comm]
  simp only [a, b, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.re_smul_add_im_smul]

/-- The complex linear part of a real Cauchy–Riemann operator is a real Cauchy–Riemann
operator. -/
theorem isRealCauchyRiemannOperator_sectionComplexLinearPart
    (hD : IsRealCauchyRiemannOperator F j D) :
    IsRealCauchyRiemannOperator F j (sectionComplexLinearPart D) where
  isZeroOneForm σ x v := by
    simp only [sectionComplexLinearPart_apply, smul_apply, sub_apply, hD.isZeroOneForm σ x v,
      hD.isZeroOneForm (Complex.I • σ) x v, smul_neg, smul_sub, smul_comm Complex.I (2⁻¹ : ℝ)]
    abel
  add {σ σ' x} hσ hσ' := by
    have hIσ := hσ.const_smul_section Complex.I
    have hIσ' := hσ'.const_smul_section Complex.I
    simp only [sectionComplexLinearPart_apply, smul_add, hD.add hσ hσ', hD.add hIσ hIσ']
    module
  leibniz {σ g x} hσ hg := by
    have hIσ := hσ.const_smul_section Complex.I
    have hcomm : Complex.I • (g • σ) = g • (Complex.I • σ) := by
      ext y
      exact smul_comm Complex.I (g y) (σ y)
    simp only [sectionComplexLinearPart_apply, hcomm, hD.leibniz hσ hg, hD.leibniz hIσ hg,
      dbarSMulRight_complex_I_smul, smul_add, Complex.I_smul_I_smul, smul_comm Complex.I (g x)]
    module

/-- The complex linear part of a real Cauchy–Riemann operator is complex linear. -/
theorem isComplexLinearOperator_sectionComplexLinearPart (hD : IsRealCauchyRiemannOperator F j D) :
    IsComplexLinearOperator F (sectionComplexLinearPart D) := by
  refine hD.isRealCauchyRiemannOperator_sectionComplexLinearPart.isComplexLinearOperator ?_
  intro σ x hσ
  simp only [sectionComplexLinearPart_apply, hD.neg hσ, smul_sub, smul_neg,
    smul_comm Complex.I (2⁻¹ : ℝ), Complex.I_smul_I_smul]
  module

variable [VectorBundle ℝ F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

/-- The antilinear part `A = D - D^ℂ` of a real Cauchy–Riemann operator, a zeroth-order term:
`A (ξ x) = ½ (D ξ + i • D (i • ξ))` (`TauCeti.IsRealCauchyRiemannOperator.antilinearPart_apply`).
-/
def antilinearPart (hD : IsRealCauchyRiemannOperator F j D) (x : M) :
    V x →L[ℝ] TangentSpace I x →L[ℝ] V x :=
  hD.difference hD.isRealCauchyRiemannOperator_sectionComplexLinearPart x

/-- The antilinear part of a real Cauchy–Riemann operator is its difference with its complex
linear part. -/
theorem antilinearPart_eq_difference (hD : IsRealCauchyRiemannOperator F j D) :
    hD.antilinearPart = hD.difference hD.isRealCauchyRiemannOperator_sectionComplexLinearPart :=
  (rfl)

theorem antilinearPart_apply (hD : IsRealCauchyRiemannOperator F j D) {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) :
    hD.antilinearPart x (σ x) = (2⁻¹ : ℝ) • (D σ x + Complex.I • D (Complex.I • σ) x) := by
  rw [antilinearPart, difference_apply _ _ hσ, sectionComplexLinearPart_apply]
  module

/-- A real Cauchy–Riemann operator is the sum of its complex linear part and its antilinear
part. -/
theorem sectionComplexLinearPart_add_antilinearPart (hD : IsRealCauchyRiemannOperator F j D)
    {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x) :
    sectionComplexLinearPart D σ x + hD.antilinearPart x (σ x) = D σ x :=
  (hD.eq_add_difference hD.isRealCauchyRiemannOperator_sectionComplexLinearPart hσ).symm

/-- The antilinear part of a real Cauchy–Riemann operator takes values in `(0,1)`-forms. -/
theorem isZeroOneForm_antilinearPart (hD : IsRealCauchyRiemannOperator F j D) (x : M) (e : V x) :
    j.IsZeroOneForm (hD.antilinearPart x e) :=
  hD.isZeroOneForm_difference _ x e

/-- The antilinear part of a real Cauchy–Riemann operator is complex antilinear on `V`. -/
theorem antilinearPart_complex_I_smul (hD : IsRealCauchyRiemannOperator F j D) (x : M) (e : V x) :
    hD.antilinearPart x (Complex.I • e) = -(Complex.I • hD.antilinearPart x e) := by
  have hσ := mdifferentiableAt_extend I F e
  have hIσ := hσ.const_smul_section Complex.I
  have h₁ := hD.antilinearPart_apply hIσ
  have h₂ := hD.antilinearPart_apply hσ
  simp only [Pi.smul_apply, extend_apply_self] at h₁ h₂
  rw [h₁, h₂, Complex.I_smul_I_smul, hD.neg hσ]
  simp only [smul_add, smul_neg, smul_comm Complex.I (2⁻¹ : ℝ), Complex.I_smul_I_smul]
  module

/-- **Complex linearity can be tested on `C¹` sections.** A real Cauchy–Riemann operator which at
every point `x` commutes with multiplication by `i` on the sections that are `C¹` near `x` is
complex linear: it then commutes with `i` also on sections that are only differentiable at `x`,
because its antilinear part is of order zero. -/
theorem isComplexLinearOperator_of_contMDiffAt (hD : IsRealCauchyRiemannOperator F j D)
    (hI : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, (∀ᶠ y in 𝓝 x, CMDiffAt 1 (T% σ) y) →
      D (Complex.I • σ) x = Complex.I • D σ x) :
    IsComplexLinearOperator F D := by
  refine hD.isComplexLinearOperator fun σ x hσ ↦ ?_
  -- Compute the antilinear part at `σ x` on a section `C¹` near `x`.
  obtain ⟨U, hU, hτU⟩ := exists_contMDiffOn_extend (k := 1) I F (σ x)
  have hτ : ∀ᶠ y in 𝓝 x, CMDiffAt 1 (T% (extend F (σ x))) y := by
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy
    exact hτU.contMDiffAt hy
  have h₀ : hD.antilinearPart x (σ x) = 0 := by
    have h := hD.antilinearPart_apply (hτ.self_of_nhds.mdifferentiableAt one_ne_zero)
    rwa [hI hτ, Complex.I_smul_I_smul, add_neg_cancel, smul_zero, extend_apply_self] at h
  -- So `D σ + i • D (i • σ) = 0` at `x`; multiply by `i`.
  have h := (hD.antilinearPart_apply hσ).symm.trans h₀
  have h' := congrArg (Complex.I • ·) ((smul_eq_zero_iff_right (by norm_num)).1 h)
  simp only [smul_add, Complex.I_smul_I_smul, smul_zero] at h'
  exact (add_neg_eq_zero.1 h').symm

/-- Uniqueness of the antilinear part (McDuff–Salamon, Exercise C.1.7): if a real Cauchy–Riemann
operator is the sum of a complex linear operator and a complex antilinear zeroth-order term, then
that term is its antilinear part. -/
theorem antilinearPart_eq_of_eq_add (hD : IsRealCauchyRiemannOperator F j D)
    {D₀ : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
    (hD₀ : IsComplexLinearOperator F D₀) (α : Π x : M, V x →L[ℝ] TangentSpace I x →L[ℝ] V x)
    (hα : ∀ x e, α x (Complex.I • e) = -(Complex.I • α x e))
    (hDeq : ∀ ⦃σ : Π x : M, V x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → D σ x = D₀ σ x + α x (σ x))
    (x : M) : hD.antilinearPart x = α x := by
  ext e : 1
  have hσ := mdifferentiableAt_extend I F e
  have h := hD.sectionComplexLinearPart_add_antilinearPart hσ
  rw [sectionComplexLinearPart_eq_of_eq_add hD₀ α hα hDeq hσ, hDeq hσ, add_right_inj,
    extend_apply_self] at h
  exact h

end ComplexPart

end IsRealCauchyRiemannOperator

end Manifold

/-! ### `(0,1)`-forms on complex curves -/

section Curve

open Set
open scoped TauCeti.ComplexManifold
open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)]

/-- On a complex curve, the almost complex structure is multiplication by `i` on every tangent
space `ℂ`, so a one-form is a `(0,1)`-form exactly when `η (i • v) = -(i • η v)` for all `v`. -/
theorem SmoothAlmostComplexStructure.isZeroOneForm_ofComplexManifold_iff {x : M}
    {η : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x} :
    (ofComplexManifold ℂ M).IsZeroOneForm η ↔ ∀ v : ℂ, η (Complex.I • v) = -(Complex.I • η v) :=
  isZeroOneForm_iff.trans (forall_congr' fun v ↦ by rw [ofComplexManifold_apply_tangentSpace])

/-- On a complex curve, the almost complex structure is multiplication by `i` on every tangent
space `ℂ`, so the `(0,1)`-part of an `F`-valued one-form is its complex antilinear part
`ContinuousLinearMap.complexAntilinearPartL`, at every point. -/
theorem SmoothAlmostComplexStructure.zeroOnePart_ofComplexManifold {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {x : M}
    (η : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Bundle.Trivial M F x) :
    (ofComplexManifold ℂ M).zeroOnePart η =
      ContinuousLinearMap.complexAntilinearPartL (E := ℂ) (F := F) η := by
  ext v
  rw [zeroOnePart_apply, ofComplexManifold_apply_tangentSpace]
  exact (ContinuousLinearMap.complexAntilinearPartL_apply_apply (E := ℂ) (F := F) η v).symm

namespace SmoothAlmostComplexStructure.IsZeroOneForm

/-- On a complex curve, a nonzero `(0,1)`-form on a tangent plane `ℂ` vanishes only at `0`. -/
theorem apply_ne_zero {x : M} {η : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : (ofComplexManifold ℂ M).IsZeroOneForm η) (hη₀ : η ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    η w ≠ 0 := by
  intro h
  have hi : η (Complex.I • w) = 0 := by
    rw [isZeroOneForm_ofComplexManifold_iff.mp hη, h, smul_zero, neg_zero]
  -- Read the tangent plane as `ℂ` and expand in the real basis `w, i • w`.
  let L : ℂ →L[ℝ] V x := η
  have hL (v : ℂ) : L v = 0 := by
    have hv : (v / w).re • w + (v / w).im • (Complex.I • w) = v := by
      rw [Complex.re_smul_add_im_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
    rw [← hv, map_add, map_smul, map_smul, show L w = 0 from h,
      show L (Complex.I • w) = 0 from hi, smul_zero, smul_zero, add_zero]
  exact hη₀ (ContinuousLinearMap.ext fun v ↦ hL v)

/-- On a complex curve, a `(0,1)`-form vanishes exactly when it vanishes on the nonzero
coordinate vector `dφ⁻¹ 1`. -/
theorem eq_zero_iff_apply_mfderivWithin_extChartAt_symm_one
    {x₀ : M} {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).target)
    {η : TangentSpace 𝓘(ℝ, ℂ) ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) →L[ℝ]
      V ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z)}
    (hη : (ofComplexManifold ℂ M).IsZeroOneForm η) :
    η = 0 ↔ η (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀).symm
      (range 𝓘(ℝ, ℂ)) z (1 : ℂ)) = 0 := by
  constructor
  · rintro rfl
    exact zero_apply _
  · contrapose!
    intro hη₀
    apply hη.apply_ne_zero hη₀
    obtain ⟨e, he⟩ := isInvertible_mfderivWithin_extChartAt_symm hz
    rw [← he, ContinuousLinearEquiv.coe_coe]
    exact e.map_ne_zero_iff.2 (one_ne_zero : (1 : ℂ) ≠ 0)

variable [∀ x, IsScalarTower ℝ ℂ (V x)]

/-- On a complex curve, a `(0,1)`-form on a tangent plane `ℂ` is conjugate linear:
`η (c * v) = conj c • η v`. -/
theorem apply_mul {x : M} {η : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : (ofComplexManifold ℂ M).IsZeroOneForm η) (c v : ℂ) :
    η (c * v) = starRingEnd ℂ c • η v :=
  -- Read `η` as a map out of `ℂ` with its own real structure.
  (η.comp (ContinuousLinearMap.id ℝ ℂ)).toLinearMap.map_smul_eq_conj_smul_of_map_I_smul
    (isZeroOneForm_ofComplexManifold_iff.1 hη) c v

/-- On a complex curve, a `(0,1)`-form on a tangent plane `ℂ` is determined by its value at `1`:
on `w` it is `conj w` times that value. -/
theorem apply_eq_conj_smul {x : M} {η : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : (ofComplexManifold ℂ M).IsZeroOneForm η) (w : ℂ) :
    η w = starRingEnd ℂ w • η (1 : ℂ) := by
  simpa only [mul_one] using hη.apply_mul w 1

/-- On a complex curve, a `(0,1)`-form at the point `φ⁻¹ z` of the chart `φ` at `x₀` is determined
by its value on the coordinate vector `∂/∂x = dφ⁻¹ 1`: on `dφ⁻¹ w` it is `conj w` times that
value. -/
theorem apply_mfderivWithin_extChartAt_symm {x₀ : M}
    {z : ℂ} (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).target)
    {η : TangentSpace 𝓘(ℝ, ℂ) ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z) →L[ℝ]
      V ((extChartAt 𝓘(ℝ, ℂ) x₀).symm z)}
    (hη : (ofComplexManifold ℂ M).IsZeroOneForm η) (w : ℂ) :
    η (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀).symm (range 𝓘(ℝ, ℂ)) z w) =
      starRingEnd ℂ w • η (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀).symm
        (range 𝓘(ℝ, ℂ)) z (1 : ℂ)) := by
  -- `dφ⁻¹`, read as a map `ℂ → ℂ`, is complex linear, so `dφ⁻¹ w = w • dφ⁻¹ 1`, and `η` is
  -- conjugate linear.
  set L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℂ).comp
    (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀).symm (range 𝓘(ℝ, ℂ)) z)
  have hLI : L Complex.I = Complex.I • L 1 :=
    (ofComplexManifold_apply_mfderivWithin_extChartAt_symm_one hz).symm.trans
      (toEndomorphism_ofComplexManifold_apply _ _)
  have hL : L w = w * L 1 := by
    rw [show L w = w.re • L 1 + w.im • L Complex.I from
      L.toLinearMap.apply_eq_re_smul_one_add_im_smul_I w, hLI, Complex.re_smul_add_im_smul,
      smul_eq_mul]
  exact (congrArg η hL).trans (hη.apply_mul w _)

end SmoothAlmostComplexStructure.IsZeroOneForm

end Curve

end TauCeti
