/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# The standard symplectic structure on the Euclidean product

For a real inner product space `V`, the product `V × V` carries the supremum norm, for which
`ω₀(·, J₀ ·)` is not the inner product. This file transports the standard symplectic form
`ω₀((x₁, y₁), (x₂, y₂)) = ⟪x₁, y₂⟫ - ⟪y₁, x₂⟫` and the standard complex structure
`J₀ (x, y) = (-y, x)` along the identity map to the Euclidean product `WithLp 2 (V × V)`. There
`ω₀(·, J₀ ·)` is the inner product, and the zero section `{y = 0}` is isotropic, so the results on
symplectic vector spaces whose inner product is the metric `ω(·, J ·)` apply to it.

## Main declarations

* `TauCeti.stdSymplecticFormL2`, `TauCeti.AlmostComplexStructure.productL2`: the standard
  symplectic form and complex structure on `WithLp 2 (V × V)`.
* `TauCeti.stdSymplecticFormL2_apply`, `TauCeti.AlmostComplexStructure.productL2_apply`: their
  coordinate formulas.
* `TauCeti.stdSymplecticFormL2_apply_productL2`: `ω₀(·, J₀ ·)` is the inner product.
* `TauCeti.zeroSectionL2` and `TauCeti.isIsotropic_zeroSectionL2`: the zero section of
  `WithLp 2 (V × V)` is isotropic.
* `TauCeti.AlmostComplexStructure.productL2_mem_orthogonal_zeroSectionL2`,
  `TauCeti.AlmostComplexStructure.productL2_mem_zeroSectionL2`: `J₀` exchanges the zero section
  and its orthogonal complement.
* `TauCeti.stdPrimitiveL2`: the primitive `(x, y) ↦ -⟪y, dx⟫` of the standard symplectic form,
  which vanishes along the zero section (`TauCeti.stdPrimitiveL2_eq_zero`) and whose exterior
  derivative is the standard symplectic form (`TauCeti.extDeriv_stdPrimitiveL2_apply_pair`).
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V]

section

variable [InnerProductSpace ℝ V]

/-- The standard symplectic form `ω₀((x₁, y₁), (x₂, y₂)) = ⟪x₁, y₂⟫ - ⟪y₁, x₂⟫`, on the Euclidean
product `WithLp 2 (V × V)`. -/
noncomputable def stdSymplecticFormL2 : SymplecticForm (WithLp 2 (V × V)) :=
  stdSymplecticForm.transport (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toLinearEquiv

/-- The standard symplectic form on the Euclidean product is the transport of the standard
symplectic form on `V × V` along the identity map. -/
theorem stdSymplecticFormL2_eq_transport :
    (stdSymplecticFormL2 : SymplecticForm (WithLp 2 (V × V))) =
      stdSymplecticForm.transport (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toLinearEquiv :=
  (rfl)

/-- The coordinate formula for the standard symplectic form on the Euclidean product. -/
@[simp]
theorem stdSymplecticFormL2_apply (v w : WithLp 2 (V × V)) :
    stdSymplecticFormL2 v w = ⟪v.fst, w.snd⟫ - ⟪v.snd, w.fst⟫ := by
  simp [stdSymplecticFormL2]

end

section

variable [NormedSpace ℝ V]

variable (V) in
/-- The standard complex structure `(x, y) ↦ (-y, x)`, on the ℓ² product of a real
normed space with itself. -/
noncomputable def AlmostComplexStructure.productL2 :
    AlmostComplexStructure (WithLp 2 (V × V)) :=
  (AlmostComplexStructure.product V).transport
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toLinearEquiv

variable (V) in
/-- The standard complex structure on the ℓ² product is the transport of the product
structure on `V × V` along the identity map. -/
theorem AlmostComplexStructure.productL2_eq_transport :
    AlmostComplexStructure.productL2 V = (AlmostComplexStructure.product V).transport
      (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toLinearEquiv :=
  (rfl)

/-- The coordinate formula `J₀ (x, y) = (-y, x)` for the standard complex structure on the
ℓ² product. -/
@[simp]
theorem AlmostComplexStructure.productL2_apply (a : WithLp 2 (V × V)) :
    AlmostComplexStructure.productL2 V a = WithLp.toLp 2 (-a.snd, a.fst) := by
  simp [AlmostComplexStructure.productL2]

end

variable [InnerProductSpace ℝ V]

variable (V) in
/-- The zero section `{(x, 0)}` of the Euclidean product `WithLp 2 (V × V)`. -/
noncomputable def zeroSectionL2 : Submodule ℝ (WithLp 2 (V × V)) :=
  LinearMap.ker (WithLp.sndₗ 2 ℝ V V)

@[simp]
theorem mem_zeroSectionL2 {x : WithLp 2 (V × V)} : x ∈ zeroSectionL2 V ↔ x.snd = 0 :=
  LinearMap.mem_ker

/-- The orthogonal complement of the zero section is the fibre `{(0, y)}`. -/
@[simp]
theorem mem_orthogonal_zeroSectionL2 {x : WithLp 2 (V × V)} :
    x ∈ (zeroSectionL2 V)ᗮ ↔ x.fst = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · simpa [WithLp.prod_inner_apply] using Submodule.inner_right_of_mem_orthogonal
      (u := WithLp.toLp 2 (x.fst, 0)) (by simp) hx
  · simp_all [WithLp.prod_inner_apply]

/-- On the Euclidean product, `ω₀(·, J₀ ·)` is the inner product. -/
theorem stdSymplecticFormL2_apply_productL2 (v w : WithLp 2 (V × V)) :
    stdSymplecticFormL2 v (AlmostComplexStructure.productL2 V w) = ⟪v, w⟫ := by
  simp [WithLp.prod_inner_apply]

/-- The zero section of the Euclidean product is isotropic for the standard symplectic form. -/
theorem isIsotropic_zeroSectionL2 : stdSymplecticFormL2.IsIsotropic (zeroSectionL2 V) :=
  SymplecticForm.isIsotropic_iff.2 fun x hx y hy ↦ by
    rw [mem_zeroSectionL2] at hx hy
    simp [hx, hy]

/-- The standard complex structure sends the zero section into its orthogonal complement. -/
theorem AlmostComplexStructure.productL2_mem_orthogonal_zeroSectionL2 {x : WithLp 2 (V × V)}
    (hx : x ∈ zeroSectionL2 V) : AlmostComplexStructure.productL2 V x ∈ (zeroSectionL2 V)ᗮ := by
  simpa using hx

/-- The standard complex structure sends the orthogonal complement of the zero section into the
zero section. -/
theorem AlmostComplexStructure.productL2_mem_zeroSectionL2 {x : WithLp 2 (V × V)}
    (hx : x ∈ (zeroSectionL2 V)ᗮ) : AlmostComplexStructure.productL2 V x ∈ zeroSectionL2 V := by
  simpa using hx

variable (V) in
/-- The standard primitive `(x, y) ↦ -⟪y, dx⟫` of the standard symplectic form on the Euclidean
product `WithLp 2 (V × V)`, as a covector field which is a continuous linear function of the base
point. It vanishes along the zero section, and its exterior derivative is
`TauCeti.stdSymplecticFormL2`. It is the coordinate formula of the normal primitive
`TauCeti.IsMaximalTotallyReal.normalPrimitive` of the zero section for the product structure. -/
noncomputable def stdPrimitiveL2 : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) →L[ℝ] ℝ :=
  -((innerSL ℝ).bilinearComp (WithLp.sndL 2 ℝ V V) (WithLp.fstL 2 ℝ V V))

/-- The coordinate formula for the standard primitive. -/
@[simp]
theorem stdPrimitiveL2_apply (a b : WithLp 2 (V × V)) :
    stdPrimitiveL2 V a b = -⟪a.snd, b.fst⟫ := by
  simp [stdPrimitiveL2]

/-- The standard primitive vanishes along the zero section. -/
theorem stdPrimitiveL2_eq_zero {a : WithLp 2 (V × V)} (ha : a ∈ zeroSectionL2 V) :
    stdPrimitiveL2 V a = 0 := by
  ext b
  simp_all

/-- The exterior derivative of the standard primitive is the standard symplectic form. -/
theorem extDeriv_stdPrimitiveL2_apply_pair (p v w : WithLp 2 (V × V)) :
    extDeriv (fun q ↦ ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (stdPrimitiveL2 V q))
      p ![v, w] = stdSymplecticFormL2 v w := by
  rw [extDeriv_ofSubsingletonLIE_apply_pair, (stdPrimitiveL2 V).fderiv]
  simp [real_inner_comm v.fst]
  ring

end TauCeti
