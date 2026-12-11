/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.SymplecticTransport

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
* `TauCeti.stdSymplecticFormL2_apply_productL2`: `ω₀(·, J₀ ·)` is the inner product.
* `TauCeti.zeroSectionL2` and `TauCeti.isIsotropic_zeroSectionL2`: the zero section of
  `WithLp 2 (V × V)` is isotropic.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The standard symplectic form `ω₀((x₁, y₁), (x₂, y₂)) = ⟪x₁, y₂⟫ - ⟪y₁, x₂⟫`, on the Euclidean
product `WithLp 2 (V × V)`. -/
@[expose] noncomputable def stdSymplecticFormL2 : SymplecticForm (WithLp 2 (V × V)) :=
  stdSymplecticForm.transport (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toLinearEquiv

variable (V) in
/-- The standard complex structure `(x, y) ↦ (-y, x)`, on the Euclidean product
`WithLp 2 (V × V)`. -/
@[expose] noncomputable def AlmostComplexStructure.productL2 :
    AlmostComplexStructure (WithLp 2 (V × V)) :=
  (AlmostComplexStructure.product V).transport
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.toLinearEquiv

variable (V) in
/-- The zero section `{(x, 0)}` of the Euclidean product `WithLp 2 (V × V)`. -/
noncomputable def zeroSectionL2 : Submodule ℝ (WithLp 2 (V × V)) :=
  LinearMap.ker (WithLp.sndₗ 2 ℝ V V)

theorem mem_zeroSectionL2 {x : WithLp 2 (V × V)} : x ∈ zeroSectionL2 V ↔ x.snd = 0 :=
  LinearMap.mem_ker

/-- On the Euclidean product, `ω₀(·, J₀ ·)` is the inner product. -/
theorem stdSymplecticFormL2_apply_productL2 (v w : WithLp 2 (V × V)) :
    stdSymplecticFormL2 v (AlmostComplexStructure.productL2 V w) = ⟪v, w⟫ := by
  simp [stdSymplecticFormL2, AlmostComplexStructure.productL2, WithLp.prod_inner_apply]

/-- The zero section of the Euclidean product is isotropic for the standard symplectic form. -/
theorem isIsotropic_zeroSectionL2 : stdSymplecticFormL2.IsIsotropic (zeroSectionL2 V) :=
  SymplecticForm.isIsotropic_iff.2 fun x hx y hy ↦ by
    rw [mem_zeroSectionL2] at hx hy
    simp [stdSymplecticFormL2, hx, hy]

end TauCeti
