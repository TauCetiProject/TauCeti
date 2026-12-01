/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FixedField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# The fixed field of the coefficient action on a Weierstrass function field

For a Galois extension `K/F`, the functions on `W_K` fixed by every coefficient automorphism are
exactly the functions defined over `F`. This applies to infinite Galois extensions, including the
separable closure over an imperfect field. Neither ellipticity nor perfectness is required.

The basis `{1, y}` over `K(x)` separates a function into two rational functions; coefficient
automorphisms act on those two coefficients and fix the basis. This supplies the fixed-field
calculation needed to descend equivariant function-field maps.
`WeierstrassCurve.mem_range_functionFieldMap_iff_fixed` specializes
`WeierstrassCurve.mem_range_functionFieldMap_of_forall_fixed` to the Galois group using
Mathlib's fixed-field theorem `InfiniteGalois.mem_range_algebraMap_iff_fixed`. To use
the general coefficient-map formulas with a Galois action, rewrite its evaluation with
`RingHom.congr_fun (W.functionFieldMapBaseChange_eq_galoisAction σ)` in reverse.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2 and III.6.
-/

public section

open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : WeierstrassCurve F)

/-- The functions fixed by every coefficient automorphism of a Galois extension are exactly the
images of ground-field functions. This holds for infinite extensions as well. -/
theorem mem_range_functionFieldMap_iff_fixed [IsGalois F K]
    (z : (W⁄K).toAffine.FunctionField) :
    z ∈ Set.range (Affine.FunctionField.map W.toAffine (algebraMap F K)) ↔
      ∀ σ : K ≃ₐ[F] K, functionFieldGaloisAction W σ z = z := by
  constructor
  · rintro ⟨w, rfl⟩ σ
    exact functionFieldGaloisAction_map_algebraMap W σ w
  · intro hz
    apply W.mem_range_functionFieldMap_of_forall_fixed
      (S := Set.range (AlgEquiv.toAlgHom : (K ≃ₐ[F] K) → K →ₐ[F] K))
    · intro c hc
      exact (InfiniteGalois.mem_range_algebraMap_iff_fixed c).mpr fun σ ↦ hc _ ⟨σ, rfl⟩
    · rintro _ ⟨σ, rfl⟩
      exact (RingHom.congr_fun (W.functionFieldMapBaseChange_eq_galoisAction σ) z).trans (hz σ)

end WeierstrassCurve

end
