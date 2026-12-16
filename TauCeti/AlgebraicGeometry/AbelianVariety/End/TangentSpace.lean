/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.TangentSpace
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.Dimension.DivisionRing

/-!
# The action of endomorphisms on the tangent space

An endomorphism of an abelian variety `A` over a field `K` acts on the tangent space `T₀A` at the
identity through its differential. Since the differential is additive
(`AbelianVariety.tangentSpaceMap_mul`) and turns composition into composition, this is a ring
homomorphism `End A →+* Module.End K T₀A`, which extends `K`-linearly to the algebra
`K ⊗[ℤ] End A` of endomorphisms with coefficients in `K`. For `K = ℚ` that algebra is the rational
endomorphism algebra `End0 A = ℚ ⊗[ℤ] End A`, so endomorphisms up to isogeny act on `T₀A`.

Consequently `T₀A` is a module over every division `K`-algebra `D` acting unitally through
`K ⊗[ℤ] End A`, and the tower law shows that the `K`-dimension of `D` divides the dimension of
`T₀A`, which is the dimension of `A` (`AbelianVariety.finrank_tangentSpace_eq_dim`); the linear
algebra is `AlgHom.finrank_dvd_finrank`. Over `ℚ` this
says that the degree of a division algebra acting on `A` up to isogeny divides `dim A`. In
characteristic `p` the rational algebra `End0 A` cannot act on the nonzero `K`-vector space `T₀A`,
since `p` is zero there, and the statement concerns `K ⊗[ℤ] End A` instead.

## Main declarations

* `AbelianVariety.tangentSpaceMap_mulBy`: `[n]` acts on the tangent space as `n`.
* `AbelianVariety.End.tangentSpaceRingHom`: the ring homomorphism `End A →+* Module.End K T₀A`.
* `AbelianVariety.End.tangentSpaceAlgHom`: its `K`-linear extension
  `K ⊗[ℤ] End A →ₐ[K] Module.End K T₀A`.
* `AbelianVariety.finrank_dvd_finrank_tangentSpace`: if a division `K`-algebra `D` maps unitally to
  `K ⊗[ℤ] End A`, then `dim_K D` divides `dim_K T₀A`.

## References

* K. A. Ribet, *Abelian varieties over ℚ and modular forms*, §2.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

variable {K : Type u} [Field K]

/-- Multiplication by `n` acts on the tangent space at the identity as multiplication by `n`. -/
@[simp]
lemma tangentSpaceMap_mulBy (A : AbelianVariety K) (n : ℤ) :
    tangentSpaceMap (mulBy A n) = n • LinearMap.id := by
  rw [mulBy_eq_zpow, tangentSpaceMap_zpow, tangentSpaceMap_id]

/-- Multiplication by `n` sends a tangent vector `v` at the identity to `n • v`. -/
lemma tangentSpaceMap_mulBy_apply (A : AbelianVariety K) (n : ℤ) (v : A.TangentSpace) :
    tangentSpaceMap (mulBy A n) v = n • v := by
  rw [tangentSpaceMap_mulBy, LinearMap.smul_apply, LinearMap.id_apply]

namespace End

/-- The endomorphism ring of an abelian variety acts on its tangent space at the identity: an
endomorphism acts through its differential. -/
noncomputable def tangentSpaceRingHom (A : AbelianVariety K) :
    End A →+* Module.End K A.TangentSpace where
  toFun x := tangentSpaceMap (toHom x)
  map_one' := by rw [toHom_one, tangentSpaceMap_id, Module.End.one_eq_id]
  map_mul' x y := by rw [toHom_mul, tangentSpaceMap_comp, Module.End.mul_eq_comp]
  map_zero' := by rw [toHom_zero, tangentSpaceMap_one]
  map_add' x y := by rw [toHom_add, tangentSpaceMap_mul]

/-- An endomorphism acts on the tangent space through its differential. -/
@[simp]
lemma tangentSpaceRingHom_apply (A : AbelianVariety K) (x : End A) :
    tangentSpaceRingHom A x = tangentSpaceMap (toHom x) :=
  (rfl)

/-- The `K`-linear extension of the action of the endomorphism ring on the tangent space to the
endomorphisms with coefficients in `K`. For `K = ℚ` this is the action of the rational
endomorphism algebra `End0 A = ℚ ⊗[ℤ] End A`. -/
noncomputable def tangentSpaceAlgHom (A : AbelianVariety K) :
    K ⊗[ℤ] End A →ₐ[K] Module.End K A.TangentSpace :=
  AlgHom.liftEquiv ℤ K (End A) (Module.End K A.TangentSpace)
    (tangentSpaceRingHom A).toIntAlgHom

/-- The pure tensor `k ⊗ x` acts on the tangent space as `k` times the differential of `x`. -/
@[simp]
lemma tangentSpaceAlgHom_tmul (A : AbelianVariety K) (k : K) (x : End A) :
    tangentSpaceAlgHom A (k ⊗ₜ x) = k • tangentSpaceMap (toHom x) :=
  AlgHom.liftEquiv_tmul _ k x

end End

/-- **The dimension of an acting division algebra divides the dimension of the tangent space.**
If a division `K`-algebra `D` maps unitally into the endomorphisms of `A` with coefficients in
`K`, then `dim_K D` divides `dim_K T₀A`, which is `dim A` by `finrank_tangentSpace_eq_dim`. For
`K = ℚ` the map is a unital action `D →ₐ[ℚ] End0 A` of `D` by endomorphisms up to isogeny. -/
theorem finrank_dvd_finrank_tangentSpace (A : AbelianVariety K) {D : Type*} [DivisionRing D]
    [Algebra K D] (ι : D →ₐ[K] K ⊗[ℤ] End A) :
    Module.finrank K D ∣ Module.finrank K A.TangentSpace :=
  ((End.tangentSpaceAlgHom A).comp ι).finrank_dvd_finrank

end AbelianVariety

end AlgebraicGeometry

end TauCeti
