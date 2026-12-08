/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Product

/-!
# The differential is additive

The differential at the identity, `AbelianVariety.tangentSpaceMap`, turns the pointwise group law
on homomorphisms of abelian varieties into addition of linear maps:
`d(f * g) = df + dg`. This is what makes the endomorphism ring of an abelian variety act on its
tangent space at the identity, and is the first step in computing the dimension of an abelian
variety from the endomorphisms acting on it.

The proof is the usual one. The tangent space of a product is the product of the tangent spaces,
through the differentials of the two projections; this map is surjective, since the inclusions of
the two factors give a right inverse, and both sides have dimension `dim A + dim B`. The product
`f * g` factors as `prod.lift f g ≫ (prod.fst * prod.snd)`, and the differential of
`prod.fst * prod.snd` is addition, because it restricts to the identity on both factors.

## Main declarations

* `AbelianVariety.tangentSpaceMap_one`: the constant homomorphism has zero differential, since it
  factors through the trivial abelian variety, whose tangent space is zero.
* `AbelianVariety.tangentSpaceProdEquiv`: `T₀(A × B) ≃ T₀A × T₀B`, through the differentials of
  the projections, with the inverse `AbelianVariety.tangentSpaceProdEquiv_symm_apply` given by the
  differentials of the inclusions of the factors.
* `AbelianVariety.tangentSpaceMap_mul`: `d(f * g) = df + dg`, with the consequences
  `tangentSpaceMap_inv`, `tangentSpaceMap_div` and `tangentSpaceMap_zpow`.

## References

* D. Mumford, *Abelian Varieties*, §4.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

open scoped Hom

variable {K : Type u} [Field K]

/-- The constant homomorphism, the identity element of the group `A ⟶ B`, has zero differential:
it factors through the trivial abelian variety. -/
@[simp]
lemma tangentSpaceMap_one (A B : AbelianVariety K) : tangentSpaceMap (1 : A ⟶ B) = 0 := by
  ext v
  rw [← toTrivial_comp_fromTrivial, tangentSpaceMap_comp_apply,
    Subsingleton.elim (tangentSpaceMap (toTrivial A) v) 0, map_zero, LinearMap.zero_apply]

/-- The differential of the first projection undoes the differential of a pairing. -/
@[simp]
lemma tangentSpaceMap_fst_tangentSpaceMap_lift {A B C : AbelianVariety K} (f : C ⟶ A)
    (g : C ⟶ B) (v : C.TangentSpace) :
    tangentSpaceMap (prod.fst A B) (tangentSpaceMap (prod.lift f g) v) = tangentSpaceMap f v := by
  rw [← tangentSpaceMap_comp_apply, prod.lift_fst]

/-- The differential of the second projection undoes the differential of a pairing. -/
@[simp]
lemma tangentSpaceMap_snd_tangentSpaceMap_lift {A B C : AbelianVariety K} (f : C ⟶ A)
    (g : C ⟶ B) (v : C.TangentSpace) :
    tangentSpaceMap (prod.snd A B) (tangentSpaceMap (prod.lift f g) v) = tangentSpaceMap g v := by
  rw [← tangentSpaceMap_comp_apply, prod.lift_snd]

/-- The differentials of the inclusions of the two factors, followed by the differentials of the
projections, recover the tangent vector of each factor. -/
private lemma tangentSpaceMap_prod_inl_inr (A B : AbelianVariety K) (v : A.TangentSpace)
    (w : B.TangentSpace) :
    ((tangentSpaceMap (prod.fst A B)).prod (tangentSpaceMap (prod.snd A B)))
        (tangentSpaceMap (prod.lift (𝟙 A) 1) v + tangentSpaceMap (prod.lift 1 (𝟙 B)) w) =
      (v, w) := by
  simp [← tangentSpaceMap_comp_apply]

/-- The tangent space of a product of abelian varieties is the product of the tangent spaces,
through the differentials of the two projections. -/
noncomputable def tangentSpaceProdEquiv (A B : AbelianVariety K) :
    (prod A B).TangentSpace ≃ₗ[K] A.TangentSpace × B.TangentSpace :=
  have hsurj : Function.Surjective
      ((tangentSpaceMap (prod.fst A B)).prod (tangentSpaceMap (prod.snd A B))) :=
    fun p ↦ ⟨_, tangentSpaceMap_prod_inl_inr A B p.1 p.2⟩
  LinearEquiv.ofBijective _
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_tangentSpace_prod, Module.finrank_prod])).mpr hsurj, hsurj⟩

/-- The equivalence `T₀(A × B) ≃ T₀A × T₀B` is given by the differentials of the projections. -/
@[simp]
lemma tangentSpaceProdEquiv_apply (A B : AbelianVariety K) (v : (prod A B).TangentSpace) :
    tangentSpaceProdEquiv A B v =
      (tangentSpaceMap (prod.fst A B) v, tangentSpaceMap (prod.snd A B) v) :=
  (rfl)

/-- The inverse of `T₀(A × B) ≃ T₀A × T₀B` is the sum of the differentials of the inclusions
`A ⟶ A × B` and `B ⟶ A × B` of the two factors. -/
@[simp]
lemma tangentSpaceProdEquiv_symm_apply (A B : AbelianVariety K)
    (p : A.TangentSpace × B.TangentSpace) :
    (tangentSpaceProdEquiv A B).symm p =
      tangentSpaceMap (prod.lift (𝟙 A) 1) p.1 + tangentSpaceMap (prod.lift 1 (𝟙 B)) p.2 :=
  (LinearEquiv.symm_apply_eq _).mpr (tangentSpaceMap_prod_inl_inr A B p.1 p.2).symm

/-- The differential of a pairing into a product is the pairing of the differentials. -/
lemma tangentSpaceProdEquiv_tangentSpaceMap_lift {A B C : AbelianVariety K} (f : C ⟶ A)
    (g : C ⟶ B) (v : C.TangentSpace) :
    tangentSpaceProdEquiv A B (tangentSpaceMap (prod.lift f g) v) =
      (tangentSpaceMap f v, tangentSpaceMap g v) := by
  simp

/-- The differential of the group law `prod.fst * prod.snd : A × A ⟶ A` is addition of the two
components. -/
lemma tangentSpaceMap_fst_mul_snd_apply (A : AbelianVariety K) (v : (prod A A).TangentSpace) :
    tangentSpaceMap (prod.fst A A * prod.snd A A) v =
      tangentSpaceMap (prod.fst A A) v + tangentSpaceMap (prod.snd A A) v := by
  conv_lhs => rw [← (tangentSpaceProdEquiv A A).symm_apply_apply v]
  rw [tangentSpaceProdEquiv_symm_apply, map_add, ← tangentSpaceMap_comp_apply,
    ← tangentSpaceMap_comp_apply, Hom.comp_mul, Hom.comp_mul]
  simp

/-- **The differential is additive**: the differential of the pointwise product of two
homomorphisms of abelian varieties is the sum of their differentials. -/
@[simp]
theorem tangentSpaceMap_mul {A B : AbelianVariety K} (f g : A ⟶ B) :
    tangentSpaceMap (f * g) = tangentSpaceMap f + tangentSpaceMap g := by
  have h : f * g = prod.lift f g ≫ (prod.fst B B * prod.snd B B) := by
    rw [Hom.comp_mul, prod.lift_fst, prod.lift_snd]
  ext v
  rw [h, tangentSpaceMap_comp_apply, tangentSpaceMap_fst_mul_snd_apply,
    ← tangentSpaceMap_comp_apply, ← tangentSpaceMap_comp_apply, prod.lift_fst, prod.lift_snd,
    LinearMap.add_apply]

/-- The differential, as a homomorphism from the group of homomorphisms of abelian varieties
(written additively) to the group of linear maps of tangent spaces. -/
noncomputable def tangentSpaceMapAddHom (A B : AbelianVariety K) :
    Additive (A ⟶ B) →+ (A.TangentSpace →ₗ[K] B.TangentSpace) where
  toFun f := tangentSpaceMap f.toMul
  map_zero' := tangentSpaceMap_one A B
  map_add' f g := tangentSpaceMap_mul f.toMul g.toMul

/-- The additive differential is the differential of the underlying homomorphism. -/
@[simp]
lemma tangentSpaceMapAddHom_apply (A B : AbelianVariety K) (f : Additive (A ⟶ B)) :
    tangentSpaceMapAddHom A B f = tangentSpaceMap f.toMul :=
  (rfl)

/-- The differential of the pointwise inverse is the negative of the differential. -/
@[simp]
lemma tangentSpaceMap_inv {A B : AbelianVariety K} (f : A ⟶ B) :
    tangentSpaceMap f⁻¹ = -tangentSpaceMap f :=
  (tangentSpaceMapAddHom A B).map_neg (Additive.ofMul f)

/-- The differential of a pointwise quotient is the difference of the differentials. -/
@[simp]
lemma tangentSpaceMap_div {A B : AbelianVariety K} (f g : A ⟶ B) :
    tangentSpaceMap (f / g) = tangentSpaceMap f - tangentSpaceMap g :=
  (tangentSpaceMapAddHom A B).map_sub (Additive.ofMul f) (Additive.ofMul g)

/-- The differential of a pointwise integer power is the integer multiple of the differential. -/
@[simp]
lemma tangentSpaceMap_zpow {A B : AbelianVariety K} (f : A ⟶ B) (n : ℤ) :
    tangentSpaceMap (f ^ n) = n • tangentSpaceMap f :=
  map_zsmul (tangentSpaceMapAddHom A B) n (Additive.ofMul f)

end AbelianVariety

end AlgebraicGeometry

end TauCeti
