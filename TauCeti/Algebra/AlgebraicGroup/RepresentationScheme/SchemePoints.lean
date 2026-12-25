/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic

/-!
# Points of the representation scheme with values in a scheme

Let `G = Spec A` be an affine group scheme over a commutative ring `R`, and let `Γ` be a group with
a finite generating family. The spectrum of the representing algebra of `Hom(Γ, G)` represents the
functor of homomorphisms from `Γ` to `G` on all schemes over `R`, not only on the affine ones: for
each scheme `T` over `Spec R`, the morphisms from `T` to it are the homomorphisms `Γ →* G(T)`.

## Main declarations

* `TauCeti.RepresentationScheme.schemePointsEquiv`: morphisms to the representation scheme are
  homomorphisms from `Γ` to the group of points of `G`.
* `TauCeti.RepresentationScheme.schemePointsEquiv_comp`: this is natural in the test scheme.
-/

public section

open CategoryTheory WithConv AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti

namespace RepresentationScheme

universe u v

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [_root_.HopfAlgebra R A]

variable {Γ : Type v} {S : Type u} [Group Γ] [Fintype S] [DecidableEq S] {s : S → Γ}
  (hs : Subgroup.closure (Set.range s) = ⊤)

/-- The homomorphism from `Γ` to the `T`-valued points of `G` attached to a morphism from `T` to
the representation scheme: the pullback of the universal homomorphism. -/
private noncomputable def schemePointsHom {T : Over (Spec (.of R))}
    (f : T ⟶ (Spec (.of (RepresentationAlgebra R A s))).asOver (Spec (.of R))) :
    Γ →* (T ⟶ (Spec (.of A)).asOver (Spec (.of R))) where
  toFun x := f ≫ Spec.mapMulEquiv (universalHom R A hs x)
  map_one' := by rw [map_one, map_one, MonObj.comp_one]
  map_mul' _ _ := by rw [map_mul, map_mul, MonObj.comp_mul]

omit [Fintype S] in
private theorem schemePointsHom_apply {T : Over (Spec (.of R))}
    (f : T ⟶ (Spec (.of (RepresentationAlgebra R A s))).asOver (Spec (.of R))) (x : Γ) :
    schemePointsHom hs f x = f ≫ Spec.mapMulEquiv (universalHom R A hs x) := rfl

omit [Fintype S] in
private theorem schemePointsHom_bijective [Finite S] (T : Over (Spec (.of R))) :
    Function.Bijective (schemePointsHom (A := A) hs (T := T)) := by
  cases nonempty_fintype S
  let e := (WithConv.equiv _).symm.trans
    (CommHopfAlgCat.schemePointsAlgΓEquiv (RepresentationAlgebra R A s) T).symm
  rw [← Function.Bijective.of_comp_iff _ e.bijective]
  convert ((homEquiv (A := A) hs).trans
    (CommHopfAlgCat.schemePointsAlgΓMulEquiv A T).symm.monoidHomCongrRightEquiv).bijective using 1
  funext φ
  ext1 x
  simp only [Function.comp_apply, schemePointsHom_apply, e, Equiv.trans_apply, homEquiv_apply,
    CommHopfAlgCat.schemePointsAlgΓEquiv_symm_comp_mapMulEquiv, WithConv.symm_equiv_apply,
    MulEquiv.monoidHomCongrRightEquiv_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- **The representation scheme represents homomorphisms on all schemes.** For a scheme `T` over
`Spec R`, the morphisms from `T` to the representation scheme are the homomorphisms from `Γ` to the
group of `T`-valued points of `G`. -/
noncomputable def schemePointsEquiv (T : Over (Spec (.of R))) :
    (T ⟶ (Spec (.of (RepresentationAlgebra R A s))).asOver (Spec (.of R))) ≃
      (Γ →* (T ⟶ (Spec (.of A)).asOver (Spec (.of R)))) :=
  Equiv.ofBijective _ (schemePointsHom_bijective hs T)

/-- The homomorphism attached to a morphism `f` is the pullback along `f` of the universal
homomorphism. -/
@[simp]
theorem schemePointsEquiv_apply {T : Over (Spec (.of R))}
    (f : T ⟶ (Spec (.of (RepresentationAlgebra R A s))).asOver (Spec (.of R))) (x : Γ) :
    schemePointsEquiv hs T f x = f ≫ Spec.mapMulEquiv (universalHom R A hs x) := (rfl)

/-- The morphism attached to a homomorphism `ρ` pulls the universal homomorphism back to `ρ`. -/
@[reassoc (attr := simp)]
theorem schemePointsEquiv_symm_comp {T : Over (Spec (.of R))}
    (ρ : Γ →* (T ⟶ (Spec (.of A)).asOver (Spec (.of R)))) (x : Γ) :
    (schemePointsEquiv hs T).symm ρ ≫ Spec.mapMulEquiv (universalHom R A hs x) = ρ x := by
  rw [← schemePointsEquiv_apply, Equiv.apply_symm_apply]

/-- The points of the representation scheme are natural in the test scheme. -/
theorem schemePointsEquiv_comp {T T' : Over (Spec (.of R))} (g : T' ⟶ T)
    (f : T ⟶ (Spec (.of (RepresentationAlgebra R A s))).asOver (Spec (.of R))) (x : Γ) :
    schemePointsEquiv hs T' (g ≫ f) x = g ≫ schemePointsEquiv hs T f x := by
  rw [schemePointsEquiv_apply, schemePointsEquiv_apply, Category.assoc]

end RepresentationScheme

end TauCeti
