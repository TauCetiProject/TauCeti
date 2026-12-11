/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.OfSpecZ

/-!
# The morphisms between base changes of a scheme over `Spec ℤ`

Let `X` be a scheme over `Spec ℤ` and write `X_S = X ×_{Spec ℤ} S` for its base change to a
scheme `S`, the source of `pullback.snd X.hom (specULiftZIsTerminal.from S)`. This is how the
group schemes `TauCeti.GroupScheme.diagonalizable` and `TauCeti.GroupScheme.Gm` are built. A
morphism `f : S' ⟶ S` induces the morphism `X_{S'} ⟶ X_S` which is the identity on the factor `X`
(`TauCeti.GroupScheme.ofSpecZBaseChangeMap`). It lies over `f`, and the resulting square is
cartesian: `X_{S'}` is the base change of `X_S` along `f`. The construction is functorial in `f`
and natural in `X`.

When `X` is a monoid object, for instance a group scheme, the morphism carries the multiplication
and the identity of `X_{S'}` to those of `X_S`. The multiplication is compared through the
projection `G ×_T T' ⟶ G` from a base change, which carries the multiplication of the base change
to that of `G` (`TauCeti.GroupScheme.mul_left_pullback_fst`). These are the properties needed to
pull back homomorphisms out of `X_S` along a base change, as for the multiplicative level
structures `μ_{N,S} ↪ E[N]` on elliptic curves.

## Main declarations

* `TauCeti.GroupScheme.ofSpecZBaseChangeMap X f`: the morphism `X_{S'} ⟶ X_S` over
  `f : S' ⟶ S`.
* `TauCeti.GroupScheme.isPullback_ofSpecZBaseChangeMap`: `X_{S'}` is the base change of `X_S`
  along `f`.
* `TauCeti.GroupScheme.ofSpecZBaseChangeMap_id` and `TauCeti.GroupScheme.ofSpecZBaseChangeMap_comp`:
  functoriality in `f`.
* `TauCeti.GroupScheme.ofSpecZBaseChangeMap_naturality`: naturality in `X`.
* `TauCeti.GroupScheme.mul_left_pullback_fst`: the projection from the base change of a monoid
  object carries the multiplication of the base change to that of the monoid object.
* `TauCeti.GroupScheme.mul_left_ofSpecZBaseChangeMap` and
  `TauCeti.GroupScheme.one_left_ofSpecZBaseChangeMap`: for a monoid object, the morphism carries
  the multiplication and the identity of `X_{S'}` to those of `X_S`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable (X : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) {S S' S'' : Scheme.{u}}

/-- The morphism `X_{S'} ⟶ X_S` induced by `f : S' ⟶ S` between the base changes from `Spec ℤ` of
a scheme `X` over `Spec ℤ`: the identity on the factor `X`, and `f` on the second factor. -/
noncomputable def ofSpecZBaseChangeMap (f : S' ⟶ S) :
    pullback X.hom (specULiftZIsTerminal.from S') ⟶ pullback X.hom (specULiftZIsTerminal.from S) :=
  pullback.map _ _ _ _ (𝟙 _) f (𝟙 _) (by simp) (specULiftZIsTerminal.hom_ext _ _)

/-- The morphism `X_{S'} ⟶ X_S` is the identity on the factor `X`. -/
@[reassoc (attr := simp)]
theorem ofSpecZBaseChangeMap_fst (f : S' ⟶ S) :
    ofSpecZBaseChangeMap X f ≫ pullback.fst X.hom (specULiftZIsTerminal.from S) =
      pullback.fst X.hom (specULiftZIsTerminal.from S') := by
  simp [ofSpecZBaseChangeMap]

/-- The morphism `X_{S'} ⟶ X_S` lies over `f`. -/
@[reassoc (attr := simp)]
theorem ofSpecZBaseChangeMap_snd (f : S' ⟶ S) :
    ofSpecZBaseChangeMap X f ≫ pullback.snd X.hom (specULiftZIsTerminal.from S) =
      pullback.snd X.hom (specULiftZIsTerminal.from S') ≫ f := by
  simp [ofSpecZBaseChangeMap]

/-- **`X_{S'}` is the base change of `X_S` along `f`.** The square formed by the morphism
`X_{S'} ⟶ X_S`, the two structure morphisms and `f` is a pullback square. -/
theorem isPullback_ofSpecZBaseChangeMap (f : S' ⟶ S) :
    IsPullback (ofSpecZBaseChangeMap X f) (pullback.snd X.hom (specULiftZIsTerminal.from S'))
      (pullback.snd X.hom (specULiftZIsTerminal.from S)) f := by
  -- paste with the square defining `X_S`: the outer square is the one defining `X_{S'}`
  refine IsPullback.of_right ?_ (ofSpecZBaseChangeMap_snd X f) (IsPullback.of_hasPullback _ _)
  rw [ofSpecZBaseChangeMap_fst,
    specULiftZIsTerminal.hom_ext (f ≫ specULiftZIsTerminal.from S) (specULiftZIsTerminal.from S')]
  exact IsPullback.of_hasPullback _ _

/-- The morphism induced by the identity of `S` is the identity. -/
@[simp]
theorem ofSpecZBaseChangeMap_id : ofSpecZBaseChangeMap X (𝟙 S) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
@[reassoc]
theorem ofSpecZBaseChangeMap_comp (f' : S'' ⟶ S') (f : S' ⟶ S) :
    ofSpecZBaseChangeMap X (f' ≫ f) = ofSpecZBaseChangeMap X f' ≫ ofSpecZBaseChangeMap X f := by
  apply pullback.hom_ext <;> simp

/-- The morphisms `X_{S'} ⟶ X_S` are natural in `X`: they commute with the base changes of a
morphism `φ : X ⟶ Y` over `Spec ℤ`. -/
@[reassoc]
theorem ofSpecZBaseChangeMap_naturality {Y : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))}
    (φ : X ⟶ Y) (f : S' ⟶ S) :
    ((Over.pullback (specULiftZIsTerminal.from S')).map φ).left ≫ ofSpecZBaseChangeMap Y f =
      ofSpecZBaseChangeMap X f ≫ ((Over.pullback (specULiftZIsTerminal.from S)).map φ).left := by
  apply pullback.hom_ext <;> simp

section Mon

open scoped CategoryTheory.Obj

/-- **The projection from a base change is multiplicative.** For a monoid object `G` of `Over T`
and `s : T' ⟶ T`, the projection `G ×_T T' ⟶ G` carries the multiplication of the base change of
`G` along `s` to that of `G`. -/
@[reassoc]
theorem mul_left_pullback_fst {T T' : Scheme.{u}} (s : T' ⟶ T) (G : Over T) [MonObj G] :
    μ[(Over.pullback s).obj G].left ≫ pullback.fst G.hom s =
      pullback.map _ _ _ _ (pullback.fst G.hom s) (pullback.fst G.hom s) s
          pullback.condition.symm pullback.condition.symm ≫ μ[G].left := by
  rw [Functor.obj.μ_def, Over.comp_left, Category.assoc]
  simp only [Over.pullback_map_left, pullback.lift_fst]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simpa using Over.μ_pullback_left_fst_fst (f := s) G G
  · simpa using Over.μ_pullback_left_fst_snd (f := s) G G

/-- The multiplication of a base change lies over the new base. -/
@[reassoc]
theorem mul_left_pullback_snd {T T' : Scheme.{u}} (s : T' ⟶ T) (G : Over T) [MonObj G] :
    μ[(Over.pullback s).obj G].left ≫ pullback.snd G.hom s =
      pullback.fst (pullback.snd G.hom s) (pullback.snd G.hom s) ≫ pullback.snd G.hom s :=
  Over.w μ[(Over.pullback s).obj G]

variable [MonObj X]

/-- **The morphism `X_{S'} ⟶ X_S` is multiplicative.** For a monoid object `X` over `Spec ℤ`, the
morphism `X_{S'} ⟶ X_S` induced by `f : S' ⟶ S` carries the multiplication of `X_{S'}` to that of
`X_S`. -/
@[reassoc]
theorem mul_left_ofSpecZBaseChangeMap (f : S' ⟶ S) :
    μ[(Over.pullback (specULiftZIsTerminal.from S')).obj X].left ≫ ofSpecZBaseChangeMap X f =
      pullback.map _ _ _ _ (ofSpecZBaseChangeMap X f) (ofSpecZBaseChangeMap X f) f
          (ofSpecZBaseChangeMap_snd X f).symm (ofSpecZBaseChangeMap_snd X f).symm ≫
        μ[(Over.pullback (specULiftZIsTerminal.from S)).obj X].left := by
  apply pullback.hom_ext
  · -- on the factor `X` both sides are the product in `X` of the two factors
    rw [Category.assoc, ofSpecZBaseChangeMap_fst, mul_left_pullback_fst, Category.assoc,
      mul_left_pullback_fst, ← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp
  · -- both sides lie over `f`
    simp only [Category.assoc, ofSpecZBaseChangeMap_snd, mul_left_pullback_snd_assoc,
      mul_left_pullback_snd, pullback.lift_fst_assoc]

/-- **The morphism `X_{S'} ⟶ X_S` preserves the identity.** For a monoid object `X` over `Spec ℤ`,
the morphism `X_{S'} ⟶ X_S` induced by `f : S' ⟶ S` carries the identity section of `X_{S'}` to the
base change along `f` of that of `X_S`. -/
@[reassoc]
theorem one_left_ofSpecZBaseChangeMap (f : S' ⟶ S) :
    η[(Over.pullback (specULiftZIsTerminal.from S')).obj X].left ≫ ofSpecZBaseChangeMap X f =
      f ≫ η[(Over.pullback (specULiftZIsTerminal.from S)).obj X].left := by
  apply pullback.hom_ext
  · -- on the factor `X` both sides are the identity of `X`
    rw [Category.assoc, ofSpecZBaseChangeMap_fst, Category.assoc, Functor.obj.η_def,
      Functor.obj.η_def, Over.baseChange_section_left_fst, Over.baseChange_section_left_fst,
      ← Category.assoc, specULiftZIsTerminal.hom_ext (f ≫ specULiftZIsTerminal.from S)]
  · -- both sides lie over `f`, as the identities are sections
    have h (T : Scheme.{u}) : η[(Over.pullback (specULiftZIsTerminal.from T)).obj X].left ≫
        pullback.snd X.hom (specULiftZIsTerminal.from T) = 𝟙 T :=
      Over.w η[(Over.pullback (specULiftZIsTerminal.from T)).obj X]
    rw [Category.assoc, ofSpecZBaseChangeMap_snd, reassoc_of% (h S'), Category.assoc, h S]
    exact (Category.id_comp f).trans (Category.comp_id f).symm

end Mon

end TauCeti.GroupScheme
