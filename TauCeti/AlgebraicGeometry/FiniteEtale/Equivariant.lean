/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber

/-!
# Finite étale covers equivariant for an endomorphism of the base

Let `φ : S ⟶ S` be an endomorphism of a scheme. A finite étale scheme over `S` *equivariant* for
`φ` is a finite étale scheme `T ⟶ S` with an endomorphism `T ⟶ T` lying over `φ` for which the
square over `φ` is cartesian. The last condition says that the induced morphism from `T` to its
base change along `φ` is an isomorphism, so an equivariant scheme is a finite étale scheme with an
isomorphism `T ≅ φ^* T`. Morphisms are the morphisms over `S` commuting with the endomorphisms.

If `p : S ⟶ X` satisfies `φ ≫ p = p`, the base change along `p` of a finite étale `X`-scheme `Y`
is equivariant, through the endomorphism `id × φ` of `Y ×_X S`. This gives a functor
`TauCeti.FiniteEtaleScheme.pullbackEquivariant` from finite étale `X`-schemes to equivariant finite
étale `S`-schemes, which plays the role of the pullback from the quotient of `S` by `φ`.

For `S` a product of schemes over a finite field and `φ` the Frobenius of one of the factors, these
are the covers with a partial Frobenius of Drinfeld's lemma.

## Main definitions

* `TauCeti.FiniteEtaleScheme.Equivariant φ`: the category of finite étale `S`-schemes equivariant
  for `φ`, with the faithful functor `TauCeti.FiniteEtaleScheme.Equivariant.forget` to finite étale
  `S`-schemes, which reflects isomorphisms.
* `TauCeti.FiniteEtaleScheme.pullbackEquivariant p hp`: base change along `p`, for `φ ≫ p = p`, as
  a functor to equivariant finite étale schemes.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S X : Scheme.{u}}

/-- A finite étale `S`-scheme equivariant for an endomorphism `φ` of `S`: a finite étale
`S`-scheme with an endomorphism lying over `φ`, such that the square over `φ` is cartesian. -/
structure Equivariant (φ : S ⟶ S) where
  /-- The underlying finite étale `S`-scheme. -/
  cover : FiniteEtaleScheme S
  /-- The endomorphism of the total space lying over `φ`. -/
  act : cover.obj.left ⟶ cover.obj.left
  /-- The square over `φ` is cartesian. -/
  isPullback : IsPullback act cover.obj.hom cover.obj.hom φ

namespace Equivariant

variable {φ : S ⟶ S}

/-- The endomorphism of an equivariant scheme lies over `φ`. -/
@[reassoc (attr := simp)]
theorem act_hom (T : Equivariant φ) : T.act ≫ T.cover.obj.hom = T.cover.obj.hom ≫ φ :=
  T.isPullback.w

/-- The endomorphism of an equivariant scheme is an isomorphism if `φ` is. -/
instance isIso_act (T : Equivariant φ) [IsIso φ] : IsIso T.act :=
  T.isPullback.isIso_fst_of_isIso

/-- Morphisms of equivariant finite étale schemes: morphisms over `S` commuting with the
endomorphisms. -/
@[ext]
structure Hom (T T' : Equivariant φ) where
  /-- The underlying morphism of finite étale `S`-schemes. -/
  hom : T.cover ⟶ T'.cover
  /-- The morphism commutes with the endomorphisms. -/
  comm : T.act ≫ hom.hom.left = hom.hom.left ≫ T'.act

attribute [reassoc (attr := simp)] Hom.comm

@[simps]
instance : Category (Equivariant φ) where
  Hom := Hom
  id T := { hom := 𝟙 _, comm := by simp }
  comp f g := { hom := f.hom ≫ g.hom, comm := by simp }

/-- Two morphisms of equivariant schemes agree if their underlying morphisms do. -/
@[ext]
theorem hom_ext {T T' : Equivariant φ} {f g : T ⟶ T'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

variable (φ) in
/-- The functor forgetting the endomorphism of an equivariant finite étale scheme. -/
-- Exposed, since the two sides of `forget_map` have the same type only by unfolding `forget`.
@[expose, simps]
def forget : Equivariant φ ⥤ FiniteEtaleScheme S where
  obj T := T.cover
  map f := f.hom

instance : (forget φ).Faithful where
  map_injective h := hom_ext h

/-- An isomorphism of finite étale schemes commuting with the endomorphisms is an isomorphism of
equivariant schemes. -/
def isoMk {T T' : Equivariant φ} (e : T.cover ≅ T'.cover)
    (h : T.act ≫ e.hom.hom.left = e.hom.hom.left ≫ T'.act) : T ≅ T' where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    have h₁ : e.hom.hom.left ≫ e.inv.hom.left = 𝟙 _ :=
      congr(($(e.hom_inv_id)).hom.left)
    have h₂ : e.inv.hom.left ≫ e.hom.hom.left = 𝟙 _ :=
      congr(($(e.inv_hom_id)).hom.left)
    calc T'.act ≫ e.inv.hom.left
        = (e.inv.hom.left ≫ e.hom.hom.left) ≫ T'.act ≫ e.inv.hom.left := by
          rw [h₂, Category.id_comp]
      _ = e.inv.hom.left ≫ T.act := by
          rw [Category.assoc, ← reassoc_of% h, h₁, Category.comp_id]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp]
theorem isoMk_hom_hom {T T' : Equivariant φ} (e : T.cover ≅ T'.cover)
    (h : T.act ≫ e.hom.hom.left = e.hom.hom.left ≫ T'.act) : (isoMk e h).hom.hom = e.hom :=
  (rfl)

@[simp]
theorem isoMk_inv_hom {T T' : Equivariant φ} (e : T.cover ≅ T'.cover)
    (h : T.act ≫ e.hom.hom.left = e.hom.hom.left ≫ T'.act) : (isoMk e h).inv.hom = e.inv :=
  (rfl)

instance : (forget φ).ReflectsIsomorphisms where
  reflects f hf := (isoMk (@asIso _ _ _ _ f.hom hf) f.comm).isIso_hom

end Equivariant

section Pullback

variable {φ : S ⟶ S} (p : S ⟶ X) (hp : φ ≫ p = p)

/-- The endomorphism `id × φ` of the base change `Y ×_X S` along `p : S ⟶ X`, for `φ ≫ p = p`. -/
noncomputable def pullbackAct (Y : FiniteEtaleScheme X) :
    Limits.pullback Y.obj.hom p ⟶ Limits.pullback Y.obj.hom p :=
  pullback.lift (pullback.fst Y.obj.hom p) (pullback.snd Y.obj.hom p ≫ φ)
    (by rw [Category.assoc, hp, pullback.condition])

/-- The endomorphism `id × φ` is the identity on the first factor. -/
@[reassoc (attr := simp)]
theorem pullbackAct_fst (Y : FiniteEtaleScheme X) :
    pullbackAct p hp Y ≫ pullback.fst Y.obj.hom p = pullback.fst Y.obj.hom p :=
  pullback.lift_fst _ _ _

/-- The endomorphism `id × φ` lies over `φ`. -/
@[reassoc (attr := simp)]
theorem pullbackAct_snd (Y : FiniteEtaleScheme X) :
    pullbackAct p hp Y ≫ pullback.snd Y.obj.hom p = pullback.snd Y.obj.hom p ≫ φ :=
  pullback.lift_snd _ _ _

/-- The endomorphism `id × φ` of `Y ×_X S` is the base change of `φ`. -/
theorem isPullback_pullbackAct (Y : FiniteEtaleScheme X) :
    IsPullback (pullbackAct p hp Y) (pullback.snd Y.obj.hom p) (pullback.snd Y.obj.hom p) φ := by
  refine .of_right ?_ (pullbackAct_snd p hp Y) (IsPullback.of_hasPullback Y.obj.hom p)
  rw [pullbackAct_fst, hp]
  exact IsPullback.of_hasPullback Y.obj.hom p

/-- The endomorphism `id × φ` of `Y ×_X S` is natural in `Y`. -/
@[reassoc]
theorem pullbackAct_comp_map_left {Y Y' : FiniteEtaleScheme X} (f : Y ⟶ Y') :
    pullbackAct p hp Y ≫ ((Over.pullback p).map f.hom).left =
      ((Over.pullback p).map f.hom).left ≫ pullbackAct p hp Y' := by
  have h : ((Over.pullback p).map f.hom).left =
      pullback.lift (f := Y'.obj.hom) (g := p) (pullback.fst Y.obj.hom p ≫ f.hom.left)
        (pullback.snd Y.obj.hom p) (by simp [pullback.condition]) := Over.pullback_map_left ..
  rw [h]
  apply pullback.hom_ext <;> simp

/-- **Base change to equivariant finite étale schemes.** For `p : S ⟶ X` with `φ ≫ p = p`, the base
change `Y ×_X S` of a finite étale `X`-scheme `Y` is equivariant for `φ`, through `id × φ`. -/
-- Exposed, since the two sides of `pullbackEquivariant_map_hom` have the same type only by unfolding
-- `pullbackEquivariant`.
@[expose, simps]
noncomputable def pullbackEquivariant : FiniteEtaleScheme X ⥤ Equivariant φ where
  obj Y :=
    { cover := (pullback p).obj Y
      act := pullbackAct p hp Y
      isPullback := isPullback_pullbackAct p hp Y }
  map f :=
    { hom := (pullback p).map f
      comm := pullbackAct_comp_map_left p hp f }
  map_id _ := Equivariant.hom_ext ((pullback p).map_id _)
  map_comp _ _ := Equivariant.hom_ext ((pullback p).map_comp _ _)

/-- Forgetting the endomorphism, `pullbackEquivariant` is base change. -/
theorem pullbackEquivariant_comp_forget :
    pullbackEquivariant p hp ⋙ Equivariant.forget φ = pullback p :=
  (rfl)

/-- `pullbackEquivariant` is faithful if base change along `p` is. -/
instance faithful_pullbackEquivariant [(pullback p).Faithful] :
    (pullbackEquivariant p hp).Faithful :=
  .of_comp_eq (pullbackEquivariant_comp_forget p hp)

end Pullback

end TauCeti.FiniteEtaleScheme
