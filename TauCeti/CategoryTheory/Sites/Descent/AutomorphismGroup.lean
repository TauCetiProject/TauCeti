/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

import Mathlib.Algebra.Category.Grp.Limits

/-!
# The automorphism group sheaf of an object of a prestack

An object of a prestack over `U` has a sheaf of automorphism groups on the
slice site over `U`. Restriction pulls back automorphisms, using the pseudofunctor's
composition comparison to identify the two iterated pullbacks. For groupoid fibres its underlying
sheaf of sets is Mathlib's sheaf of morphisms from the object to itself.

## References

* [Stacks Project, Definition 8.2.2](https://stacks.math.columbia.edu/tag/02ZB)
* [Stacks Project, Definition 101.5.3](https://stacks.math.columbia.edu/tag/06PP)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Pseudofunctor

open LocallyDiscreteOpToCat

universe w v v' u

variable {C : Type u} [Category.{v} C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', w})
variable {U : C} (x : F.obj (.mk (op U)))

/-- The presheaf of automorphisms of pullbacks of `x` to objects of the slice over `U`. -/
-- Its object function is exposed so that the restriction formulas can mention actual automorphisms.
@[expose]
def automorphismPresheaf : (Over U)ᵒᵖ ⥤ GrpCat.{v'} where
  obj T := GrpCat.of (Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x))
  map {T T'} f := GrpCat.ofHom
    { toFun := fun a ↦ .of (asIso (pullHom a.asIso.hom f.unop.left T'.unop.hom T'.unop.hom
        (Over.w f.unop) (Over.w f.unop)))
      map_one' := Aut.ext (Iso.ext (pullHom_id_self _ _ _ (Over.w f.unop)))
      map_mul' a b := Aut.ext (Iso.ext (pullHom_comp b.asIso.hom a.asIso.hom f.unop.left
        T'.unop.hom T'.unop.hom T'.unop.hom (Over.w f.unop) (Over.w f.unop) (Over.w f.unop))) }
  map_id T := by
    apply GrpCat.hom_ext
    apply DFunLike.ext
    intro a
    apply Aut.ext
    apply Iso.ext
    exact pullHom_id a.asIso.hom
  map_comp {T T' T''} f g := by
    apply GrpCat.hom_ext
    apply DFunLike.ext
    intro a
    apply Aut.ext
    apply Iso.ext
    exact (pullHom_pullHom a.asIso.hom f.unop.left T'.unop.hom T'.unop.hom g.unop.left
      T''.unop.hom T''.unop.hom (Over.w f.unop) (Over.w f.unop) (Over.w g.unop)
      (Over.w g.unop)).symm

/-- The underlying morphism of a restricted automorphism is the restriction of its morphism. -/
@[simp↓]
theorem automorphismPresheaf_map_hom {T T' : (Over U)ᵒᵖ} (f : T ⟶ T')
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) :
    (Aut.asIso ((F.automorphismPresheaf x).map f a)).hom =
      (F.presheafHom x x).map f a.asIso.hom := by
  unfold automorphismPresheaf
  rfl

/-- The underlying morphism of a restricted automorphism is the pullback of its morphism, conjugated
by the composition comparison that identifies the two iterated pullbacks of `x`. -/
theorem automorphismPresheaf_map_hom_eq_mapComp' {T T' : (Over U)ᵒᵖ} (f : T ⟶ T')
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) :
    (Aut.asIso ((F.automorphismPresheaf x).map f a)).hom =
      (F.mapComp' T.unop.hom.op.toLoc f.unop.left.op.toLoc T'.unop.hom.op.toLoc
          (by rw [← Over.w f.unop]; rfl)).hom.toNatTrans.app x ≫
        (F.map f.unop.left.op.toLoc).toFunctor.map a.asIso.hom ≫
        (F.mapComp' T.unop.hom.op.toLoc f.unop.left.op.toLoc T'.unop.hom.op.toLoc
          (by rw [← Over.w f.unop]; rfl)).inv.toNatTrans.app x := by
  -- Restriction in `presheafHom` is `pullHom`, which is defined as this conjugation.
  rw [automorphismPresheaf_map_hom]
  rfl

/-- The inverse of a restricted automorphism is the restriction of its inverse. -/
@[simp↓]
theorem automorphismPresheaf_map_inv {T T' : (Over U)ᵒᵖ} (f : T ⟶ T')
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) :
    (Aut.asIso ((F.automorphismPresheaf x).map f a)).inv =
      (F.presheafHom x x).map f a.asIso.inv := by
  -- The restriction in both presheaves uses the same pullback of local morphisms.
  change (asIso (pullHom a.asIso.hom f.unop.left T'.unop.hom T'.unop.hom
    (Over.w f.unop) (Over.w f.unop))).inv =
      pullHom a.asIso.inv f.unop.left T'.unop.hom T'.unop.hom (Over.w f.unop) (Over.w f.unop)
  rw [asIso_inv, inv_pullHom, IsIso.inv_eq_of_hom_inv_id a.asIso.hom_inv_id]

/-- In groupoid fibres, forgetting that a local automorphism is invertible identifies the
automorphism presheaf with the presheaf of endomorphisms. -/
def automorphismPresheafForgetIso [∀ T : C, IsGroupoid (F.obj (.mk (op T)))] :
    F.automorphismPresheaf x ⋙ forget GrpCat ≅ F.presheafHom x x :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun a ↦ a.asIso.hom
      invFun := fun f ↦ .of (asIso f)
      left_inv := fun _ ↦ Aut.ext (Iso.ext rfl)
      right_inv := fun _ ↦ rfl }) (fun f ↦ by
    apply ConcreteCategory.hom_ext
    intro a
    exact F.automorphismPresheaf_map_hom x f a)

/-- The forward groupoid comparison takes the underlying local endomorphism. -/
@[simp↓]
theorem automorphismPresheafForgetIso_hom_app_apply
    [∀ T : C, IsGroupoid (F.obj (.mk (op T)))] (T : (Over U)ᵒᵖ)
    (a : Aut ((F.map T.unop.hom.op.toLoc).toFunctor.obj x)) :
    (F.automorphismPresheafForgetIso x).hom.app T a = a.asIso.hom := by
  unfold automorphismPresheafForgetIso
  rfl

/-- The inverse groupoid comparison regards the local endomorphism as invertible. -/
@[simp↓]
theorem automorphismPresheafForgetIso_inv_app_apply
    [∀ T : C, IsGroupoid (F.obj (.mk (op T)))] (T : (Over U)ᵒᵖ)
    (f : (F.presheafHom x x).obj T) :
    (F.automorphismPresheafForgetIso x).inv.app T f = Aut.of (asIso f) := by
  unfold automorphismPresheafForgetIso
  rfl

/-- If local endomorphisms satisfy descent, so do the automorphisms. -/
theorem isSheaf_automorphismPresheaf (J : GrothendieckTopology C)
    (hEnd : Presheaf.IsSheaf (J.over U) (F.presheafHom x x)) :
    Presheaf.IsSheaf (J.over U) (F.automorphismPresheaf x) := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget GrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  have hHom := (isSheaf_iff_isSheaf_of_type _ _).1 hEnd
  intro T R hR a ha
  let homs : R.arrows.FamilyOfElements (F.presheafHom x x) := fun _ f hf ↦ (a f hf).asIso.hom
  let invs : R.arrows.FamilyOfElements (F.presheafHom x x) := fun _ f hf ↦ (a f hf).asIso.inv
  have hHoms : homs.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ eq
    exact (F.automorphismPresheaf_map_hom x g₁.op _).symm.trans
      ((congrArg (fun b : Aut ((F.map Z.hom.op.toLoc).toFunctor.obj x) ↦ b.asIso.hom)
        (ha g₁ g₂ h₁ h₂ eq)).trans (F.automorphismPresheaf_map_hom x g₂.op _))
  have hInvs : invs.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ eq
    exact (F.automorphismPresheaf_map_inv x g₁.op _).symm.trans
      ((congrArg (fun b : Aut ((F.map Z.hom.op.toLoc).toFunctor.obj x) ↦ b.asIso.inv)
        (ha g₁ g₂ h₁ h₂ eq)).trans (F.automorphismPresheaf_map_inv x g₂.op _))
  let h := hHom R hR
  obtain ⟨f, hf, -⟩ := h homs hHoms
  obtain ⟨g, hg, -⟩ := h invs hInvs
  have hComp (p q : (F.presheafHom x x).obj (op T))
      (hpq : ∀ ⦃Y : Over U⦄ (k : Y ⟶ T), R k →
        (F.presheafHom x x).map k.op p ≫ (F.presheafHom x x).map k.op q = 𝟙 _) :
      p ≫ q = 𝟙 _ := by
    apply h.isSeparatedFor.ext
    intro Y k hk
    simp only [presheafHom_map, TypeCat.ofHom_apply, Quiver.Hom.unop_op]
    rw [pullHom_comp p q k.left Y.hom Y.hom Y.hom (Over.w k) (Over.w k) (Over.w k),
      pullHom_id_self]
    exact hpq k hk
  have hfg := hComp f g fun _ k hk ↦ by
    rw [hf k hk, hg k hk]
    exact (a k hk).asIso.hom_inv_id
  have hgf := hComp g f fun _ k hk ↦ by
    rw [hg k hk, hf k hk]
    exact (a k hk).asIso.inv_hom_id
  refine ⟨Aut.of ⟨f, g, hfg, hgf⟩, ?_, ?_⟩
  · intro Y k hk
    exact Aut.ext (Iso.ext ((F.automorphismPresheaf_map_hom x k.op _).trans (hf k hk)))
  · intro b hb
    apply Aut.ext
    apply Iso.ext
    apply h.isSeparatedFor.ext
    intro Y k hk
    exact (F.automorphismPresheaf_map_hom x k.op b).symm.trans
      ((congrArg (fun c : Aut ((F.map Y.hom.op.toLoc).toFunctor.obj x) ↦ c.asIso.hom)
        (hb k hk)).trans (hf k hk).symm)

/-- The group-valued sheaf of automorphisms of an object of a prestack. -/
@[expose, simps obj]
def automorphismGroup (J : GrothendieckTopology C) [F.IsPrestack J] : Sheaf (J.over U) GrpCat :=
  ⟨F.automorphismPresheaf x, F.isSheaf_automorphismPresheaf x J (IsPrestack.isSheaf J x x)⟩

end CategoryTheory.Pseudofunctor
