/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import TauCeti.CategoryTheory.Monoidal.Comod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Comap
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualComonoid

/-!
# Modules over a monoid are comodules over its dual

Let a monoidal category `C` act on `D`, let `A` be a monoid object of `C` with left dual `B`, given
by an exact pairing `p : ExactPairing B A`, and give `B` the dual comonoid structure
`p.comonObj`. The adjunction between the actions of `A` and of `B` on `D` turns a morphism
`A ⊙ₗ X ⟶ X` into a morphism `X ⟶ B ⊙ₗ X`. This file shows that actions of `A` correspond to
coactions of `B`, and that this is an equivalence of categories `Mod D A ≌ Comod D B` which is the
identity on underlying objects and morphisms. Restriction of scalars along a morphism of monoids
corresponds to corestriction along its mate.

## Main definitions

* `TauCeti.Comod.ofMod`, `TauCeti.Comod.toMod`: the two functors.
* `TauCeti.Comod.modEquivalence`: the equivalence between modules over `A` and comodules over `B`.
* `TauCeti.Comod.comapCompOfMod`: compatibility with change of monoid.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.8.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory ComonObj MonObj MonoidalLeftAction
open scoped MonoidalLeftAction

namespace TauCeti.Comod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalLeftAction C D] {A A' B B' : C}
  (p : ExactPairing B A)

section

variable {X Y : D} {s : A ⊙ₗ X ⟶ X} {c : X ⟶ B ⊙ₗ X} {s' : A ⊙ₗ Y ⟶ Y} {c' : Y ⟶ B ⊙ₗ Y}

variable [MonObj A] in
/-- Under the pairing, the counit law of a coaction is the unit law of the action. -/
private theorem counit_iff (h : A ⊴ₗ c ≫ actionPairingCounit B A X = s) :
    letI := p.comonObj
    c ≫ ε[B] ⊵ₗ X = (λₗ X).inv ↔ η[A] ⊵ₗ X ≫ s = (λₗ X).hom := by
  let := p.comonObj
  have key : 𝟙_ C ⊴ₗ (c ≫ ε[B] ⊵ₗ X) ≫ actionPairingCounit (𝟙_ C) (𝟙_ C) X =
      η[A] ⊵ₗ X ≫ s := by
    rw [ExactPairing.comonObj_counit, actionHomRight_comp, Category.assoc,
      actionHomRight_leftMate_comp_actionPairingCounit, action_exchange_assoc, h]
  have key' : 𝟙_ C ⊴ₗ (λₗ X).inv ≫ actionPairingCounit (𝟙_ C) (𝟙_ C) X = (λₗ X).hom := by
    simp [actionPairingCounit_unit]
  rw [← key, ← key']
  exact ⟨fun e => by rw [e], eq_of_actionHomRight_comp_actionPairingCounit_eq _ _⟩

variable [MonObj A] in
/-- Under the pairing, the coassociativity of a coaction is the associativity of the action. -/
private theorem comul_iff (h : A ⊴ₗ c ≫ actionPairingCounit B A X = s) :
    letI := p.comonObj
    c ≫ Δ[B] ⊵ₗ X = c ≫ B ⊴ₗ c ≫ (αₗ B B X).inv ↔
      μ[A] ⊵ₗ X ≫ s = (αₗ A A X).hom ≫ A ⊴ₗ s ≫ s := by
  let := p.comonObj
  have key : (A ⊗ A) ⊴ₗ (c ≫ Δ[B] ⊵ₗ X) ≫ actionPairingCounit (B ⊗ B) (A ⊗ A) X =
      μ[A] ⊵ₗ X ≫ s := by
    rw [ExactPairing.comonObj_comul, actionHomRight_comp, Category.assoc,
      actionHomRight_leftMate_comp_actionPairingCounit, action_exchange_assoc, h]
  have key' : (A ⊗ A) ⊴ₗ (c ≫ B ⊴ₗ c ≫ (αₗ B B X).inv) ≫
      actionPairingCounit (B ⊗ B) (A ⊗ A) X = (αₗ A A X).hom ≫ A ⊴ₗ s ≫ s := by
    simp only [actionPairingCounit_tensorObj, tensor_actionHomRight, Category.assoc,
      Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [actionHomRight_comp A c, Category.assoc, actionPairingCounit_naturality, reassoc_of% h,
      actionHomRight_comp_assoc, h]
  rw [← key, ← key']
  exact ⟨fun e => by rw [e], eq_of_actionHomRight_comp_actionPairingCounit_eq _ _⟩

/-- Under the pairing, morphisms commuting with coactions are morphisms commuting with the
actions. -/
private theorem hom_iff (h : A ⊴ₗ c ≫ actionPairingCounit B A X = s)
    (h' : A ⊴ₗ c' ≫ actionPairingCounit B A Y = s') (f : X ⟶ Y) :
    f ≫ c' = c ≫ B ⊴ₗ f ↔ s ≫ f = A ⊴ₗ f ≫ s' := by
  have key : A ⊴ₗ (f ≫ c') ≫ actionPairingCounit B A Y = A ⊴ₗ f ≫ s' := by
    rw [actionHomRight_comp, Category.assoc, h']
  have key' : A ⊴ₗ (c ≫ B ⊴ₗ f) ≫ actionPairingCounit B A Y = s ≫ f := by
    rw [actionHomRight_comp, Category.assoc, actionPairingCounit_naturality, reassoc_of% h]
  rw [← key, ← key', eq_comm]
  exact ⟨fun e => by rw [e], eq_of_actionHomRight_comp_actionPairingCounit_eq _ _⟩

/-- The coaction corresponding to an action recovers it. -/
private theorem recover_action (s : A ⊙ₗ X ⟶ X) :
    A ⊴ₗ (actionPairingUnit B A X ≫ B ⊴ₗ s) ≫ actionPairingCounit B A X = s := by
  rw [actionHomRight_comp, Category.assoc, actionPairingCounit_naturality,
    reassoc_of% actionPairing_left_triangle B A X]

end

variable (D) [MonObj A]

/-- The functor from modules over `A` to comodules over its left dual `B`: the coaction
`X ⟶ B ⊙ₗ X` is the coevaluation followed by the action of `A`. -/
@[expose, simps]
noncomputable def ofMod : letI := p.comonObj; Mod D A ⥤ Comod D B :=
  letI := p.comonObj
  { obj M :=
      { X := M.X
        coact := actionPairingUnit B A M.X ≫ B ⊴ₗ γ[A, M.X]
        coact_counit := by exact (counit_iff p (recover_action p _)).2 (ModObj.one_smul M.X)
        coact_comul := by exact (comul_iff p (recover_action p _)).2 (ModObj.mul_smul M.X) }
    map f :=
      { hom := f.hom
        hom_coact := by
          exact (hom_iff p (recover_action p _) (recover_action p _) f.hom).2
            IsModHom.smul_hom } }

/-- The functor from comodules over the left dual `B` of `A` to modules over `A`: the action
`A ⊙ₗ X ⟶ X` is the coaction of `B` followed by the evaluation. -/
@[expose, simps]
noncomputable def toMod : letI := p.comonObj; Comod D B ⥤ Mod D A :=
  letI := p.comonObj
  { obj N :=
      { X := N.X
        mod :=
          { smul := A ⊴ₗ N.coact ≫ actionPairingCounit B A N.X
            one_smul := by exact (counit_iff p rfl).1 N.coact_counit
            mul_smul := by exact (comul_iff p rfl).1 N.coact_comul } }
    map f := Mod.Hom.mk' f.hom (by exact (hom_iff p rfl rfl f.hom).1 f.hom_coact) }

/-- The module recovered from the coaction of a module `M` is isomorphic to `M`. -/
private noncomputable def recoverIso (M : Mod D A) :
    letI := p.comonObj
    (toMod D p).obj ((ofMod D p).obj M) ≅ M :=
  letI := p.comonObj
  Mod.mkIso (M := (toMod D p).obj ((ofMod D p).obj M)) (N := M) (Iso.refl M.X) <| by
    -- Write out the action recovered from the coaction of `M`.
    change (A ⊴ₗ (actionPairingUnit B A M.X ≫ B ⊴ₗ γ[A, M.X]) ≫ actionPairingCounit B A M.X) ≫
      𝟙 M.X = A ⊴ₗ 𝟙 M.X ≫ γ[A, M.X]
    rw [recover_action, actionHomRight_id, Category.id_comp, Category.comp_id]

private theorem recoverIso_hom_hom (M : Mod D A) : (recoverIso D p M).hom.hom = 𝟙 M.X :=
  Mod.mkIso_hom_hom (M := (toMod D p).obj ((ofMod D p).obj M)) (N := M) (Iso.refl M.X) _

private theorem recoverIso_inv_hom (M : Mod D A) : (recoverIso D p M).inv.hom = 𝟙 M.X :=
  Mod.mkIso_inv_hom (M := (toMod D p).obj ((ofMod D p).obj M)) (N := M) (Iso.refl M.X) _

/-- Turning an action into a coaction and back recovers the module. -/
noncomputable def ofModCompToMod :
    letI := p.comonObj
    ofMod D p ⋙ toMod D p ≅ 𝟭 (Mod D A) :=
  letI := p.comonObj
  NatIso.ofComponents (recoverIso D p) fun {M N} f => Mod.hom_ext _ _ <|
    (congrArg (f.hom ≫ ·) (recoverIso_hom_hom D p N)).trans <|
      ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm).trans
        (congrArg (· ≫ f.hom) (recoverIso_hom_hom D p M)).symm

/-- Turning a coaction into an action and back recovers the comodule. -/
noncomputable def toModCompOfMod :
    letI := p.comonObj
    toMod D p ⋙ ofMod D p ≅ 𝟭 (Comod D B) :=
  letI := p.comonObj
  NatIso.ofComponents
    (fun N => isoMk (M := (ofMod D p).obj ((toMod D p).obj N)) (N := N) (Iso.refl N.X) <| by
      exact (hom_iff p (s := A ⊴ₗ N.coact ≫ actionPairingCounit B A N.X)
        (recover_action p _) rfl (𝟙 N.X)).2 <| by
          rw [actionHomRight_id, Category.id_comp, Category.comp_id])
    fun f => hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)

@[simp]
theorem ofModCompToMod_hom_app_hom (M : Mod D A) :
    ((ofModCompToMod D p).hom.app M).hom = 𝟙 M.X :=
  recoverIso_hom_hom D p M

@[simp]
theorem ofModCompToMod_inv_app_hom (M : Mod D A) :
    ((ofModCompToMod D p).inv.app M).hom = 𝟙 M.X :=
  recoverIso_inv_hom D p M

@[simp]
theorem toModCompOfMod_hom_app_hom : letI := p.comonObj; ∀ N : Comod D B,
    ((toModCompOfMod D p).hom.app N).hom = 𝟙 N.X :=
  fun _ => (rfl)

@[simp]
theorem toModCompOfMod_inv_app_hom : letI := p.comonObj; ∀ N : Comod D B,
    ((toModCompOfMod D p).inv.app N).hom = 𝟙 N.X :=
  fun _ => (rfl)

/-- Modules over a monoid object `A` are equivalent to comodules over its left dual. -/
-- Exposed so that the functors reduce in the types of the unit and counit projections.
@[expose, simps]
noncomputable def modEquivalence : letI := p.comonObj; Mod D A ≌ Comod D B :=
  letI := p.comonObj
  { functor := ofMod D p
    inverse := toMod D p
    unitIso := (ofModCompToMod D p).symm
    counitIso := toModCompOfMod D p
    functor_unitIso_comp M := by
      exact hom_ext <|
        (congrArg (· ≫ 𝟙 M.X) (ofModCompToMod_inv_app_hom D p M)).trans (Category.comp_id _) }

/-- Restricting scalars along a morphism of monoids `f : A ⟶ A'` corresponds to corestricting
comodules along its mate `B' ⟶ B`. -/
noncomputable def comapCompOfMod [MonObj A'] (p' : ExactPairing B' A') (f : A ⟶ A') [IsMonHom f] :
    letI := p.comonObj
    letI := p'.comonObj
    haveI := ExactPairing.isComonHom_leftMate p p' f
    Mod.comap f ⋙ ofMod D p ≅ ofMod D p' ⋙ corestrict (ExactPairing.leftMate p p' f) :=
  letI := p.comonObj
  letI := p'.comonObj
  haveI := ExactPairing.isComonHom_leftMate p p' f
  NatIso.ofComponents
    (fun M => isoMk (M := (ofMod D p).obj ((Mod.comap f).obj M))
      (N := (corestrict (ExactPairing.leftMate p p' f)).obj ((ofMod D p').obj M))
      (Iso.refl M.X) <| by
      exact (hom_iff p (s := f ⊵ₗ M.X ≫ γ[A', M.X]) (s' := f ⊵ₗ M.X ≫ γ[A', M.X])
        (c' := (actionPairingUnit B' A' M.X ≫ B' ⊴ₗ γ[A', M.X]) ≫
          ExactPairing.leftMate p p' f ⊵ₗ M.X)
        (recover_action p _) (by
          rw [actionHomRight_comp, Category.assoc,
            actionHomRight_leftMate_comp_actionPairingCounit, action_exchange_assoc,
            recover_action]) (𝟙 M.X)).2 <| by
          rw [actionHomRight_id, Category.id_comp, Category.comp_id])
    fun f => hom_ext ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)

@[simp]
theorem comapCompOfMod_hom_app_hom [MonObj A'] (p' : ExactPairing B' A') (f : A ⟶ A') [IsMonHom f]
    (M : Mod D A') :
    letI := p.comonObj
    ((comapCompOfMod D p p' f).hom.app M).hom = 𝟙 M.X :=
  (rfl)

@[simp]
theorem comapCompOfMod_inv_app_hom [MonObj A'] (p' : ExactPairing B' A') (f : A ⟶ A') [IsMonHom f]
    (M : Mod D A') :
    letI := p.comonObj
    ((comapCompOfMod D p p' f).inv.app M).hom = 𝟙 M.X :=
  (rfl)

end TauCeti.Comod
