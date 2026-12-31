/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Sheaves of commutative rings are sheaves of rings

On any site, composing a sheaf of commutative rings with `forget₂ CommRingCat RingCat` gives a sheaf
of rings (`CategoryTheory.GrothendieckTopology.hasSheafCompose_forget₂_commRingCat`). This includes
large sites such as the big sites of schemes, on which `forget₂ CommRingCat RingCat` is not known
to preserve the limits that the sheaf condition involves. The sheafification lift of a map
to a sheaf of commutative rings also induces a map of the underlying ring sheaves.

A ring homomorphism `c` from a semiring `L` to the global sections of a sheaf of commutative rings,
its sections over a terminal object, makes `L` act on the sections over every object, through
`CategoryTheory.Sheaf.coefficientHom`.
-/

public section

open CategoryTheory Limits Opposite

universe u w

/-- Sheaves of commutative rings are sheaves of rings, on any site. This includes large sites such
as the big sites of schemes, on which `forget₂ CommRingCat RingCat` is not known to preserve the
limits that the sheaf condition involves. -/
instance CategoryTheory.GrothendieckTopology.hasSheafCompose_forget₂_commRingCat {C : Type*}
    [Category* C] (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u}) where
  isSheaf P hP := by
    rw [Presheaf.isSheaf_iff_isLimit] at hP ⊢
    refine fun X S hS ↦ (hP S hS).map fun hc ↦ ?_
    -- The limit in `CommRingCat` is preserved by the forgetful functor to types, so its
    -- underlying sections form a small type. Then `RingCat` has the corresponding limit, and
    -- `forget₂ CommRingCat RingCat`, which creates it, preserves it.
    have hc' := isLimitOfPreserves (forget₂ CommRingCat CommMonCat ⋙ forget CommMonCat) hc
    have : Small.{u} ((S.arrows.diagram.op ⋙ P) ⋙ forget CommRingCat).sections :=
      ⟨_, ⟨(Types.isLimitEquivSections hc').symm⟩⟩
    have : Small.{u} (((S.arrows.diagram.op ⋙ P) ⋙ forget₂ CommRingCat RingCat) ⋙
      forget RingCat).sections := this
    exact isLimitOfPreserves (forget₂ CommRingCat RingCat) hc

/-! ### Coefficients -/

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {B : Sheaf J CommRingCat.{u}}
  {L : Type w} [Semiring L] {T : C} (hT : IsTerminal T) (c : L →+* B.obj.obj (op T))

variable (B) in
/-- The ring homomorphism from `L` to the sections of `B` over `U` given by a ring homomorphism `c`
from `L` to the global sections of `B`. -/
def coefficientHom (U : Cᵒᵖ) : L →+* B.obj.obj U :=
  (B.obj.map (hT.from U.unop).op).hom.comp c

theorem coefficientHom_apply (U : Cᵒᵖ) (a : L) :
    B.coefficientHom hT c U a = B.obj.map (hT.from U.unop).op (c a) :=
  (rfl)

/-- Over the terminal object, the coefficients are given by `c`. -/
@[simp]
theorem coefficientHom_self : B.coefficientHom hT c (op T) = c := by
  ext a
  rw [coefficientHom_apply, hT.hom_ext (hT.from _) (𝟙 T), op_id, B.obj.map_id,
    CommRingCat.id_apply]

/-- The coefficients are compatible with restriction. -/
@[simp]
theorem map_coefficientHom {U V : Cᵒᵖ} (f : U ⟶ V) (a : L) :
    B.obj.map f (B.coefficientHom hT c U a) = B.coefficientHom hT c V a := by
  rw [coefficientHom_apply, coefficientHom_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
    show (hT.from U.unop).op ≫ f = (hT.from V.unop).op from Quiver.Hom.unop_inj (hT.hom_ext _ _)]

variable {c} in
/-- If an endomorphism `φ` of `B` acts on the coefficients through `σ` on global sections, then it
does so on the sections over every object. -/
theorem app_coefficientHom {φ : B ⟶ B} {σ : L → L}
    (hc : ∀ a, φ.hom.app (op T) (c a) = c (σ a)) (U : Cᵒᵖ) (a : L) :
    φ.hom.app U (B.coefficientHom hT c U a) = B.coefficientHom hT c U (σ a) := by
  rw [coefficientHom_apply, coefficientHom_apply, NatTrans.naturality_apply, hc]

end CategoryTheory.Sheaf

/-! ### Lifts to the sheafification -/

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {A : Cᵒᵖ ⥤ CommRingCat.{u}} (B : Sheaf J CommRingCat.{u}) (φ : A ⟶ B.obj)
  [HasWeakSheafify J CommRingCat.{u}]

/-- The extension of a presheaf ring map to the sheafification of its source, viewed as a
morphism of sheaves of rings. -/
noncomputable def sheafifyLiftToRingCat :
    (sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u})).obj
      ((presheafToSheaf J CommRingCat.{u}).obj A) ⟶
      (sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u})).obj B :=
  ⟨Functor.whiskerRight (sheafifyLift J φ B.property) (forget₂ CommRingCat.{u} RingCat.{u})⟩

/-- The underlying presheaf map of the extended ring map is the sheafification lift
followed by forgetting commutativity. -/
theorem sheafifyLiftToRingCat_hom :
    (B.sheafifyLiftToRingCat φ).hom =
      Functor.whiskerRight (sheafifyLift J φ B.property) (forget₂ CommRingCat RingCat) :=
  (rfl)

/-- The extension of a presheaf ring map factors the original map through sheafification. -/
@[reassoc (attr := simp)]
theorem toSheafify_comp_sheafifyLiftToRingCat_hom :
    Functor.whiskerRight (toSheafify J A) (forget₂ CommRingCat RingCat) ≫
      (B.sheafifyLiftToRingCat φ).hom = Functor.whiskerRight φ (forget₂ CommRingCat RingCat) := by
  rw [sheafifyLiftToRingCat_hom, ← Functor.whiskerRight_comp, toSheafify_sheafifyLift]

/-- The extended ring map agrees with the original on images of presheaf sections. -/
@[simp]
theorem sheafifyLiftToRingCat_hom_app_toSheafify_apply (U : Cᵒᵖ) (r : A.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
      ((B.sheafifyLiftToRingCat φ).hom.app U ((toSheafify J A).app U r) = φ.app U r) :=
  congrArg (fun (g : A ⟶ B.obj) ↦ g.app U r) (toSheafify_sheafifyLift J φ B.property)

end CategoryTheory.Sheaf
