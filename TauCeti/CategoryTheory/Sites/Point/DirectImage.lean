/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Point.Category

/-!
# Stalks of direct images at points of a site

Let `F : (C, J) ⥤ (D, K)` be a functor, `Φ` a point of `(D, K)` and `Ψ` a point of `(C, J)`.
A natural map of fibres `η : Ψ.fiber ⟶ F ⋙ Φ.fiber` chooses, for each point of `Ψ` over `U`, a
lift over `F.obj U`, naturally in `U`. It induces a natural map from the `Ψ`-stalk of the
restriction `F.op ⋙ P` of a presheaf `P` on `D` to the `Φ`-stalk of `P`
(`Point.presheafPushforwardCompPresheafFiber`), and, for continuous `F`, from the `Ψ`-stalk of
the direct image `F_* S` of a sheaf `S` to the `Φ`-stalk of `S`
(`Point.sheafPushforwardCompSheafFiber`). Both take the germ of a section over `U` to its germ
over `F.obj U` at the chosen lift.

## Main declarations

* `Point.presheafPushforwardCompPresheafFiber`, `Point.sheafPushforwardCompSheafFiber`: the stalk
  maps.
* `Point.toPresheafFiber_presheafPushforwardCompPresheafFiber_app`,
  `Point.toSheafFiber_sheafPushforwardCompSheafFiber_app`: their germ rules.
* `Point.sheafPushforwardCompSheafFiber_comp_app`,
  `Point.sheafPushforwardCompSheafFiber_precompose_app`,
  `Point.sheafPushforwardCompSheafFiber_id_app`: compatibility with composition of site functors,
  natural transformations of site functors and the identity site functor, where the map becomes
  Mathlib's `Point.Hom.sheafFiber`.

## References

* A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IV, §6.2.
* [Stacks Project, Lemma 59.55.3](https://stacks.math.columbia.edu/tag/0959).
-/

public section

universe w

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology.Point

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (Φ : Point.{w} K) (F : C ⥤ D) {Ψ : Point.{w} J}
  (η : Ψ.fiber ⟶ F ⋙ Φ.fiber) (A : Type*) [Category* A] [HasColimitsOfSize.{w, w} A]

/-- A map from the fibre of `Ψ` to the fibre of `Φ` after `F` induces a natural map from the
`Ψ`-stalk of the restriction of a presheaf along `F` to the `Φ`-stalk of the presheaf. -/
noncomputable def presheafPushforwardCompPresheafFiber :
    (Functor.whiskeringLeft _ _ A).obj F.op ⋙ Ψ.presheafFiber ⟶ Φ.presheafFiber where
  app P := Ψ.presheafFiberDesc (fun U y ↦ Φ.toPresheafFiber (F.obj U) (η.app U y) P) <| by
    intro U V a x
    -- Restriction along `a` in `F.op ⋙ P` is restriction along `F.map a` in `P`.
    refine (Φ.toPresheafFiber_w (F.map a) (η.app U x) P).trans ?_
    congr 1
    exact (ConcreteCategory.congr_hom (η.naturality a) x).symm
  naturality P Q g := Ψ.presheafFiber_hom_ext fun U y ↦ by simp

/-- On germs, the presheaf stalk map takes the section over `U` to its germ over `F.obj U` at the
image of the chosen fibre element. -/
@[reassoc (attr := simp)]
theorem toPresheafFiber_presheafPushforwardCompPresheafFiber_app
    (P : Dᵒᵖ ⥤ A) (U : C) (y : Ψ.fiber.obj U) :
    Ψ.toPresheafFiber U y (F.op ⋙ P) ≫ (Φ.presheafPushforwardCompPresheafFiber F η A).app P =
      Φ.toPresheafFiber (F.obj U) (η.app U y) P :=
  Ψ.toPresheafFiber_presheafFiberDesc (P := F.op ⋙ P)
    (fun U y ↦ Φ.toPresheafFiber (F.obj U) (η.app U y) P) (by intros; simp) U y

variable [F.IsContinuous J K]

/-- A map from the fibre of `Ψ` to the fibre of `Φ` after `F` induces a natural map from the
`Ψ`-stalk of a direct image to the `Φ`-stalk of the original sheaf. -/
noncomputable def sheafPushforwardCompSheafFiber :
    F.sheafPushforwardContinuous A J K ⋙ Ψ.sheafFiber ⟶ Φ.sheafFiber :=
  Functor.whiskerLeft (sheafToPresheaf K A) (presheafPushforwardCompPresheafFiber Φ F η A)

/-- On germs, the stalk map takes the section over `U` to its germ over `F.obj U` at the
image of the chosen fibre element. -/
@[simp]
theorem toSheafFiber_sheafPushforwardCompSheafFiber_app
    (S : Sheaf K A) (U : C) (y : Ψ.fiber.obj U) :
    Ψ.toSheafFiber U y ((F.sheafPushforwardContinuous A J K).obj S) ≫
      (Φ.sheafPushforwardCompSheafFiber F η A).app S =
        Φ.toSheafFiber (F.obj U) (η.app U y) S := by
  rw [toSheafFiber_def, toSheafFiber_def]
  exact Φ.toPresheafFiber_presheafPushforwardCompPresheafFiber_app F η A S.obj U y

-- Explicit: `@[reassoc]` would give the right side the source of the left side, the sections of
-- the direct image over `U`, so later rewrites on the right side would not match.
/-- The germ rule `Point.toSheafFiber_sheafPushforwardCompSheafFiber_app` for the stalk map
followed by a further map `h` out of the `Φ`-stalk. -/
@[simp]
theorem toSheafFiber_sheafPushforwardCompSheafFiber_app_assoc
    (S : Sheaf K A) (U : C) (y : Ψ.fiber.obj U) {Z : A} (h : Φ.sheafFiber.obj S ⟶ Z) :
    Ψ.toSheafFiber U y ((F.sheafPushforwardContinuous A J K).obj S) ≫
      (Φ.sheafPushforwardCompSheafFiber F η A).app S ≫ h =
        Φ.toSheafFiber (F.obj U) (η.app U y) S ≫ h :=
  (Category.assoc _ _ _).symm.trans
    (eq_whisker (Φ.toSheafFiber_sheafPushforwardCompSheafFiber_app F η A S U y) h)

/-- Restriction to the final stalk along a composite is restriction along its two factors. -/
theorem sheafPushforwardCompSheafFiber_comp_app
    {E : Type*} [Category* E] {L : GrothendieckTopology E}
    (Ξ : Point.{w} L) (G : D ⥤ E) [G.IsContinuous K L]
    (θ : Φ.fiber ⟶ G ⋙ Ξ.fiber) (S : Sheaf L A) :
    letI := Functor.isContinuous_comp F G J K L
    Ψ.sheafFiber.map ((Functor.sheafPushforwardContinuousComp F G A J K L).hom.app S) ≫
        (Ξ.sheafPushforwardCompSheafFiber (F ⋙ G)
          (η ≫ Functor.whiskerLeft F θ ≫ (Functor.associator F G Ξ.fiber).inv) A).app S =
      (Φ.sheafPushforwardCompSheafFiber F η A).app
          ((G.sheafPushforwardContinuous A K L).obj S) ≫
        (Ξ.sheafPushforwardCompSheafFiber G θ A).app S := by
  let := Functor.isContinuous_comp F G J K L
  refine Ψ.sheafFiber_hom_ext fun U x ↦ ?_
  rw [toSheafFiber_naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [toSheafFiber_sheafPushforwardCompSheafFiber_app_assoc,
    toSheafFiber_sheafPushforwardCompSheafFiber_app,
    toSheafFiber_sheafPushforwardCompSheafFiber_app]
  simp only [Functor.sheafPushforwardContinuousComp_hom_app_hom_app, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app]
  -- The identity is taken in the sections of the direct image along `F ⋙ G` over `U`.
  exact Category.id_comp _

/-- Replacing the site functor by a natural transformation transports the chosen fibre
elements by that transformation. -/
theorem sheafPushforwardCompSheafFiber_precompose_app
    {F' : C ⥤ D} [F'.IsContinuous J K] (α : F ⟶ F') (S : Sheaf K A) :
    Ψ.sheafFiber.map ((Functor.sheafPushforwardContinuousNatTrans α A J K).app S) ≫
        (Φ.sheafPushforwardCompSheafFiber F η A).app S =
      (Φ.sheafPushforwardCompSheafFiber F' (η ≫ Functor.whiskerRight α Φ.fiber) A).app S := by
  refine Ψ.sheafFiber_hom_ext fun U y ↦ ?_
  rw [toSheafFiber_naturality_assoc, toSheafFiber_sheafPushforwardCompSheafFiber_app,
    toSheafFiber_sheafPushforwardCompSheafFiber_app]
  simp only [Functor.sheafPushforwardContinuousNatTrans_app_hom, Functor.whiskerRight_app,
    NatTrans.op_app, NatTrans.comp_app]
  -- Restriction along `α.app U` starts in the sections of the direct image along `F'` over `U`.
  exact Φ.toSheafFiber_w (α.app U) (η.app U y) S

/-- Along the identity site functor, the stalk map for a morphism of points `f` is the stalk map
`Point.Hom.sheafFiber f`, once the direct image is identified with the sheaf itself. -/
theorem sheafPushforwardCompSheafFiber_id_app {Φ₁ Φ₂ : Point.{w} J} (f : Φ₁ ⟶ Φ₂)
    (S : Sheaf J A) :
    (Φ₁.sheafPushforwardCompSheafFiber (𝟭 C) (f.hom ≫ (Functor.leftUnitor Φ₁.fiber).inv) A).app S =
      Φ₂.sheafFiber.map ((Functor.sheafPushforwardContinuousId A J).hom.app S) ≫
        (Hom.sheafFiber f).app S := by
  refine Φ₂.sheafFiber_hom_ext (S := (Functor.sheafPushforwardContinuous (𝟭 C) A J J).obj S)
    fun U y ↦ ?_
  rw [toSheafFiber_sheafPushforwardCompSheafFiber_app, toSheafFiber_naturality_assoc]
  dsimp only [Functor.id_obj]
  rw [Hom.toSheafFiber_sheafFiber_app]
  simp only [Functor.sheafPushforwardContinuousId_hom_app_hom_app, NatTrans.comp_app,
    Functor.leftUnitor_inv_app]
  -- The identity is taken in the sections of the direct image along `𝟭 C` over `U`.
  exact (Category.id_comp _).symm

/-- Along the identity site functor and the identity fibre map, the stalk map is the stalk of
the identification of the direct image with the sheaf itself. -/
@[simp]
theorem sheafPushforwardCompSheafFiber_leftUnitor_inv_app (Θ : Point.{w} J) (S : Sheaf J A) :
    (Θ.sheafPushforwardCompSheafFiber (𝟭 C) (Functor.leftUnitor Θ.fiber).inv A).app S =
      Θ.sheafFiber.map ((Functor.sheafPushforwardContinuousId A J).hom.app S) := by
  simpa using Θ.sheafPushforwardCompSheafFiber_id_app A (𝟙 Θ) S

end CategoryTheory.GrothendieckTopology.Point
