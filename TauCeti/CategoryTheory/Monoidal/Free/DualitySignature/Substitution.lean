/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.DualitySignature.Basic

/-!
# Substitution of rigid expressions for coupons

A `DualitySignature.Substitution S T` replaces each generating object of `S` by a formal rigid
object over `T` and each coupon of `S` by a raw rigid morphism expression over `T` whose source
and target are the substituted boundaries. The boundaries are substituted by the object
substitution `RigidObject.subst`, so a generator may be replaced by the unit, by a tensor product
of several ports or by a formal dual, and a formal dual in a coupon boundary becomes the formal
dual of the replacing object. By `RigidObject.normalize_subst`, the winding word of a substituted
boundary is the winding word substitution `WindingWord.subst`: a replacing word at a port of
level `n` is transported through `n` duals, without reduction of levels modulo two.

`FreeRigid.Hom.subst` performs this replacement on raw expressions before quotienting by the
rigid monoidal axioms. It sends every structural generator, including the evaluations and
coevaluations of the formal right and left duals, to the same structural generator at the
substituted objects, so `FreeRigid.HomEquiv.subst` shows that it respects the axioms of a monoidal
category and the zigzag identities, with no condition on the replacing coupons. On equivalence
classes, `Substitution.toFunctor` is the induced functor `S.FreeRigid ⥤ T.FreeRigid`. It is
strict monoidal, sends the chosen duals, evaluations and coevaluations of `S.FreeRigid` to those
of `T.FreeRigid` (`Substitution.toFunctor_mapRightDualIso`,
`Substitution.toFunctor_mapLeftDualIso`), and `Substitution.toFunctor_map_homMk` identifies its
action on representatives with raw substitution.

Substitutions compose: `Substitution.comp σ τ` substitutes `τ` into the replacements chosen by
`σ`, and `Substitution.id S` replaces every generator by itself. On raw expressions,
`FreeRigid.Hom.subst_subst_heq` and `FreeRigid.Hom.subst_substitutionId_heq` show that
substituting `σ` and then `τ` is substituting `σ.comp τ`, and that the identity substitution
changes nothing. These are heterogeneous equalities, because the boundaries agree only up to the
propositional identities `RigidObject.subst_subst` and `RigidObject.subst_self`. Consequently
composition is associative with the identity substitution as a two-sided unit
(`Substitution.comp_assoc`, `Substitution.id_comp`, `Substitution.comp_id`), and the induced
functors satisfy `Substitution.toFunctor_comp` and `Substitution.toFunctor_id`.

## Main definitions and results

* `TauCeti.DualitySignature.Substitution S T`: typed substitutions between duality signatures,
  across independent universes.
* `FreeRigid.Hom.subst` and `FreeRigid.HomEquiv.subst`: raw substitution and its soundness for the
  rigid monoidal axioms.
* `FreeRigid.Hom.subst_subst_heq_of_comm`: commuting squares of substitutions act equally
  on raw expressions across the boundary identifications.
* `Substitution.toFunctor`: the induced strict monoidal functor, preserving chosen duals.
* `Substitution.id` and `Substitution.comp`, with `id_comp`, `comp_id`, `comp_assoc`,
  `toFunctor_id` and `toFunctor_comp`.

The design parallels the monoidal `TauCeti.TensorSignature.Substitution` and the braided
`TauCeti.TensorSignature.BraidedSubstitution`, with formal rigid objects as boundaries.

## References

* A. Joyal and R. Street, *Planar diagrams and tensor algebra*, unpublished manuscript (1988),
  §2 (autonomous tensor schemes).
* P. Selinger, *A survey of graphical languages for monoidal categories*, New Structures for
  Physics, Lecture Notes in Phys. 813 (2011), §4.1.
-/

public section

universe u v u' v' u'' v'' u''' v'''

open CategoryTheory MonoidalCategory

namespace TauCeti.DualitySignature

/-- A typed substitution between duality signatures. Generating objects are replaced by formal
rigid objects, and coupons by raw rigid morphism expressions between the substituted source and
target. The object and coupon types of the two signatures need not have the same universes. -/
@[ext]
structure Substitution (S : DualitySignature.{u, v}) (T : DualitySignature.{u', v'}) where
  /-- The formal rigid object replacing each generating object. -/
  obj : S.Obj → RigidObject T.Obj
  /-- The raw rigid morphism expression replacing each coupon. -/
  coupon : ∀ g : S.Coupon, FreeRigid.Hom ((S.src g).subst obj) ((S.tgt g).subst obj)

variable {S : DualitySignature.{u, v}} {T : DualitySignature.{u', v'}}

namespace FreeRigid

/-- Substitute formal rigid objects for generating objects and raw rigid expressions for coupons.
Every structural generator is sent to the same structural generator at the substituted
objects. -/
def Hom.subst (σ : Substitution S T) :
    ∀ {X Y : RigidObject S.Obj}, Hom X Y → Hom (X.subst σ.obj) (Y.subst σ.obj)
  | _, _, .id X => .id (X.subst σ.obj)
  | _, _, .α_hom X Y Z => .α_hom (X.subst σ.obj) (Y.subst σ.obj) (Z.subst σ.obj)
  | _, _, .α_inv X Y Z => .α_inv (X.subst σ.obj) (Y.subst σ.obj) (Z.subst σ.obj)
  | _, _, .l_hom X => .l_hom (X.subst σ.obj)
  | _, _, .l_inv X => .l_inv (X.subst σ.obj)
  | _, _, .ρ_hom X => .ρ_hom (X.subst σ.obj)
  | _, _, .ρ_inv X => .ρ_inv (X.subst σ.obj)
  | _, _, .ε_right X => .ε_right (X.subst σ.obj)
  | _, _, .η_right X => .η_right (X.subst σ.obj)
  | _, _, .ε_left X => .ε_left (X.subst σ.obj)
  | _, _, .η_left X => .η_left (X.subst σ.obj)
  | _, _, .coupon g => σ.coupon g
  | _, _, .comp f g => (f.subst σ).comp (g.subst σ)
  | _, _, .whiskerLeft X f => (f.subst σ).whiskerLeft (X.subst σ.obj)
  | _, _, .whiskerRight f X => (f.subst σ).whiskerRight (X.subst σ.obj)
  | _, _, .tensor f g => (f.subst σ).tensor (g.subst σ)

@[simp]
theorem Hom.subst_id (σ : Substitution S T) (X : RigidObject S.Obj) :
    (Hom.id X).subst σ = .id (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_coupon (σ : Substitution S T) (g : S.Coupon) :
    (Hom.coupon g).subst σ = σ.coupon g := (rfl)

@[simp]
theorem Hom.subst_comp (σ : Substitution S T) {X Y Z : RigidObject S.Obj} (f : Hom X Y)
    (g : Hom Y Z) : (f.comp g).subst σ = (f.subst σ).comp (g.subst σ) := (rfl)

@[simp]
theorem Hom.subst_tensor (σ : Substitution S T) {W X Y Z : RigidObject S.Obj} (f : Hom W X)
    (g : Hom Y Z) : (f.tensor g).subst σ = (f.subst σ).tensor (g.subst σ) := (rfl)

@[simp]
theorem Hom.subst_whiskerLeft (σ : Substitution S T) (X : RigidObject S.Obj)
    {Y Z : RigidObject S.Obj} (f : Hom Y Z) :
    (f.whiskerLeft X).subst σ = (f.subst σ).whiskerLeft (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_whiskerRight (σ : Substitution S T) {Y Z : RigidObject S.Obj} (f : Hom Y Z)
    (X : RigidObject S.Obj) :
    (f.whiskerRight X).subst σ = (f.subst σ).whiskerRight (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_α_hom (σ : Substitution S T) (X Y Z : RigidObject S.Obj) :
    (Hom.α_hom X Y Z).subst σ = .α_hom (X.subst σ.obj) (Y.subst σ.obj) (Z.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_α_inv (σ : Substitution S T) (X Y Z : RigidObject S.Obj) :
    (Hom.α_inv X Y Z).subst σ = .α_inv (X.subst σ.obj) (Y.subst σ.obj) (Z.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_l_hom (σ : Substitution S T) (X : RigidObject S.Obj) :
    (Hom.l_hom X).subst σ = .l_hom (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_l_inv (σ : Substitution S T) (X : RigidObject S.Obj) :
    (Hom.l_inv X).subst σ = .l_inv (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_ρ_hom (σ : Substitution S T) (X : RigidObject S.Obj) :
    (Hom.ρ_hom X).subst σ = .ρ_hom (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_ρ_inv (σ : Substitution S T) (X : RigidObject S.Obj) :
    (Hom.ρ_inv X).subst σ = .ρ_inv (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_ε_right (σ : Substitution S T) (X : RigidObject S.Obj) :
    (Hom.ε_right X).subst σ = .ε_right (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_η_right (σ : Substitution S T) (X : RigidObject S.Obj) :
    (Hom.η_right X).subst σ = .η_right (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_ε_left (σ : Substitution S T) (X : RigidObject S.Obj) :
    (Hom.ε_left X).subst σ = .ε_left (X.subst σ.obj) := (rfl)

@[simp]
theorem Hom.subst_η_left (σ : Substitution S T) (X : RigidObject S.Obj) :
    (Hom.η_left X).subst σ = .η_left (X.subst σ.obj) := (rfl)

/-- Substitution preserves the relation generated by the axioms of a monoidal category and the
zigzag identities: each axiom is sent to the same axiom at the substituted objects. No equation
between the replacing coupons is required. -/
theorem HomEquiv.subst (σ : Substitution S T) {X Y : RigidObject S.Obj} {f g : Hom X Y}
    (h : HomEquiv f g) : HomEquiv (f.subst σ) (g.subst σ) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | whiskerLeft _ _ _ _ ih => exact .whiskerLeft _ _ _ ih
  | whiskerRight _ _ _ _ ih => exact .whiskerRight _ _ _ ih
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂
  | tensorHom_def => exact .tensorHom_def _ _
  | comp_id => exact .comp_id _
  | id_comp => exact .id_comp _
  | assoc => exact .assoc _ _ _
  | id_tensorHom_id => exact .id_tensorHom_id
  | tensorHom_comp_tensorHom => exact .tensorHom_comp_tensorHom _ _ _ _
  | whiskerLeft_id => exact .whiskerLeft_id _ _
  | id_whiskerRight => exact .id_whiskerRight _ _
  | α_hom_inv => exact .α_hom_inv
  | α_inv_hom => exact .α_inv_hom
  | associator_naturality => exact .associator_naturality _ _ _
  | ρ_hom_inv => exact .ρ_hom_inv
  | ρ_inv_hom => exact .ρ_inv_hom
  | ρ_naturality => exact .ρ_naturality _
  | l_hom_inv => exact .l_hom_inv
  | l_inv_hom => exact .l_inv_hom
  | l_naturality => exact .l_naturality _
  | pentagon => exact .pentagon
  | triangle => exact .triangle
  | right_coevaluation_evaluation => exact .right_coevaluation_evaluation
  | right_evaluation_coevaluation => exact .right_evaluation_coevaluation
  | left_coevaluation_evaluation => exact .left_coevaluation_evaluation
  | left_evaluation_coevaluation => exact .left_evaluation_coevaluation

end FreeRigid

namespace Substitution

open FreeRigid

variable (σ : Substitution S T)

-- Exposed so that `σ.toFunctor.obj` reduces on `𝟙_`, `⊗` and the chosen duals, allowing the
-- monoidal and duality computation rules to be stated directly against identities.
/-- The functor induced by a substitution: it substitutes into the formal rigid object underlying
an object, and into representatives of morphism classes. It is strict monoidal and preserves the
chosen duals with their evaluations and coevaluations. -/
@[expose] def toFunctor : S.FreeRigid ⥤ T.FreeRigid where
  obj X := ⟨X.as.subst σ.obj⟩
  map := Quotient.map (Hom.subst σ) fun _ _ ↦ HomEquiv.subst σ
  map_id X := congrArg (Quotient.mk _) (Hom.subst_id σ X.as)
  map_comp := by
    rintro _ _ _ ⟨f⟩ ⟨g⟩
    exact congrArg (Quotient.mk _) (Hom.subst_comp σ f g)

/-- On objects, `σ.toFunctor` substitutes into the underlying formal rigid object. -/
theorem toFunctor_obj (X : S.FreeRigid) : σ.toFunctor.obj X = ⟨X.as.subst σ.obj⟩ := rfl

/-- `σ.toFunctor` sends each generating object `of a` to its replacement `σ.obj a`. -/
@[simp]
theorem toFunctor_obj_of (a : S.Obj) : σ.toFunctor.obj (of a) = ⟨σ.obj a⟩ := rfl

/-- Applying `σ.toFunctor` to the class of a raw expression gives the class of its
substitution. -/
@[simp]
theorem toFunctor_map_homMk {X Y : RigidObject S.Obj} (f : Hom X Y) :
    σ.toFunctor.map (homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f) = homMk (f.subst σ) := (rfl)

/-- `σ.toFunctor` sends each coupon `g` to the class of `σ.coupon g`. -/
@[simp]
theorem toFunctor_map_coupon (g : S.Coupon) :
    σ.toFunctor.map (FreeRigid.coupon g) = homMk (σ.coupon g) :=
  (congrArg σ.toFunctor.map (homMk_coupon g)).symm.trans (σ.toFunctor_map_homMk (.coupon g))

/-- `σ.toFunctor` preserves tensor products of objects strictly. -/
@[simp]
theorem toFunctor_obj_tensor (X Y : S.FreeRigid) :
    σ.toFunctor.obj (X ⊗ Y) = σ.toFunctor.obj X ⊗ σ.toFunctor.obj Y := rfl

/-- `σ.toFunctor` preserves the tensor unit strictly. -/
@[simp]
theorem toFunctor_obj_tensorUnit : σ.toFunctor.obj (𝟙_ S.FreeRigid) = 𝟙_ T.FreeRigid := rfl

/-- `σ.toFunctor` sends the chosen right dual to the chosen right dual. -/
@[simp]
theorem toFunctor_obj_rightDual (X : S.FreeRigid) : σ.toFunctor.obj Xᘁ = (σ.toFunctor.obj X)ᘁ :=
  rfl

/-- `σ.toFunctor` sends the chosen left dual to the chosen left dual. -/
@[simp]
theorem toFunctor_obj_leftDual (X : S.FreeRigid) :
    σ.toFunctor.obj (ᘁX : S.FreeRigid) = (ᘁ(σ.toFunctor.obj X) : T.FreeRigid) := rfl

/-- `σ.toFunctor` preserves left whiskering strictly. -/
@[simp]
theorem toFunctor_map_whiskerLeft (X : S.FreeRigid) {Y₁ Y₂ : S.FreeRigid} (f : Y₁ ⟶ Y₂) :
    σ.toFunctor.map (X ◁ f) = σ.toFunctor.obj X ◁ σ.toFunctor.map f := by
  induction f using Quotient.inductionOn
  rfl

/-- `σ.toFunctor` preserves right whiskering strictly. -/
@[simp]
theorem toFunctor_map_whiskerRight {X₁ X₂ : S.FreeRigid} (f : X₁ ⟶ X₂) (Y : S.FreeRigid) :
    σ.toFunctor.map (f ▷ Y) = σ.toFunctor.map f ▷ σ.toFunctor.obj Y := by
  induction f using Quotient.inductionOn
  rfl

/-- `σ.toFunctor` preserves tensor products of morphisms strictly. -/
@[simp]
theorem toFunctor_map_tensorHom {X₁ Y₁ X₂ Y₂ : S.FreeRigid} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    σ.toFunctor.map (f ⊗ₘ g) = σ.toFunctor.map f ⊗ₘ σ.toFunctor.map g := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

/-- `σ.toFunctor` sends the forward associator to the forward associator. -/
@[simp]
theorem toFunctor_map_associator_hom (X Y Z : S.FreeRigid) :
    σ.toFunctor.map (α_ X Y Z).hom =
      (α_ (σ.toFunctor.obj X) (σ.toFunctor.obj Y) (σ.toFunctor.obj Z)).hom := (rfl)

/-- `σ.toFunctor` sends the inverse associator to the inverse associator. -/
@[simp]
theorem toFunctor_map_associator_inv (X Y Z : S.FreeRigid) :
    σ.toFunctor.map (α_ X Y Z).inv =
      (α_ (σ.toFunctor.obj X) (σ.toFunctor.obj Y) (σ.toFunctor.obj Z)).inv := (rfl)

/- The unitor lemmas are not `@[simp]`, matching `FreeRigid.lift`: `Functor.LaxMonoidal`
unitality lemmas rewrite unitors back into `map` of a unitor. -/

/-- `σ.toFunctor` sends the forward left unitor to the forward left unitor. -/
theorem toFunctor_map_leftUnitor_hom (X : S.FreeRigid) :
    σ.toFunctor.map (λ_ X).hom = (λ_ (σ.toFunctor.obj X)).hom := (rfl)

/-- `σ.toFunctor` sends the inverse left unitor to the inverse left unitor. -/
theorem toFunctor_map_leftUnitor_inv (X : S.FreeRigid) :
    σ.toFunctor.map (λ_ X).inv = (λ_ (σ.toFunctor.obj X)).inv := (rfl)

/-- `σ.toFunctor` sends the forward right unitor to the forward right unitor. -/
theorem toFunctor_map_rightUnitor_hom (X : S.FreeRigid) :
    σ.toFunctor.map (ρ_ X).hom = (ρ_ (σ.toFunctor.obj X)).hom := (rfl)

/-- `σ.toFunctor` sends the inverse right unitor to the inverse right unitor. -/
theorem toFunctor_map_rightUnitor_inv (X : S.FreeRigid) :
    σ.toFunctor.map (ρ_ X).inv = (ρ_ (σ.toFunctor.obj X)).inv := (rfl)

/-- `σ.toFunctor` sends the evaluation of the chosen right dual to that of the image. -/
@[simp]
theorem toFunctor_map_evaluation_rightDual (X : S.FreeRigid) :
    σ.toFunctor.map (ε_ X Xᘁ) = ε_ (σ.toFunctor.obj X) (σ.toFunctor.obj X)ᘁ := (rfl)

/-- `σ.toFunctor` sends the coevaluation of the chosen right dual to that of the image. -/
@[simp]
theorem toFunctor_map_coevaluation_rightDual (X : S.FreeRigid) :
    σ.toFunctor.map (η_ X Xᘁ) = η_ (σ.toFunctor.obj X) (σ.toFunctor.obj X)ᘁ := (rfl)

/-- `σ.toFunctor` sends the evaluation of the chosen left dual to that of the image. -/
@[simp]
theorem toFunctor_map_evaluation_leftDual (X : S.FreeRigid) :
    σ.toFunctor.map (ε_ (ᘁX : S.FreeRigid) X) =
      ε_ (ᘁ(σ.toFunctor.obj X) : T.FreeRigid) (σ.toFunctor.obj X) := (rfl)

/-- `σ.toFunctor` sends the coevaluation of the chosen left dual to that of the image. -/
@[simp]
theorem toFunctor_map_coevaluation_leftDual (X : S.FreeRigid) :
    σ.toFunctor.map (η_ (ᘁX : S.FreeRigid) X) =
      η_ (ᘁ(σ.toFunctor.obj X) : T.FreeRigid) (σ.toFunctor.obj X) := (rfl)

/-- `σ.toFunctor` is strong monoidal, with identity unit comparison and tensorator. -/
instance : σ.toFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := by
        intros
        dsimp only [Iso.refl_hom, toFunctor_obj_tensor]
        simp
      μIso_hom_natural_right := by
        intros
        dsimp only [Iso.refl_hom, toFunctor_obj_tensor]
        simp
      associativity := by
        intros
        dsimp only [Iso.refl_hom, toFunctor_obj_tensor]
        simp
      left_unitality := by
        intros
        dsimp only [Iso.refl_hom, toFunctor_obj_tensor, toFunctor_obj_tensorUnit]
        simp [toFunctor_map_leftUnitor_hom]
      right_unitality := by
        intros
        dsimp only [Iso.refl_hom, toFunctor_obj_tensor, toFunctor_obj_tensorUnit]
        simp [toFunctor_map_rightUnitor_hom] }

/-- The unit morphism of `σ.toFunctor` is the identity. -/
@[simp]
theorem toFunctor_ε : Functor.LaxMonoidal.ε σ.toFunctor = 𝟙 _ := (rfl)

/-- The counit morphism of `σ.toFunctor` is the identity. -/
@[simp]
theorem toFunctor_η : Functor.OplaxMonoidal.η σ.toFunctor = 𝟙 _ := (rfl)

/-- The tensorator of `σ.toFunctor` is the identity. -/
@[simp]
theorem toFunctor_μ (X Y : S.FreeRigid) : Functor.LaxMonoidal.μ σ.toFunctor X Y = 𝟙 _ := (rfl)

/-- The inverse tensorator of `σ.toFunctor` is the identity. -/
@[simp]
theorem toFunctor_δ (X Y : S.FreeRigid) : Functor.OplaxMonoidal.δ σ.toFunctor X Y = 𝟙 _ :=
  (rfl)

/-- The comparison between the image of the chosen right dual under `σ.toFunctor` and the chosen
right dual of the image is the identity: substitution preserves chosen right duals on the
nose. -/
@[simp]
theorem toFunctor_mapRightDualIso (X : S.FreeRigid) :
    σ.toFunctor.mapRightDualIso X = Iso.refl _ := by
  ext
  refine ExactPairing.rightHom_ext (X := σ.toFunctor.obj X) ?_
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation]
  simp

/-- The comparison between the image of the chosen left dual under `σ.toFunctor` and the chosen
left dual of the image is the identity: substitution preserves chosen left duals on the nose. -/
@[simp]
theorem toFunctor_mapLeftDualIso (X : S.FreeRigid) :
    σ.toFunctor.mapLeftDualIso X = Iso.refl _ := by
  ext
  refine ExactPairing.leftDualHom_ext (Y := σ.toFunctor.obj X) ?_
  rw [Functor.whiskerLeft_mapLeftDualIso_hom_evaluation]
  simp

/-- Two substitutions are equal if they replace each generating object by the same formal rigid
object and each coupon by the same raw expression. The replacing expressions are compared
heterogeneously, coupon by coupon, since their types depend on the replacing objects; this is a
pointwise form of `Substitution.ext`. -/
theorem hext {σ σ' : Substitution S T} (hobj : σ.obj = σ'.obj)
    (hcoupon : ∀ g, σ.coupon g ≍ σ'.coupon g) : σ = σ' := by
  obtain ⟨obj, coupon⟩ := σ
  obtain ⟨obj', coupon'⟩ := σ'
  subst hobj
  congr
  funext g
  exact eq_of_heq (hcoupon g)

variable (S) in
/-- The identity substitution, replacing each generating object and each coupon of `S` by
itself. -/
def id : Substitution S S where
  obj := RigidObject.of
  coupon g := cast (by rw [RigidObject.subst_self, RigidObject.subst_self]) (Hom.coupon g)

@[simp]
theorem id_obj : (Substitution.id S).obj = RigidObject.of := (rfl)

/-- The identity substitution replaces a coupon by the coupon itself, up to the identification
`RigidObject.subst_self` of its boundaries. -/
theorem id_coupon_heq (g : S.Coupon) : (Substitution.id S).coupon g ≍ Hom.coupon g :=
  cast_heq _ _

variable {U : DualitySignature.{u'', v''}}

/-- The composite of the substitutions `σ` and `τ`: each generating object and each coupon of
`S` is replaced by its replacement under `σ`, into which `τ` is substituted. The order is
diagrammatic, as for `Functor.comp`: `σ` is applied first (`Substitution.toFunctor_comp`). -/
def comp (σ : Substitution S T) (τ : Substitution T U) : Substitution S U where
  obj a := (σ.obj a).subst τ.obj
  coupon g :=
    cast (by rw [RigidObject.subst_subst, RigidObject.subst_subst]) ((σ.coupon g).subst τ)

@[simp]
theorem comp_obj (σ : Substitution S T) (τ : Substitution T U) (a : S.Obj) :
    (σ.comp τ).obj a = (σ.obj a).subst τ.obj :=
  (rfl)

/-- The composite substitution replaces a coupon by the substitution of `τ` into its replacement
under `σ`, up to the identification `RigidObject.subst_subst` of the boundaries. -/
theorem comp_coupon_heq (σ : Substitution S T) (τ : Substitution T U) (g : S.Coupon) :
    (σ.comp τ).coupon g ≍ (σ.coupon g).subst τ :=
  cast_heq _ _

end Substitution

namespace FreeRigid

/-- Substituting into heterogeneously equal raw expressions gives heterogeneously equal
results. -/
theorem Hom.subst_congr_heq (σ : Substitution S T) {X X' Y Y' : RigidObject S.Obj}
    {f : Hom X Y} {f' : Hom X' Y'} (hX : X = X') (hY : Y = Y') (h : f ≍ f') :
    f.subst σ ≍ f'.subst σ := by
  subst hX hY
  rw [eq_of_heq h]

/-! The constructors of raw expressions respect heterogeneous equality, given equal objects. -/

private theorem α_hom_heq {X X' Y Y' Z Z' : RigidObject S.Obj} (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') : Hom.α_hom X Y Z ≍ Hom.α_hom X' Y' Z' := by
  subst hX hY hZ
  rfl

private theorem α_inv_heq {X X' Y Y' Z Z' : RigidObject S.Obj} (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') : Hom.α_inv X Y Z ≍ Hom.α_inv X' Y' Z' := by
  subst hX hY hZ
  rfl

private theorem comp_heq {X X' Y Y' Z Z' : RigidObject S.Obj} {f : Hom X Y} {f' : Hom X' Y'}
    {g : Hom Y Z} {g' : Hom Y' Z'} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hf : f ≍ f')
    (hg : g ≍ g') : f.comp g ≍ f'.comp g' := by
  subst hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem whiskerLeft_heq {X X' Y₁ Y₁' Y₂ Y₂' : RigidObject S.Obj} {f : Hom Y₁ Y₂}
    {f' : Hom Y₁' Y₂'} (hX : X = X') (h₁ : Y₁ = Y₁') (h₂ : Y₂ = Y₂') (hf : f ≍ f') :
    f.whiskerLeft X ≍ f'.whiskerLeft X' := by
  subst hX h₁ h₂
  rw [eq_of_heq hf]

private theorem whiskerRight_heq {X₁ X₁' X₂ X₂' Y Y' : RigidObject S.Obj} {f : Hom X₁ X₂}
    {f' : Hom X₁' X₂'} (h₁ : X₁ = X₁') (h₂ : X₂ = X₂') (hY : Y = Y') (hf : f ≍ f') :
    f.whiskerRight Y ≍ f'.whiskerRight Y' := by
  subst h₁ h₂ hY
  rw [eq_of_heq hf]

private theorem tensor_heq {W W' X X' Y Y' Z Z' : RigidObject S.Obj} {f : Hom W Y}
    {f' : Hom W' Y'} {g : Hom X Z} {g' : Hom X' Z'} (hW : W = W') (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') (hf : f ≍ f') (hg : g ≍ g') : f.tensor g ≍ f'.tensor g' := by
  subst hW hX hY hZ
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem homMk_heq {X X' Y Y' : RigidObject S.Obj} {f : Hom X Y} {f' : Hom X' Y'}
    (hX : X = X') (hY : Y = Y') (hf : f ≍ f') :
    homMk (X := ⟨X⟩) (Y := ⟨Y⟩) f ≍ homMk (X := ⟨X'⟩) (Y := ⟨Y'⟩) f' := by
  subst hX hY
  rw [eq_of_heq hf]

/-- Substituting the identity substitution into a raw expression gives the expression itself, up
to the identification `RigidObject.subst_self` of its boundaries. -/
theorem Hom.subst_substitutionId_heq {X Y : RigidObject S.Obj} (f : Hom X Y) :
    f.subst (Substitution.id S) ≍ f := by
  have h (X : RigidObject S.Obj) : X.subst (Substitution.id S).obj = X :=
    RigidObject.subst_self X
  induction f with
  | id X => exact congr_arg_heq Hom.id (h X)
  | α_hom X Y Z => exact α_hom_heq (h X) (h Y) (h Z)
  | α_inv X Y Z => exact α_inv_heq (h X) (h Y) (h Z)
  | l_hom X => exact congr_arg_heq Hom.l_hom (h X)
  | l_inv X => exact congr_arg_heq Hom.l_inv (h X)
  | ρ_hom X => exact congr_arg_heq Hom.ρ_hom (h X)
  | ρ_inv X => exact congr_arg_heq Hom.ρ_inv (h X)
  | ε_right X => exact congr_arg_heq Hom.ε_right (h X)
  | η_right X => exact congr_arg_heq Hom.η_right (h X)
  | ε_left X => exact congr_arg_heq Hom.ε_left (h X)
  | η_left X => exact congr_arg_heq Hom.η_left (h X)
  | coupon g => exact Substitution.id_coupon_heq g
  | comp f g hf hg => exact comp_heq (h _) (h _) (h _) hf hg
  | whiskerLeft X f hf => exact whiskerLeft_heq (h X) (h _) (h _) hf
  | whiskerRight f X hf => exact whiskerRight_heq (h _) (h _) (h X) hf
  | tensor f g hf hg => exact tensor_heq (h _) (h _) (h _) (h _) hf hg

variable {U : DualitySignature.{u'', v''}}

/-- Substituting `σ` and then `τ` into a raw expression is substituting their composite, up to
the identification `RigidObject.subst_subst` of the boundaries. -/
theorem Hom.subst_subst_heq (σ : Substitution S T) (τ : Substitution T U)
    {X Y : RigidObject S.Obj} (f : Hom X Y) :
    (f.subst σ).subst τ ≍ f.subst (σ.comp τ) := by
  have h (X : RigidObject S.Obj) :
      (X.subst σ.obj).subst τ.obj = X.subst (σ.comp τ).obj :=
    RigidObject.subst_subst τ.obj σ.obj X
  induction f with
  | id X => exact congr_arg_heq Hom.id (h X)
  | α_hom X Y Z => exact α_hom_heq (h X) (h Y) (h Z)
  | α_inv X Y Z => exact α_inv_heq (h X) (h Y) (h Z)
  | l_hom X => exact congr_arg_heq Hom.l_hom (h X)
  | l_inv X => exact congr_arg_heq Hom.l_inv (h X)
  | ρ_hom X => exact congr_arg_heq Hom.ρ_hom (h X)
  | ρ_inv X => exact congr_arg_heq Hom.ρ_inv (h X)
  | ε_right X => exact congr_arg_heq Hom.ε_right (h X)
  | η_right X => exact congr_arg_heq Hom.η_right (h X)
  | ε_left X => exact congr_arg_heq Hom.ε_left (h X)
  | η_left X => exact congr_arg_heq Hom.η_left (h X)
  | coupon g => exact (Substitution.comp_coupon_heq σ τ g).symm
  | comp f g hf hg => exact comp_heq (h _) (h _) (h _) hf hg
  | whiskerLeft X f hf => exact whiskerLeft_heq (h X) (h _) (h _) hf
  | whiskerRight f X hf => exact whiskerRight_heq (h _) (h _) (h X) hf
  | tensor f g hf hg => exact tensor_heq (h _) (h _) (h _) (h _) hf hg

/-- The two paths around a commuting square of substitutions agree on every raw expression
up to identification of the substituted boundaries. -/
theorem Hom.subst_subst_heq_of_comm {V : DualitySignature.{u''', v'''}}
    (ρ : Substitution S T) (τ : Substitution T V) (σ : Substitution S U) (υ : Substitution U V)
    (h : ρ.comp τ = σ.comp υ) {X Y : RigidObject S.Obj} (f : Hom X Y) :
    (f.subst ρ).subst τ ≍ (f.subst σ).subst υ := by
  have he : f.subst (ρ.comp τ) ≍ f.subst (σ.comp υ) := by rw [h]
  exact (f.subst_subst_heq ρ τ).trans (he.trans (f.subst_subst_heq σ υ).symm)

end FreeRigid

namespace Substitution

open FreeRigid

variable {U : DualitySignature.{u'', v''}}

/-- The identity substitution is a left unit for composition. -/
@[simp]
theorem id_comp (σ : Substitution S T) : (Substitution.id S).comp σ = σ :=
  hext rfl fun g ↦ (comp_coupon_heq _ σ g).trans
    (Hom.subst_congr_heq σ (RigidObject.subst_self _) (RigidObject.subst_self _)
      (id_coupon_heq g))

/-- The identity substitution is a right unit for composition. -/
@[simp]
theorem comp_id (σ : Substitution S T) : σ.comp (Substitution.id T) = σ :=
  hext (funext fun a ↦ RigidObject.subst_self (σ.obj a)) fun g ↦
    (comp_coupon_heq σ _ g).trans (Hom.subst_substitutionId_heq _)

/-- Composition of substitutions is associative. -/
theorem comp_assoc {W : DualitySignature.{u''', v'''}} (σ : Substitution S T)
    (τ : Substitution T U) (ρ : Substitution U W) : (σ.comp τ).comp ρ = σ.comp (τ.comp ρ) :=
  hext (funext fun a ↦ RigidObject.subst_subst ρ.obj τ.obj (σ.obj a)) fun g ↦
    ((comp_coupon_heq _ ρ g).trans
      (Hom.subst_congr_heq ρ (RigidObject.subst_subst _ _ _).symm
        (RigidObject.subst_subst _ _ _).symm (comp_coupon_heq σ τ g))).trans
      ((Hom.subst_subst_heq τ ρ _).trans (comp_coupon_heq σ _ g).symm)

/-- The functor induced by the identity substitution is the identity functor. -/
@[simp]
theorem toFunctor_id : (Substitution.id S).toFunctor = 𝟭 S.FreeRigid := by
  refine Functor.hext (fun X ↦ congrArg FreeRigid.mk (RigidObject.subst_self X.as))
    fun ⟨X⟩ ⟨Y⟩ f ↦ ?_
  induction f using Quotient.inductionOn with | _ f
  exact ((Substitution.id S).toFunctor_map_homMk f).heq.trans
    (homMk_heq (RigidObject.subst_self X) (RigidObject.subst_self Y)
      (Hom.subst_substitutionId_heq f))

/-- The functor induced by a composite substitution is the composite of the induced
functors. -/
@[simp]
theorem toFunctor_comp (σ : Substitution S T) (τ : Substitution T U) :
    (σ.comp τ).toFunctor = σ.toFunctor ⋙ τ.toFunctor := by
  refine Functor.hext
    (fun X ↦ congrArg FreeRigid.mk (RigidObject.subst_subst τ.obj σ.obj X.as).symm)
    fun ⟨X⟩ ⟨Y⟩ f ↦ ?_
  induction f using Quotient.inductionOn with | _ f
  exact ((σ.comp τ).toFunctor_map_homMk f).heq.trans
    (homMk_heq (RigidObject.subst_subst τ.obj σ.obj X).symm
      (RigidObject.subst_subst τ.obj σ.obj Y).symm (Hom.subst_subst_heq σ τ f).symm)

end Substitution

end TauCeti.DualitySignature
