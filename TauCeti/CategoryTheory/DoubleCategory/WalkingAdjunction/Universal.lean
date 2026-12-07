/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
public import TauCeti.CategoryTheory.Category.Cat
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Adj.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor

/-!
# The universal extension of the walking adjunction

A specified adjunction in a strict bicategory determines a strict 2-functor out
of the presented walking adjunction. Its action on paths is the free-category
extension, and its action on cells interprets the unit, counit and pastings.
For ordinary adjunctions converted to `Cat` by Mathlib's `Adjunction.toCat` (Joël Riou),
the components of the interpreted unit and counit are the chosen ordinary unit and counit.

This universal property packages into a bijective correspondence `adjunctionEquiv` between
specified adjunctions in a strict 2-category `B` and strict 2-functors out of
`WalkingAdjunction`, compatible with postcomposition (`walkingExtension_comp`,
`adjunctionEquiv_comp`, `adjunctionEquiv_symm_comp`). A strict 2-functor out of
`WalkingAdjunction` is therefore determined by its images of the two objects, two generating
arrows, unit, and counit (`ext_walkingAdjunction_unit_counit`).

## References

* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **27** (1986), 81–83.
* The interpretation and quotient descent follow Yuma Mizuno's Mathlib
  `FreeBicategory.liftHom₂` and `FreeBicategory.lift`, with strict path boundaries
  and the generating unit and counit.
-/

public section

universe w v u w' v' u'

namespace TauCeti.WalkingAdjunction

open CategoryTheory CategoryTheory.Bicategory Quiver
open CategoryTheory.Functor CategoryTheory.StrictPseudofunctor
open CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

namespace Raw

/-- Interpret a formal cell using a functor on paths and a specified adjunction
between the images of the two generating arrows. -/
def eval (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g) :
    ∀ {a b : WalkingAdjunction} {p q : a ⟶ b}, Raw p q → (E.map p ⟶ E.map q)
  | _, _, _, _, .id p => 𝟙 (E.map p)
  | _, _, _, _, .unit =>
      eqToHom (E.map_id plus) ≫ A.unit ≫ eqToHom (E.map_comp f g).symm
  | _, _, _, _, .counit =>
      eqToHom (E.map_comp g f) ≫ A.counit ≫ eqToHom (E.map_id minus).symm
  | _, _, _, _, .comp α β => eval E A α ≫ eval E A β
  | _, _, _, _, .whiskerLeft p (q := q) (r := r) α =>
      eqToHom (E.map_comp p q) ≫ E.map p ◁ eval E A α ≫
        eqToHom (E.map_comp p r).symm
  | _, _, _, _, .whiskerRight (p := p) (q := q) α r =>
      eqToHom (E.map_comp p r) ≫ eval E A α ▷ E.map r ≫
        eqToHom (E.map_comp q r).symm

@[simp]
theorem eval_id (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g)
    {a b : WalkingAdjunction} (p : a ⟶ b) : (Raw.id p).eval E A = 𝟙 (E.map p) := by rfl

@[simp]
theorem eval_unit (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g) :
    Raw.unit.eval E A =
      eqToHom (E.map_id plus) ≫ A.unit ≫ eqToHom (E.map_comp f g).symm := by rfl

@[simp]
theorem eval_counit (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g) :
    Raw.counit.eval E A =
      eqToHom (E.map_comp g f) ≫ A.counit ≫ eqToHom (E.map_id minus).symm := by rfl

@[simp]
theorem eval_comp (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g)
    {a b : WalkingAdjunction} {p q r : a ⟶ b} (α : Raw p q) (β : Raw q r) :
    (α.comp β).eval E A = α.eval E A ≫ β.eval E A := by rfl

@[simp]
theorem eval_whiskerLeft (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g)
    {a b c : WalkingAdjunction} (p : a ⟶ b) {q r : b ⟶ c} (α : Raw q r) :
    (Raw.whiskerLeft p α).eval E A =
      eqToHom (E.map_comp p q) ≫ E.map p ◁ α.eval E A ≫
        eqToHom (E.map_comp p r).symm := by rfl

@[simp]
theorem eval_whiskerRight (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g)
    {a b c : WalkingAdjunction} {p q : a ⟶ b} (α : Raw p q) (r : b ⟶ c) :
    (α.whiskerRight r).eval E A =
      eqToHom (E.map_comp p r) ≫ α.eval E A ▷ E.map r ≫
        eqToHom (E.map_comp q r).symm := by rfl

@[simp]
theorem eval_cast (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g)
    {a b : WalkingAdjunction} {p p' q q' : a ⟶ b}
    (hp : p = p') (hq : q = q') (α : Raw p q) :
    (α.cast hp hq).eval E A =
      eqToHom (congrArg E.map hp.symm) ≫ α.eval E A ≫ eqToHom (congrArg E.map hq) := by
  subst hp hq
  simp only [Raw.cast_rfl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Interpreting formal cells respects every generating equation, including both triangles. -/
theorem eval_rel (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g)
    {a b : WalkingAdjunction} {p q : a ⟶ b} {α β : Raw p q} (h : Rel α β) :
    α.eval E A = β.eval E A := by
  induction h <;>
    simp_all only [eval, eval_cast, Category.id_comp, Category.comp_id, Category.assoc,
      Bicategory.whiskerLeft_id, id_whiskerRight, Functor.map_comp, eqToHom_naturality,
      Bicategory.whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, whisker_assoc,
      Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  case id_whiskerLeft a b p q α =>
    rw [congr_whiskerLeft (E.map_id a)]
    simp [Strict.leftUnitor_eqToIso, Category.assoc]
  case comp_whiskerLeft a b c d p q r s α =>
    rw [congr_whiskerLeft (E.map_comp p q)]
    simp [Strict.associator_eqToIso, Category.assoc]
  case whiskerRight_id a b p q α =>
    rw [whiskerRight_congr (E.map_id b)]
    simp [Strict.rightUnitor_eqToIso, Category.assoc]
  case whiskerRight_comp a b c d p q α r s =>
    rw [whiskerRight_congr (E.map_comp r s)]
    simp [Strict.associator_eqToIso, Category.assoc]
  case exchange => rw [whisker_exchange_assoc]
  case left_triangle =>
    have h := A.left_triangle
    rw [leftZigzag_eq] at h
    simp only [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
    rw [← cancel_epi (eqToHom (Strict.id_comp (E.map f))),
      ← cancel_mono (eqToHom (Strict.comp_id (E.map f)).symm)]
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h
  case right_triangle =>
    have h := A.right_triangle
    rw [rightZigzag_eq] at h
    simp only [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
    rw [← cancel_epi (eqToHom (Strict.comp_id (E.map g))),
      ← cancel_mono (eqToHom (Strict.id_comp (E.map g)).symm)]
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h

end Raw

/-- Extend a functor on the free paths to a strict 2-functor by interpreting the
generating cells as the unit and counit of the given specified adjunction. -/
-- Its object and arrow maps compute in the types of mapped cells.
@[expose, implicit_reducible]
def _root_.CategoryTheory.Functor.liftWalkingAdjunction
    (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g) :
    StrictPseudofunctor WalkingAdjunction B :=
  StrictPseudofunctor.mk'' {
    obj := E.obj
    map := E.map
    map_id := E.map_id
    map_comp := E.map_comp
    map₂ := Quot.lift (Raw.eval E A) (fun _ _ h ↦ Raw.eval_rel E A h)
    map₂_id := by intro a b p; rfl
    map₂_comp := by rintro a b p q r ⟨α⟩ ⟨β⟩; rfl
    map₂_whisker_left := by rintro a b c p q r ⟨α⟩; rfl
    map₂_whisker_right := by rintro a b c p q ⟨α⟩ r; rfl }

@[simp]
theorem _root_.CategoryTheory.Functor.liftWalkingAdjunction_obj
    (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g)
    (a : WalkingAdjunction) : (liftWalkingAdjunction E A).obj a = E.obj a := (rfl)

@[simp]
theorem _root_.CategoryTheory.Functor.liftWalkingAdjunction_map
    (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g)
    {a b : WalkingAdjunction} (p : a ⟶ b) : (liftWalkingAdjunction E A).map p = E.map p := (rfl)

/-- The extension sends the generating unit to the specified unit, with the
equality transports forced by the functor on paths. -/
@[simp]
theorem _root_.CategoryTheory.Functor.liftWalkingAdjunction_map₂_unit
    (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g) :
    (liftWalkingAdjunction E A).map₂ unit =
      eqToHom (E.map_id plus) ≫ A.unit ≫ eqToHom (E.map_comp f g).symm := by
  rw [← Raw.mk_unit]
  rfl

/-- The extension sends the generating counit to the specified counit. -/
@[simp]
theorem _root_.CategoryTheory.Functor.liftWalkingAdjunction_map₂_counit
    (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g) :
    (liftWalkingAdjunction E A).map₂ counit =
      eqToHom (E.map_comp g f) ≫ A.counit ≫ eqToHom (E.map_id minus).symm := by
  rw [← Raw.mk_counit]
  rfl

/-- Restriction of the extension to paths is the original functor. -/
@[simp]
theorem _root_.CategoryTheory.Functor.liftWalkingAdjunction_toFunctor
    (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g) :
    (liftWalkingAdjunction E A).toFunctor = E := by rfl

/-- Restriction to the generating adjunction recovers the specified unit and
counit, rather than only the two adjoint arrows. -/
@[simp]
theorem _root_.CategoryTheory.Functor.liftWalkingAdjunction_mapAdjunction
    (E : WalkingAdjunction ⥤ B) (A : E.map f ⊣ E.map g) :
    (liftWalkingAdjunction E A).mapAdjunction adjunction = A := by
  apply Bicategory.Adjunction.ext
  · rw [StrictPseudofunctor.mapAdjunction_unit', adjunction_unit, liftWalkingAdjunction_map₂_unit]
    -- Re-elaborate the hom-category instances through the strict-functor constructor.
    change eqToHom (E.map_id plus).symm ≫
      (eqToHom (E.map_id plus) ≫ A.unit ≫ eqToHom (E.map_comp f g).symm) ≫
        eqToHom (E.map_comp f g) = A.unit
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
  · rw [StrictPseudofunctor.mapAdjunction_counit', adjunction_counit,
      liftWalkingAdjunction_map₂_counit]
    -- Re-elaborate the hom-category instances through the strict-functor constructor.
    change eqToHom (E.map_comp g f).symm ≫
      (eqToHom (E.map_comp g f) ≫ A.counit ≫ eqToHom (E.map_id minus).symm) ≫
        eqToHom (E.map_id minus) = A.counit
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]

/-- A strict 2-functor from the walking adjunction is recovered by extending
its path action and its image of the generating specified adjunction. -/
@[simp]
theorem _root_.CategoryTheory.StrictPseudofunctor.walkingAdjunction_lift_restrict
    (F : StrictPseudofunctor WalkingAdjunction B) :
    liftWalkingAdjunction F.toFunctor (F.mapAdjunction adjunction) = F := by
  dsimp only [StrictPseudofunctor.toFunctor]
  apply StrictPseudofunctor.hext
  · intro; rfl
  · intro a b p; rfl
  · intro a b p q α
    apply heq_of_eq
    induction α using cell_induction with
    | id p => simp only [PrelaxFunctor.map₂_id]; rfl
    | unit =>
      -- `toFunctor` packages the same arrow map behind a semireducible definition.
      erw [liftWalkingAdjunction_map₂_unit, StrictPseudofunctor.mapAdjunction_unit',
        adjunction_unit]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rfl
    | counit =>
      -- Unfold the packaging of the underlying functor when matching its mapped arrows.
      erw [liftWalkingAdjunction_map₂_counit, StrictPseudofunctor.mapAdjunction_counit',
        adjunction_counit]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id]
      rfl
    | comp α β ihα ihβ =>
      simp only [PrelaxFunctor.map₂_comp, ihα, ihβ]
      rfl
    | whiskerLeft p α ih =>
      simp only [Pseudofunctor.map₂_whisker_left, StrictPseudofunctor.mapComp_eq_eqToIso,
        eqToIso.hom, eqToIso.inv, ih]
      rfl
    | whiskerRight α p ih =>
      simp only [Pseudofunctor.map₂_whisker_right, StrictPseudofunctor.mapComp_eq_eqToIso,
        eqToIso.hom, eqToIso.inv, ih]
      rfl

/-- Strict 2-functors from the walking adjunction correspond to functors on its
free paths together with a full specified adjunction on the generating arrows. -/
def liftEquiv :
    (Σ E : WalkingAdjunction ⥤ B, E.map f ⊣ E.map g) ≃
      StrictPseudofunctor WalkingAdjunction B where
  toFun d := liftWalkingAdjunction d.1 d.2
  invFun F := ⟨F.toFunctor, F.mapAdjunction adjunction⟩
  left_inv d := by
    rcases d with ⟨E, A⟩
    exact Sigma.ext (liftWalkingAdjunction_toFunctor E A)
      (heq_of_eq (liftWalkingAdjunction_mapAdjunction E A))
  right_inv := walkingAdjunction_lift_restrict

@[simp]
theorem liftEquiv_apply (d : Σ E : WalkingAdjunction ⥤ B, E.map f ⊣ E.map g) :
    liftEquiv d = d.1.liftWalkingAdjunction d.2 := by rfl

@[simp]
theorem liftEquiv_symm_apply (H : StrictPseudofunctor WalkingAdjunction B) :
    liftEquiv.symm H = ⟨H.toFunctor, H.mapAdjunction adjunction⟩ := by rfl

section Extension

open WalkingAdjunctionQuiver

variable {a b : B} (F : a ⟶ b) (G : b ⟶ a)

/-- The free-category extension of the two chosen arrows. -/
-- Its object map must compute in the types of the generator evaluation formulas.
@[expose, implicit_reducible]
def pathFunctor : WalkingAdjunction ⥤ B :=
  let φ : Obj ⥤q B := {
    obj := fun | .plus => a | .minus => b
    map := fun | .f => F | .g => G }
  { obj := φ.obj
    map := (Paths.lift φ).map
    map_id := (Paths.lift φ).map_id
    map_comp := (Paths.lift φ).map_comp }

@[simp]
theorem pathFunctor_obj_plus : (pathFunctor F G).obj plus = a := (rfl)

@[simp]
theorem pathFunctor_obj_minus : (pathFunctor F G).obj minus = b := (rfl)

@[simp]
theorem pathFunctor_map_f : (pathFunctor F G).map f = F := by
  exact Paths.lift_toPath (V := Obj) _ Arrow.f

@[simp]
theorem pathFunctor_map_g : (pathFunctor F G).map g = G := by
  exact Paths.lift_toPath (V := Obj) _ Arrow.g

/-- A functor on the free paths is recovered from its two generating arrows. -/
@[simp]
theorem _root_.CategoryTheory.Functor.walkingAdjunction_pathFunctor_restrict
    (E : WalkingAdjunction ⥤ B) :
    pathFunctor (E.map f) (E.map g) = E := by
  refine Paths.ext_functor (by funext x; cases x <;> rfl) ?_
  intro x y e
  cases e
  · -- Compute the object map on `plus` and `minus` in the boundary transports.
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact pathFunctor_map_f (E.map f) (E.map g)
  · -- Compute the same two object images in the reversed boundary.
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact pathFunctor_map_g (E.map f) (E.map g)

variable {F G}

/-- Interpret the generating adjunction with the equality transports required
by free-category path evaluation. -/
def _root_.CategoryTheory.Bicategory.Adjunction.onWalkingPaths
    (A : F ⊣ G) : (pathFunctor F G).map f ⊣ (pathFunctor F G).map g :=
  cast (congrArg₂ (fun (l : a ⟶ b) (r : b ⟶ a) ↦ l ⊣ r)
    (pathFunctor_map_f F G).symm (pathFunctor_map_g F G).symm) A

private theorem onWalkingPaths_heq (A : F ⊣ G) : HEq (onWalkingPaths A) A := by
  unfold onWalkingPaths
  exact cast_heq _ A

/-- The path interpretation inserts only the equality identifying the two
composite arrow images in the specified unit. -/
@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.onWalkingPaths_unit
    (A : F ⊣ G) :
    (onWalkingPaths A).unit = A.unit ≫
      eqToHom (congrArg₂ (· ≫ ·) (pathFunctor_map_f F G).symm
        (pathFunctor_map_g F G).symm) := by
  have aux {l : a ⟶ b} {r : b ⟶ a} (hl : l = F) (hr : r = G)
      (A' : l ⊣ r) (h : HEq A' A) :
      A'.unit = A.unit ≫ eqToHom (congrArg₂ (· ≫ ·) hl.symm hr.symm) := by
    subst l r
    cases eq_of_heq h
    simp
  exact aux (pathFunctor_map_f F G) (pathFunctor_map_g F G) _ (onWalkingPaths_heq A)

/-- The path interpretation inserts only the equality identifying the two
composite arrow images in the specified counit. -/
@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.onWalkingPaths_counit
    (A : F ⊣ G) :
    (onWalkingPaths A).counit =
      eqToHom (congrArg₂ (· ≫ ·) (pathFunctor_map_g F G) (pathFunctor_map_f F G)) ≫
        A.counit := by
  have aux {l : a ⟶ b} {r : b ⟶ a} (hl : l = F) (hr : r = G)
      (A' : l ⊣ r) (h : HEq A' A) :
      A'.counit = eqToHom (congrArg₂ (· ≫ ·) hr hl) ≫ A.counit := by
    subst l r
    cases eq_of_heq h
    simp
  exact aux (pathFunctor_map_f F G) (pathFunctor_map_g F G) _ (onWalkingPaths_heq A)

/-- The universal strict 2-functor taking the generating adjunction to `A`. -/
@[expose]
def _root_.CategoryTheory.Bicategory.Adjunction.walkingExtension
    (A : F ⊣ G) : StrictPseudofunctor WalkingAdjunction B :=
  liftWalkingAdjunction (pathFunctor F G) (onWalkingPaths A)

@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.walkingExtension_obj_plus
    (A : F ⊣ G) : (walkingExtension A).obj plus = a := (rfl)

@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.walkingExtension_obj_minus
    (A : F ⊣ G) : (walkingExtension A).obj minus = b := (rfl)

@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.walkingExtension_map_f
    (A : F ⊣ G) : (walkingExtension A).map f = F := by
  exact pathFunctor_map_f F G

@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.walkingExtension_map_g
    (A : F ⊣ G) : (walkingExtension A).map g = G := by
  exact pathFunctor_map_g F G

/-- The universal extension sends the unit to the chosen unit, with precisely
the boundary equalities of free-path evaluation. -/
@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.walkingExtension_map₂_unit
    (A : F ⊣ G) :
    (walkingExtension A).map₂ unit =
      eqToHom ((pathFunctor F G).map_id plus) ≫ A.unit ≫
        eqToHom ((congrArg₂ (· ≫ ·) (pathFunctor_map_f F G).symm
          (pathFunctor_map_g F G).symm).trans ((pathFunctor F G).map_comp f g).symm) := by
  refine (liftWalkingAdjunction_map₂_unit (pathFunctor F G) (onWalkingPaths A)).trans ?_
  rw [onWalkingPaths_unit]
  simp only [Category.assoc, eqToHom_trans]
  rfl

/-- The universal extension sends the counit to the chosen counit, with
precisely the boundary equalities of free-path evaluation. -/
@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.walkingExtension_map₂_counit
    (A : F ⊣ G) :
    (walkingExtension A).map₂ counit =
      eqToHom (((pathFunctor F G).map_comp g f).trans
        (congrArg₂ (· ≫ ·) (pathFunctor_map_g F G) (pathFunctor_map_f F G))) ≫
        A.counit ≫ eqToHom ((pathFunctor F G).map_id minus).symm := by
  refine (liftWalkingAdjunction_map₂_counit (pathFunctor F G) (onWalkingPaths A)).trans ?_
  rw [onWalkingPaths_counit]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rfl

/-- The image of the generating adjunction recovers all the chosen adjunction
data, up to the equalities of its two arrow images. -/
@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.walkingExtension_mapAdjunction_heq
    (A : F ⊣ G) :
    HEq ((walkingExtension A).mapAdjunction adjunction) A :=
  (heq_of_eq (liftWalkingAdjunction_mapAdjunction (pathFunctor F G) (onWalkingPaths A))).trans
    (onWalkingPaths_heq A)

/-- Every strict 2-functor from the walking adjunction is the universal extension
of its image of the generating specified adjunction. -/
@[simp]
theorem _root_.CategoryTheory.StrictPseudofunctor.walkingAdjunction_extension_restrict
    (H : StrictPseudofunctor WalkingAdjunction B) :
    walkingExtension (H.mapAdjunction adjunction) = H := by
  have h : (⟨pathFunctor (H.map f) (H.map g), onWalkingPaths (H.mapAdjunction adjunction)⟩ :
      Σ E : WalkingAdjunction ⥤ B, E.map f ⊣ E.map g) =
      ⟨H.toFunctor, H.mapAdjunction adjunction⟩ :=
    Sigma.ext (walkingAdjunction_pathFunctor_restrict H.toFunctor) (onWalkingPaths_heq _)
  exact (congrArg (fun d ↦ liftWalkingAdjunction d.1 d.2) h).trans
    (walkingAdjunction_lift_restrict H)

end Extension

/-- Strict 2-functors agreeing on paths and on the full generating adjunction
are equal. In particular there is no unconstrained coherence data. -/
theorem _root_.CategoryTheory.StrictPseudofunctor.ext_walkingAdjunction_of_toFunctor
    {H K : StrictPseudofunctor WalkingAdjunction B}
    (h : H.toFunctor = K.toFunctor)
    (hA : HEq (H.mapAdjunction adjunction) (K.mapAdjunction adjunction)) : H = K :=
  liftEquiv.symm.injective (Sigma.ext h hA)

/-- The images of the two objects, the two arrows and their specified adjunction
determine a strict 2-functor from the walking adjunction. -/
theorem _root_.CategoryTheory.StrictPseudofunctor.ext_walkingAdjunction_generators
    {H K : StrictPseudofunctor WalkingAdjunction B}
    (hplus : H.obj plus = K.obj plus) (hminus : H.obj minus = K.obj minus)
    (hf : HEq (H.map f) (K.map f)) (hg : HEq (H.map g) (K.map g))
    (hA : HEq (H.mapAdjunction adjunction) (K.mapAdjunction adjunction)) : H = K := by
  apply ext_walkingAdjunction_of_toFunctor (hA := hA)
  refine Paths.ext_functor (funext fun x ↦ ?_) ?_
  · cases x
    · exact hplus
    · exact hminus
  · intro a b e
    cases e
    · exact (conj_eqToHom_iff_heq (H.map f) (K.map f) hplus hminus).2 hf
    · exact (conj_eqToHom_iff_heq (H.map g) (K.map g) hminus hplus).2 hg

/-- The images of the two objects, the two arrows, the generating unit, and the generating
counit determine a strict 2-functor from the walking adjunction. -/
theorem _root_.CategoryTheory.StrictPseudofunctor.ext_walkingAdjunction_unit_counit
    {H K : StrictPseudofunctor WalkingAdjunction B}
    (hplus : H.obj plus = K.obj plus) (hminus : H.obj minus = K.obj minus)
    (hf : HEq (H.map f) (K.map f)) (hg : HEq (H.map g) (K.map g))
    (hunit : HEq (H.map₂ unit) (K.map₂ unit))
    (hcounit : HEq (H.map₂ counit) (K.map₂ counit)) : H = K := by
  refine ext_walkingAdjunction_generators hplus hminus hf hg ?_
  refine (Bicategory.Adjunction.heq_iff_unit_counit hplus hminus hf hg
    (H.mapAdjunction adjunction) (K.mapAdjunction adjunction)).2 ⟨?_, ?_⟩
  · have hu : HEq (H.map₂ adjunction.unit) (K.map₂ adjunction.unit) := by
      simpa [adjunction_unit] using hunit
    exact (H.mapAdjunction_unit_heq adjunction).trans
      (hu.trans (K.mapAdjunction_unit_heq adjunction).symm)
  · have hc : HEq (H.map₂ adjunction.counit) (K.map₂ adjunction.counit) := by
      simpa [adjunction_counit] using hcounit
    exact (H.mapAdjunction_counit_heq adjunction).trans
      (hc.trans (K.mapAdjunction_counit_heq adjunction).symm)

/-- Extending the generating adjunction inside the walking adjunction gives the identity
strict 2-functor. -/
@[simp]
theorem walkingExtension_adjunction :
    adjunction.walkingExtension = StrictPseudofunctor.id WalkingAdjunction := by
  have h := (StrictPseudofunctor.id WalkingAdjunction).walkingAdjunction_extension_restrict
  rwa [StrictPseudofunctor.id_mapAdjunction] at h

/-- Postcomposing the universal extension with a strict 2-functor extends the mapped
specified adjunction. -/
@[simp]
theorem _root_.CategoryTheory.Bicategory.Adjunction.walkingExtension_comp
    {C : Type u'} [Bicategory.{w', v'} C] [Bicategory.Strict C]
    {a b : B} {F : a ⟶ b} {G : b ⟶ a} (A : F ⊣ G) (K : StrictPseudofunctor B C) :
    A.walkingExtension.comp K = (K.mapAdjunction A).walkingExtension := by
  apply StrictPseudofunctor.ext_walkingAdjunction_generators
  · rfl
  · rfl
  · -- `(A.walkingExtension.comp K).map f` is definitionally `K.map (A.walkingExtension.map f)`.
    exact heq_of_eq ((congrArg K.map A.walkingExtension_map_f).trans
      (K.mapAdjunction A).walkingExtension_map_f.symm)
  · -- `(A.walkingExtension.comp K).map g` is definitionally `K.map (A.walkingExtension.map g)`.
    exact heq_of_eq ((congrArg K.map A.walkingExtension_map_g).trans
      (K.mapAdjunction A).walkingExtension_map_g.symm)
  · rw [StrictPseudofunctor.comp_mapAdjunction]
    exact (K.mapAdjunction_congr_heq A.walkingExtension_map_f A.walkingExtension_map_g
      A.walkingExtension_mapAdjunction_heq).trans
      (K.mapAdjunction A).walkingExtension_mapAdjunction_heq.symm

/-- Specified adjunctions in a strict 2-category `B` correspond bijectively to strict
2-functors out of the walking adjunction into `B`. -/
def adjunctionEquiv (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] :
    (Σ a b : B, Adj.Hom a b) ≃ StrictPseudofunctor WalkingAdjunction B where
  toFun d := d.2.2.adj.walkingExtension
  invFun H := ⟨H.obj plus, H.obj minus, Adj.Hom.mk (H.mapAdjunction adjunction)⟩
  left_inv d := by
    rcases d with ⟨a, b, F⟩
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    obtain ⟨hu, hc⟩ := (Bicategory.Adjunction.heq_iff_unit_counit rfl rfl
      (heq_of_eq F.adj.walkingExtension_map_f) (heq_of_eq F.adj.walkingExtension_map_g)
      ((F.adj.walkingExtension).mapAdjunction adjunction) F.adj).1
      F.adj.walkingExtension_mapAdjunction_heq
    exact Adj.Hom.ext F.adj.walkingExtension_map_f F.adj.walkingExtension_map_g hu hc
  right_inv := StrictPseudofunctor.walkingAdjunction_extension_restrict

@[simp]
theorem adjunctionEquiv_apply (d : Σ a b : B, Adj.Hom a b) :
    adjunctionEquiv B d = d.2.2.adj.walkingExtension := (rfl)

@[simp]
theorem adjunctionEquiv_symm_apply (H : StrictPseudofunctor WalkingAdjunction B) :
    (adjunctionEquiv B).symm H =
      ⟨H.obj plus, H.obj minus, Adj.Hom.mk (H.mapAdjunction adjunction)⟩ := (rfl)

/-- Under `adjunctionEquiv`, the generating adjunction corresponds to the identity strict
2-functor on the walking adjunction. -/
theorem adjunctionEquiv_id :
    adjunctionEquiv WalkingAdjunction ⟨plus, minus, Adj.Hom.mk adjunction⟩ =
      StrictPseudofunctor.id WalkingAdjunction :=
  walkingExtension_adjunction

/-- Postcomposing the universal extension with a strict 2-functor agrees with applying
`adjunctionEquiv` to the mapped specified adjunction. -/
theorem adjunctionEquiv_comp {C : Type u'} [Bicategory.{w', v'} C] [Bicategory.Strict C]
    (d : Σ a b : B, Adj.Hom a b) (K : StrictPseudofunctor B C) :
    (adjunctionEquiv B d).comp K =
      adjunctionEquiv C ⟨K.obj d.1, K.obj d.2.1, Adj.Hom.mk (K.mapAdjunction d.2.2.adj)⟩ :=
  d.2.2.adj.walkingExtension_comp K

/-- Postcomposition with a strict 2-functor transports the extracted specified adjunction
by `K.mapAdjunction`. -/
theorem adjunctionEquiv_symm_comp {C : Type u'} [Bicategory.{w', v'} C] [Bicategory.Strict C]
    (H : StrictPseudofunctor WalkingAdjunction B) (K : StrictPseudofunctor B C) :
    (adjunctionEquiv C).symm (H.comp K) =
      ⟨K.obj ((adjunctionEquiv B).symm H).1, K.obj ((adjunctionEquiv B).symm H).2.1,
        Adj.Hom.mk (K.mapAdjunction ((adjunctionEquiv B).symm H).2.2.adj)⟩ := by
  apply (adjunctionEquiv C).injective
  rw [Equiv.apply_symm_apply, ← adjunctionEquiv_comp, Equiv.apply_symm_apply]

end TauCeti.WalkingAdjunction

namespace CategoryTheory.Adjunction

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The component of the universal extension's unit is the chosen ordinary unit. -/
theorem toCat_walkingExtension_map₂_unit_app (X : C) :
    (adj.toCat.walkingExtension.map₂ TauCeti.WalkingAdjunction.unit).toNatTrans.app X =
      adj.unit.app X := by
  rw [Bicategory.Adjunction.walkingExtension_map₂_unit]
  -- Adjunction.toCat wraps the ordinary unit/counit with NatTrans.toCatHom₂;
  -- taking toNatTrans and app cancels that wrapper definitionally.
  exact eq_of_heq (Cat.Hom₂.eqToHom_comp_app_heq (C := Cat.of C) (D := Cat.of C) _ _ _ X)

/-- The component of the universal extension's counit is the chosen ordinary counit. -/
theorem toCat_walkingExtension_map₂_counit_app (Y : D) :
    (adj.toCat.walkingExtension.map₂ TauCeti.WalkingAdjunction.counit).toNatTrans.app Y =
      adj.counit.app Y := by
  rw [Bicategory.Adjunction.walkingExtension_map₂_counit]
  -- Adjunction.toCat wraps the ordinary unit/counit with NatTrans.toCatHom₂;
  -- taking toNatTrans and app cancels that wrapper definitionally.
  exact eq_of_heq (Cat.Hom₂.eqToHom_comp_app_heq (C := Cat.of D) (D := Cat.of D) _ _ _ Y)

end CategoryTheory.Adjunction
