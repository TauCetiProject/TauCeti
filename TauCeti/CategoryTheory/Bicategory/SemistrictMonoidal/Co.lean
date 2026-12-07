/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Co
public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Basic

/-!
# The 2-cell dual of a Gray monoid

Reversing the 2-morphisms of a Gray monoid preserves its tensor product of objects and
1-morphisms. The tensorator is the opposite of the inverse tensorator: taking an opposite
reverses its direction, so inversion is necessary to retain the prescribed tensorator boundary.

The compatibility equations for inverse tensorators follow from the equations for their
forward maps. Endpoint equalities and heterogeneous arrow equalities are retained throughout;
strictness does not make associativity of object tensor definitionally true.

## References

* J. Baez, M. Neuchl, *Higher dimensional algebra I: braided monoidal 2-categories*,
  Adv. Math. 121 (1996), §2.1.
* G. M. Kelly, R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics 420 (1974), 75–103.
-/

public section

universe w v u

namespace TauCeti.SemistrictMonoidal

open CategoryTheory Bicategory Opposite TauCeti.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

-- The hom-categories can differ before the equalities of their outer objects are eliminated.
private theorem inv_heq_of_hom_heq {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (e : f ≅ g) (e' : f' ≅ g') (ha : a = a') (hb : b = b')
    (hf : f ≍ f') (hg : g ≍ g') (he : e.hom ≍ e'.hom) : e.inv ≍ e'.inv := by
  cases ha
  cases hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl : e = e' := Iso.ext (eq_of_heq he)
  rfl

variable [SemistrictMonoidal B]

/-- Left tensoring is compatible with the inverse tensorator. -/
theorem tensorator_inv_tensorLeftMap (a : B) {s t s' t' : B}
    (f : s ⟶ t) (g : s' ⟶ t') :
    (tensorator (tensorLeftMap a f) g).inv ≍ tensorLeftMap₂ a (tensorator f g).inv := by
  apply inv_heq_of_hom_heq (tensorator (tensorLeftMap a f) g)
    ((tensorLeft a).map₂Iso (tensorator f g)) (tensorObj_assoc a s s')
    (tensorObj_assoc a t t')
  · change tensorLeftMap (a ⊠ s) g ≫ tensorRightMap (tensorLeftMap a f) t' ≍
      tensorLeftMap a (tensorLeftMap s g ≫ tensorRightMap f t')
    rw [tensorLeftMap_comp]
    exact heq_comp (tensorObj_assoc a s s') (tensorObj_assoc a s t')
      (tensorObj_assoc a t t') (tensorLeftMap_tensorObj a s g)
      (tensorLeftMap_tensorRightMap a f t').symm
  · change tensorRightMap (tensorLeftMap a f) s' ≫ tensorLeftMap (a ⊠ t) g ≍
      tensorLeftMap a (tensorRightMap f s' ≫ tensorLeftMap t g)
    rw [tensorLeftMap_comp]
    exact heq_comp (tensorObj_assoc a s s') (tensorObj_assoc a t s')
      (tensorObj_assoc a t t') (tensorLeftMap_tensorRightMap a f s').symm
      (tensorLeftMap_tensorObj a t g)
  · exact tensorator_hom_tensorLeftMap a f g

/-- Moving an object between the two tensorator variables also preserves its inverse. -/
theorem tensorator_inv_tensorRightMap_left {s t : B} (f : s ⟶ t) (b : B)
    {s' t' : B} (g : s' ⟶ t') :
    (tensorator (tensorRightMap f b) g).inv ≍ (tensorator f (tensorLeftMap b g)).inv := by
  apply inv_heq_of_hom_heq (tensorator (tensorRightMap f b) g)
    (tensorator f (tensorLeftMap b g)) (tensorObj_assoc s b s') (tensorObj_assoc t b t')
  · exact heq_comp (tensorObj_assoc s b s') (tensorObj_assoc s b t')
      (tensorObj_assoc t b t') (tensorLeftMap_tensorObj s b g)
      (tensorRightMap_tensorObj f b t').symm
  · exact heq_comp (tensorObj_assoc s b s') (tensorObj_assoc t b s')
      (tensorObj_assoc t b t') (tensorRightMap_tensorObj f b s').symm
      (tensorLeftMap_tensorObj t b g)
  · exact tensorator_hom_tensorRightMap_left f b g

/-- Right tensoring is compatible with the inverse tensorator. -/
theorem tensorator_inv_tensorRightMap_right {s t s' t' : B}
    (f : s ⟶ t) (g : s' ⟶ t') (b : B) :
    (tensorator f (tensorRightMap g b)).inv ≍ tensorRightMap₂ (tensorator f g).inv b := by
  apply inv_heq_of_hom_heq (tensorator f (tensorRightMap g b))
    ((tensorRight b).map₂Iso (tensorator f g)) (tensorObj_assoc s s' b).symm
    (tensorObj_assoc t t' b).symm
  · change tensorLeftMap s (tensorRightMap g b) ≫ tensorRightMap f (t' ⊠ b) ≍
      tensorRightMap (tensorLeftMap s g ≫ tensorRightMap f t') b
    rw [tensorRightMap_comp]
    exact heq_comp (tensorObj_assoc s s' b).symm (tensorObj_assoc s t' b).symm
      (tensorObj_assoc t t' b).symm (tensorLeftMap_tensorRightMap s g b)
      (tensorRightMap_tensorObj f t' b)
  · change tensorRightMap f (s' ⊠ b) ≫ tensorLeftMap t (tensorRightMap g b) ≍
      tensorRightMap (tensorRightMap f s' ≫ tensorLeftMap t g) b
    rw [tensorRightMap_comp]
    exact heq_comp (tensorObj_assoc s s' b).symm (tensorObj_assoc t s' b).symm
      (tensorObj_assoc t t' b).symm (tensorRightMap_tensorObj f s' b)
      (tensorLeftMap_tensorRightMap t g b)
  · exact tensorator_hom_tensorRightMap_right f g b

-- Opposite objects belong to different hom-category types before their endpoints are identified.
private theorem op_heq {α β : Type v} {x : α} {y : β} (h : x ≍ y) : op x ≍ op y := by
  cases h
  rfl

-- These equations use the raw dual operations, before the monoidal instance is installed.
private theorem co_tensorLeftMap₂_whiskerLeft (a : B) {s t u : B} (g : s ⟶ t)
    {h h' : t ⟶ u} (η : h ⟶ h') :
    (tensorLeftMap₂ a (g ◁ η)).op =
      eqToHom (congrArg op (tensorLeftMap_comp a g h')) ≫
        whiskerLeft (B := Co B)
          (op (tensorLeftMap a g) : Co.co (a ⊠ s) ⟶ Co.co (a ⊠ t))
          (tensorLeftMap₂ a η).op ≫
          eqToHom (congrArg op (tensorLeftMap_comp a g h)).symm := by
  simpa only [CategoryTheory.op_comp, Co.op_comp₁, Co.op_whiskerLeft,
    CategoryTheory.eqToHom_op, Category.assoc] using
    congrArg Quiver.Hom.op (tensorLeftMap₂_whiskerLeft a g η)

private theorem co_tensorLeftMap₂_whiskerRight (a : B) {s t u : B} {g g' : s ⟶ t}
    (η : g ⟶ g') (h : t ⟶ u) :
    (tensorLeftMap₂ a (η ▷ h)).op =
      eqToHom (congrArg op (tensorLeftMap_comp a g' h)) ≫
        whiskerRight (B := Co B) (tensorLeftMap₂ a η).op
          (op (tensorLeftMap a h) : Co.co (a ⊠ t) ⟶ Co.co (a ⊠ u)) ≫
          eqToHom (congrArg op (tensorLeftMap_comp a g h)).symm := by
  simpa only [CategoryTheory.op_comp, Co.op_comp₁, Co.op_whiskerRight,
    CategoryTheory.eqToHom_op, Category.assoc] using
    congrArg Quiver.Hom.op (tensorLeftMap₂_whiskerRight a η h)

private theorem co_tensorRightMap₂_whiskerLeft {s t u : B} (f : s ⟶ t)
    {h h' : t ⟶ u} (η : h ⟶ h') (b : B) :
    (tensorRightMap₂ (f ◁ η) b).op =
      eqToHom (congrArg op (tensorRightMap_comp f h' b)) ≫
        whiskerLeft (B := Co B)
          (op (tensorRightMap f b) : Co.co (s ⊠ b) ⟶ Co.co (t ⊠ b))
          (tensorRightMap₂ η b).op ≫
          eqToHom (congrArg op (tensorRightMap_comp f h b)).symm := by
  simpa only [CategoryTheory.op_comp, Co.op_comp₁, Co.op_whiskerLeft,
    CategoryTheory.eqToHom_op, Category.assoc] using
    congrArg Quiver.Hom.op (tensorRightMap₂_whiskerLeft f η b)

private theorem co_tensorRightMap₂_whiskerRight {s t u : B} {f f' : s ⟶ t}
    (η : f ⟶ f') (h : t ⟶ u) (b : B) :
    (tensorRightMap₂ (η ▷ h) b).op =
      eqToHom (congrArg op (tensorRightMap_comp f' h b)) ≫
        whiskerRight (B := Co B) (tensorRightMap₂ η b).op
          (op (tensorRightMap h b) : Co.co (t ⊠ b) ⟶ Co.co (u ⊠ b)) ≫
          eqToHom (congrArg op (tensorRightMap_comp f h b)).symm := by
  simpa only [CategoryTheory.op_comp, Co.op_comp₁, Co.op_whiskerRight,
    CategoryTheory.eqToHom_op, Category.assoc] using
    congrArg Quiver.Hom.op (tensorRightMap₂_whiskerRight η h b)

private theorem co_tensorator_hom_naturality_left {s t s' t' : B} {f f' : s ⟶ t}
    (η : f ⟶ f') (g : s' ⟶ t') :
    whiskerLeft (B := Co B)
      (op (tensorLeftMap s g) : Co.co (s ⊠ s') ⟶ Co.co (s ⊠ t'))
      (tensorRightMap₂ η t').op ≫ (tensorator f g).symm.op.hom =
      (tensorator f' g).symm.op.hom ≫
        whiskerRight (B := Co B) (tensorRightMap₂ η s').op (op (tensorLeftMap t g)) := by
  simpa only [CategoryTheory.op_comp, Co.op_comp₁, Co.op_whiskerLeft, Co.op_whiskerRight,
    Iso.op, Iso.symm_hom] using
    congrArg Quiver.Hom.op (tensorator_inv_naturality_left η g)

private theorem co_tensorator_hom_naturality_right {s t s' t' : B} (f : s ⟶ t)
    {g g' : s' ⟶ t'} (θ : g ⟶ g') :
    whiskerRight (B := Co B) (tensorLeftMap₂ s θ).op
      (op (tensorRightMap f t') : Co.co (s ⊠ t') ⟶ Co.co (t ⊠ t')) ≫
        (tensorator f g).symm.op.hom =
      (tensorator f g').symm.op.hom ≫
        whiskerLeft (B := Co B) (op (tensorRightMap f s')) (tensorLeftMap₂ t θ).op := by
  simpa only [CategoryTheory.op_comp, Co.op_comp₁, Co.op_whiskerLeft, Co.op_whiskerRight,
    Iso.op, Iso.symm_hom] using
    congrArg Quiver.Hom.op (tensorator_inv_naturality_right f θ)

private theorem co_tensorator_hom_comp_left {s t u s' t' : B}
    (f₁ : s ⟶ t) (f₂ : t ⟶ u) (g : s' ⟶ t') :
    (tensorator (f₁ ≫ f₂) g).symm.op.hom =
      whiskerLeft (B := Co B)
        (op (tensorLeftMap s g) : Co.co (s ⊠ s') ⟶ Co.co (s ⊠ t'))
        (eqToHom (congrArg op (tensorRightMap_comp f₁ f₂ t'))) ≫
        (associator (B := Co B) _ _ _).inv ≫
          whiskerRight (B := Co B) (tensorator f₁ g).symm.op.hom
            (op (tensorRightMap f₂ t')) ≫
          (associator (B := Co B) _ _ _).hom ≫
            whiskerLeft (B := Co B) (op (tensorRightMap f₁ s'))
              (tensorator f₂ g).symm.op.hom ≫
            (associator (B := Co B) _ _ _).inv ≫
              whiskerRight (B := Co B)
                (eqToHom (congrArg op (tensorRightMap_comp f₁ f₂ s')).symm)
                (op (tensorLeftMap u g)) := by
  simpa only [CategoryTheory.op_comp, Co.op_comp₁, Co.op_whiskerLeft, Co.op_whiskerRight,
    Co.op_associator_hom, Co.op_associator_inv, CategoryTheory.eqToHom_op,
    Iso.op, Iso.symm_hom, Category.assoc] using
    congrArg Quiver.Hom.op (tensorator_inv_comp_left f₁ f₂ g)

private theorem co_tensorator_hom_comp_right {s t s' t' u' : B}
    (f : s ⟶ t) (g₁ : s' ⟶ t') (g₂ : t' ⟶ u') :
    (tensorator f (g₁ ≫ g₂)).symm.op.hom =
      whiskerRight (B := Co B) (eqToHom (congrArg op (tensorLeftMap_comp s g₁ g₂)))
        (op (tensorRightMap f u') : Co.co (s ⊠ u') ⟶ Co.co (t ⊠ u')) ≫
        (associator (B := Co B) _ _ _).hom ≫
          whiskerLeft (B := Co B) (op (tensorLeftMap s g₁)) (tensorator f g₂).symm.op.hom ≫
          (associator (B := Co B) _ _ _).inv ≫
            whiskerRight (B := Co B) (tensorator f g₁).symm.op.hom
              (op (tensorLeftMap t g₂)) ≫
            (associator (B := Co B) _ _ _).hom ≫
              whiskerLeft (B := Co B) (op (tensorRightMap f s'))
                (eqToHom (congrArg op (tensorLeftMap_comp t g₁ g₂)).symm) := by
  simpa only [CategoryTheory.op_comp, Co.op_comp₁, Co.op_whiskerLeft, Co.op_whiskerRight,
    Co.op_associator_hom, Co.op_associator_inv, CategoryTheory.eqToHom_op,
    Iso.op, Iso.symm_hom, Category.assoc] using
    congrArg Quiver.Hom.op (tensorator_inv_comp_right f g₁ g₂)

/-- The 2-cell dual of a Gray monoid, with the same tensor order and inverse tensorator. -/
instance instSemistrictMonoidalCo : SemistrictMonoidal (Co B) where
  toStrict := Co.instStrict
  tensorObj a b := Co.co (a.unco ⊠ b.unco)
  tensorUnit := Co.co tensorUnit
  tensorLeftMap a _ _ g := op (tensorLeftMap a.unco (unop g))
  tensorRightMap f b := op (tensorRightMap (unop f) b.unco)
  tensorLeftMap₂ a _ _ _ _ η := (tensorLeftMap₂ a.unco η.unop).op
  tensorRightMap₂ η b := (tensorRightMap₂ η.unop b.unco).op
  tensorator f g := (tensorator (unop f) (unop g)).symm.op
  tensorLeftMap₂_id a _ _ g := Quiver.Hom.unop_inj (tensorLeftMap₂_id a.unco (unop g))
  tensorLeftMap₂_comp a _ _ _ _ _ η θ :=
    Quiver.Hom.unop_inj (tensorLeftMap₂_comp a.unco θ.unop η.unop)
  tensorLeftMap_id a b := congrArg op (tensorLeftMap_id a.unco b.unco)
  tensorLeftMap_comp a _ _ _ g h :=
    congrArg op (tensorLeftMap_comp a.unco (unop g) (unop h))
  tensorLeftMap₂_whiskerLeft a _ _ _ g _ _ η := by
    exact co_tensorLeftMap₂_whiskerLeft a.unco (unop g) η.unop
  tensorLeftMap₂_whiskerRight a _ _ _ _ _ η h := by
    exact co_tensorLeftMap₂_whiskerRight a.unco η.unop (unop h)
  tensorRightMap₂_id f b := Quiver.Hom.unop_inj (tensorRightMap₂_id (unop f) b.unco)
  tensorRightMap₂_comp η θ b :=
    Quiver.Hom.unop_inj (tensorRightMap₂_comp θ.unop η.unop b.unco)
  tensorRightMap_id a b := congrArg op (tensorRightMap_id a.unco b.unco)
  tensorRightMap_comp f g b :=
    congrArg op (tensorRightMap_comp (unop f) (unop g) b.unco)
  tensorRightMap₂_whiskerLeft f _ _ η b := by
    exact co_tensorRightMap₂_whiskerLeft (unop f) η.unop b.unco
  tensorRightMap₂_whiskerRight η h b := by
    exact co_tensorRightMap₂_whiskerRight η.unop (unop h) b.unco
  tensorObj_assoc a b c := congrArg Co.co (tensorObj_assoc a.unco b.unco c.unco)
  tensorUnit_tensorObj a := congrArg Co.co (tensorUnit_tensorObj a.unco)
  tensorObj_tensorUnit a := congrArg Co.co (tensorObj_tensorUnit a.unco)
  tensorLeftMap_tensorUnit g := by
    exact op_heq (tensorLeftMap_tensorUnit (unop g))
  tensorLeftMap₂_tensorUnit η := by exact op_heq (tensorLeftMap₂_tensorUnit η.unop)
  tensorRightMap_tensorUnit f := by
    exact op_heq (tensorRightMap_tensorUnit (unop f))
  tensorRightMap₂_tensorUnit η := by exact op_heq (tensorRightMap₂_tensorUnit η.unop)
  tensorLeftMap_tensorObj a b _ _ g := by
    exact op_heq (tensorLeftMap_tensorObj a.unco b.unco (unop g))
  tensorLeftMap₂_tensorObj a b _ _ _ _ η := by
    exact op_heq (tensorLeftMap₂_tensorObj a.unco b.unco η.unop)
  tensorLeftMap_tensorRightMap a _ _ g b := by
    exact op_heq (tensorLeftMap_tensorRightMap a.unco (unop g) b.unco)
  tensorLeftMap₂_tensorRightMap₂ a _ _ _ _ η b := by
    exact op_heq (tensorLeftMap₂_tensorRightMap₂ a.unco η.unop b.unco)
  tensorRightMap_tensorObj f a b := by
    exact op_heq (tensorRightMap_tensorObj (unop f) a.unco b.unco)
  tensorRightMap₂_tensorObj η a b := by
    exact op_heq (tensorRightMap₂_tensorObj η.unop a.unco b.unco)
  tensorator_hom_naturality_left η g := by
    exact co_tensorator_hom_naturality_left η.unop (unop g)
  tensorator_hom_naturality_right f _ _ θ := by
    exact co_tensorator_hom_naturality_right (unop f) θ.unop
  tensorator_hom_comp_left f g h := by
    exact co_tensorator_hom_comp_left (unop f) (unop g) (unop h)
  tensorator_hom_comp_right f g h := by
    exact co_tensorator_hom_comp_right (unop f) (unop g) (unop h)
  tensorator_hom_tensorLeftMap a _ _ _ _ f g := by
    exact op_heq (tensorator_inv_tensorLeftMap a.unco (unop f) (unop g))
  tensorator_hom_tensorRightMap_left f b _ _ g := by
    exact op_heq (tensorator_inv_tensorRightMap_left (unop f) b.unco (unop g))
  tensorator_hom_tensorRightMap_right f g b := by
    exact op_heq (tensorator_inv_tensorRightMap_right (unop f) (unop g) b.unco)

@[simp]
theorem tensorObj_co (a b : Co B) : (a ⊠ b).unco = a.unco ⊠ b.unco := rfl

@[simp]
theorem tensorUnit_co : (tensorUnit (B := Co B)).unco = tensorUnit := rfl

@[simp]
theorem tensorLeftMap_co (a : Co B) {b c : Co B} (g : b ⟶ c) :
    unop (tensorLeftMap a g) = tensorLeftMap a.unco (unop g) := rfl

@[simp]
theorem tensorRightMap_co {a b : Co B} (f : a ⟶ b) (c : Co B) :
    unop (tensorRightMap f c) = tensorRightMap (unop f) c.unco := rfl

@[simp]
theorem tensorator_hom_co {a b c d : Co B} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorator f g).hom.unop = (tensorator (unop f) (unop g)).inv := rfl

@[simp]
theorem tensorator_inv_co {a b c d : Co B} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorator f g).inv.unop = (tensorator (unop f) (unop g)).hom := rfl

end TauCeti.SemistrictMonoidal
