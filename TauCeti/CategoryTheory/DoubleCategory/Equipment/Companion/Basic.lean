/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Iso

/-!
# Companions and conjoints in pseudo double categories

A *companion* of a tight arrow `f : a ⟶ b` in a pseudo double category `D` is a loose arrow
`f_! : Loose a b` equipped with cells `unit : Cell (looseId a) f_! (𝟙 a) f` and
`counit : Cell f_! (looseId b) f (𝟙 b)` satisfying the tight and loose zigzag identities:
`vcomp unit counit = unitCell f` and `hcomp unit counit` matches `cellId f_!` via the unitors.
Dually, a *conjoint* of `f` is a loose arrow `f^* : Loose b a` with cells
`unit : Cell (looseId a) f^* f (𝟙 a)` and `counit : Cell f^* (looseId b) (𝟙 b) f` satisfying
the corresponding tight and loose zigzag identities.

## Main declarations

* `TauCeti.Companion` and `TauCeti.Conjoint`: companion and conjoint structures for a tight
  arrow `f : a ⟶ b`.
* `TauCeti.HasCompanions` and `TauCeti.HasConjoints`: typeclasses asserting that every tight
  arrow has a companion (resp. conjoint).
* `TauCeti.Companion.id`, `TauCeti.Companion.cast`, and their `Conjoint` counterparts: identity
  companions/conjoints and frame transport.
* `TauCeti.Companion.uniqueUpToIso` and `TauCeti.Conjoint.uniqueUpToIso`: any two companions
  (resp. conjoints) of `f` are canonically isomorphic via a unique globular isomorphism commuting
  with units and counits.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  Theorem 4.1(iii) and equations (4.2)–(4.4). For Proposition 4.16, see
  `Companion/Pseudofunctor.lean`.
* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §1.2.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct CategoryTheory.Bicategory

section Struct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A companion of a tight arrow `f : a ⟶ b`: a loose arrow `loose : Loose a b` together with
binding cells `counit` and `unit` satisfying the vertical and horizontal zigzag identities. -/
structure Companion {a b : D} (f : a ⟶ b) where
  /-- The companion loose arrow `f_!`. -/
  loose : Loose a b
  /-- The counit cell with frames `(f, 𝟙 b)`. -/
  counit : Cell loose (looseId b) f (𝟙 b)
  /-- The unit cell with frames `(𝟙 a, f)`. -/
  unit : Cell (looseId a) loose (𝟙 a) f
  /-- Vertical composition of `unit` and `counit` is `unitCell f`. -/
  unit_vcomp_counit :
    vcomp unit counit (Category.id_comp f) (Category.comp_id f) = unitCell f
  /-- Horizontal composition of `unit` and `counit` is `cellId loose` up to unitors. -/
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor :
    vcomp (vcomp (leftUnitorInv loose) (hcomp unit counit)
        (Category.id_comp _) (Category.id_comp _))
      (rightUnitor loose) (Category.id_comp _) (Category.id_comp _) = cellId loose

attribute [simp] Companion.unit_vcomp_counit
  Companion.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor

/-- A conjoint of a tight arrow `f : a ⟶ b`: a loose arrow `loose : Loose b a` together with
binding cells `counit` and `unit` satisfying the vertical and horizontal zigzag identities. -/
structure Conjoint {a b : D} (f : a ⟶ b) where
  /-- The conjoint loose arrow `f^*`. -/
  loose : Loose b a
  /-- The counit cell with frames `(𝟙 b, f)`. -/
  counit : Cell loose (looseId b) (𝟙 b) f
  /-- The unit cell with frames `(f, 𝟙 a)`. -/
  unit : Cell (looseId a) loose f (𝟙 a)
  /-- Vertical composition of `unit` and `counit` is `unitCell f`. -/
  unit_vcomp_counit :
    vcomp unit counit (Category.comp_id f) (Category.id_comp f) = unitCell f
  /-- Horizontal composition of `counit` and `unit` is `cellId loose` up to unitors. -/
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor :
    vcomp (vcomp (rightUnitorInv loose) (hcomp counit unit)
        (Category.id_comp _) (Category.id_comp _))
      (leftUnitor loose) (Category.id_comp _) (Category.id_comp _) = cellId loose

attribute [simp] Conjoint.unit_vcomp_counit
  Conjoint.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor

/-- Typeclass asserting that every tight arrow in `D` has a companion. -/
class HasCompanions (D : Type u) [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D] :
    Prop where
  /-- Every tight arrow admits a companion. -/
  nonempty_companion : ∀ {a b : D} (f : a ⟶ b), Nonempty (Companion f)

/-- Typeclass asserting that every tight arrow in `D` has a conjoint. -/
class HasConjoints (D : Type u) [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D] :
    Prop where
  /-- Every tight arrow admits a conjoint. -/
  nonempty_conjoint : ∀ {a b : D} (f : a ⟶ b), Nonempty (Conjoint f)

namespace Companion

/-- Transport a companion along an equality of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(F.cast h).loose`.
@[expose] def cast {a b : D} {f g : a ⟶ b} (F : Companion f) (h : f = g) : Companion g where
  loose := F.loose
  counit := F.counit.cast h rfl
  unit := F.unit.cast rfl h
  unit_vcomp_counit := by subst h; simp
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by subst h; simp

@[simp]
theorem cast_loose {a b : D} {f g : a ⟶ b} (F : Companion f) (h : f = g) :
    (F.cast h).loose = F.loose := rfl

@[simp]
theorem cast_unit {a b : D} {f g : a ⟶ b} (F : Companion f) (h : f = g) :
    (F.cast h).unit = F.unit.cast rfl h := (rfl)

@[simp]
theorem cast_counit {a b : D} {f g : a ⟶ b} (F : Companion f) (h : f = g) :
    (F.cast h).counit = F.counit.cast h rfl := (rfl)

@[simp]
theorem cast_rfl {a b : D} {f : a ⟶ b} (F : Companion f) : F.cast rfl = F := by
  cases F; simp [Companion.cast]

@[simp]
theorem cast_cast {a b : D} {f g k : a ⟶ b} (F : Companion f) (h₁ : f = g) (h₂ : g = k) :
    (F.cast h₁).cast h₂ = F.cast (h₁.trans h₂) := by
  subst h₁ h₂; simp

end Companion

/-- A chosen companion of a tight arrow `f`, available whenever `HasCompanions D` holds. -/
noncomputable def Companion.choose [HasCompanions D] {a b : D} (f : a ⟶ b) : Companion f :=
  (HasCompanions.nonempty_companion f).some

namespace Conjoint

/-- Transport a conjoint along an equality of tight arrows. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(G.cast h).loose`.
@[expose] def cast {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) : Conjoint g where
  loose := G.loose
  counit := G.counit.cast rfl h
  unit := G.unit.cast h rfl
  unit_vcomp_counit := by subst h; simp
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by subst h; simp

@[simp]
theorem cast_loose {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) :
    (G.cast h).loose = G.loose := rfl

@[simp]
theorem cast_unit {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) :
    (G.cast h).unit = G.unit.cast h rfl := (rfl)

@[simp]
theorem cast_counit {a b : D} {f g : a ⟶ b} (G : Conjoint f) (h : f = g) :
    (G.cast h).counit = G.counit.cast rfl h := (rfl)

@[simp]
theorem cast_rfl {a b : D} {f : a ⟶ b} (G : Conjoint f) : G.cast rfl = G := by
  cases G; simp [Conjoint.cast]

@[simp]
theorem cast_cast {a b : D} {f g k : a ⟶ b} (G : Conjoint f) (h₁ : f = g) (h₂ : g = k) :
    (G.cast h₁).cast h₂ = G.cast (h₁.trans h₂) := by
  subst h₁ h₂; simp

end Conjoint

/-- A chosen conjoint of a tight arrow `f`, available whenever `HasConjoints D` holds. -/
noncomputable def Conjoint.choose [HasConjoints D] {a b : D} (f : a ⟶ b) : Conjoint f :=
  (HasConjoints.nonempty_conjoint f).some

end Struct

section Lawful

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

namespace Companion

/-- Reassociated vertical zigzag identity for a companion. -/
@[simp]
theorem unit_vcomp_counit_assoc {a b c d : D} {f : a ⟶ b} (F : Companion f)
    {m : Loose c d} {g : b ⟶ c} {h : b ⟶ d} {fg : a ⟶ c} {fh : a ⟶ d}
    (α : Cell (looseId b) m g h)
    (hf₁ : f ≫ g = fg := by cat_disch) (hg₁ : 𝟙 b ≫ h = h := Category.id_comp _)
    (hf₂ : 𝟙 a ≫ fg = fg := Category.id_comp _) (hg₂ : f ≫ h = fh := by cat_disch) :
    vcomp F.unit (vcomp F.counit α hf₁ hg₁) hf₂ hg₂ =
      vcomp (unitCell f) α hf₁ hg₂ := by
  rw [← PseudoDoubleCategory.vcomp_assoc F.unit F.counit α (Category.id_comp f)
    (Category.comp_id f) hf₁ hg₁ hf₁ hg₂ hf₂ hg₂, F.unit_vcomp_counit]

/-- Slide a binding counit past the inverse right unitor and cancel the vertical zigzag. -/
theorem unit_vcomp_rightUnitorInv_vcomp_hcomp_counit {a b : D} {f : a ⟶ b}
    (F : Companion f) :
    vcomp (vcomp F.unit (rightUnitorInv F.loose)
        (Category.comp_id _) (Category.comp_id _))
      (hcomp F.counit (cellId (looseId b))) (Category.id_comp f) (Category.comp_id f) =
      vcomp (unitCell f) (rightUnitorInv (looseId b))
        (Category.comp_id _) (Category.comp_id _) := by
  rw [vcomp_globular_vcomp, ← PseudoDoubleCategory.unitCell_id b,
    ← PseudoDoubleCategory.rightUnitorInv_naturality,
    ← vcomp_vcomp_globular, F.unit_vcomp_counit]

/-- Rearranged horizontal zigzag law expressing `hcomp F.unit F.counit` via unitors. -/
theorem hcomp_unit_counit {a b : D} {f : a ⟶ b} (F : Companion f) :
    hcomp F.unit F.counit =
      vcomp (leftUnitor F.loose) (rightUnitorInv F.loose)
        (Category.id_comp _) (Category.id_comp _) := by
  have h := F.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor
  rw [← rightUnitorIso_hom,
    ← (rightUnitorIso F.loose).eq_vcomp_inv_iff (hf := Category.id_comp _)
      (hg := Category.id_comp _) (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    rightUnitorIso_inv, PseudoDoubleCategory.id_vcomp] at h
  rw [← leftUnitorIso_inv,
    (leftUnitorIso F.loose).inv_vcomp_eq_iff (hf := Category.id_comp _)
      (hg := Category.id_comp _) (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    leftUnitorIso_hom] at h
  exact h

/-- The loose identity `looseId a` is a companion of the tight identity `𝟙 a`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(Companion.id a).loose`.
@[expose] def id (a : D) : Companion (𝟙 a) where
  loose := looseId a
  counit := cellId (looseId a)
  unit := cellId (looseId a)
  unit_vcomp_counit := by simp
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := by simp

@[simp]
theorem id_loose (a : D) : (Companion.id a).loose = looseId a := rfl

@[simp]
theorem id_unit (a : D) : (Companion.id a).unit = cellId (looseId a) := (rfl)

@[simp]
theorem id_counit (a : D) : (Companion.id a).counit = cellId (looseId a) := (rfl)

/-! ### Uniqueness up to unique globular isomorphism -/

private def uniqueUpToIsoHom {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) :
    Globular F₁.loose F₂.loose :=
  vcomp (vcomp (leftUnitorInv F₁.loose) (hcomp F₂.unit F₁.counit)
      (Category.id_comp _) (Category.id_comp _))
    (rightUnitor F₂.loose) (Category.id_comp _) (Category.id_comp _)

private theorem unit_vcomp_uniqueUpToIsoHom {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) :
    vcomp F₁.unit (uniqueUpToIsoHom F₁ F₂) (Category.comp_id _) (Category.comp_id _) =
      F₂.unit := by
  -- Move the unit past the unitor, then interchange exposes the vertical zigzag.
  unfold uniqueUpToIsoHom
  rw [← vcomp_vcomp_globular, ← vcomp_globular_vcomp,
    PseudoDoubleCategory.leftUnitorInv_naturality, globular_vcomp_vcomp,
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
      (Category.comp_id _),
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp, F₁.unit_vcomp_counit,
    leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

private theorem uniqueUpToIsoHom_vcomp_counit {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) :
    vcomp (uniqueUpToIsoHom F₁ F₂) F₂.counit (Category.id_comp _) (Category.id_comp _) =
      F₁.counit := by
  -- Move the counit past the unitor, then cancel the vertical zigzag by interchange.
  unfold uniqueUpToIsoHom
  rw [vcomp_globular_vcomp, ← PseudoDoubleCategory.rightUnitor_naturality F₂.counit,
    ← vcomp_vcomp_globular]
  -- Reassociate the pasting beginning with the inverse unitor, before interchange.
  rw [globular_vcomp_vcomp (leftUnitorInv F₁.loose)]
  rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
      (Category.id_comp _),
    F₂.unit_vcomp_counit, PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    ← leftUnitor_looseId_eq_rightUnitor_looseId,
    leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

private theorem eq_uniqueUpToIsoHom_of_unit {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f)
    (α : Globular F₁.loose F₂.loose)
    (h : vcomp F₁.unit α (Category.comp_id _) (Category.comp_id _) = F₂.unit) :
    α = uniqueUpToIsoHom F₁ F₂ := by
  -- Substitute the unit equation, slide the globular cell through the unitors,
  -- and cancel the horizontal zigzag.
  unfold uniqueUpToIsoHom
  rw [← h, ← PseudoDoubleCategory.vcomp_id F₁.counit,
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    ← globular_vcomp_vcomp (hf := Category.id_comp _) (hg := Category.id_comp _),
    vcomp_vcomp_globular, ← PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.rightUnitor_naturality α, ← vcomp_globular_vcomp,
    F₁.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor, PseudoDoubleCategory.id_vcomp]

private theorem eq_uniqueUpToIsoHom_of_counit {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f)
    (α : Globular F₁.loose F₂.loose)
    (h : vcomp α F₂.counit (Category.id_comp _) (Category.id_comp _) = F₁.counit) :
    α = uniqueUpToIsoHom F₁ F₂ := by
  -- Substitute the counit equation, slide the globular cell through the unitors,
  -- and cancel the horizontal zigzag.
  unfold uniqueUpToIsoHom
  rw [← h, ← PseudoDoubleCategory.id_vcomp F₂.unit,
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    ← globular_vcomp_vcomp (hf := Category.id_comp _) (hg := Category.id_comp _),
    ← PseudoDoubleCategory.unitCell_id,
    ← PseudoDoubleCategory.leftUnitorInv_naturality α,
    globular_vcomp_vcomp, globular_vcomp_vcomp]
  -- Regroup the binding cells with their final unitor to expose the horizontal zigzag.
  rw [← vcomp_vcomp_globular (γ := rightUnitor F₂.loose)]
  rw [F₂.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor, PseudoDoubleCategory.vcomp_id]

/-- Canonical globular isomorphism between any two companions of the same tight arrow. -/
def uniqueUpToIso {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) : GlobularIso F₁.loose F₂.loose where
  hom := uniqueUpToIsoHom F₁ F₂
  inv := uniqueUpToIsoHom F₂ F₁
  hom_inv_id := by
    symm
    refine (eq_uniqueUpToIsoHom_of_unit F₁ F₁ (cellId F₁.loose) (by simp)).trans ?_
    refine (eq_uniqueUpToIsoHom_of_unit F₁ F₁ _ ?_).symm
    rw [← vcomp_vcomp_globular, unit_vcomp_uniqueUpToIsoHom, unit_vcomp_uniqueUpToIsoHom]
  inv_hom_id := by
    symm
    refine (eq_uniqueUpToIsoHom_of_unit F₂ F₂ (cellId F₂.loose) (by simp)).trans ?_
    refine (eq_uniqueUpToIsoHom_of_unit F₂ F₂ _ ?_).symm
    rw [← vcomp_vcomp_globular, unit_vcomp_uniqueUpToIsoHom, unit_vcomp_uniqueUpToIsoHom]

/-- The canonical comparison is the pasting of the two binding cells and unitors. -/
theorem uniqueUpToIso_hom_def {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) :
    (F₁.uniqueUpToIso F₂).hom =
      vcomp (vcomp (leftUnitorInv F₁.loose) (hcomp F₂.unit F₁.counit)
          (Category.id_comp _) (Category.id_comp _))
        (rightUnitor F₂.loose) (Category.id_comp _) (Category.id_comp _) := (rfl)

/-- The inverse canonical comparison is the comparison in the reverse direction. -/
@[simp]
theorem uniqueUpToIso_inv {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) :
    (F₁.uniqueUpToIso F₂).inv = (F₂.uniqueUpToIso F₁).hom := (rfl)

/-- The canonical comparison carries the first binding unit to the second. -/
@[simp]
theorem unit_vcomp_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) :
    vcomp F₁.unit (F₁.uniqueUpToIso F₂).hom (Category.comp_id _) (Category.comp_id _) =
      F₂.unit :=
  unit_vcomp_uniqueUpToIsoHom F₁ F₂

/-- Reassociated unit compatibility of the canonical companion comparison. -/
@[simp]
theorem unit_vcomp_uniqueUpToIso_hom_assoc {a b c d : D} {f : a ⟶ b}
    (F₁ F₂ : Companion f) {m : Loose c d} {g : a ⟶ c} {h : b ⟶ d} {fh : a ⟶ d}
    (α : Cell F₂.loose m g h)
    (hf₁ : 𝟙 a ≫ g = g := Category.id_comp _) (hg₁ : 𝟙 b ≫ h = h := Category.id_comp _)
    (hf₂ : 𝟙 a ≫ g = g := Category.id_comp _) (hg₂ : f ≫ h = fh := by cat_disch) :
    vcomp F₁.unit (vcomp (F₁.uniqueUpToIso F₂).hom α hf₁ hg₁) hf₂ hg₂ =
      vcomp F₂.unit α hf₂ hg₂ := by
  rw [← PseudoDoubleCategory.vcomp_assoc F₁.unit (F₁.uniqueUpToIso F₂).hom α
    (Category.comp_id _) (Category.comp_id _) hf₁ hg₁ hf₂ hg₂ hf₂ hg₂,
    unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison followed by the second counit is the first counit. -/
@[simp]
theorem uniqueUpToIso_hom_vcomp_counit {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) :
    vcomp (F₁.uniqueUpToIso F₂).hom F₂.counit (Category.id_comp _) (Category.id_comp _) =
      F₁.counit :=
  uniqueUpToIsoHom_vcomp_counit F₁ F₂

/-- Any globular cell commuting with companion units equals `(F₁.uniqueUpToIso F₂).hom`. -/
theorem eq_uniqueUpToIso_hom_of_unit {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f)
    (α : Globular F₁.loose F₂.loose)
    (h : vcomp F₁.unit α (Category.comp_id _) (Category.comp_id _) = F₂.unit) :
    α = (F₁.uniqueUpToIso F₂).hom :=
  eq_uniqueUpToIsoHom_of_unit F₁ F₂ α h

/-- Any globular cell commuting with companion counits equals `(F₁.uniqueUpToIso F₂).hom`. -/
theorem eq_uniqueUpToIso_hom_of_counit {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f)
    (α : Globular F₁.loose F₂.loose)
    (h : vcomp α F₂.counit (Category.id_comp _) (Category.id_comp _) = F₁.counit) :
    α = (F₁.uniqueUpToIso F₂).hom :=
  eq_uniqueUpToIsoHom_of_counit F₁ F₂ α h

/-- The canonical comparison of a companion with itself is the identity. -/
@[simp]
theorem uniqueUpToIso_self {a b : D} {f : a ⟶ b} (F : Companion f) :
    F.uniqueUpToIso F = CellIso.refl F.loose := by
  apply CellIso.ext_hom
  rw [CellIso.refl_hom]
  exact (eq_uniqueUpToIso_hom_of_unit F F (cellId F.loose) (by simp)).symm

/-- Reversing the canonical comparison gives its inverse. -/
@[simp]
theorem uniqueUpToIso_symm {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) :
    (F₁.uniqueUpToIso F₂).symm = F₂.uniqueUpToIso F₁ := by
  apply CellIso.ext_hom
  rw [CellIso.symm_hom, uniqueUpToIso_inv]

/-- Canonical comparisons compose to the canonical comparison. -/
@[simp]
theorem uniqueUpToIso_trans {a b : D} {f : a ⟶ b} (F₁ F₂ F₃ : Companion f) :
    (F₁.uniqueUpToIso F₂).trans (F₂.uniqueUpToIso F₃) = F₁.uniqueUpToIso F₃ := by
  apply CellIso.ext_hom
  refine eq_uniqueUpToIso_hom_of_unit F₁ F₃ _ ?_
  rw [CellIso.trans_hom]
  simp

/-- Globular composition of canonical comparison homs is the canonical comparison hom. -/
@[simp]
theorem uniqueUpToIso_trans_hom {a b : D} {f : a ⟶ b} (F₁ F₂ F₃ : Companion f) :
    Globular.comp (F₁.uniqueUpToIso F₂).hom (F₂.uniqueUpToIso F₃).hom =
      (F₁.uniqueUpToIso F₃).hom :=
  (GlobularIso.trans_hom _ _).symm.trans (congrArg CellIso.hom (uniqueUpToIso_trans F₁ F₂ F₃))

-- The loose endpoints depend on the cast argument, so cast_rfl cannot rewrite
-- inside this comparison; characterize its hom by the unit instead.
/-- Transport of the first argument along a self-equality preserves the comparison. -/
@[simp]
theorem uniqueUpToIso_cast_self_left {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) (h : f = f) :
    (F₁.cast h).uniqueUpToIso F₂ = F₁.uniqueUpToIso F₂ := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F₁.cast h) F₂ (F₁.uniqueUpToIso F₂).hom ?_).symm
  simp only [cast_unit, Cell.cast_rfl]
  exact unit_vcomp_uniqueUpToIso_hom F₁ F₂

/-- Transport of the second argument along a self-equality preserves the comparison. -/
@[simp]
theorem uniqueUpToIso_cast_self_right {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) (h : f = f) :
    F₁.uniqueUpToIso (F₂.cast h) = F₁.uniqueUpToIso F₂ := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit F₁ (F₂.cast h) (F₁.uniqueUpToIso F₂).hom ?_).symm
  simp only [cast_unit, Cell.cast_rfl]
  exact unit_vcomp_uniqueUpToIso_hom F₁ F₂

/-- Simultaneous transport preserves the canonical comparison. -/
@[simp]
theorem uniqueUpToIso_cast {a b : D} {f g : a ⟶ b} (F₁ F₂ : Companion f) (h : f = g) :
    (F₁.cast h).uniqueUpToIso (F₂.cast h) = F₁.uniqueUpToIso F₂ := by
  subst h
  rw [uniqueUpToIso_cast_self_left, uniqueUpToIso_cast_self_right]

/-- Moving a `cast` from the second argument of `uniqueUpToIso` to the first. -/
theorem uniqueUpToIso_cast_right {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ : Companion f) (F₂ : Companion g) :
    F₁.uniqueUpToIso (F₂.cast h.symm) = (F₁.cast h).uniqueUpToIso F₂ := by
  subst h
  rw [uniqueUpToIso_cast_self_right, uniqueUpToIso_cast_self_left]

/-- Transitivity of `uniqueUpToIso` absorbs an intervening `cast`. -/
@[simp]
theorem uniqueUpToIso_trans_cast_right {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ F₂ : Companion f) (F₃ : Companion g) :
    (F₁.uniqueUpToIso F₂).trans ((F₂.cast h).uniqueUpToIso F₃) =
      (F₁.cast h).uniqueUpToIso F₃ := by
  subst h
  simp

/-- Composing canonical comparison homs absorbs an intervening transport. -/
@[simp]
theorem uniqueUpToIso_trans_cast_right_hom {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ F₂ : Companion f) (F₃ : Companion g) :
    vcomp (F₁.uniqueUpToIso F₂).hom ((F₂.cast h).uniqueUpToIso F₃).hom
        (Category.id_comp _) (Category.id_comp _) =
      ((F₁.cast h).uniqueUpToIso F₃).hom :=
  (Globular.comp_def _ _).symm.trans
    ((GlobularIso.trans_hom _ _).symm.trans
      (congrArg CellIso.hom (uniqueUpToIso_trans_cast_right h F₁ F₂ F₃)))

/-- Three comparison homs ending at a transported companion compose to its cast comparison. -/
@[simp]
theorem uniqueUpToIso_trans_trans_cast_right_hom {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ F₂ F₃ : Companion f) (F₄ : Companion g) :
    vcomp (F₁.uniqueUpToIso F₂).hom
        (vcomp (F₂.uniqueUpToIso F₃).hom (F₃.uniqueUpToIso (F₄.cast h.symm)).hom
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((F₁.cast h).uniqueUpToIso F₄).hom := by
  rw [← Globular.comp_def, ← Globular.comp_def,
    uniqueUpToIso_trans_hom, uniqueUpToIso_trans_hom]
  exact congrArg CellIso.hom (uniqueUpToIso_cast_right h F₁ F₄)

private theorem eq_leftUnitorInv_hcomp_unit_vcomp {a b c d : D} {f : a ⟶ b} (C : Companion f)
    {m : Loose c d} {h : a ⟶ c} {k : b ⟶ d} (α : Cell C.loose m h k) :
    α = vcomp (vcomp (leftUnitorInv C.loose)
        (hcomp (vcomp C.unit α (Category.id_comp h) rfl)
          (vcomp C.counit (unitCell k) rfl (Category.id_comp k)))
        (Category.id_comp h) (Category.id_comp k))
      (rightUnitor m) (Category.comp_id h) (Category.comp_id k) := by
  calc α = vcomp (cellId C.loose) α (Category.id_comp h) (Category.id_comp k) :=
        (PseudoDoubleCategory.id_vcomp α).symm
    _ = vcomp (vcomp (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor C.loose) (Category.id_comp _) (Category.id_comp _))
        α (Category.id_comp h) (Category.id_comp k) := by
          rw [C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor]
    _ = vcomp (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp α (unitCell k)) (rightUnitor m)
          (Category.comp_id h) (Category.comp_id k))
        (Category.id_comp h) (Category.id_comp k) := by
          rw [globular_vcomp_vcomp, ← PseudoDoubleCategory.rightUnitor_naturality α]
    _ = vcomp (vcomp (leftUnitorInv C.loose)
          (hcomp (vcomp C.unit α (Category.id_comp h) rfl)
            (vcomp C.counit (unitCell k) rfl (Category.id_comp k)))
          (Category.id_comp h) (Category.id_comp k))
        (rightUnitor m) (Category.comp_id h) (Category.comp_id k) := by
          rw [← vcomp_vcomp_globular, vcomp_globular_vcomp,
            ← PseudoDoubleCategory.interchange C.unit α C.counit (unitCell k)
              (Category.id_comp h) rfl (Category.id_comp k)]

private theorem eq_leftUnitorInv_hcomp_vcomp_counit {a b c d : D} {f : c ⟶ d} (C : Companion f)
    {m : Loose a b} {h : a ⟶ c} {k : b ⟶ d} (α : Cell m C.loose h k) :
    α = vcomp (leftUnitorInv m)
      (vcomp (hcomp (vcomp (unitCell h) C.unit (Category.comp_id h) rfl)
          (vcomp α C.counit rfl (Category.comp_id k)))
        (rightUnitor C.loose) (Category.comp_id h) (Category.comp_id k))
      (Category.id_comp h) (Category.id_comp k) := by
  calc α = vcomp α (cellId C.loose) (Category.comp_id h) (Category.comp_id k) :=
        (PseudoDoubleCategory.vcomp_id α).symm
    _ = vcomp α (vcomp (vcomp (leftUnitorInv C.loose) (hcomp C.unit C.counit)
            (Category.id_comp _) (Category.id_comp _))
          (rightUnitor C.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id h) (Category.comp_id k) := by
          rw [C.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor]
    _ = vcomp (vcomp (leftUnitorInv m) (hcomp (unitCell h) α)
          (Category.id_comp h) (Category.id_comp k))
        (vcomp (hcomp C.unit C.counit) (rightUnitor C.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id h) (Category.comp_id k) := by
          rw [← vcomp_vcomp_globular, ← vcomp_globular_vcomp,
            PseudoDoubleCategory.leftUnitorInv_naturality α,
            ← vcomp_vcomp_globular,
            PseudoDoubleCategory.vcomp_assoc (vcomp (leftUnitorInv m) (hcomp (unitCell h) α)
                (Category.id_comp h) (Category.id_comp k))
              (hcomp C.unit C.counit) (rightUnitor C.loose)
              (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id k)
              (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)]
    _ = vcomp (leftUnitorInv m)
        (vcomp (hcomp (vcomp (unitCell h) C.unit (Category.comp_id h) rfl)
            (vcomp α C.counit rfl (Category.comp_id k)))
          (rightUnitor C.loose) (Category.comp_id h) (Category.comp_id k))
        (Category.id_comp h) (Category.id_comp k) := by
          rw [globular_vcomp_vcomp,
            ← PseudoDoubleCategory.vcomp_assoc (hcomp (unitCell h) α) (hcomp C.unit C.counit)
              (rightUnitor C.loose) (hf₁₂ := Category.comp_id h) (hg₁₂ := Category.comp_id k)
              (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
            ← PseudoDoubleCategory.interchange (unitCell h) C.unit α C.counit
              (Category.comp_id h) rfl (Category.comp_id k)]

/-- Two cells out of the loose arrow of a companion are equal once their vertical composites with
`C.unit` coincide. -/
theorem eq_of_unit_vcomp_eq {a b c d : D} {f : a ⟶ b} {C : Companion f} {m : Loose c d}
    {h : a ⟶ c} {k : b ⟶ d} {α β : Cell C.loose m h k}
    (hv : vcomp C.unit α (Category.id_comp h) rfl = vcomp C.unit β (Category.id_comp h) rfl) :
    α = β := by
  rw [eq_leftUnitorInv_hcomp_unit_vcomp C α, eq_leftUnitorInv_hcomp_unit_vcomp C β, hv]

/-- Two cells into the loose arrow of a companion are equal once their vertical composites with
`C.counit` coincide. -/
theorem eq_of_vcomp_counit_eq {a b c d : D} {f : c ⟶ d} {C : Companion f} {m : Loose a b}
    {h : a ⟶ c} {k : b ⟶ d} {α β : Cell m C.loose h k}
    (hc : vcomp α C.counit rfl (Category.comp_id k) = vcomp β C.counit rfl (Category.comp_id k)) :
    α = β := by
  rw [eq_leftUnitorInv_hcomp_vcomp_counit C α, eq_leftUnitorInv_hcomp_vcomp_counit C β, hc]

/-- Two companions with the same loose arrow and matching units are equal. -/
@[ext]
theorem ext_of_unit {a b : D} {f : a ⟶ b} {F₁ F₂ : Companion f}
    (hl : F₁.loose = F₂.loose) (hu : HEq F₁.unit F₂.unit) : F₁ = F₂ := by
  rcases F₁ with ⟨l₁, c₁, u₁, hv₁, hh₁⟩
  rcases F₂ with ⟨l₂, c₂, u₂, hv₂, hh₂⟩
  dsimp at hl hu
  subst hl
  obtain rfl : u₁ = u₂ := eq_of_heq hu
  let F₁' : Companion f := ⟨l₁, c₁, u₁, hv₁, hh₁⟩
  let F₂' : Companion f := ⟨l₁, c₂, u₁, hv₂, hh₂⟩
  have h1 : cellId l₁ = (F₁'.uniqueUpToIso F₂').hom :=
    eq_uniqueUpToIso_hom_of_unit F₁' F₂' (cellId l₁) (by simp [F₁', F₂'])
  have h2 := uniqueUpToIso_hom_vcomp_counit F₁' F₂'
  rw [← h1, PseudoDoubleCategory.id_vcomp] at h2
  dsimp [F₁', F₂'] at h2
  subst h2; rfl

/-- Two companions with the same loose arrow and matching counits are equal. -/
theorem ext_of_counit {a b : D} {f : a ⟶ b} {F₁ F₂ : Companion f}
    (hl : F₁.loose = F₂.loose) (hc : HEq F₁.counit F₂.counit) : F₁ = F₂ := by
  rcases F₁ with ⟨l₁, c₁, u₁, hv₁, hh₁⟩
  rcases F₂ with ⟨l₂, c₂, u₂, hv₂, hh₂⟩
  dsimp at hl hc
  subst hl
  obtain rfl : c₁ = c₂ := eq_of_heq hc
  let F₁' : Companion f := ⟨l₁, c₁, u₁, hv₁, hh₁⟩
  let F₂' : Companion f := ⟨l₁, c₁, u₂, hv₂, hh₂⟩
  have h1 : cellId l₁ = (F₁'.uniqueUpToIso F₂').hom :=
    eq_uniqueUpToIso_hom_of_counit F₁' F₂' (cellId l₁) (by simp [F₁', F₂'])
  have h2 := unit_vcomp_uniqueUpToIso_hom F₁' F₂'
  rw [← h1, PseudoDoubleCategory.vcomp_id] at h2
  dsimp [F₁', F₂'] at h2
  subst h2; rfl

/-- The canonical isomorphism from the loose arrow of a companion of `𝟙 a`
to `looseId a`, induced by `uniqueUpToIso`. -/
def idIso {a : D} (F : Companion (𝟙 a)) : Iso (C := LooseHom a a) F.loose (looseId a) :=
  (F.uniqueUpToIso (Companion.id a)).toIso

@[simp]
theorem idIso_hom {a : D} (F : Companion (𝟙 a)) :
    (idIso F).hom = (F.uniqueUpToIso (Companion.id a)).hom := by
  unfold idIso
  exact GlobularIso.toIso_hom (F.uniqueUpToIso (Companion.id a))

@[simp]
theorem idIso_inv {a : D} (F : Companion (𝟙 a)) :
    (idIso F).inv = (F.uniqueUpToIso (Companion.id a)).inv := by
  unfold idIso
  exact GlobularIso.toIso_inv (F.uniqueUpToIso (Companion.id a))

end Companion

namespace Conjoint

/-- Reassociated vertical zigzag identity for a conjoint. -/
@[simp]
theorem unit_vcomp_counit_assoc {a b c d : D} {f : a ⟶ b} (G : Conjoint f)
    {m : Loose c d} {g : b ⟶ c} {h : b ⟶ d} {fg : a ⟶ c} {fh : a ⟶ d}
    (α : Cell (looseId b) m g h)
    (hf₁ : 𝟙 b ≫ g = g := Category.id_comp _) (hg₁ : f ≫ h = fh := by cat_disch)
    (hf₂ : f ≫ g = fg := by cat_disch) (hg₂ : 𝟙 a ≫ fh = fh := Category.id_comp _) :
    vcomp G.unit (vcomp G.counit α hf₁ hg₁) hf₂ hg₂ =
      vcomp (unitCell f) α hf₂ hg₁ := by
  rw [← PseudoDoubleCategory.vcomp_assoc G.unit G.counit α (Category.comp_id f)
    (Category.id_comp f) hf₁ hg₁ hf₂ hg₁ hf₂ hg₂, G.unit_vcomp_counit]

/-- Slide a binding counit past the inverse left unitor and cancel the vertical zigzag. -/
theorem unit_vcomp_leftUnitorInv_vcomp_hcomp_counit {a b : D} {f : a ⟶ b}
    (F : Conjoint f) :
    vcomp (vcomp F.unit (leftUnitorInv F.loose)
        (Category.comp_id _) (Category.comp_id _))
      (hcomp (cellId (looseId b)) F.counit) (Category.comp_id f) (Category.id_comp f) =
      vcomp (unitCell f) (leftUnitorInv (looseId b))
        (Category.comp_id _) (Category.comp_id _) := by
  rw [vcomp_globular_vcomp, ← PseudoDoubleCategory.unitCell_id b,
    ← PseudoDoubleCategory.leftUnitorInv_naturality,
    ← vcomp_vcomp_globular, F.unit_vcomp_counit]

/-- Rearranged horizontal zigzag law expressing `hcomp G.counit G.unit` via unitors. -/
theorem hcomp_counit_unit {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    hcomp G.counit G.unit =
      vcomp (rightUnitor G.loose) (leftUnitorInv G.loose)
        (Category.id_comp _) (Category.id_comp _) := by
  have h := G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor
  rw [← leftUnitorIso_hom,
    ← (leftUnitorIso G.loose).eq_vcomp_inv_iff (hf := Category.id_comp _)
      (hg := Category.id_comp _) (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    leftUnitorIso_inv, PseudoDoubleCategory.id_vcomp] at h
  rw [← rightUnitorIso_inv,
    (rightUnitorIso G.loose).inv_vcomp_eq_iff (hf := Category.id_comp _)
      (hg := Category.id_comp _) (hf' := Category.id_comp _) (hg' := Category.id_comp _),
    rightUnitorIso_hom] at h
  exact h

/-- The loose identity `looseId a` is a conjoint of the tight identity `𝟙 a`. -/
-- Body exposed so consumers can compute `unit`/`counit` types from `(Conjoint.id a).loose`.
@[expose] def id (a : D) : Conjoint (𝟙 a) where
  loose := looseId a
  counit := cellId (looseId a)
  unit := cellId (looseId a)
  unit_vcomp_counit := by simp
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := by simp

@[simp]
theorem id_loose (a : D) : (Conjoint.id a).loose = looseId a := rfl

@[simp]
theorem id_unit (a : D) : (Conjoint.id a).unit = cellId (looseId a) := (rfl)

@[simp]
theorem id_counit (a : D) : (Conjoint.id a).counit = cellId (looseId a) := (rfl)

/-! ### Uniqueness up to unique globular isomorphism -/

private def uniqueUpToIsoHom {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    Globular G₁.loose G₂.loose :=
  vcomp (vcomp (rightUnitorInv G₁.loose) (hcomp G₁.counit G₂.unit)
      (Category.id_comp _) (Category.id_comp _))
    (leftUnitor G₂.loose) (Category.id_comp _) (Category.id_comp _)

private theorem unit_vcomp_uniqueUpToIsoHom {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    vcomp G₁.unit (uniqueUpToIsoHom G₁ G₂) (Category.comp_id _) (Category.comp_id _) =
      G₂.unit := by
  -- Move the unit past the unitor, then interchange exposes the vertical zigzag.
  unfold uniqueUpToIsoHom
  rw [← vcomp_vcomp_globular, ← vcomp_globular_vcomp,
    PseudoDoubleCategory.rightUnitorInv_naturality, globular_vcomp_vcomp,
    ← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
      (Category.id_comp _),
    PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp, G₁.unit_vcomp_counit,
    ← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
    leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

private theorem uniqueUpToIsoHom_vcomp_counit {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    vcomp (uniqueUpToIsoHom G₁ G₂) G₂.counit (Category.id_comp _) (Category.id_comp _) =
      G₁.counit := by
  -- Move the counit past the unitor, then cancel the vertical zigzag by interchange.
  unfold uniqueUpToIsoHom
  rw [vcomp_globular_vcomp, ← PseudoDoubleCategory.leftUnitor_naturality G₂.counit,
    ← vcomp_vcomp_globular]
  -- Reassociate the pasting beginning with the inverse unitor, before interchange.
  rw [globular_vcomp_vcomp (rightUnitorInv G₁.loose)]
  rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
      (Category.id_comp _),
    G₂.unit_vcomp_counit, PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.vcomp_id,
    leftUnitor_looseId_eq_rightUnitor_looseId,
    rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

private theorem eq_uniqueUpToIsoHom_of_unit {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f)
    (α : Globular G₁.loose G₂.loose)
    (h : vcomp G₁.unit α (Category.comp_id _) (Category.comp_id _) = G₂.unit) :
    α = uniqueUpToIsoHom G₁ G₂ := by
  -- Substitute the unit equation, slide the globular cell through the unitors,
  -- and cancel the horizontal zigzag.
  unfold uniqueUpToIsoHom
  rw [← h, ← PseudoDoubleCategory.vcomp_id G₁.counit,
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.comp_id _)
      (hh := Category.id_comp _),
    ← globular_vcomp_vcomp (hf := Category.id_comp _) (hg := Category.id_comp _),
    vcomp_vcomp_globular, ← PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.leftUnitor_naturality α, ← vcomp_globular_vcomp,
    G₁.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor, PseudoDoubleCategory.id_vcomp]

private theorem eq_uniqueUpToIsoHom_of_counit {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f)
    (α : Globular G₁.loose G₂.loose)
    (h : vcomp α G₂.counit (Category.id_comp _) (Category.id_comp _) = G₁.counit) :
    α = uniqueUpToIsoHom G₁ G₂ := by
  -- Substitute the counit equation, slide the globular cell through the unitors,
  -- and cancel the horizontal zigzag.
  unfold uniqueUpToIsoHom
  rw [← h, ← PseudoDoubleCategory.id_vcomp G₂.unit,
    PseudoDoubleCategory.interchange (hf := Category.id_comp _) (hg := Category.id_comp _)
      (hh := Category.id_comp _),
    ← globular_vcomp_vcomp (hf := Category.id_comp _) (hg := Category.id_comp _),
    ← PseudoDoubleCategory.unitCell_id,
    ← PseudoDoubleCategory.rightUnitorInv_naturality α,
    globular_vcomp_vcomp, globular_vcomp_vcomp]
  -- Regroup the binding cells with their final unitor to expose the horizontal zigzag.
  rw [← vcomp_vcomp_globular (γ := leftUnitor G₂.loose)]
  rw [G₂.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor, PseudoDoubleCategory.vcomp_id]

/-- Canonical globular isomorphism between any two conjoints of the same tight arrow. -/
def uniqueUpToIso {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) : GlobularIso G₁.loose G₂.loose where
  hom := uniqueUpToIsoHom G₁ G₂
  inv := uniqueUpToIsoHom G₂ G₁
  hom_inv_id := by
    symm
    refine (eq_uniqueUpToIsoHom_of_unit G₁ G₁ (cellId G₁.loose) (by simp)).trans ?_
    refine (eq_uniqueUpToIsoHom_of_unit G₁ G₁ _ ?_).symm
    rw [← vcomp_vcomp_globular, unit_vcomp_uniqueUpToIsoHom, unit_vcomp_uniqueUpToIsoHom]
  inv_hom_id := by
    symm
    refine (eq_uniqueUpToIsoHom_of_unit G₂ G₂ (cellId G₂.loose) (by simp)).trans ?_
    refine (eq_uniqueUpToIsoHom_of_unit G₂ G₂ _ ?_).symm
    rw [← vcomp_vcomp_globular, unit_vcomp_uniqueUpToIsoHom, unit_vcomp_uniqueUpToIsoHom]

/-- The canonical comparison is the pasting of the two binding cells and unitors. -/
theorem uniqueUpToIso_hom_def {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    (G₁.uniqueUpToIso G₂).hom =
      vcomp (vcomp (rightUnitorInv G₁.loose) (hcomp G₁.counit G₂.unit)
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor G₂.loose) (Category.id_comp _) (Category.id_comp _) := (rfl)

/-- The inverse canonical comparison is the comparison in the reverse direction. -/
@[simp]
theorem uniqueUpToIso_inv {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    (G₁.uniqueUpToIso G₂).inv = (G₂.uniqueUpToIso G₁).hom := (rfl)

/-- The canonical comparison carries the first binding unit to the second. -/
@[simp]
theorem unit_vcomp_uniqueUpToIso_hom {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    vcomp G₁.unit (G₁.uniqueUpToIso G₂).hom (Category.comp_id _) (Category.comp_id _) =
      G₂.unit :=
  unit_vcomp_uniqueUpToIsoHom G₁ G₂

/-- Reassociated unit compatibility of the canonical conjoint comparison. -/
@[simp]
theorem unit_vcomp_uniqueUpToIso_hom_assoc {a b c d : D} {f : a ⟶ b}
    (G₁ G₂ : Conjoint f) {m : Loose c d} {g : b ⟶ c} {h : a ⟶ d} {fg : a ⟶ c}
    (α : Cell G₂.loose m g h)
    (hf₁ : 𝟙 b ≫ g = g := Category.id_comp _) (hg₁ : 𝟙 a ≫ h = h := Category.id_comp _)
    (hf₂ : f ≫ g = fg := by cat_disch) (hg₂ : 𝟙 a ≫ h = h := Category.id_comp _) :
    vcomp G₁.unit (vcomp (G₁.uniqueUpToIso G₂).hom α hf₁ hg₁) hf₂ hg₂ =
      vcomp G₂.unit α hf₂ hg₂ := by
  rw [← PseudoDoubleCategory.vcomp_assoc G₁.unit (G₁.uniqueUpToIso G₂).hom α
    (Category.comp_id _) (Category.comp_id _) hf₁ hg₁ hf₂ hg₂ hf₂ hg₂,
    unit_vcomp_uniqueUpToIso_hom]

/-- The canonical comparison followed by the second counit is the first counit. -/
@[simp]
theorem uniqueUpToIso_hom_vcomp_counit {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    vcomp (G₁.uniqueUpToIso G₂).hom G₂.counit (Category.id_comp _) (Category.id_comp _) =
      G₁.counit :=
  uniqueUpToIsoHom_vcomp_counit G₁ G₂

/-- Any globular cell commuting with conjoint units equals `(G₁.uniqueUpToIso G₂).hom`. -/
theorem eq_uniqueUpToIso_hom_of_unit {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f)
    (α : Globular G₁.loose G₂.loose)
    (h : vcomp G₁.unit α (Category.comp_id _) (Category.comp_id _) = G₂.unit) :
    α = (G₁.uniqueUpToIso G₂).hom :=
  eq_uniqueUpToIsoHom_of_unit G₁ G₂ α h

/-- Any globular cell commuting with conjoint counits equals `(G₁.uniqueUpToIso G₂).hom`. -/
theorem eq_uniqueUpToIso_hom_of_counit {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f)
    (α : Globular G₁.loose G₂.loose)
    (h : vcomp α G₂.counit (Category.id_comp _) (Category.id_comp _) = G₁.counit) :
    α = (G₁.uniqueUpToIso G₂).hom :=
  eq_uniqueUpToIsoHom_of_counit G₁ G₂ α h

/-- The canonical comparison of a conjoint with itself is the identity. -/
@[simp]
theorem uniqueUpToIso_self {a b : D} {f : a ⟶ b} (G : Conjoint f) :
    G.uniqueUpToIso G = CellIso.refl G.loose := by
  apply CellIso.ext_hom
  rw [CellIso.refl_hom]
  exact (eq_uniqueUpToIso_hom_of_unit G G (cellId G.loose) (by simp)).symm

/-- Reversing the canonical comparison gives its inverse. -/
@[simp]
theorem uniqueUpToIso_symm {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    (G₁.uniqueUpToIso G₂).symm = G₂.uniqueUpToIso G₁ := by
  apply CellIso.ext_hom
  rw [CellIso.symm_hom, uniqueUpToIso_inv]

/-- Canonical comparisons compose to the canonical comparison. -/
@[simp]
theorem uniqueUpToIso_trans {a b : D} {f : a ⟶ b} (G₁ G₂ G₃ : Conjoint f) :
    (G₁.uniqueUpToIso G₂).trans (G₂.uniqueUpToIso G₃) = G₁.uniqueUpToIso G₃ := by
  apply CellIso.ext_hom
  refine eq_uniqueUpToIso_hom_of_unit G₁ G₃ _ ?_
  rw [CellIso.trans_hom]
  simp

/-- Globular composition of canonical comparison homs is the canonical comparison hom. -/
@[simp]
theorem uniqueUpToIso_trans_hom {a b : D} {f : a ⟶ b} (G₁ G₂ G₃ : Conjoint f) :
    Globular.comp (G₁.uniqueUpToIso G₂).hom (G₂.uniqueUpToIso G₃).hom =
      (G₁.uniqueUpToIso G₃).hom :=
  (GlobularIso.trans_hom _ _).symm.trans (congrArg CellIso.hom (uniqueUpToIso_trans G₁ G₂ G₃))

-- The loose endpoints depend on the cast argument, so cast_rfl cannot rewrite
-- inside this comparison; characterize its hom by the unit instead.
/-- Transport of the first argument along a self-equality preserves the comparison. -/
@[simp]
theorem uniqueUpToIso_cast_self_left {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) (h : f = f) :
    (G₁.cast h).uniqueUpToIso G₂ = G₁.uniqueUpToIso G₂ := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (G₁.cast h) G₂ (G₁.uniqueUpToIso G₂).hom ?_).symm
  simp only [cast_unit, Cell.cast_rfl]
  exact unit_vcomp_uniqueUpToIso_hom G₁ G₂

/-- Transport of the second argument along a self-equality preserves the comparison. -/
@[simp]
theorem uniqueUpToIso_cast_self_right {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) (h : f = f) :
    G₁.uniqueUpToIso (G₂.cast h) = G₁.uniqueUpToIso G₂ := by
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit G₁ (G₂.cast h) (G₁.uniqueUpToIso G₂).hom ?_).symm
  simp only [cast_unit, Cell.cast_rfl]
  exact unit_vcomp_uniqueUpToIso_hom G₁ G₂

/-- Simultaneous transport preserves the canonical comparison. -/
@[simp]
theorem uniqueUpToIso_cast {a b : D} {f g : a ⟶ b} (G₁ G₂ : Conjoint f) (h : f = g) :
    (G₁.cast h).uniqueUpToIso (G₂.cast h) = G₁.uniqueUpToIso G₂ := by
  subst h
  rw [uniqueUpToIso_cast_self_left, uniqueUpToIso_cast_self_right]

/-- Moving a `cast` from the second argument of `uniqueUpToIso` to the first. -/
theorem uniqueUpToIso_cast_right {a b : D} {f g : a ⟶ b} (h : f = g)
    (G₁ : Conjoint f) (G₂ : Conjoint g) :
    G₁.uniqueUpToIso (G₂.cast h.symm) = (G₁.cast h).uniqueUpToIso G₂ := by
  subst h
  rw [uniqueUpToIso_cast_self_right, uniqueUpToIso_cast_self_left]

/-- Transitivity of `uniqueUpToIso` absorbs an intervening `cast`. -/
@[simp]
theorem uniqueUpToIso_trans_cast_right {a b : D} {f g : a ⟶ b} (h : f = g)
    (G₁ G₂ : Conjoint f) (G₃ : Conjoint g) :
    (G₁.uniqueUpToIso G₂).trans ((G₂.cast h).uniqueUpToIso G₃) =
      (G₁.cast h).uniqueUpToIso G₃ := by
  subst h
  simp

/-- Composing canonical comparison homs absorbs an intervening transport. -/
@[simp]
theorem uniqueUpToIso_trans_cast_right_hom {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ F₂ : Conjoint f) (F₃ : Conjoint g) :
    vcomp (F₁.uniqueUpToIso F₂).hom ((F₂.cast h).uniqueUpToIso F₃).hom
        (Category.id_comp _) (Category.id_comp _) =
      ((F₁.cast h).uniqueUpToIso F₃).hom :=
  (Globular.comp_def _ _).symm.trans
    ((GlobularIso.trans_hom _ _).symm.trans
      (congrArg CellIso.hom (uniqueUpToIso_trans_cast_right h F₁ F₂ F₃)))

/-- Three comparison homs ending at a transported conjoint compose to its cast comparison. -/
@[simp]
theorem uniqueUpToIso_trans_trans_cast_right_hom {a b : D} {f g : a ⟶ b} (h : f = g)
    (F₁ F₂ F₃ : Conjoint f) (F₄ : Conjoint g) :
    vcomp (F₁.uniqueUpToIso F₂).hom
        (vcomp (F₂.uniqueUpToIso F₃).hom (F₃.uniqueUpToIso (F₄.cast h.symm)).hom
          (Category.id_comp _) (Category.id_comp _))
        (Category.id_comp _) (Category.id_comp _) =
      ((F₁.cast h).uniqueUpToIso F₄).hom := by
  rw [← Globular.comp_def, ← Globular.comp_def,
    uniqueUpToIso_trans_hom, uniqueUpToIso_trans_hom]
  exact congrArg CellIso.hom (uniqueUpToIso_cast_right h F₁ F₄)

private theorem eq_rightUnitorInv_hcomp_unit_vcomp {a b c d : D} {f : a ⟶ b} (G : Conjoint f)
    {m : Loose d c} {k : b ⟶ d} {h : a ⟶ c} (α : Cell G.loose m k h) :
    α = vcomp (vcomp (rightUnitorInv G.loose)
        (hcomp (vcomp G.counit (unitCell k) (Category.id_comp k) rfl)
          (vcomp G.unit α rfl (Category.id_comp h)))
        (Category.id_comp k) (Category.id_comp h))
      (leftUnitor m) (Category.comp_id k) (Category.comp_id h) := by
  calc α = vcomp (cellId G.loose) α (Category.id_comp k) (Category.id_comp h) :=
        (PseudoDoubleCategory.id_vcomp α).symm
    _ = vcomp (vcomp (vcomp (rightUnitorInv G.loose) (hcomp G.counit G.unit)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor G.loose) (Category.id_comp _) (Category.id_comp _))
        α (Category.id_comp k) (Category.id_comp h) := by
          rw [G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor]
    _ = vcomp (vcomp (rightUnitorInv G.loose) (hcomp G.counit G.unit)
          (Category.id_comp _) (Category.id_comp _))
        (vcomp (hcomp (unitCell k) α) (leftUnitor m)
          (Category.comp_id k) (Category.comp_id h))
        (Category.id_comp k) (Category.id_comp h) := by
          rw [globular_vcomp_vcomp, ← PseudoDoubleCategory.leftUnitor_naturality α]
    _ = vcomp (vcomp (rightUnitorInv G.loose)
          (hcomp (vcomp G.counit (unitCell k) (Category.id_comp k) rfl)
            (vcomp G.unit α rfl (Category.id_comp h)))
          (Category.id_comp k) (Category.id_comp h))
        (leftUnitor m) (Category.comp_id k) (Category.comp_id h) := by
          rw [← vcomp_vcomp_globular, vcomp_globular_vcomp,
            ← PseudoDoubleCategory.interchange G.counit (unitCell k) G.unit α
              (Category.id_comp k) rfl (Category.id_comp h)]

private theorem eq_rightUnitorInv_hcomp_vcomp_counit {a b c d : D} {f : c ⟶ d} (G : Conjoint f)
    {m : Loose b a} {k : b ⟶ d} {h : a ⟶ c} (α : Cell m G.loose k h) :
    α = vcomp (rightUnitorInv m)
      (vcomp (hcomp (vcomp α G.counit (Category.comp_id k) rfl)
          (vcomp (unitCell h) G.unit rfl (Category.comp_id h)))
        (leftUnitor G.loose) (Category.comp_id k) (Category.comp_id h))
      (Category.id_comp k) (Category.id_comp h) := by
  calc α = vcomp α (cellId G.loose) (Category.comp_id k) (Category.comp_id h) :=
        (PseudoDoubleCategory.vcomp_id α).symm
    _ = vcomp α (vcomp (vcomp (rightUnitorInv G.loose) (hcomp G.counit G.unit)
            (Category.id_comp _) (Category.id_comp _))
          (leftUnitor G.loose) (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id k) (Category.comp_id h) := by
          rw [G.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor]
    _ = vcomp (vcomp (rightUnitorInv m) (hcomp α (unitCell h))
          (Category.id_comp k) (Category.id_comp h))
        (vcomp (hcomp G.counit G.unit) (leftUnitor G.loose)
          (Category.id_comp _) (Category.id_comp _))
        (Category.comp_id k) (Category.comp_id h) := by
          rw [← vcomp_vcomp_globular, ← vcomp_globular_vcomp,
            PseudoDoubleCategory.rightUnitorInv_naturality α,
            ← vcomp_vcomp_globular,
            PseudoDoubleCategory.vcomp_assoc (vcomp (rightUnitorInv m) (hcomp α (unitCell h))
                (Category.id_comp k) (Category.id_comp h))
              (hcomp G.counit G.unit) (leftUnitor G.loose)
              (hf₁₂ := Category.comp_id k) (hg₁₂ := Category.comp_id h)
              (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _)]
    _ = vcomp (rightUnitorInv m)
        (vcomp (hcomp (vcomp α G.counit (Category.comp_id k) rfl)
            (vcomp (unitCell h) G.unit rfl (Category.comp_id h)))
          (leftUnitor G.loose) (Category.comp_id k) (Category.comp_id h))
        (Category.id_comp k) (Category.id_comp h) := by
          rw [globular_vcomp_vcomp,
            ← PseudoDoubleCategory.vcomp_assoc (hcomp α (unitCell h)) (hcomp G.counit G.unit)
              (leftUnitor G.loose) (hf₁₂ := Category.comp_id k) (hg₁₂ := Category.comp_id h)
              (hf₂₃ := Category.id_comp _) (hg₂₃ := Category.id_comp _),
            ← PseudoDoubleCategory.interchange α G.counit (unitCell h) G.unit
              (Category.comp_id k) rfl (Category.comp_id h)]

/-- Two cells out of the loose arrow of a conjoint are equal once their vertical composites with
`G.unit` coincide. -/
theorem eq_of_unit_vcomp_eq {a b c d : D} {f : a ⟶ b} {G : Conjoint f} {m : Loose d c}
    {k : b ⟶ d} {h : a ⟶ c} {α β : Cell G.loose m k h}
    (hv : vcomp G.unit α rfl (Category.id_comp h) = vcomp G.unit β rfl (Category.id_comp h)) :
    α = β := by
  rw [eq_rightUnitorInv_hcomp_unit_vcomp G α, eq_rightUnitorInv_hcomp_unit_vcomp G β, hv]

/-- Two cells into the loose arrow of a conjoint are equal once their vertical composites with
`G.counit` coincide. -/
theorem eq_of_vcomp_counit_eq {a b c d : D} {f : c ⟶ d} {G : Conjoint f} {m : Loose b a}
    {k : b ⟶ d} {h : a ⟶ c} {α β : Cell m G.loose k h}
    (hc : vcomp α G.counit (Category.comp_id k) rfl = vcomp β G.counit (Category.comp_id k) rfl) :
    α = β := by
  rw [eq_rightUnitorInv_hcomp_vcomp_counit G α, eq_rightUnitorInv_hcomp_vcomp_counit G β, hc]

/-- Two conjoints with the same loose arrow and matching units are equal. -/
@[ext]
theorem ext_of_unit {a b : D} {f : a ⟶ b} {G₁ G₂ : Conjoint f}
    (hl : G₁.loose = G₂.loose) (hu : HEq G₁.unit G₂.unit) : G₁ = G₂ := by
  rcases G₁ with ⟨l₁, c₁, u₁, hv₁, hh₁⟩
  rcases G₂ with ⟨l₂, c₂, u₂, hv₂, hh₂⟩
  dsimp at hl hu
  subst hl
  obtain rfl : u₁ = u₂ := eq_of_heq hu
  let G₁' : Conjoint f := ⟨l₁, c₁, u₁, hv₁, hh₁⟩
  let G₂' : Conjoint f := ⟨l₁, c₂, u₁, hv₂, hh₂⟩
  have h1 : cellId l₁ = (G₁'.uniqueUpToIso G₂').hom :=
    eq_uniqueUpToIso_hom_of_unit G₁' G₂' (cellId l₁) (by simp [G₁', G₂'])
  have h2 := uniqueUpToIso_hom_vcomp_counit G₁' G₂'
  rw [← h1, PseudoDoubleCategory.id_vcomp] at h2
  dsimp [G₁', G₂'] at h2
  subst h2; rfl

/-- Two conjoints with the same loose arrow and matching counits are equal. -/
theorem ext_of_counit {a b : D} {f : a ⟶ b} {G₁ G₂ : Conjoint f}
    (hl : G₁.loose = G₂.loose) (hc : HEq G₁.counit G₂.counit) : G₁ = G₂ := by
  rcases G₁ with ⟨l₁, c₁, u₁, hv₁, hh₁⟩
  rcases G₂ with ⟨l₂, c₂, u₂, hv₂, hh₂⟩
  dsimp at hl hc
  subst hl
  obtain rfl : c₁ = c₂ := eq_of_heq hc
  let G₁' : Conjoint f := ⟨l₁, c₁, u₁, hv₁, hh₁⟩
  let G₂' : Conjoint f := ⟨l₁, c₁, u₂, hv₂, hh₂⟩
  have h1 : cellId l₁ = (G₁'.uniqueUpToIso G₂').hom :=
    eq_uniqueUpToIso_hom_of_counit G₁' G₂' (cellId l₁) (by simp [G₁', G₂'])
  have h2 := unit_vcomp_uniqueUpToIso_hom G₁' G₂'
  rw [← h1, PseudoDoubleCategory.vcomp_id] at h2
  dsimp [G₁', G₂'] at h2
  subst h2; rfl

/-- The canonical isomorphism from the loose arrow of a conjoint of `𝟙 a`
to `looseId a`, induced by `uniqueUpToIso`. -/
def idIso {a : D} (F : Conjoint (𝟙 a)) : Iso (C := LooseHom a a) F.loose (looseId a) :=
  (F.uniqueUpToIso (Conjoint.id a)).toIso

@[simp]
theorem idIso_hom {a : D} (F : Conjoint (𝟙 a)) :
    (idIso F).hom = (F.uniqueUpToIso (Conjoint.id a)).hom := by
  unfold idIso
  exact GlobularIso.toIso_hom (F.uniqueUpToIso (Conjoint.id a))

@[simp]
theorem idIso_inv {a : D} (F : Conjoint (𝟙 a)) :
    (idIso F).inv = (F.uniqueUpToIso (Conjoint.id a)).inv := by
  unfold idIso
  exact GlobularIso.toIso_inv (F.uniqueUpToIso (Conjoint.id a))

end Conjoint

end Lawful

end TauCeti
