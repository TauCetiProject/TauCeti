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
    (F.cast h).loose = F.loose := (rfl)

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
    (G.cast h).loose = G.loose := (rfl)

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
theorem id_loose (a : D) : (Companion.id a).loose = looseId a := (rfl)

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
  calc
    vcomp F₁.unit (uniqueUpToIsoHom F₁ F₂) (Category.comp_id _) (Category.comp_id _)
      = vcomp (vcomp (vcomp F₁.unit (leftUnitorInv F₁.loose)
            (Category.comp_id _) (Category.comp_id _))
          (hcomp F₂.unit F₁.counit) (Category.id_comp _) (Category.comp_id _))
          (rightUnitor F₂.loose) (Category.comp_id _) (Category.comp_id _) := by
        unfold uniqueUpToIsoHom
        rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f),
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f)]
    _ = vcomp (vcomp (leftUnitorInv (looseId a))
          (vcomp (hcomp (unitCell (𝟙 a)) F₁.unit) (hcomp F₂.unit F₁.counit)
            (Category.id_comp _) (Category.comp_id _))
          (Category.id_comp _) (Category.id_comp _))
          (rightUnitor F₂.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [PseudoDoubleCategory.leftUnitorInv_naturality]
        conv_lhs => arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := f)]
    _ = vcomp (vcomp (leftUnitorInv (looseId a)) (hcomp F₂.unit (unitCell f))
          (Category.id_comp _) (Category.id_comp _))
          (rightUnitor F₂.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.id_comp _)
          (Category.comp_id _), PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp,
          F₁.unit_vcomp_counit]
    _ = F₂.unit := by
        rw [leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
          rightUnitorInv_vcomp_hcomp_unitCell_vcomp_rightUnitor]

private theorem uniqueUpToIsoHom_vcomp_counit {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) :
    vcomp (uniqueUpToIsoHom F₁ F₂) F₂.counit (Category.id_comp _) (Category.id_comp _) =
      F₁.counit := by
  -- Move the counit past the unitor, then cancel the vertical zigzag by interchange.
  calc
    vcomp (uniqueUpToIsoHom F₁ F₂) F₂.counit (Category.id_comp _) (Category.id_comp _)
      = vcomp (vcomp (leftUnitorInv F₁.loose)
          (vcomp (hcomp F₂.unit F₁.counit) (hcomp F₂.counit (unitCell (𝟙 b)))
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
          (rightUnitor (looseId b)) (Category.comp_id _) (Category.id_comp _) := by
        unfold uniqueUpToIsoHom
        rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := 𝟙 b),
          ← PseudoDoubleCategory.rightUnitor_naturality F₂.counit,
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 b)]
        conv_lhs => arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := 𝟙 b)]
    _ = vcomp (vcomp (leftUnitorInv F₁.loose) (hcomp (unitCell f) F₁.counit)
          (Category.id_comp _) (Category.id_comp _))
          (rightUnitor (looseId b)) (Category.comp_id _) (Category.id_comp _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
          (Category.id_comp _), F₂.unit_vcomp_counit, PseudoDoubleCategory.unitCell_id,
          PseudoDoubleCategory.vcomp_id]
    _ = F₁.counit := by
        rw [← leftUnitor_looseId_eq_rightUnitor_looseId,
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
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.rightUnitor_naturality α,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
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
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b),
    ← PseudoDoubleCategory.unitCell_id,
    ← PseudoDoubleCategory.leftUnitorInv_naturality α,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 a) (g₂₃ := 𝟙 b),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := 𝟙 b) (leftUnitorInv F₂.loose),
    F₂.leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor, PseudoDoubleCategory.vcomp_id]

/-- Canonical globular isomorphism between any two companions of the same tight arrow. -/
def uniqueUpToIso {a b : D} {f : a ⟶ b} (F₁ F₂ : Companion f) : GlobularIso F₁.loose F₂.loose where
  hom := uniqueUpToIsoHom F₁ F₂
  inv := uniqueUpToIsoHom F₂ F₁
  hom_inv_id := by
    symm
    refine (eq_uniqueUpToIsoHom_of_unit F₁ F₁ (cellId F₁.loose) (by simp)).trans ?_
    refine (eq_uniqueUpToIsoHom_of_unit F₁ F₁ _ ?_).symm
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f),
      unit_vcomp_uniqueUpToIsoHom, unit_vcomp_uniqueUpToIsoHom]
  inv_hom_id := by
    symm
    refine (eq_uniqueUpToIsoHom_of_unit F₂ F₂ (cellId F₂.loose) (by simp)).trans ?_
    refine (eq_uniqueUpToIsoHom_of_unit F₂ F₂ _ ?_).symm
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f),
      unit_vcomp_uniqueUpToIsoHom, unit_vcomp_uniqueUpToIsoHom]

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
  rw [CellIso.symm_hom]
  rfl

/-- Canonical comparisons compose to the canonical comparison. -/
@[simp]
theorem uniqueUpToIso_trans {a b : D} {f : a ⟶ b} (F₁ F₂ F₃ : Companion f) :
    (F₁.uniqueUpToIso F₂).trans (F₂.uniqueUpToIso F₃) = F₁.uniqueUpToIso F₃ := by
  apply CellIso.ext_hom
  refine eq_uniqueUpToIso_hom_of_unit F₁ F₃ _ ?_
  rw [CellIso.trans_hom, ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 a) (g₁₂ := f),
    unit_vcomp_uniqueUpToIso_hom, unit_vcomp_uniqueUpToIso_hom]

/-- Simultaneous transport preserves the canonical comparison. -/
@[simp]
theorem uniqueUpToIso_cast {a b : D} {f g : a ⟶ b} (F₁ F₂ : Companion f) (h : f = g) :
    (F₁.cast h).uniqueUpToIso (F₂.cast h) = F₁.uniqueUpToIso F₂ := by
  subst h
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (F₁.cast rfl) (F₂.cast rfl) (F₁.uniqueUpToIso F₂).hom
    ?_).symm
  simp only [cast_unit, Cell.cast_rfl]
  exact unit_vcomp_uniqueUpToIso_hom F₁ F₂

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
theorem id_loose (a : D) : (Conjoint.id a).loose = looseId a := (rfl)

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
  calc
    vcomp G₁.unit (uniqueUpToIsoHom G₁ G₂) (Category.comp_id _) (Category.comp_id _)
      = vcomp (vcomp (vcomp G₁.unit (rightUnitorInv G₁.loose)
            (Category.comp_id _) (Category.comp_id _))
          (hcomp G₁.counit G₂.unit) (Category.comp_id _) (Category.id_comp _))
          (leftUnitor G₂.loose) (Category.comp_id _) (Category.comp_id _) := by
        unfold uniqueUpToIsoHom
        rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 a),
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 a)]
    _ = vcomp (vcomp (rightUnitorInv (looseId a))
          (vcomp (hcomp G₁.unit (unitCell (𝟙 a))) (hcomp G₁.counit G₂.unit)
            (Category.comp_id _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
          (leftUnitor G₂.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [PseudoDoubleCategory.rightUnitorInv_naturality]
        conv_lhs => arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := f) (g₂₃ := 𝟙 a)]
    _ = vcomp (vcomp (rightUnitorInv (looseId a)) (hcomp (unitCell f) G₂.unit)
          (Category.id_comp _) (Category.id_comp _))
          (leftUnitor G₂.loose) (Category.comp_id _) (Category.comp_id _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.comp_id _) (Category.id_comp _)
          (Category.id_comp _), PseudoDoubleCategory.unitCell_id, PseudoDoubleCategory.id_vcomp,
          G₁.unit_vcomp_counit]
    _ = G₂.unit := by
        rw [← leftUnitorInv_looseId_eq_rightUnitorInv_looseId,
          leftUnitorInv_vcomp_hcomp_unitCell_vcomp_leftUnitor]

private theorem uniqueUpToIsoHom_vcomp_counit {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) :
    vcomp (uniqueUpToIsoHom G₁ G₂) G₂.counit (Category.id_comp _) (Category.id_comp _) =
      G₁.counit := by
  -- Move the counit past the unitor, then cancel the vertical zigzag by interchange.
  calc
    vcomp (uniqueUpToIsoHom G₁ G₂) G₂.counit (Category.id_comp _) (Category.id_comp _)
      = vcomp (vcomp (rightUnitorInv G₁.loose)
          (vcomp (hcomp G₁.counit G₂.unit) (hcomp (unitCell (𝟙 b)) G₂.counit)
            (Category.id_comp _) (Category.id_comp _))
          (Category.id_comp _) (Category.id_comp _))
          (leftUnitor (looseId b)) (Category.id_comp _) (Category.comp_id _) := by
        unfold uniqueUpToIsoHom
        rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := f),
          ← PseudoDoubleCategory.leftUnitor_naturality G₂.counit,
          ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 b) (g₁₂ := f)]
        conv_lhs => arg 1; rw [PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := f)]
    _ = vcomp (vcomp (rightUnitorInv G₁.loose) (hcomp G₁.counit (unitCell f))
          (Category.id_comp _) (Category.id_comp _))
          (leftUnitor (looseId b)) (Category.id_comp _) (Category.comp_id _) := by
        rw [← PseudoDoubleCategory.interchange _ _ _ _ (Category.id_comp _) (Category.comp_id _)
          (Category.id_comp _), G₂.unit_vcomp_counit, PseudoDoubleCategory.unitCell_id,
          PseudoDoubleCategory.vcomp_id]
    _ = G₁.counit := by
        rw [leftUnitor_looseId_eq_rightUnitor_looseId,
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
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.unitCell_id,
    PseudoDoubleCategory.leftUnitor_naturality α,
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a),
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
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a),
    ← PseudoDoubleCategory.unitCell_id,
    ← PseudoDoubleCategory.rightUnitorInv_naturality α,
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a),
    PseudoDoubleCategory.vcomp_assoc (f₂₃ := 𝟙 b) (g₂₃ := 𝟙 a),
    ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := 𝟙 b) (g₁₂ := 𝟙 a) (rightUnitorInv G₂.loose),
    G₂.rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor, PseudoDoubleCategory.vcomp_id]

/-- Canonical globular isomorphism between any two conjoints of the same tight arrow. -/
def uniqueUpToIso {a b : D} {f : a ⟶ b} (G₁ G₂ : Conjoint f) : GlobularIso G₁.loose G₂.loose where
  hom := uniqueUpToIsoHom G₁ G₂
  inv := uniqueUpToIsoHom G₂ G₁
  hom_inv_id := by
    symm
    refine (eq_uniqueUpToIsoHom_of_unit G₁ G₁ (cellId G₁.loose) (by simp)).trans ?_
    refine (eq_uniqueUpToIsoHom_of_unit G₁ G₁ _ ?_).symm
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 a),
      unit_vcomp_uniqueUpToIsoHom, unit_vcomp_uniqueUpToIsoHom]
  inv_hom_id := by
    symm
    refine (eq_uniqueUpToIsoHom_of_unit G₂ G₂ (cellId G₂.loose) (by simp)).trans ?_
    refine (eq_uniqueUpToIsoHom_of_unit G₂ G₂ _ ?_).symm
    rw [← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 a),
      unit_vcomp_uniqueUpToIsoHom, unit_vcomp_uniqueUpToIsoHom]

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
  rw [CellIso.symm_hom]
  rfl

/-- Canonical comparisons compose to the canonical comparison. -/
@[simp]
theorem uniqueUpToIso_trans {a b : D} {f : a ⟶ b} (G₁ G₂ G₃ : Conjoint f) :
    (G₁.uniqueUpToIso G₂).trans (G₂.uniqueUpToIso G₃) = G₁.uniqueUpToIso G₃ := by
  apply CellIso.ext_hom
  refine eq_uniqueUpToIso_hom_of_unit G₁ G₃ _ ?_
  rw [CellIso.trans_hom, ← PseudoDoubleCategory.vcomp_assoc (f₁₂ := f) (g₁₂ := 𝟙 a),
    unit_vcomp_uniqueUpToIso_hom, unit_vcomp_uniqueUpToIso_hom]

/-- Simultaneous transport preserves the canonical comparison. -/
@[simp]
theorem uniqueUpToIso_cast {a b : D} {f g : a ⟶ b} (G₁ G₂ : Conjoint f) (h : f = g) :
    (G₁.cast h).uniqueUpToIso (G₂.cast h) = G₁.uniqueUpToIso G₂ := by
  subst h
  apply CellIso.ext_hom
  refine (eq_uniqueUpToIso_hom_of_unit (G₁.cast rfl) (G₂.cast rfl) (G₁.uniqueUpToIso G₂).hom
    ?_).symm
  simp only [cast_unit, Cell.cast_rfl]
  exact unit_vcomp_uniqueUpToIso_hom G₁ G₂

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
