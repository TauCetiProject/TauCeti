/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Inclusion
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Proarrow.FromEquipment

/-!
# Unit-pure pseudo double categories

A pseudo double category `D` is *unit-pure* when its loose-unit functor
`PseudoDoubleCategory.unit D : D ⥤ LooseArrow D` is full. Since a morphism
`(unit D).obj a ⟶ (unit D).obj b` is a cell `Cell (looseId a) (looseId b) f g`, this says that
every cell between loose identities has equal frames `f = g` and is the unit cell `unitCell f`
(`TauCeti.full_unit_iff`). We state unit-purity as the Mathlib property
`(PseudoDoubleCategory.unit D).Full`; it is equivalent to local discreteness of the tight
2-category (`TauCeti.TightBicat.isLocallyDiscrete_iff_full_unit`).

Through the sliding bijections
`Cell (looseId a) (looseId b) f g ≃ (g_! ⟶ f_!) ≃ (f^* ⟶ g^*)` of
`TauCeti.TightBicat.companionMap₂Equiv` and `TauCeti.TightBicat.conjointMap₂Equiv`, unit-purity
says equivalently that a globular cell between companions, or between conjoints, of parallel tight
arrows exists only when the two arrows are equal, and is then unique
(`TauCeti.full_unit_iff_companion`, `TauCeti.full_unit_iff_conjoint`). In particular, in a
unit-pure equipment `f_! ≅ g_!` forces `f = g`, and every globular endomorphism of a companion or
conjoint is the identity.

In a unit-pure double category every inclusion is a monomorphism and every cover is an
epimorphism of the tight category (`TauCeti.mono_of_isInclusion`, `TauCeti.epi_of_isCover`): if
`u ≫ f = v ≫ f`, the unit cell of `u ≫ f` factors through the cartesian unit cell of `f` as a cell
between loose identities with frames `u` and `v`. Moreover each loose identity `looseId a` is
tabulated by `a` itself with identity legs (`TauCeti.looseIdTabulator`).

## Main declarations

* `TauCeti.eq_of_cell_looseId`, `TauCeti.cell_looseId_eq_unitCell` and the instance
  `TauCeti.subsingleton_cell_looseId`: cells between loose identities in a unit-pure double
  category.
* `TauCeti.full_unit_iff`, `TauCeti.full_unit_iff_of_isFlat`: elementary characterizations of
  unit-purity.
* `TauCeti.full_unit_iff_companion`, `TauCeti.full_unit_iff_conjoint`: unit-purity in terms of
  globular cells between companions or between conjoints.
* `TauCeti.looseIdTabulator`: the tabulator of a loose identity.
* `TauCeti.mono_of_isInclusion`, `TauCeti.epi_of_isCover`.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 4.3.7 and Remark 4.3.8.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Definition 4.3 and Lemma 4.6.
* K. Hoshino and H. Nasu, *Double categories of relations relative to factorisation systems*,
  Applied Categorical Structures **33** (2025), no. 2
  ([arXiv:2310.19428v3](https://arxiv.org/abs/2310.19428v3)), Definition 4.1.1 and Lemma 4.1.4
  (arXiv numbering).
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-! ### Cells between loose identities -/

section Cells

variable [(PseudoDoubleCategory.unit D).Full]

/-- In a unit-pure pseudo double category, the two frames of a cell between loose identities are
equal. -/
theorem eq_of_cell_looseId {a b : D} {f g : a ⟶ b} (α : Cell (looseId a) (looseId b) f g) :
    f = g := by
  obtain ⟨h, hh⟩ := (PseudoDoubleCategory.unit D).map_surjective
    (⟨f, g, α⟩ : (PseudoDoubleCategory.unit D).obj a ⟶ (PseudoDoubleCategory.unit D).obj b)
  rw [PseudoDoubleCategory.unit_map] at hh
  obtain ⟨rfl, rfl, -⟩ := LooseArrow.Hom.mk.inj hh
  rfl

/-- In a unit-pure pseudo double category, the only cell between loose identities with both frames
`f` is the unit cell of `f`. -/
theorem cell_looseId_eq_unitCell {a b : D} {f : a ⟶ b} (α : Cell (looseId a) (looseId b) f f) :
    α = unitCell f := by
  obtain ⟨h, hh⟩ := (PseudoDoubleCategory.unit D).map_surjective
    (⟨f, f, α⟩ : (PseudoDoubleCategory.unit D).obj a ⟶ (PseudoDoubleCategory.unit D).obj b)
  rw [PseudoDoubleCategory.unit_map] at hh
  obtain ⟨rfl, -, hα⟩ := LooseArrow.Hom.mk.inj hh
  exact (eq_of_heq hα).symm

/-- In a unit-pure pseudo double category there is at most one cell between loose identities with
given frames. -/
instance subsingleton_cell_looseId {a b : D} {f g : a ⟶ b} :
    Subsingleton (Cell (looseId a) (looseId b) f g) where
  allEq α β := by
    obtain rfl := eq_of_cell_looseId α
    rw [cell_looseId_eq_unitCell α, cell_looseId_eq_unitCell β]

end Cells

/-- A pseudo double category is unit-pure iff every cell between loose identities has equal
frames and, when its frames are both `f`, is the unit cell of `f`. -/
theorem full_unit_iff :
    (PseudoDoubleCategory.unit D).Full ↔
      (∀ {a b : D} {f g : a ⟶ b}, Cell (looseId a) (looseId b) f g → f = g) ∧
        ∀ {a b : D} {f : a ⟶ b} (α : Cell (looseId a) (looseId b) f f), α = unitCell f := by
  refine ⟨fun _ => ⟨eq_of_cell_looseId, cell_looseId_eq_unitCell⟩, fun ⟨hfg, hα⟩ => ?_⟩
  refine ⟨fun {a b} φ => ?_⟩
  rcases φ with ⟨f, g, α⟩
  obtain rfl := hfg α
  exact ⟨f, LooseArrow.Hom.ext' rfl rfl (heq_of_eq (hα α).symm)⟩

/-- A flat pseudo double category is unit-pure iff every cell between loose identities has equal
frames. -/
theorem full_unit_iff_of_isFlat [IsFlat D] :
    (PseudoDoubleCategory.unit D).Full ↔
      ∀ {a b : D} {f g : a ⟶ b}, Cell (looseId a) (looseId b) f g → f = g :=
  full_unit_iff.trans ⟨fun h => h.1, fun h => ⟨h, fun _ => Subsingleton.elim _ _⟩⟩

/-! ### Companions and conjoints -/

section CompanionConjoint

open TightBicat

section Full

variable [(PseudoDoubleCategory.unit D).Full]

/-- In a unit-pure pseudo double category, a globular cell `f_! ⟶ g_!` between companions of
parallel tight arrows forces `f = g`. -/
theorem eq_of_globular_companion {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g)
    (φ : Globular F.loose G.loose) : f = g :=
  (eq_of_cell_looseId ((companionMap₂Equiv F G).symm φ)).symm

/-- In a unit-pure pseudo double category there is at most one globular cell between companions
of parallel tight arrows. -/
instance subsingleton_globular_companion {a b : D} {f g : a ⟶ b} (F : Companion f)
    (G : Companion g) : Subsingleton (Globular F.loose G.loose) :=
  (companionMap₂Equiv F G).symm.injective.subsingleton

/-- In a unit-pure pseudo double category every globular endomorphism of a companion is the
identity. -/
theorem globular_companion_eq_cellId {a b : D} {f : a ⟶ b} (F : Companion f)
    (φ : Globular F.loose F.loose) : φ = cellId F.loose :=
  Subsingleton.elim _ _

/-- In a unit-pure pseudo double category, a globular cell `f^* ⟶ g^*` between conjoints of
parallel tight arrows forces `f = g`. -/
theorem eq_of_globular_conjoint {a b : D} {f g : a ⟶ b} (F' : Conjoint f) (G' : Conjoint g)
    (φ : Globular F'.loose G'.loose) : f = g :=
  eq_of_cell_looseId ((conjointMap₂Equiv G' F').symm φ)

/-- In a unit-pure pseudo double category there is at most one globular cell between conjoints
of parallel tight arrows. -/
instance subsingleton_globular_conjoint {a b : D} {f g : a ⟶ b} (F' : Conjoint f)
    (G' : Conjoint g) : Subsingleton (Globular F'.loose G'.loose) :=
  (conjointMap₂Equiv G' F').symm.injective.subsingleton

/-- In a unit-pure pseudo double category every globular endomorphism of a conjoint is the
identity. -/
theorem globular_conjoint_eq_cellId {a b : D} {f : a ⟶ b} (F' : Conjoint f)
    (φ : Globular F'.loose F'.loose) : φ = cellId F'.loose :=
  Subsingleton.elim _ _

end Full

/-- A pseudo double category with companions is unit-pure iff a globular cell between companions
of parallel tight arrows `f` and `g` exists only when `f = g`, and is then unique. -/
theorem full_unit_iff_companion [HasCompanions D] :
    (PseudoDoubleCategory.unit D).Full ↔
      ∀ {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g),
        (Globular F.loose G.loose → f = g) ∧ Subsingleton (Globular F.loose G.loose) := by
  refine ⟨fun _ _ _ _ _ F G => ⟨eq_of_globular_companion F G, inferInstance⟩, fun h => ?_⟩
  refine full_unit_iff.mpr ⟨fun {_ _ f g} α => ?_, fun {_ _ f} α => ?_⟩
  · exact ((h (Companion.choose g) (Companion.choose f)).1
      (companionMap₂Equiv (Companion.choose g) (Companion.choose f) α)).symm
  · have := (h (Companion.choose f) (Companion.choose f)).2
    exact (companionMap₂Equiv (Companion.choose f) (Companion.choose f)).injective
      (Subsingleton.elim _ _)

/-- A pseudo double category with conjoints is unit-pure iff a globular cell between conjoints
of parallel tight arrows `f` and `g` exists only when `f = g`, and is then unique. -/
theorem full_unit_iff_conjoint [HasConjoints D] :
    (PseudoDoubleCategory.unit D).Full ↔
      ∀ {a b : D} {f g : a ⟶ b} (F' : Conjoint f) (G' : Conjoint g),
        (Globular F'.loose G'.loose → f = g) ∧ Subsingleton (Globular F'.loose G'.loose) := by
  refine ⟨fun _ _ _ _ _ F' G' => ⟨eq_of_globular_conjoint F' G', inferInstance⟩, fun h => ?_⟩
  refine full_unit_iff.mpr ⟨fun {_ _ f g} α => ?_, fun {_ _ f} α => ?_⟩
  · exact (h (Conjoint.choose f) (Conjoint.choose g)).1
      (conjointMap₂Equiv (Conjoint.choose g) (Conjoint.choose f) α)
  · have := (h (Conjoint.choose f) (Conjoint.choose f)).2
    exact (conjointMap₂Equiv (Conjoint.choose f) (Conjoint.choose f)).injective
      (Subsingleton.elim _ _)

end CompanionConjoint

/-! ### Tabulators of loose identities -/

section Tabulator

variable [(PseudoDoubleCategory.unit D).Full]

/-- In a unit-pure pseudo double category the loose identity on `a` is tabulated by `a` itself,
with both legs the identity and the identity cell as tabulating cell: a cell
`Cell (looseId h) (looseId a) f g` forces `f = g` and factors through `a` along `f`. -/
-- Exposed so that the apex and the legs of `looseIdTabulator a` reduce to `a` and `𝟙 a`, which the
-- statements of the `looseIdTabulator_cell` and `looseIdTabulator_lift` lemmas below require.
@[expose]
def looseIdTabulator (a : D) : Tabulator (looseId a) where
  pt := a
  left := 𝟙 a
  right := 𝟙 a
  cell := cellId (looseId a)
  lift {_ f _} _ := f
  lift_left _ := Category.comp_id _
  lift_right θ := (Category.comp_id _).trans (eq_of_cell_looseId θ)
  unitCell_lift_vcomp _ := Subsingleton.elim _ _
  lift_unique _ u hl _ _ := (Category.comp_id u).symm.trans hl

@[simp]
theorem looseIdTabulator_pt (a : D) : (looseIdTabulator a).pt = a := (rfl)

@[simp]
theorem looseIdTabulator_left (a : D) : (looseIdTabulator a).left = 𝟙 a := (rfl)

@[simp]
theorem looseIdTabulator_right (a : D) : (looseIdTabulator a).right = 𝟙 a := (rfl)

@[simp]
theorem looseIdTabulator_cell (a : D) : (looseIdTabulator a).cell = cellId (looseId a) := (rfl)

@[simp]
theorem looseIdTabulator_lift (a : D) {h : D} {f g : h ⟶ a}
    (θ : Cell (looseId h) (looseId a) f g) : (looseIdTabulator a).lift θ = f := (rfl)

end Tabulator

/-! ### Inclusions and covers -/

section InclusionCover

variable [(PseudoDoubleCategory.unit D).Full]

/-- In a unit-pure pseudo double category every inclusion is a monomorphism of the tight
category. -/
instance mono_of_isInclusion {a b : D} (f : a ⟶ b) [IsInclusion f] : Mono f where
  right_cancellation u _ huv :=
    eq_of_cell_looseId (IsCartesianCell.lift (unitCell f) (unitCell (u ≫ f)) rfl huv.symm)

/-- In a unit-pure pseudo double category every cover is an epimorphism of the tight
category. -/
instance epi_of_isCover {a b : D} (f : a ⟶ b) [IsCover f] : Epi f where
  left_cancellation u _ huv :=
    eq_of_cell_looseId (IsOpcartesianCell.desc (unitCell f) (unitCell (f ≫ u)) rfl huv.symm)

end InclusionCover

end TauCeti
