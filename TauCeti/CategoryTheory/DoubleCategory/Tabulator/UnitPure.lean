/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Proarrow.FromEquipment
public import TauCeti.CategoryTheory.DoubleCategory.Tabulator.Basic

/-!
# Unit-pure pseudo double categories

A pseudo double category `D` is *unit-pure* (`TauCeti.IsUnitPure D`) when every cell
`α : Cell (looseId a) (looseId b) f g` between loose identities has `f = g` and is the unit cell
`unitCell f`. Equivalently, the loose-unit functor `PseudoDoubleCategory.unit D : D ⥤ LooseArrow D`
is full (`TauCeti.isUnitPure_iff_full_unit`), or the tight 2-category `TightBicat D` is locally
discrete (`TauCeti.isUnitPure_iff_isLocallyDiscrete`). In the theory of cartesian equipments,
unit-purity is the hypothesis under which tabulators of `f_! ⊙ g^*` are pullbacks in the tight
category and inclusions are monomorphisms. The double categories of relations, spans and cospans are
unit-pure, while the double category of profunctors is not.

When tight arrows have companions, a cell between loose identities corresponds to a globular cell
between companions (`TauCeti.TightBicat.companionMap₂Equiv`), and similarly for conjoints
(`TauCeti.TightBicat.conjointMap₂Equiv`). Hence `D` is unit-pure iff every globular cell
`F.loose ⟶ G.loose` between companions `F` of `f` and `G` of `g` forces `f = g` and is the
canonical comparison `Companion.uniqueUpToIso F G`
(`TauCeti.isUnitPure_iff_companion`), and likewise for conjoints
(`TauCeti.isUnitPure_iff_conjoint`). In a flat pseudo double category with companions this reduces
to: a globular cell `f_! ⟶ g_!` exists only when `f = g`
(`TauCeti.isUnitPure_iff_companion_of_isFlat`).

In a unit-pure pseudo double category the loose identity on `a` is tabulated by `a` itself with both
legs the identity (`TauCeti.looseIdTabulator`), so every tabulator of a loose identity has equal
legs, which are isomorphisms.

## Main declarations

* `TauCeti.IsUnitPure`, `TauCeti.isUnitPure_iff_full_unit`,
  `TauCeti.isUnitPure_iff_isLocallyDiscrete`.
* `TauCeti.isUnitPure_iff_companion`, `TauCeti.isUnitPure_iff_conjoint`,
  `TauCeti.isUnitPure_iff_companion_of_isFlat`.
* `TauCeti.looseIdTabulator`.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 4.3.7, Remark 4.3.8 and Examples 4.3.9, 4.3.10.
* M. Lambert, *Double categories of relations*, Theory and Applications of Categories **38**
  (2022), no. 33, 1249–1283 ([arXiv:2107.07621](https://arxiv.org/abs/2107.07621)),
  Definition 4.3.
* K. Hoshino and H. Nasu, *Double categories of relations relative to factorisation systems*,
  Applied Categorical Structures **33** (2025), no. 2
  ([arXiv:2310.19428](https://arxiv.org/abs/2310.19428)), Definition 4.1.1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section Struct

variable (D : Type u) [Category.{v} D] [PseudoDoubleCategoryStruct.{u, v, w, x} D]

/-- A pseudo double category is *unit-pure* when every cell between loose identities is the unit
cell of a tight arrow: its two tight frames agree and it equals `unitCell` of their common value. -/
class IsUnitPure : Prop where
  /-- The tight frames of a cell between loose identities agree. -/
  eq_of_cell : ∀ {a b : D} {f g : a ⟶ b}, Cell (looseId a) (looseId b) f g → f = g
  /-- A cell between loose identities with equal frames `f` is `unitCell f`. -/
  eq_unitCell : ∀ {a b : D} {f : a ⟶ b} (α : Cell (looseId a) (looseId b) f f), α = unitCell f

variable {D}

/-- In a unit-pure pseudo double category, cells between loose identities with fixed frames form
a subsingleton. -/
instance IsUnitPure.instSubsingletonCell [IsUnitPure D] {a b : D} {f g : a ⟶ b} :
    Subsingleton (Cell (looseId a) (looseId b) f g) := by
  refine ⟨fun α β => ?_⟩
  obtain rfl := IsUnitPure.eq_of_cell α
  rw [IsUnitPure.eq_unitCell α, IsUnitPure.eq_unitCell β]

/-! ### Tabulators of loose identities -/

/-- In a unit-pure pseudo double category, the loose identity on `a` is tabulated by `a` with both
legs `𝟙 a` and cell `unitCell (𝟙 a)`: a cell `Cell (looseId h) (looseId a) f g` forces `f = g`
and factors through `f`. -/
@[expose, simps pt left right cell]
def looseIdTabulator [IsUnitPure D] (a : D) : Tabulator (looseId a) where
  pt := a
  left := 𝟙 a
  right := 𝟙 a
  cell := unitCell (𝟙 a)
  lift {_ f _} _ := f
  lift_left _ := Category.comp_id _
  lift_right θ := (Category.comp_id _).trans (IsUnitPure.eq_of_cell θ)
  unitCell_lift_vcomp _ := Subsingleton.elim _ _
  lift_unique _ _ hl _ _ := (Category.comp_id _).symm.trans hl

@[simp]
theorem looseIdTabulator_lift [IsUnitPure D] (a : D) {h : D} {f g : h ⟶ a}
    (θ : Cell (looseId h) (looseId a) f g) : (looseIdTabulator a).lift θ = f :=
  (rfl)

/-- In a unit-pure pseudo double category, the two legs of a tabulator of a loose identity
agree. -/
theorem Tabulator.left_eq_right_of_isUnitPure [IsUnitPure D] {a : D} (T : Tabulator (looseId a)) :
    T.left = T.right :=
  IsUnitPure.eq_of_cell T.cell

end Struct

section Pseudo

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

/-- A pseudo double category is unit-pure iff its tight 2-category is locally discrete. -/
theorem isUnitPure_iff_isLocallyDiscrete :
    IsUnitPure D ↔ Bicategory.IsLocallyDiscrete (TightBicat D) := by
  refine ⟨fun _ _ _ =>
    { eq_of_hom := fun α => TightBicat.hom_ext (IsUnitPure.eq_of_cell α).symm
      subsingleton := fun _ _ => IsUnitPure.instSubsingletonCell },
    fun _ => ⟨fun {a b f g} α => ?_, fun {a b f} α => ?_⟩⟩
  -- A 2-cell `g' ⟶ f'` of `TightBicat D` is a cell between loose identities with frames `f, g`.
  · let f' : TightBicat.mk a ⟶ TightBicat.mk b := ⟨f⟩
    let g' : TightBicat.mk a ⟶ TightBicat.mk b := ⟨g⟩
    exact congrArg TightBicat.Hom.hom (IsDiscrete.eq_of_hom (X := g') (Y := f') α).symm
  · let f' : TightBicat.mk a ⟶ TightBicat.mk b := ⟨f⟩
    exact Subsingleton.elim (α := f' ⟶ f') α (unitCell f)

/-- A pseudo double category is unit-pure iff its loose-unit functor is full. -/
theorem isUnitPure_iff_full_unit : IsUnitPure D ↔ (PseudoDoubleCategory.unit D).Full :=
  isUnitPure_iff_isLocallyDiscrete.trans TightBicat.isLocallyDiscrete_iff_full_unit

/-- The loose-unit functor of a unit-pure pseudo double category is full. -/
instance IsUnitPure.full_unit [IsUnitPure D] : (PseudoDoubleCategory.unit D).Full :=
  isUnitPure_iff_full_unit.mp inferInstance

/-! ### Companions and conjoints -/

/-- In a unit-pure pseudo double category, a globular cell `F.loose ⟶ G.loose` between companions
`F` of `f` and `G` of `g` forces `f = g`. -/
theorem IsUnitPure.eq_of_globular_companion [IsUnitPure D] {a b : D} {f g : a ⟶ b}
    (F : Companion f) (G : Companion g) (φ : Globular F.loose G.loose) : f = g :=
  (IsUnitPure.eq_of_cell ((TightBicat.companionMap₂Equiv F G).symm φ)).symm

/-- In a unit-pure pseudo double category, every globular cell between two companions of the same
tight arrow is their canonical comparison; for `F = G` it is the identity
(`Companion.uniqueUpToIso_self`). -/
theorem IsUnitPure.globular_companion_eq_uniqueUpToIso_hom [IsUnitPure D] {a b : D} {f : a ⟶ b}
    (F G : Companion f) (φ : Globular F.loose G.loose) : φ = (F.uniqueUpToIso G).hom :=
  (TightBicat.companionMap₂Equiv F G).symm.injective (Subsingleton.elim _ _)

/-- In a unit-pure pseudo double category, a globular cell `F.loose ⟶ G.loose` between conjoints
`F` of `f` and `G` of `g` forces `f = g`. -/
theorem IsUnitPure.eq_of_globular_conjoint [IsUnitPure D] {a b : D} {f g : a ⟶ b}
    (F : Conjoint f) (G : Conjoint g) (φ : Globular F.loose G.loose) : f = g :=
  IsUnitPure.eq_of_cell ((TightBicat.conjointMap₂Equiv F G).symm φ)

/-- In a unit-pure pseudo double category, every globular cell between two conjoints of the same
tight arrow is their canonical comparison; for `F = G` it is the identity
(`Conjoint.uniqueUpToIso_self`). -/
theorem IsUnitPure.globular_conjoint_eq_uniqueUpToIso_hom [IsUnitPure D] {a b : D} {f : a ⟶ b}
    (F G : Conjoint f) (φ : Globular F.loose G.loose) : φ = (F.uniqueUpToIso G).hom :=
  (TightBicat.conjointMap₂Equiv F G).symm.injective (Subsingleton.elim _ _)

/-- A pseudo double category with companions is unit-pure iff every globular cell between
companions of parallel tight arrows `f` and `g` forces `f = g`, and every globular cell between
two companions of the same tight arrow is their canonical comparison. -/
theorem isUnitPure_iff_companion [HasCompanions D] :
    IsUnitPure D ↔
      (∀ {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g),
        Globular F.loose G.loose → f = g) ∧
      ∀ {a b : D} {f : a ⟶ b} (F G : Companion f) (φ : Globular F.loose G.loose),
        φ = (F.uniqueUpToIso G).hom := by
  refine ⟨fun _ => ⟨IsUnitPure.eq_of_globular_companion,
    IsUnitPure.globular_companion_eq_uniqueUpToIso_hom⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun {a b f g} α => ?_, fun {a b f} α => ?_⟩⟩
  · exact (h₁ _ _ (TightBicat.companionMap₂Equiv (Companion.choose g) (Companion.choose f) α)).symm
  · let F := Companion.choose f
    apply (TightBicat.companionMap₂Equiv F F).injective
    rw [h₂ F F (TightBicat.companionMap₂Equiv F F α),
      h₂ F F (TightBicat.companionMap₂Equiv F F (unitCell f))]

/-- A pseudo double category with conjoints is unit-pure iff every globular cell between
conjoints of parallel tight arrows `f` and `g` forces `f = g`, and every globular cell between
two conjoints of the same tight arrow is their canonical comparison. -/
theorem isUnitPure_iff_conjoint [HasConjoints D] :
    IsUnitPure D ↔
      (∀ {a b : D} {f g : a ⟶ b} (F : Conjoint f) (G : Conjoint g),
        Globular F.loose G.loose → f = g) ∧
      ∀ {a b : D} {f : a ⟶ b} (F G : Conjoint f) (φ : Globular F.loose G.loose),
        φ = (F.uniqueUpToIso G).hom := by
  refine ⟨fun _ => ⟨IsUnitPure.eq_of_globular_conjoint,
    IsUnitPure.globular_conjoint_eq_uniqueUpToIso_hom⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun {a b f g} α => ?_, fun {a b f} α => ?_⟩⟩
  · exact h₁ _ _ (TightBicat.conjointMap₂Equiv (Conjoint.choose f) (Conjoint.choose g) α)
  · let F := Conjoint.choose f
    apply (TightBicat.conjointMap₂Equiv F F).injective
    rw [h₂ F F (TightBicat.conjointMap₂Equiv F F α),
      h₂ F F (TightBicat.conjointMap₂Equiv F F (unitCell f))]

/-- A flat pseudo double category with companions is unit-pure iff a globular cell `F.loose ⟶
G.loose` between companions `F` of `f` and `G` of `g` exists only when `f = g`. -/
theorem isUnitPure_iff_companion_of_isFlat [IsFlat D] [HasCompanions D] :
    IsUnitPure D ↔
      ∀ {a b : D} {f g : a ⟶ b} (F : Companion f) (G : Companion g),
        Globular F.loose G.loose → f = g :=
  isUnitPure_iff_companion.trans
    ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => Subsingleton.elim _ _⟩⟩

/-! ### Legs of tabulators of loose identities -/

variable [IsUnitPure D]

/-- In a unit-pure pseudo double category, the left leg of a tabulator of a loose identity is the
canonical isomorphism from its apex to the apex `a` of `looseIdTabulator a`. -/
theorem Tabulator.left_eq_uniqueUpToIso_looseIdTabulator_hom {a : D} (T : Tabulator (looseId a)) :
    T.left = (T.uniqueUpToIso (looseIdTabulator a)).hom := by
  rw [Tabulator.uniqueUpToIso_hom, looseIdTabulator_lift]

/-- In a unit-pure pseudo double category, the left leg of a tabulator of a loose identity is an
isomorphism. -/
instance Tabulator.isIso_left_of_isUnitPure {a : D} (T : Tabulator (looseId a)) :
    IsIso T.left := by
  rw [T.left_eq_uniqueUpToIso_looseIdTabulator_hom]
  exact Iso.isIso_hom _

/-- In a unit-pure pseudo double category, the right leg of a tabulator of a loose identity is an
isomorphism. -/
instance Tabulator.isIso_right_of_isUnitPure {a : D} (T : Tabulator (looseId a)) :
    IsIso T.right := by
  rw [← T.left_eq_right_of_isUnitPure]
  infer_instance

end Pseudo

end TauCeti
