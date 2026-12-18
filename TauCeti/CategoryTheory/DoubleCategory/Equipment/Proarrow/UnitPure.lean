/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Proarrow.FromEquipment
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Flat
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.UnitPure

/-!
# Unit-purity through companions and conjoints

When tight arrows have companions, a cell between loose identities corresponds to a globular cell
between companions (`TauCeti.TightBicat.companionMap₂Equiv`), and similarly for conjoints
(`TauCeti.TightBicat.conjointMap₂Equiv`). Hence a pseudo double category `D` is unit-pure
(`TauCeti.IsUnitPure`) iff every globular cell `F.loose ⟶ G.loose` between companions `F` of `f`
and `G` of `g` forces `f = g` and is the canonical comparison `Companion.uniqueUpToIso F G`
(`TauCeti.isUnitPure_iff_companion`), and likewise for conjoints
(`TauCeti.isUnitPure_iff_conjoint`). In a flat pseudo double category with companions this reduces
to: a globular cell `f_! ⟶ g_!` exists only when `f = g`
(`TauCeti.isUnitPure_iff_companion_of_isFlat`).

## Main declarations

* `TauCeti.isUnitPure_iff_companion`, `TauCeti.isUnitPure_iff_conjoint`,
  `TauCeti.isUnitPure_iff_companion_of_isFlat`.

## References

* E. Aleiferi, *Cartesian double categories with an emphasis on characterizing spans*, PhD thesis,
  Dalhousie University, 2018 ([arXiv:1809.06940](https://arxiv.org/abs/1809.06940)),
  Definition 4.3.7 and Remark 4.3.8.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

variable {D : Type u} [Category.{v} D] [PseudoDoubleCategory.{u, v, w, x} D]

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

end TauCeti
