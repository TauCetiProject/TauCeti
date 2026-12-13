/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Monoidal

/-!
# Normality is necessary for companion and conjoint preservation

Every internal monoid `A : Mon C` in a monoidal category `C` induces a lax monoidal functor
`Discrete PUnit ⥤ C` sending the unique object to `A.X` with unit comparison `η[A.X] : 𝟙_ C ⟶ A.X`.
Viewing this as a lax double functor `monToLaxDoubleFunctor A` between monoidal double
categories, we show:

* `isNormal_monToLaxDoubleFunctor_iff`: `monToLaxDoubleFunctor A` is normal if and only if
  `η[A.X]` is an isomorphism in `C`.
* `not_exists_companion_mapLoose_looseId` and `not_exists_conjoint_mapLoose_looseId`: if
  `A.X` is not isomorphic to `𝟙_ C`, then `monToLaxDoubleFunctor A` is not normal and its loose
  image `(monToLaxDoubleFunctor A).mapLoose (looseId _) = A.X` cannot underlie a companion or a
  conjoint of `𝟙 (MonoidalDouble.star C)`.

Taking `C = Type` and `A` to be `ℕ` with addition gives a concrete non-normal lax double functor
that fails to preserve the unit companion and unit conjoint.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §2 and §6.
-/

public section

universe t₁ t₂ u v w

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory MonoidalCategory
open scoped PseudoDoubleCategoryStruct MonoidalCategory MonObj

section Obstruction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The lax double functor between monoidal double categories induced by an internal monoid
`A : Mon C`, via the equivalence between internal monoids in `C` and lax monoidal functors out of
`Discrete PUnit`. -/
@[expose] noncomputable def monToLaxDoubleFunctor (A : Mon C) :
    LaxDoubleFunctor (MonoidalDouble.{t₁} (Discrete PUnit.{w + 1})) (MonoidalDouble.{t₂} C) :=
  ((Mon.EquivLaxMonoidalFunctorPUnit.monToLaxMonoidal.{w} C).obj A).toLaxDoubleFunctor

@[simp]
theorem monToLaxDoubleFunctor_mapLoose (A : Mon C)
    (a b : MonoidalDouble.{t₁} (Discrete PUnit.{w + 1})) (m : Loose a b) :
    (monToLaxDoubleFunctor.{t₁, t₂, u, v, w} A).mapLoose m = A.X :=
  rfl

@[simp]
theorem monToLaxDoubleFunctor_mapUnit (A : Mon C)
    (a : MonoidalDouble.{t₁} (Discrete PUnit.{w + 1})) :
    (monToLaxDoubleFunctor.{t₁, t₂, u, v, w} A).mapUnit a = η[A.X] := by
  dsimp only [monToLaxDoubleFunctor, LaxMonoidalFunctor.toLaxDoubleFunctor_mapUnit,
    Mon.EquivLaxMonoidalFunctorPUnit.monToLaxMonoidal]
  exact Mon.EquivLaxMonoidalFunctorPUnit.monToLaxMonoidalObj_ε.{v, u, w} A

/-- `monToLaxDoubleFunctor A` is normal if and only if the unit morphism `η[A.X] : 𝟙_ C ⟶ A.X`
is an isomorphism in `C`. -/
theorem isNormal_monToLaxDoubleFunctor_iff (A : Mon C) :
    (monToLaxDoubleFunctor.{t₁, t₂, u, v, w} A).IsNormal ↔ IsIso (η[A.X]) := by
  constructor
  · intro h
    obtain ⟨β, h1, h2⟩ := (h.isIsoCell_mapUnit default).out
    rw [monToLaxDoubleFunctor_mapUnit] at h1 h2
    exact ⟨⟨β, h1, h2⟩⟩
  · rintro ⟨g, h1, h2⟩
    refine ⟨fun a => ?_⟩
    rw [monToLaxDoubleFunctor_mapUnit]
    exact ⟨⟨g, h1, h2⟩⟩

/-- Any companion of `𝟙 (MonoidalDouble.star C)` in `MonoidalDouble C` has underlying object
isomorphic to `𝟙_ C`. -/
theorem companion_loose_iso_tensorUnit (F : Companion (𝟙 (MonoidalDouble.star.{t₂} C))) :
    Nonempty (F.loose ≅ 𝟙_ C) := by
  have iso := F.uniqueUpToIso (Companion.id (MonoidalDouble.star.{t₂} C))
  exact ⟨⟨iso.hom, iso.inv, iso.hom_inv_id, iso.inv_hom_id⟩⟩

/-- Any conjoint of `𝟙 (MonoidalDouble.star C)` in `MonoidalDouble C` has underlying object
isomorphic to `𝟙_ C`. -/
theorem conjoint_loose_iso_tensorUnit (F : Conjoint (𝟙 (MonoidalDouble.star.{t₂} C))) :
    Nonempty (F.loose ≅ 𝟙_ C) := by
  have iso := F.uniqueUpToIso (Conjoint.id (MonoidalDouble.star.{t₂} C))
  exact ⟨⟨iso.hom, iso.inv, iso.hom_inv_id, iso.inv_hom_id⟩⟩

/-- If `A.X` is not isomorphic to `𝟙_ C`, then `monToLaxDoubleFunctor A` is not normal. -/
theorem not_isNormal_monToLaxDoubleFunctor (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ (monToLaxDoubleFunctor.{t₁, t₂, u, v, w} A).IsNormal := by
  intro hn
  have : IsIso (η[A.X]) := (isNormal_monToLaxDoubleFunctor_iff.{t₁, t₂, u, v, w} A).mp hn
  exact h.false (asIso η[A.X]).symm

/-- If `A.X` is not isomorphic to `𝟙_ C`, no companion of `𝟙 (MonoidalDouble.star C)` can have
underlying loose arrow `(monToLaxDoubleFunctor A).mapLoose (looseId _)`. -/
theorem not_exists_companion_mapLoose_looseId (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ ∃ F : Companion (𝟙 (MonoidalDouble.star.{t₂} C)),
      F.loose = (monToLaxDoubleFunctor.{t₁, t₂, u, v, w} A).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) := by
  rintro ⟨F, hF⟩
  obtain ⟨iso⟩ := companion_loose_iso_tensorUnit F
  rw [monToLaxDoubleFunctor_mapLoose] at hF
  exact h.false (hF ▸ iso)

/-- If `A.X` is not isomorphic to `𝟙_ C`, no conjoint of `𝟙 (MonoidalDouble.star C)` can have
underlying loose arrow `(monToLaxDoubleFunctor A).mapLoose (looseId _)`. -/
theorem not_exists_conjoint_mapLoose_looseId (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ ∃ F : Conjoint (𝟙 (MonoidalDouble.star.{t₂} C)),
      F.loose = (monToLaxDoubleFunctor.{t₁, t₂, u, v, w} A).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) := by
  rintro ⟨F, hF⟩
  obtain ⟨iso⟩ := conjoint_loose_iso_tensorUnit F
  rw [monToLaxDoubleFunctor_mapLoose] at hF
  exact h.false (hF ▸ iso)

end Obstruction

section NatCounterexample

/-- The additive monoid `ℕ` viewed as an internal monoid object in `Type`. -/
@[expose] noncomputable def nonUnitMonNat : Mon Type :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)

/-- `ℕ` is not isomorphic in `Type` to the monoidal unit `𝟙_ Type`. -/
theorem isEmpty_nonUnitMonNat_iso_tensorUnit : IsEmpty (nonUnitMonNat.X ≅ 𝟙_ Type) := by
  refine ⟨fun iso => ?_⟩
  dsimp only [nonUnitMonNat, MonTypeEquivalenceMon.inverse] at iso
  rw [types_tensorUnit_def] at iso
  have h01 : iso.hom (0 : ℕ) = iso.hom (1 : ℕ) := Subsingleton.elim _ _
  exact Nat.zero_ne_one ((mono_iff_injective iso.hom).mp inferInstance h01)

/-- The lax double functor induced by the additive monoid `ℕ` is not normal. -/
theorem not_isNormal_monToLaxDoubleFunctor_nonUnitMonNat :
    ¬ (monToLaxDoubleFunctor.{t₁, t₂, 1, 0, w} nonUnitMonNat).IsNormal :=
  not_isNormal_monToLaxDoubleFunctor nonUnitMonNat isEmpty_nonUnitMonNat_iso_tensorUnit

/-- The lax double functor induced by `ℕ` does not preserve the unit companion
`Companion.id (MonoidalDouble.star (Discrete PUnit))`: no companion in `MonoidalDouble Type` has
loose arrow `(monToLaxDoubleFunctor nonUnitMonNat).mapLoose (looseId _)`. -/
theorem not_exists_companion_monToLaxDoubleFunctor_nonUnitMonNat :
    ¬ ∃ F : Companion (𝟙 (MonoidalDouble.star.{t₂} Type)),
      F.loose = (monToLaxDoubleFunctor.{t₁, t₂, 1, 0, w} nonUnitMonNat).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) :=
  not_exists_companion_mapLoose_looseId.{t₁, t₂, 1, 0, w} nonUnitMonNat
    isEmpty_nonUnitMonNat_iso_tensorUnit

/-- The lax double functor induced by `ℕ` does not preserve the unit conjoint
`Conjoint.id (MonoidalDouble.star (Discrete PUnit))`: no conjoint in `MonoidalDouble Type` has
loose arrow `(monToLaxDoubleFunctor nonUnitMonNat).mapLoose (looseId _)`. -/
theorem not_exists_conjoint_monToLaxDoubleFunctor_nonUnitMonNat :
    ¬ ∃ F : Conjoint (𝟙 (MonoidalDouble.star.{t₂} Type)),
      F.loose = (monToLaxDoubleFunctor.{t₁, t₂, 1, 0, w} nonUnitMonNat).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) :=
  not_exists_conjoint_mapLoose_looseId.{t₁, t₂, 1, 0, w} nonUnitMonNat
    isEmpty_nonUnitMonNat_iso_tensorUnit

end NatCounterexample

end TauCeti
