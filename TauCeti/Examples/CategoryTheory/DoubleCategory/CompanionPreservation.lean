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
# Non-normal lax double functors need not preserve companions or conjoints

Every internal monoid `A : Mon C` in a monoidal category `C` induces a lax monoidal functor
`Discrete PUnit ⥤ C` sending the unique object to `A.X` with unit comparison `η[A.X] : 𝟙_ C ⟶ A.X`.
Viewing this as a lax double functor `A.toLaxDoubleFunctor` between monoidal double categories,
we show:

* `CategoryTheory.Mon.isNormal_toLaxDoubleFunctor_iff`: `A.toLaxDoubleFunctor` is normal if and
  only if `η[A.X]` is an isomorphism in `C`.
* `CategoryTheory.Mon.not_isNormal_toLaxDoubleFunctor`: if `A.X` is not isomorphic to `𝟙_ C`,
  then `A.toLaxDoubleFunctor` is not normal.
* `CategoryTheory.Mon.not_exists_companion_mapLoose_looseId` and
  `CategoryTheory.Mon.not_exists_conjoint_mapLoose_looseId`: if `A.X` is not isomorphic to `𝟙_ C`,
  then `A.toLaxDoubleFunctor.mapLoose (looseId _) = A.X` cannot underlie a companion or a conjoint
  of `𝟙 (MonoidalDouble.star C)`.

Taking `C = Type` and `A` to be `ℕ` with multiplication (`natMulMon`) gives a concrete non-normal
lax double functor that fails to preserve the unit companion and unit conjoint.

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

/-- Any companion of `𝟙 (MonoidalDouble.star C)` in `MonoidalDouble C` has underlying object
isomorphic to `𝟙_ C`. -/
theorem Companion.nonempty_loose_iso_tensorUnit
    (F : Companion (𝟙 (MonoidalDouble.star.{t₂} C))) :
    Nonempty (F.loose ≅ 𝟙_ C) :=
  ⟨MonoidalDouble.cellIsoToIso (F.uniqueUpToIso (Companion.id (MonoidalDouble.star.{t₂} C)))⟩

/-- Any conjoint of `𝟙 (MonoidalDouble.star C)` in `MonoidalDouble C` has underlying object
isomorphic to `𝟙_ C`. -/
theorem Conjoint.nonempty_loose_iso_tensorUnit
    (F : Conjoint (𝟙 (MonoidalDouble.star.{t₂} C))) :
    Nonempty (F.loose ≅ 𝟙_ C) :=
  ⟨MonoidalDouble.cellIsoToIso (F.uniqueUpToIso (Conjoint.id (MonoidalDouble.star.{t₂} C)))⟩

end Obstruction

end TauCeti

namespace CategoryTheory.Mon

open TauCeti PseudoDoubleCategoryStruct PseudoDoubleCategory MonoidalCategory
open scoped PseudoDoubleCategoryStruct MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The lax double functor between monoidal double categories induced by an internal monoid
`A : Mon C`, via the equivalence between internal monoids in `C` and lax monoidal functors out of
`Discrete PUnit`. -/
@[expose] noncomputable def toLaxDoubleFunctor (A : Mon C) :
    LaxDoubleFunctor (MonoidalDouble.{t₁} (Discrete PUnit.{w + 1})) (MonoidalDouble.{t₂} C) :=
  ((EquivLaxMonoidalFunctorPUnit.monToLaxMonoidal.{w} C).obj A).toLaxDoubleFunctor

@[simp]
theorem toLaxDoubleFunctor_mapLoose (A : Mon C)
    (a b : MonoidalDouble.{t₁} (Discrete PUnit.{w + 1})) (m : Loose a b) :
    (A.toLaxDoubleFunctor.{t₁, t₂, u, v, w}).mapLoose m = A.X :=
  rfl

@[simp]
theorem toLaxDoubleFunctor_mapUnit (A : Mon C)
    (a : MonoidalDouble.{t₁} (Discrete PUnit.{w + 1})) :
    (A.toLaxDoubleFunctor.{t₁, t₂, u, v, w}).mapUnit a = η[A.X] := by
  dsimp only [toLaxDoubleFunctor, LaxMonoidalFunctor.toLaxDoubleFunctor_mapUnit,
    EquivLaxMonoidalFunctorPUnit.monToLaxMonoidal]
  exact EquivLaxMonoidalFunctorPUnit.monToLaxMonoidalObj_ε.{v, u, w} A

/-- `A.toLaxDoubleFunctor` is normal if and only if the unit morphism `η[A.X] : 𝟙_ C ⟶ A.X`
is an isomorphism in `C`. -/
theorem isNormal_toLaxDoubleFunctor_iff (A : Mon C) :
    (A.toLaxDoubleFunctor.{t₁, t₂, u, v, w}).IsNormal ↔ IsIso (η[A.X]) := by
  constructor
  · intro h
    simpa [toLaxDoubleFunctor_mapUnit] using
      (MonoidalDouble.isIsoCell_iff
        (α := (A.toLaxDoubleFunctor.{t₁, t₂, u, v, w}).mapUnit default)).mp
        (h.isIsoCell_mapUnit default)
  · intro h
    refine ⟨fun a => ?_⟩
    rw [MonoidalDouble.isIsoCell_iff, toLaxDoubleFunctor_mapUnit]
    exact h

/-- If `A.X` is not isomorphic to `𝟙_ C`, then `A.toLaxDoubleFunctor` is not normal. -/
theorem not_isNormal_toLaxDoubleFunctor (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ (A.toLaxDoubleFunctor.{t₁, t₂, u, v, w}).IsNormal := by
  intro hn
  have : IsIso (η[A.X]) := (A.isNormal_toLaxDoubleFunctor_iff.{t₁, t₂, u, v, w}).mp hn
  exact h.false (asIso η[A.X]).symm

/-- If `A.X` is not isomorphic to `𝟙_ C`, no companion of `𝟙 (MonoidalDouble.star C)` can have
underlying loose arrow `A.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_companion_mapLoose_looseId (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ ∃ F : Companion (𝟙 (MonoidalDouble.star.{t₂} C)),
      F.loose = (A.toLaxDoubleFunctor.{t₁, t₂, u, v, w}).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) := by
  rintro ⟨F, hF⟩
  obtain ⟨iso⟩ := Companion.nonempty_loose_iso_tensorUnit F
  rw [toLaxDoubleFunctor_mapLoose] at hF
  exact h.false (hF ▸ iso)

/-- If `A.X` is not isomorphic to `𝟙_ C`, no conjoint of `𝟙 (MonoidalDouble.star C)` can have
underlying loose arrow `A.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_conjoint_mapLoose_looseId (A : Mon C) (h : IsEmpty (A.X ≅ 𝟙_ C)) :
    ¬ ∃ F : Conjoint (𝟙 (MonoidalDouble.star.{t₂} C)),
      F.loose = (A.toLaxDoubleFunctor.{t₁, t₂, u, v, w}).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) := by
  rintro ⟨F, hF⟩
  obtain ⟨iso⟩ := Conjoint.nonempty_loose_iso_tensorUnit F
  rw [toLaxDoubleFunctor_mapLoose] at hF
  exact h.false (hF ▸ iso)

end CategoryTheory.Mon

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory MonoidalCategory
open scoped PseudoDoubleCategoryStruct MonoidalCategory MonObj

section NatCounterexample

/-- The multiplicative monoid `ℕ` viewed as an internal monoid object in `Type`. -/
@[expose] noncomputable def natMulMon : Mon Type :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)

/-- `ℕ` is not isomorphic in `Type` to the monoidal unit `𝟙_ Type`. -/
theorem isEmpty_natMulMon_iso_tensorUnit : IsEmpty (natMulMon.X ≅ 𝟙_ Type) := by
  refine ⟨fun iso => ?_⟩
  dsimp only [natMulMon, MonTypeEquivalenceMon.inverse] at iso
  rw [types_tensorUnit_def] at iso
  have h01 : iso.hom (0 : ℕ) = iso.hom (1 : ℕ) := Subsingleton.elim _ _
  exact Nat.zero_ne_one ((mono_iff_injective iso.hom).mp inferInstance h01)

/-- The lax double functor induced by the multiplicative monoid `ℕ` is not normal. -/
theorem not_isNormal_toLaxDoubleFunctor_natMulMon :
    ¬ (natMulMon.toLaxDoubleFunctor.{t₁, t₂, 1, 0, w}).IsNormal :=
  natMulMon.not_isNormal_toLaxDoubleFunctor isEmpty_natMulMon_iso_tensorUnit

/-- The lax double functor induced by `ℕ` does not preserve the unit companion
`Companion.id (MonoidalDouble.star (Discrete PUnit))`: no companion in `MonoidalDouble Type` has
loose arrow `natMulMon.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_companion_toLaxDoubleFunctor_natMulMon :
    ¬ ∃ F : Companion (𝟙 (MonoidalDouble.star.{t₂} Type)),
      F.loose = (natMulMon.toLaxDoubleFunctor.{t₁, t₂, 1, 0, w}).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) :=
  natMulMon.not_exists_companion_mapLoose_looseId.{t₁, t₂, 1, 0, w}
    isEmpty_natMulMon_iso_tensorUnit

/-- The lax double functor induced by `ℕ` does not preserve the unit conjoint
`Conjoint.id (MonoidalDouble.star (Discrete PUnit))`: no conjoint in `MonoidalDouble Type` has
loose arrow `natMulMon.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_conjoint_toLaxDoubleFunctor_natMulMon :
    ¬ ∃ F : Conjoint (𝟙 (MonoidalDouble.star.{t₂} Type)),
      F.loose = (natMulMon.toLaxDoubleFunctor.{t₁, t₂, 1, 0, w}).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) :=
  natMulMon.not_exists_conjoint_mapLoose_looseId.{t₁, t₂, 1, 0, w}
    isEmpty_natMulMon_iso_tensorUnit

end NatCounterexample

end TauCeti
