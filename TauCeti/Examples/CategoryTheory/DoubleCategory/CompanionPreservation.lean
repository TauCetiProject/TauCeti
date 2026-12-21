/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Companion.Preservation.Monoidal

/-!
# Non-normal lax double functors need not preserve companions or conjoints

Taking `C = Type` and `A` to be the multiplicative monoid `ℕ` (`natMulMon : Mon Type`) in the
general internal-monoid obstruction (`CategoryTheory.Mon.not_isNormal_toLaxDoubleFunctor`,
`CategoryTheory.Mon.not_exists_companion_mapLoose_looseId`,
`CategoryTheory.Mon.not_exists_conjoint_mapLoose_looseId`) gives a concrete non-normal lax double
functor `natMulMon.toLaxDoubleFunctor` that fails to preserve the unit companion and unit conjoint.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)),
  §2 and §6.
-/

public section

universe t₁ t₂ w

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct MonoidalCategory
open scoped PseudoDoubleCategoryStruct

section NatCounterexample

/-- The multiplicative monoid `ℕ` viewed as an internal monoid object in `Type`. -/
noncomputable def natMulMon : Mon Type :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)

/-- The underlying type of `natMulMon` is `ℕ`. -/
@[simp]
theorem natMulMon_X : natMulMon.X = ℕ := (rfl)

/-- `ℕ` is not isomorphic in `Type` to the monoidal unit `𝟙_ Type`. -/
theorem isEmpty_natMulMon_iso_tensorUnit : IsEmpty (natMulMon.X ≅ 𝟙_ Type) := by
  refine ⟨fun iso => ?_⟩
  rw [natMulMon_X, types_tensorUnit_def] at iso
  have h01 : iso.hom (0 : ℕ) = iso.hom (1 : ℕ) := Subsingleton.elim _ _
  exact Nat.zero_ne_one ((mono_iff_injective iso.hom).mp inferInstance h01)

/-- The lax double functor induced by the multiplicative monoid `ℕ` is not normal. -/
theorem not_isNormal_toLaxDoubleFunctor_natMulMon :
    ¬ (natMulMon.toLaxDoubleFunctor.{t₁, t₂, 0, 1, w}).IsNormal :=
  natMulMon.not_isNormal_toLaxDoubleFunctor isEmpty_natMulMon_iso_tensorUnit

/-- The lax double functor induced by `ℕ` does not preserve the unit companion
`Companion.id (MonoidalDouble.star (Discrete PUnit))`: no companion in `MonoidalDouble Type` has
loose arrow `natMulMon.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_companion_toLaxDoubleFunctor_natMulMon :
    ¬ ∃ F : Companion (𝟙 (MonoidalDouble.star.{t₂} Type)),
      F.loose = (natMulMon.toLaxDoubleFunctor.{t₁, t₂, 0, 1, w}).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) :=
  natMulMon.not_exists_companion_mapLoose_looseId.{t₁, t₂, 0, 1, w}
    isEmpty_natMulMon_iso_tensorUnit

/-- The lax double functor induced by `ℕ` does not preserve the unit conjoint
`Conjoint.id (MonoidalDouble.star (Discrete PUnit))`: no conjoint in `MonoidalDouble Type` has
loose arrow `natMulMon.toLaxDoubleFunctor.mapLoose (looseId _)`. -/
theorem not_exists_conjoint_toLaxDoubleFunctor_natMulMon :
    ¬ ∃ F : Conjoint (𝟙 (MonoidalDouble.star.{t₂} Type)),
      F.loose = (natMulMon.toLaxDoubleFunctor.{t₁, t₂, 0, 1, w}).mapLoose
        (looseId (MonoidalDouble.star.{t₁} (Discrete PUnit.{w + 1}))) :=
  natMulMon.not_exists_conjoint_mapLoose_looseId.{t₁, t₂, 0, 1, w}
    isEmpty_natMulMon_iso_tensorUnit

end NatCounterexample

end TauCeti
