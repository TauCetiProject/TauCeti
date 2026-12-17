/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Injective.Dimension.Basic
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Class

import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Data.ENat.Monoid

/-!
# Bounded injective dimension subcategories

This file studies the object properties `ℐ_{≤ n}` and `ℐ_{< ∞}` of objects of bounded or finite
injective dimension in an abelian category `C`, dual to the projective dimension subcategories in
`TauCeti.CategoryTheory.Abelian.Projective.Dimension.Class`.

The classes `hasInjectiveDimensionLE C n` and `hasFiniteInjectiveDimension C` are closed under
retracts, extensions, isomorphisms, finite products, finite coproducts, and cokernels of
monomorphisms between their objects; when `C` has enough injectives, they are Auslander–Reiten
coresolving. Moreover, `hasFiniteInjectiveDimension` is a closed class (`IsClosedClass`).

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Adv. Math. 86 (1991), 111–152, §3.
-/

public section

open CategoryTheory Limits Opposite ZeroObject

namespace CategoryTheory.ObjectProperty

variable (C : Type*) [Category* C] [Abelian C]

/-- The object property `ℐ_{≤ n}` of objects of injective dimension at most `n`. -/
def hasInjectiveDimensionLE (n : ℕ) : ObjectProperty C :=
  fun X ↦ HasInjectiveDimensionLE X n

/-- The object property `ℐ_{< ∞}` of objects of finite injective dimension. -/
def hasFiniteInjectiveDimension : ObjectProperty C :=
  fun X ↦ injectiveDimension X < ⊤

variable {C}

/-- Membership in `hasInjectiveDimensionLE C n`. -/
@[simp]
theorem hasInjectiveDimensionLE_iff (n : ℕ) (X : C) :
    hasInjectiveDimensionLE C n X ↔ HasInjectiveDimensionLE X n :=
  (Iff.rfl)

/-- Membership in `hasFiniteInjectiveDimension C`. -/
@[simp]
theorem hasFiniteInjectiveDimension_iff (X : C) :
    hasFiniteInjectiveDimension C X ↔ injectiveDimension X < ⊤ :=
  (Iff.rfl)

/-- An object has finite injective dimension iff it has injective dimension `≤ n` for some
`n : ℕ`. -/
theorem hasFiniteInjectiveDimension_iff_exists (X : C) :
    hasFiniteInjectiveDimension C X ↔ ∃ n : ℕ, HasInjectiveDimensionLE X n :=
  (hasFiniteInjectiveDimension_iff X).trans <|
    lt_top_iff_ne_top.trans (injectiveDimension_ne_top_iff X)

/-- Objects of injective dimension `≤ 0` are precisely the injective objects. -/
theorem hasInjectiveDimensionLE_zero_eq_isInjective :
    hasInjectiveDimensionLE C 0 = isInjective C := by
  ext X
  rw [hasInjectiveDimensionLE_iff]
  exact (injective_iff_hasInjectiveDimensionLE_zero X).symm

section Opposite

/-- The opposite of `ℐ_{≤ n}` on `C` is `𝒫_{≤ n}` on `Cᵒᵖ`. -/
@[simp]
theorem op_hasInjectiveDimensionLE (n : ℕ) :
    (hasInjectiveDimensionLE C n).op = hasProjectiveDimensionLE Cᵒᵖ n := by
  ext X
  simp [hasInjectiveDimensionLE_iff, hasProjectiveDimensionLE_iff,
    ← hasProjectiveDimensionLE_op_iff]

/-- The opposite of `𝒫_{≤ n}` on `C` is `ℐ_{≤ n}` on `Cᵒᵖ`. -/
@[simp]
theorem op_hasProjectiveDimensionLE (n : ℕ) :
    (hasProjectiveDimensionLE C n).op = hasInjectiveDimensionLE Cᵒᵖ n := by
  ext X
  simp [hasProjectiveDimensionLE_iff, hasInjectiveDimensionLE_iff,
    ← hasInjectiveDimensionLE_op_iff]

/-- The opposite of `ℐ_{< ∞}` on `C` is `𝒫_{< ∞}` on `Cᵒᵖ`. -/
@[simp]
theorem op_hasFiniteInjectiveDimension :
    (hasFiniteInjectiveDimension C).op = hasFiniteProjectiveDimension Cᵒᵖ := by
  ext X
  simp [hasFiniteProjectiveDimension_iff, hasFiniteInjectiveDimension_iff,
    ← projectiveDimension_op X.unop]

/-- The opposite of `𝒫_{< ∞}` on `C` is `ℐ_{< ∞}` on `Cᵒᵖ`. -/
@[simp]
theorem op_hasFiniteProjectiveDimension :
    (hasFiniteProjectiveDimension C).op = hasFiniteInjectiveDimension Cᵒᵖ := by
  ext X
  simp [hasFiniteInjectiveDimension_iff, hasFiniteProjectiveDimension_iff,
    ← injectiveDimension_op X.unop]

end Opposite

section Monotonicity

/-- Monotonicity of `ℐ_{≤ n}` in `n`. -/
theorem hasInjectiveDimensionLE_mono {m n : ℕ} (h : m ≤ n) :
    hasInjectiveDimensionLE C m ≤ hasInjectiveDimensionLE C n := by
  intro X hX
  rw [hasInjectiveDimensionLE_iff] at hX ⊢
  have : HasInjectiveDimensionLT X (m + 1) := hX
  exact hasInjectiveDimensionLT_of_ge X (m + 1) (n + 1) (Nat.add_le_add_right h 1)

/-- Every object of injective dimension `≤ n` has finite injective dimension. -/
theorem hasInjectiveDimensionLE_le_hasFiniteInjectiveDimension (n : ℕ) :
    hasInjectiveDimensionLE C n ≤ hasFiniteInjectiveDimension C :=
  fun X hX ↦ (hasFiniteInjectiveDimension_iff_exists X).2
    ⟨n, (hasInjectiveDimensionLE_iff n X).1 hX⟩

/-- `ℐ_{< ∞}` is the union of `ℐ_{≤ n}` over all `n : ℕ`. -/
theorem hasFiniteInjectiveDimension_eq_iSup :
    hasFiniteInjectiveDimension C = ⨆ n : ℕ, hasInjectiveDimensionLE C n := by
  ext X
  rw [hasFiniteInjectiveDimension_iff_exists]
  simp only [iSup_apply, iSup_Prop_eq, hasInjectiveDimensionLE_iff]

end Monotonicity

section ClosureInjective

variable (n : ℕ)

instance : (hasInjectiveDimensionLE C n).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (hasInjectiveDimensionLE_iff n 0).2 <|
    hasInjectiveDimensionLT_of_ge 0 0 (n + 1) (Nat.zero_le _)⟩

instance : (hasInjectiveDimensionLE C n).IsStableUnderRetracts where
  of_retract {_ Y} r h := by
    rw [hasInjectiveDimensionLE_iff] at h ⊢
    have : HasInjectiveDimensionLT Y (n + 1) := h
    exact r.hasInjectiveDimensionLT (n + 1)

instance : (hasInjectiveDimensionLE C n).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [hasInjectiveDimensionLE_iff] at h₁ h₃ ⊢
    exact hS.hasInjectiveDimensionLT_X₂ (n + 1) h₁ h₃

instance : (hasInjectiveDimensionLE C n).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_of_isClosedUnderExtensions _

instance [EnoughInjectives C] : (hasInjectiveDimensionLE C n).IsARCoresolving := by
  unfold IsARCoresolving
  rw [op_hasInjectiveDimensionLE]
  infer_instance

instance : (hasFiniteInjectiveDimension C).IsClosedClass where
  prop_of_isZero {X} hX := by
    simp [hasFiniteInjectiveDimension_iff, (injectiveDimension_eq_bot_iff X).2 hX]
  prop_X₂_iff_prop_X₃ {S} hS h₁ := by
    rw [hasFiniteInjectiveDimension_iff] at h₁
    simp only [hasFiniteInjectiveDimension_iff]
    refine ⟨fun h₂ ↦ ?_, fun h₃ ↦ ?_⟩
    · have hlt : (injectiveDimension S.X₂ + 1) ⊔ injectiveDimension S.X₁ < ⊤ :=
        sup_lt_iff.2 ⟨ENat.WithBot.add_lt_top_of_lt_top h₂ (by decide), h₁⟩
      exact (WithBot.le_self_add (by simp : (1 : WithBot ℕ∞) ≠ ⊥) _).trans_lt
        (hS.injectiveDimension_X₃_succ_le_sup.trans_lt hlt)
    · exact hS.injectiveDimension_X₂_le_sup.trans_lt (sup_lt_iff.2 ⟨h₁, h₃⟩)

instance : (hasFiniteInjectiveDimension C).IsStableUnderRetracts where
  of_retract r h := (hasFiniteInjectiveDimension_iff _).2 <|
    r.injectiveDimension_le.trans_lt ((hasFiniteInjectiveDimension_iff _).1 h)

instance [EnoughInjectives C] : (hasFiniteInjectiveDimension C).IsARCoresolving := by
  unfold IsARCoresolving
  rw [op_hasFiniteInjectiveDimension]
  infer_instance

end ClosureInjective

end CategoryTheory.ObjectProperty

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Abelian C]

/-- In a short exact sequence, if the left and middle objects have injective dimension `≤ n`,
then so does the right object. -/
theorem hasInjectiveDimensionLE_X₃ {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (h₁ : HasInjectiveDimensionLE S.X₁ n) (h₂ : HasInjectiveDimensionLE S.X₂ n) :
    HasInjectiveDimensionLE S.X₃ n :=
  have := h₁
  hS.hasInjectiveDimensionLT_X₃ (n + 1) h₂ inferInstance

/-- In a short exact sequence, if the middle and right objects have finite injective dimension,
then so does the left object. -/
theorem hasFiniteInjectiveDimension_X₁ {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : hasFiniteInjectiveDimension C S.X₂) (h₃ : hasFiniteInjectiveDimension C S.X₃) :
    hasFiniteInjectiveDimension C S.X₁ := by
  rw [hasFiniteInjectiveDimension_iff] at h₂ h₃ ⊢
  have hlt : injectiveDimension S.X₂ ⊔ (injectiveDimension S.X₃ + 1) < ⊤ :=
    sup_lt_iff.2 ⟨h₂, ENat.WithBot.add_lt_top_of_lt_top h₃ (by decide)⟩
  exact hS.injectiveDimension_X₁_le_sup.trans_lt hlt

/-- In a short exact sequence, if the left and middle objects have finite injective dimension,
then so does the right object. -/
theorem hasFiniteInjectiveDimension_X₃ {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : hasFiniteInjectiveDimension C S.X₁) (h₂ : hasFiniteInjectiveDimension C S.X₂) :
    hasFiniteInjectiveDimension C S.X₃ :=
  (IsClosedClass.prop_X₂_iff_prop_X₃ hS h₁).1 h₂

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.Equivalence

open CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Equivalences of abelian categories preserve `ℐ_{≤ n}` via inverse image. -/
@[simp]
theorem inverseImage_hasInjectiveDimensionLE (e : C ≌ D) (n : ℕ) :
    (hasInjectiveDimensionLE D n).inverseImage e.functor = hasInjectiveDimensionLE C n := by
  ext X
  simp only [prop_inverseImage_iff, hasInjectiveDimensionLE_iff]
  exact e.hasInjectiveDimensionLT_functor_obj_iff X (n + 1)

/-- Equivalences of abelian categories preserve `ℐ_{< ∞}` via inverse image. -/
@[simp]
theorem inverseImage_hasFiniteInjectiveDimension (e : C ≌ D) :
    (hasFiniteInjectiveDimension D).inverseImage e.functor = hasFiniteInjectiveDimension C := by
  ext X
  simp [hasFiniteInjectiveDimension_iff, e.injectiveDimension_functor_obj]

end CategoryTheory.Equivalence
