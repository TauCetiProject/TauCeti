/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.CategoryTheory.Monoidal.Mon.Rescale
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Connected monoid objects

A monoid object `Q` of a linear monoidal category is *connected* when `Hom(𝟙_ C, Q)` is
one-dimensional. Over a field this says that the unit of `Q` is nonzero and that every morphism
`𝟙_ C ⟶ Q` is a multiple of it (`CategoryTheory.MonObj.finrank_unit_hom_eq_one_iff`). The results
here and in the files on connected Frobenius objects only use the second condition, so they assume

`Function.Surjective fun c : R => c • η[Q]`

over a semiring `R`, which also allows `Q` to be a zero object.

An endomorphism of `Q` commuting with right multiplication, or with left multiplication, is
determined by its composite with the unit. So for connected `Q` it is a scalar.

## Main declarations

* `CategoryTheory.MonObj.one_eq_zero_iff`, `CategoryTheory.MonObj.mul_eq_zero_iff`: the unit and the
  multiplication are nonzero unless the object is zero.
* `CategoryTheory.MonObj.finrank_unit_hom_eq_one_iff`: `Hom(𝟙_ C, Q)` is one-dimensional exactly
  when the unit is nonzero and spans it.
* `CategoryTheory.MonObj.exists_eq_smul_id_of_whiskerRight_comp_mul`,
  `CategoryTheory.MonObj.exists_eq_smul_id_of_whiskerLeft_comp_mul`: the module endomorphisms of a
  connected monoid object are scalars.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace CategoryTheory.MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C] {Q : C} [h : MonObj Q]

/-! ### Module endomorphisms of a monoid object -/

/-- An endomorphism of a monoid object commuting with right multiplication is left multiplication
by its composite with the unit. -/
theorem eq_whiskerRight_comp_mul_of_whiskerRight_comp_mul {g : Q ⟶ Q}
    (hg : g ▷ Q ≫ μ[Q] = μ[Q] ≫ g) : g = (λ_ Q).inv ≫ (η[Q] ≫ g) ▷ Q ≫ μ[Q] := by
  rw [comp_whiskerRight, Category.assoc, hg, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- An endomorphism of a monoid object commuting with left multiplication is right multiplication
by its composite with the unit. -/
theorem eq_whiskerLeft_comp_mul_of_whiskerLeft_comp_mul {g : Q ⟶ Q}
    (hg : Q ◁ g ≫ μ[Q] = μ[Q] ≫ g) : g = (ρ_ Q).inv ≫ Q ◁ (η[Q] ≫ g) ≫ μ[Q] := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, MonObj.mul_one_assoc,
    Iso.inv_hom_id_assoc]

/-! ### Connected monoid objects -/

variable [Preadditive C] [MonoidalPreadditive C]

/-- The unit of a monoid object is zero exactly when the object is zero. -/
theorem one_eq_zero_iff : η[Q] = 0 ↔ IsZero Q := by
  refine ⟨fun h0 => (IsZero.iff_id_eq_zero Q).2 ?_, fun hQ => hQ.eq_of_tgt _ _⟩
  rw [← Iso.inv_hom_id (λ_ Q), ← MonObj.one_mul, h0]
  simp

omit [MonoidalPreadditive C] in
/-- The multiplication of a monoid object is zero exactly when the object is zero. -/
theorem mul_eq_zero_iff : μ[Q] = 0 ↔ IsZero Q := by
  refine ⟨fun h0 => (IsZero.iff_id_eq_zero Q).2 ?_, fun hQ => hQ.eq_of_tgt _ _⟩
  rw [← Iso.inv_hom_id (λ_ Q), ← MonObj.one_mul, h0]
  simp

/-- A monoid object is connected, that is `Hom(𝟙_ C, Q)` is one-dimensional, exactly when its unit
is nonzero and every morphism `𝟙_ C ⟶ Q` is a multiple of the unit. -/
theorem finrank_unit_hom_eq_one_iff {K : Type*} [DivisionRing K] [Linear K C] :
    Module.finrank K (𝟙_ C ⟶ Q) = 1 ↔
      η[Q] ≠ 0 ∧ Function.Surjective fun c : K => c • η[Q] := by
  by_cases h0 : η[Q] = 0
  · have : Subsingleton (𝟙_ C ⟶ Q) :=
      ⟨fun _ _ => (one_eq_zero_iff.1 h0).eq_of_tgt _ _⟩
    simp [h0, Module.finrank_eq_zero_of_subsingleton]
  · rw [finrank_eq_one_iff_of_ne_zero' _ h0]
    exact (and_iff_right h0).symm

section

variable {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- An endomorphism of a connected monoid object commuting with right multiplication is a scalar. -/
theorem exists_eq_smul_id_of_whiskerRight_comp_mul
    (hQ : Function.Surjective fun c : R => c • η[Q]) {g : Q ⟶ Q}
    (hg : g ▷ Q ≫ μ[Q] = μ[Q] ≫ g) : ∃ c : R, g = c • 𝟙 Q := by
  obtain ⟨c, hc⟩ := hQ (η[Q] ≫ g)
  refine ⟨c, ?_⟩
  rw [eq_whiskerRight_comp_mul_of_whiskerRight_comp_mul hg, ← hc]
  simp

/-- An endomorphism of a connected monoid object commuting with left multiplication is a scalar. -/
theorem exists_eq_smul_id_of_whiskerLeft_comp_mul
    (hQ : Function.Surjective fun c : R => c • η[Q]) {g : Q ⟶ Q}
    (hg : Q ◁ g ≫ μ[Q] = μ[Q] ≫ g) : ∃ c : R, g = c • 𝟙 Q := by
  obtain ⟨c, hc⟩ := hQ (η[Q] ≫ g)
  refine ⟨c, ?_⟩
  rw [eq_whiskerLeft_comp_mul_of_whiskerLeft_comp_mul hg, ← hc]
  simp

end

/-- Rescaling a monoid object by an invertible scalar does not change whether every morphism
`𝟙_ C ⟶ Q` is a multiple of the unit. -/
theorem surjective_smul_rescale_one_iff {R : Type*} [CommSemiring R] [Linear R C]
    [MonoidalLinear R C] (c : Rˣ) :
    (Function.Surjective fun a : R => a • (h.rescale c).one) ↔
      Function.Surjective fun a : R => a • η[Q] := by
  have : (fun a : R => a • (h.rescale c).one) = (fun a : R => a • η[Q]) ∘ c.mulRight := by
    ext a
    simp [smul_smul]
  rw [this, c.mulRight.surjective.of_comp_iff]

end CategoryTheory.MonObj
