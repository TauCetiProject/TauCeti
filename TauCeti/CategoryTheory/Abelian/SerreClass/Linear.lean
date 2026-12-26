/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Serre classes in linear categories

In an `R`-linear abelian category, the objects on which an idempotent ideal of `R` acts by zero
form a Serre class. The semiring `R` need not be commutative.

## Main results

* `IsIdempotentElem.isSerreClass_smul_id_eq_zero`: the objects killed by an idempotent ideal form
  a Serre class.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, §3.3.
-/

public section

open CategoryTheory Limits
open scoped ZeroObject

namespace TauCeti

variable {R A : Type*} [Semiring R] [Category* A] [Abelian A] [Linear R A]

/-- In an `R`-linear abelian category, the objects on which every element of an idempotent ideal
`I` of `R` acts by zero form a Serre class. -/
theorem _root_.IsIdempotentElem.isSerreClass_smul_id_eq_zero {I : Ideal R}
    (hI : IsIdempotentElem I) :
    ObjectProperty.IsSerreClass (fun X : A ↦ ∀ r ∈ I, r • 𝟙 X = 0) where
  exists_zero := ⟨0, isZero_zero A, fun _ _ ↦ (isZero_zero A).eq_of_src _ _⟩
  prop_of_mono f _ hY r hr := zero_of_comp_mono f (by simpa using whisker_eq f (hY r hr))
  prop_of_epi f _ hX r hr := zero_of_epi_comp f (by simpa using eq_whisker (hX r hr) f)
  prop_X₂_of_shortExact {S} hS h₁ h₃ r hr := by
    rw [← hI.eq] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb ↦ ?_) fun x y hx hy ↦ by
      rw [add_smul, hx, hy, add_zero]
    have := hS.mono_f
    have hg : (b • 𝟙 S.X₂) ≫ S.g = 0 := by simpa using whisker_eq S.g (h₃ b hb)
    have hf : a • S.f = 0 := by simpa using eq_whisker (h₁ a ha) S.f
    rw [mul_smul, ← hS.exact.lift_f _ hg, ← Linear.comp_smul, hf, comp_zero]

end TauCeti
