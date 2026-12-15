/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Regular
public import TauCeti.LinearAlgebra.SesquilinearForm.LaurentSpecialization
public import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Basic

/-!
# Specialization can enlarge both radicals

The sesquilinear pairing `b(x, y) = invert(x) * (1 - q) * y` on `ℤ[q, q⁻¹]` has trivial left
and right radicals. Its specialization at `q = 1` is zero on the specialized modules, so both
radicals become the whole module. In particular, specializing the original radicals gives
strictly smaller submodules than taking the radicals after specializing the pairing.

This example uses the actual base change of a sesquilinear pairing, rather than just evaluating
its matrix. The two radicals are submodules over the Laurent ring even though the first
argument is semilinear for `LaurentPolynomial.invert`.

## References

Dancso--Licata, *Koszul algebras and flow lattices*, Section 3.1, for the distinction between
left and right radicals and the warning about specialization.
-/

public section

namespace TauCeti.NumericalQuotientExamples

open LaurentPolynomial

/-- The sesquilinear pairing `b(x, y) = invert(x) * (1 - q) * y` over the integral Laurent ring. -/
noncomputable def laurentPairing :
    ℤ[T;T⁻¹] →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom] ℤ[T;T⁻¹] →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  ((1 - T 1 : ℤ[T;T⁻¹]) • LinearMap.mul ℤ[T;T⁻¹] ℤ[T;T⁻¹]).comp
    (invert (R := ℤ)).toRingEquiv.toRingHom.toSemilinearMap

@[simp]
theorem laurentPairing_apply (x y : ℤ[T;T⁻¹]) :
    laurentPairing x y = invert x * (1 - T 1) * y := by
  simp only [laurentPairing, LinearMap.comp_apply, LinearMap.smul_apply,
    invert_toSemilinearMap_apply, LinearMap.mul_apply', smul_eq_mul]
  ring

/-- The left radical of `invert(x) * (1 - q) * y` is zero. -/
@[simp]
theorem leftRadical_laurentPairing : leftRadical laurentPairing = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  have h := (mem_leftRadical_iff _ x).mp hx 1
  simp only [laurentPairing_apply, mul_one] at h
  have hreg : IsRegular (1 - T 1 : ℤ[T;T⁻¹]) := by
    simpa using (isRegular_T_sub_T (R := ℤ) (m := 0) (n := 1) (by decide))
  have hinv : invert x = 0 := hreg.right.mul_right_eq_zero_iff.mp h
  exact (invert (R := ℤ)).injective (by simpa using hinv)

/-- The right radical of `invert(x) * (1 - q) * y` is zero. -/
@[simp]
theorem rightRadical_laurentPairing : rightRadical laurentPairing = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_
  have h := (mem_rightRadical_iff _ y).mp hy 1
  simp only [laurentPairing_apply, map_one, one_mul] at h
  have hreg : IsRegular (1 - T 1 : ℤ[T;T⁻¹]) := by
    simpa using (isRegular_T_sub_T (R := ℤ) (m := 0) (n := 1) (by decide))
  exact hreg.left.mul_left_eq_zero_iff.mp h

/-- After base change at `q = 1`, the pairing is identically zero. -/
@[simp]
theorem laurentSpecialize_laurentPairing :
    laurentPairing.laurentSpecialize (ε₁ := (1 : ℤˣ)) (ε₂ := (1 : ℤˣ)) (by simp) = 0 := by
  apply LinearMap.ext₂
  intro x y
  obtain ⟨x, rfl⟩ := LaurentSpecialization.mk_surjective (1 : ℤˣ) x
  obtain ⟨y, rfl⟩ := LaurentSpecialization.mk_surjective (1 : ℤˣ) y
  rw [LinearMap.laurentSpecialize_mk_mk, laurentPairing_apply]
  simp

private theorem specialization_mk_one_ne_zero :
    LaurentSpecialization.mk (1 : ℤˣ) (1 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro hz
  have heval := congrArg
    (LaurentSpecialization.lift (1 : ℤˣ) (laurentEval (1 : ℤˣ)).toLinearMap
      (by intro x; simp [smul_eq_mul])) hz
  simp at heval

/-- Specializing the left radical gives a strictly smaller submodule than the left radical of
the specialized pairing. -/
theorem map_leftRadical_laurentPairing_lt :
    ((leftRadical laurentPairing).restrictScalars ℤ).map
        ((LaurentSpecialization.mk (1 : ℤˣ)).restrictScalars ℤ) <
      leftRadical (laurentPairing.laurentSpecialize
        (ε₁ := (1 : ℤˣ)) (ε₂ := (1 : ℤˣ)) (by simp)) := by
  rw [leftRadical_laurentPairing, Submodule.restrictScalars_bot, Submodule.map_bot,
    laurentSpecialize_laurentPairing, leftRadical_zero]
  refine lt_of_le_of_ne bot_le ?_
  intro h
  apply specialization_mk_one_ne_zero
  have hmem : LaurentSpecialization.mk (1 : ℤˣ) (1 : ℤ[T;T⁻¹]) ∈
      (⊥ : Submodule ℤ _) := h.symm ▸ Submodule.mem_top
  simpa using hmem

/-- Specializing the right radical gives a strictly smaller submodule than the right radical of
the specialized pairing. -/
theorem map_rightRadical_laurentPairing_lt :
    ((rightRadical laurentPairing).restrictScalars ℤ).map
        ((LaurentSpecialization.mk (1 : ℤˣ)).restrictScalars ℤ) <
      rightRadical (laurentPairing.laurentSpecialize
        (ε₁ := (1 : ℤˣ)) (ε₂ := (1 : ℤˣ)) (by simp)) := by
  rw [rightRadical_laurentPairing, Submodule.restrictScalars_bot, Submodule.map_bot,
    laurentSpecialize_laurentPairing, rightRadical_zero]
  refine lt_of_le_of_ne bot_le ?_
  intro h
  apply specialization_mk_one_ne_zero
  have hmem : LaurentSpecialization.mk (1 : ℤˣ) (1 : ℤ[T;T⁻¹]) ∈
      (⊥ : Submodule ℤ _) := h.symm ▸ Submodule.mem_top
  simpa using hmem

end TauCeti.NumericalQuotientExamples
