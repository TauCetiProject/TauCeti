/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module.TensorProduct
import Mathlib.RingTheory.FractionalIdeal.Operations

/-!
# The tensor comparison for completed polynomial modules: checks

The comparison `R[q]^S ⊗[R] M → M[q]^S` sends `1 ⊗ m`, `q ⊗ m` and `(1 - q) ⊗ m` to the images of
the constant vector `m`, of the degree-one vector `m q` and of the affine vector `m - m q`. It is
bijective for the `ℤ`-module `ℤ/2ℤ`, which is not free.

It is not surjective in general, already over `ℤ` and for the set of all positive orders. The
completed vector `∑ P_n • (1 / n!)` over `ℚ` is not in the image, because the numbers `1 / n!` have
no common denominator. Over the free module with basis `e_0, e_1, …`, the completed vector
`∑ P_n • e_n` is not in the image, because no finitely generated submodule contains the whole basis.
-/

public section

open Polynomial PolynomialModule TauCeti.PolyFamilyLimitModule
open scoped TensorProduct Nat

namespace TauCeti.Examples

section Values

variable {R : Type*} [CommRing R] {S : Set ℕ} {M : Type*} [AddCommGroup M] [Module R M] (m : M)

/-- The comparison sends `1 ⊗ m` to the constant vector `m`. -/
example : ofTensorProduct (fun f : cycloIndex R S ↦ (f : R[X])) M (1 ⊗ₜ m) =
    of _ _ (single R 0 m) := by
  simp

/-- The comparison sends `q ⊗ m` to the degree-one vector `m q`. -/
example : ofTensorProduct (fun f : cycloIndex R S ↦ (f : R[X])) M
    (CycloCompletion.fromPoly R S X ⊗ₜ m) = of _ _ (single R 1 m) := by
  rw [ofTensorProduct_tmul, fromPoly_smul, ← _root_.map_smul, ← monomial_one_one_eq_X,
    monomial_smul_single, one_smul]

/-- The comparison sends `(1 - q) ⊗ m` to the affine vector `m - m q`. -/
example : ofTensorProduct (fun f : cycloIndex R S ↦ (f : R[X])) M
    (CycloCompletion.fromPoly R S (1 - X) ⊗ₜ m) = of _ _ (single R 0 m - single R 1 m) := by
  rw [ofTensorProduct_tmul, fromPoly_smul, ← _root_.map_smul, sub_smul, one_smul,
    ← monomial_one_one_eq_X, monomial_smul_single, one_smul]

end Values

/-- The comparison is bijective for the finitely presented `ℤ`-module `ℤ/2ℤ`. -/
example (S : Set ℕ) : Function.Bijective
    (ofTensorProduct (fun f : cycloIndex ℤ S ↦ (f : ℤ[X])) (ZMod 2)) :=
  have := Module.finitePresentation_of_finite ℤ (ZMod 2)
  CycloCompletionModule.ofTensorProduct_bijective ℤ S (ZMod 2)

/-- No finitely generated subgroup of `ℚ` contains `1 / n!` for every `n`. -/
theorem not_exists_fg_forall_inv_factorial_mem :
    ¬ ∃ P : Submodule ℤ ℚ, P.FG ∧ ∀ n : ℕ, (n ! : ℚ)⁻¹ ∈ P := by
  rintro ⟨P, hP, h⟩
  obtain ⟨d, hd, hdP⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors ℤ) hP
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  -- For `n = |d| + 1` the number `d / n!` is not an integer.
  obtain ⟨a, ha⟩ := hdP _ (h (d.natAbs + 1))
  have hfac : ((d.natAbs + 1)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hdvd : ((d.natAbs + 1)! : ℤ) ∣ d := by
    refine ⟨a, ?_⟩
    rw [zsmul_eq_mul, eq_mul_inv_iff_mul_eq₀ hfac, eq_intCast] at ha
    rw [mul_comm]
    exact_mod_cast ha.symm
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hd0) (Int.natCast_dvd.1 hdvd)
  have := Nat.self_le_factorial (d.natAbs + 1)
  lia

/-- The completed vector `∑ P_n • (1 / n!)` over `ℚ` is not in the image of
`ℤ[q]^{n > 0} ⊗ ℚ`. -/
example : ∃ x : CycloCompletionModule ℤ {n | 0 < n} ℚ,
    HasSum (fun n ↦ of _ _ (factorialPoly ℤ n • single ℤ 0 (n ! : ℚ)⁻¹)) x ∧
      x ∉ LinearMap.range (ofTensorProduct (fun f : cycloIndex ℤ {n | 0 < n} ↦ (f : ℤ[X])) ℚ) := by
  obtain ⟨x, hx⟩ := CycloCompletionModule.summable_factorialPoly_smul (S := {n | 0 < n})
    fun n ↦ single ℤ 0 (n ! : ℚ)⁻¹
  exact ⟨x, hx, fun h ↦ not_exists_fg_forall_inv_factorial_mem <|
    (CycloCompletionModule.mem_range_ofTensorProduct_iff_of_hasSum_factorialPoly hx).1 h⟩

/-- The completed vector `∑ P_n • e_n` over the free module with basis `e_0, e_1, …` is not in the
image of `ℤ[q]^{n > 0} ⊗ ⨁ ℤ`. -/
example : ∃ x : CycloCompletionModule ℤ {n | 0 < n} (ℕ →₀ ℤ),
    HasSum (fun n ↦ of _ _ (factorialPoly ℤ n • single ℤ 0 (Finsupp.single n 1))) x ∧
      x ∉ LinearMap.range
        (ofTensorProduct (fun f : cycloIndex ℤ {n | 0 < n} ↦ (f : ℤ[X])) (ℕ →₀ ℤ)) := by
  obtain ⟨x, hx⟩ := CycloCompletionModule.summable_factorialPoly_smul (S := {n | 0 < n})
    fun n ↦ single ℤ 0 (Finsupp.single n (1 : ℤ))
  refine ⟨x, hx, fun h ↦ ?_⟩
  obtain ⟨P, hP, hmem⟩ :=
    (CycloCompletionModule.mem_range_ofTensorProduct_iff_of_hasSum_factorialPoly hx).1 h
  -- A submodule containing the basis is everything, so the free module would have finite rank.
  have htop : P = ⊤ := by
    rw [eq_top_iff, ← (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ)).span_eq, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    simpa using hmem n
  have : Module.Finite ℤ (ℕ →₀ ℤ) := ⟨htop ▸ hP⟩
  exact not_finite_iff_infinite.2 inferInstance
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ)))

end TauCeti.Examples
