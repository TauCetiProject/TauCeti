/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
public import TauCeti.QuantumGroups.HalfAlgebra.DividedPower
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# Skew derivatives and the positive part of the integral form

Let `A = ℤ[v, v⁻¹]`, and let `U_A^+ ⊆ U⁺` be the positive part of Lusztig's integral form, generated
over `A` by the divided powers `Eᵢ^(n)`. Identify `U⁺` with Lusztig's algebra `f` through
`positiveHalf`, and let `Rᵢ = halfRemoveRight` and `Lᵢ = halfRemove` be its skew derivatives. When
`v` is not a root of unity, `Rᵢ` and `Lᵢ` preserve `U_A^+`.

Every element of `U⁺` is a sum `∑ sₙ Eᵢ^(n)` with `Rᵢ sₙ = 0`. This file shows that the coefficients
of an element of `U_A^+` are in `U_A^+`: the operator `Rᵢ` sends `sₙ₊₁ Eᵢ^(n + 1)` to
`vᵢ^n sₙ₊₁ Eᵢ^(n)`, so it shortens the sum by one term. The same holds for `Lᵢ` and sums
`∑ Eᵢ^(n) sₙ`. The existence of the expansions is not proved here.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_halfRemoveRight_mem_integralFormPositive`,
  `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_halfRemove_mem_integralFormPositive`:
  `Rᵢ` and `Lᵢ` preserve `U_A^+`.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_mem_integralFormPositive_of_sum_mul_mem`,
  `TauCeti.QuantizedEnvelopingAlgebra.positiveHalf_mem_integralFormPositive_of_sum_mul_mem_left`:
  the coefficients of an integral element are integral.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.13.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "χ" => cartanBraiding D (laurentParameter K)
local notation "hχ" => cartanBraiding_symm D (laurentParameter K)
local notation "H" => Half (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "φ" => positiveHalf D (laurentParameter K)

/-- The divided power `θᵢ^(n)` in `f`, in the parameter `vᵢ = v^(dᵢ)`. -/
local notation "θ^(" i ", " n ")" => quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
  (halfGenerator (cartanBraiding D (laurentParameter K))
    (cartanBraiding_symm D (laurentParameter K)) i) n

private theorem positiveHalf_dividedPower_mem (i : ι) (n : ℕ) :
    φ θ^(i, n) ∈ integralFormPositive D K := by
  rw [map_quantumDividedPower, positiveHalf_generator]
  exact quantumDividedPower_e_mem_integralFormPositive i n

private theorem pow_smul_mem {i : ι} {n : ℕ} {x : H} (hx : φ x ∈ integralFormPositive D K) :
    φ ((v ^ D.symmetrizer i) ^ n • x) ∈ integralFormPositive D K := by
  rw [map_smul, ← zpow_natCast]
  exact laurentParameter_pow_zpow_smul_mem _ _ hx

private theorem dividedPower_step (hv : IsGenericQuantumParameter v) (i j : ι) (n : ℕ) :
    φ (halfRemoveRight χ hχ i θ^(j, n)) ∈ integralFormPositive D K ∧
      φ (halfRemove χ hχ i θ^(j, n)) ∈ integralFormPositive D K := by
  rcases eq_or_ne i j with rfl | hij
  · cases n with
    | zero => simp
    | succ n =>
      have hn := quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) (n + 1)
      rw [halfRemoveRight_quantumDividedPower_succ hχ (cartanBraiding_self D v i) hn,
        halfRemove_quantumDividedPower_succ hχ (cartanBraiding_self D v i) hn]
      exact ⟨pow_smul_mem (positiveHalf_dividedPower_mem i n),
        pow_smul_mem (positiveHalf_dividedPower_mem i n)⟩
  · rw [halfRemoveRight_quantumDividedPower_of_ne χ hχ hij,
      halfRemove_quantumDividedPower_of_ne χ hχ hij, map_zero]
    exact ⟨zero_mem _, zero_mem _⟩

/-- The operators `Rᵢ`, `Lᵢ` and the scaling by `χ i` preserve `U_A^+`. -/
private theorem skew_mem (hv : IsGenericQuantumParameter v) (i : ι) {x : H}
    (hx : φ x ∈ integralFormPositive D K) :
    φ (halfScale χ hχ (χ i) x) ∈ integralFormPositive D K ∧
      φ (halfRemoveRight χ hχ i x) ∈ integralFormPositive D K ∧
        φ (halfRemove χ hχ i x) ∈ integralFormPositive D K := by
  suffices h : ∀ u ∈ integralFormPositive D K, ∃ x : H, φ x = u ∧ φ x ∈ integralFormPositive D K ∧
      φ (halfScale χ hχ (χ i) x) ∈ integralFormPositive D K ∧
        φ (halfRemoveRight χ hχ i x) ∈ integralFormPositive D K ∧
          φ (halfRemove χ hχ i x) ∈ integralFormPositive D K by
    obtain ⟨y, hy, h⟩ := h _ hx
    rw [positiveHalf_injective hv.ne_zero hy] at h
    exact h.2
  intro u hu
  refine integralFormPositive_induction (fun j n => ?_) (fun a => ?_) (fun _ _ hx hy => ?_)
    (fun _ _ hx hy => ?_) hu
  · refine ⟨θ^(j, n), by rw [map_quantumDividedPower, positiveHalf_generator],
      positiveHalf_dividedPower_mem j n, ?_, dividedPower_step hv i j n⟩
    rw [halfScale_quantumDividedPower, map_smul, cartanBraiding_apply, ← zpow_natCast, ← zpow_mul]
    exact laurentParameter_pow_zpow_smul_mem _ _ (positiveHalf_dividedPower_mem j n)
  · refine ⟨algebraMap K H (algebraMap ℤ[T;T⁻¹] K a), ?_, ?_, ?_, ?_, ?_⟩
    · rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    · rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      exact Subalgebra.algebraMap_mem _ a
    · rw [AlgHom.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      exact Subalgebra.algebraMap_mem _ a
    · rw [Algebra.algebraMap_eq_smul_one, map_smul, halfRemoveRight_one, smul_zero, map_zero]
      exact zero_mem _
    · rw [Algebra.algebraMap_eq_smul_one, map_smul, SigmaDerivation.map_one, smul_zero, map_zero]
      exact zero_mem _
  · obtain ⟨x, rfl, hx⟩ := hx
    obtain ⟨y, rfl, hy⟩ := hy
    refine ⟨x + y, map_add _ x y, ?_⟩
    simp only [map_add]
    exact ⟨add_mem hx.1 hy.1, add_mem hx.2.1 hy.2.1, add_mem hx.2.2.1 hy.2.2.1,
      add_mem hx.2.2.2 hy.2.2.2⟩
  · obtain ⟨x, rfl, hx, hσx, hRx, hLx⟩ := hx
    obtain ⟨y, rfl, hy, hσy, hRy, hLy⟩ := hy
    refine ⟨x * y, map_mul _ x y, ?_⟩
    rw [halfRemoveRight_mul, SigmaDerivation.leibniz]
    simp only [map_add, map_mul]
    exact ⟨mul_mem hx hy, mul_mem hσx hσy, add_mem (mul_mem hx hRy) (mul_mem hRx hσy),
      add_mem (mul_mem hσx hLy) (mul_mem hLx hy)⟩

/-- **The right skew derivative `Rᵢ` preserves `U_A^+`.** -/
theorem positiveHalf_halfRemoveRight_mem_integralFormPositive (hv : IsGenericQuantumParameter v)
    (i : ι) {x : H} (hx : φ x ∈ integralFormPositive D K) :
    φ (halfRemoveRight χ hχ i x) ∈ integralFormPositive D K :=
  (skew_mem hv i hx).2.1

/-- **The left skew derivative `Lᵢ` preserves `U_A^+`.** -/
theorem positiveHalf_halfRemove_mem_integralFormPositive (hv : IsGenericQuantumParameter v)
    (i : ι) {x : H} (hx : φ x ∈ integralFormPositive D K) :
    φ (halfRemove χ hχ i x) ∈ integralFormPositive D K :=
  (skew_mem hv i hx).2.2

/-- Divide an element of `U_A^+` by a power of `vᵢ`. -/
private theorem mem_of_pow_smul_mem (hv : v ≠ 0) {i : ι} {n : ℕ} {x : H}
    (hx : φ ((v ^ D.symmetrizer i) ^ n • x) ∈ integralFormPositive D K) :
    φ x ∈ integralFormPositive D K := by
  have h := laurentParameter_pow_zpow_smul_mem (K := K) (S := integralFormPositive D K)
    (D.symmetrizer i) (-(n : ℤ)) hx
  rwa [map_smul, smul_smul, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hv)), one_smul] at h

/-- **Coefficients of integral elements are integral.** If `∑_{n < N} sₙ θᵢ^(n)` has image in
`U_A^+` and `Rᵢ sₙ = 0` for every `n < N`, then each `sₙ` has image in `U_A^+`. -/
theorem positiveHalf_mem_integralFormPositive_of_sum_mul_mem (hv : IsGenericQuantumParameter v)
    (i : ι) {N : ℕ} {s : ℕ → H} (hs : ∀ n < N, halfRemoveRight χ hχ i (s n) = 0)
    (h : φ (∑ n ∈ range N, s n * θ^(i, n)) ∈ integralFormPositive D K) {n : ℕ} (hn : n < N) :
    φ (s n) ∈ integralFormPositive D K := by
  induction N generalizing s n with
  | zero => exact absurd hn n.not_lt_zero
  | succ N ih =>
    have key : ∀ m < N, φ (s (m + 1)) ∈ integralFormPositive D K := fun m hm => by
      refine mem_of_pow_smul_mem hv.ne_zero (i := i) (n := m)
        (ih (s := fun m => (v ^ D.symmetrizer i) ^ m • s (m + 1)) (fun m hm => ?_) ?_ hm)
      · rw [map_smul, hs _ (Nat.succ_lt_succ hm), smul_zero]
      · convert positiveHalf_halfRemoveRight_mem_integralFormPositive hv i h using 2
        rw [sum_range_succ', map_add, map_sum, quantumDividedPower_zero, mul_one,
          hs 0 N.succ_pos, add_zero]
        refine sum_congr rfl fun m hm => ?_
        rw [halfRemoveRight_mul, hs _ (Nat.succ_lt_succ (mem_range.1 hm)), zero_mul, add_zero,
          halfRemoveRight_quantumDividedPower_succ hχ (cartanBraiding_self D v i)
            (quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) _),
          mul_smul_comm, smul_mul_assoc]
    cases n with
    | succ n => exact key n (Nat.lt_of_succ_lt_succ hn)
    | zero =>
      rw [sum_range_succ', quantumDividedPower_zero, mul_one, map_add, map_sum] at h
      refine (add_mem_cancel_left (sum_mem fun m hm => ?_)).1 h
      rw [map_mul]
      exact mul_mem (key m (mem_range.1 hm)) (positiveHalf_dividedPower_mem i _)

/-- The mirror of `positiveHalf_mem_integralFormPositive_of_sum_mul_mem`: if
`∑_{n < N} θᵢ^(n) sₙ` has image in `U_A^+` and `Lᵢ sₙ = 0` for every `n < N`, then each `sₙ` has
image in `U_A^+`. -/
theorem positiveHalf_mem_integralFormPositive_of_sum_mul_mem_left
    (hv : IsGenericQuantumParameter v)
    (i : ι) {N : ℕ} {s : ℕ → H} (hs : ∀ n < N, halfRemove χ hχ i (s n) = 0)
    (h : φ (∑ n ∈ range N, θ^(i, n) * s n) ∈ integralFormPositive D K) {n : ℕ} (hn : n < N) :
    φ (s n) ∈ integralFormPositive D K := by
  induction N generalizing s n with
  | zero => exact absurd hn n.not_lt_zero
  | succ N ih =>
    have key : ∀ m < N, φ (s (m + 1)) ∈ integralFormPositive D K := fun m hm => by
      refine mem_of_pow_smul_mem hv.ne_zero (i := i) (n := m)
        (ih (s := fun m => (v ^ D.symmetrizer i) ^ m • s (m + 1)) (fun m hm => ?_) ?_ hm)
      · rw [map_smul, hs _ (Nat.succ_lt_succ hm), smul_zero]
      · convert positiveHalf_halfRemove_mem_integralFormPositive hv i h using 2
        rw [sum_range_succ', map_add, map_sum, quantumDividedPower_zero, one_mul,
          hs 0 N.succ_pos, add_zero]
        refine sum_congr rfl fun m hm => ?_
        rw [SigmaDerivation.leibniz, hs _ (Nat.succ_lt_succ (mem_range.1 hm)), mul_zero, zero_add,
          halfRemove_quantumDividedPower_succ hχ (cartanBraiding_self D v i)
            (quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) _),
          mul_smul_comm, smul_mul_assoc]
    cases n with
    | succ n => exact key n (Nat.lt_of_succ_lt_succ hn)
    | zero =>
      rw [sum_range_succ', quantumDividedPower_zero, one_mul, map_add, map_sum] at h
      refine (add_mem_cancel_left (sum_mem fun m hm => ?_)).1 h
      rw [map_mul]
      exact mul_mem (positiveHalf_dividedPower_mem i _) (key m (mem_range.1 hm))

end QuantizedEnvelopingAlgebra

end TauCeti
