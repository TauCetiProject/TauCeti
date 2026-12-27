/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Computability.AutomaticSequence.UniformMorphism
import Mathlib.Algebra.CharP.Two
import TauCeti.Data.Nat.Digits

/-!
# The Thue–Morse sequence

The parity of the binary digit sum gives an automatic word that is not eventually periodic.
Its two kernel states are the word and its complement. The transitions between them are also
the even and odd coefficient identities used to compute its generating series over `𝔽₂`.

## References

* J. Byszewski, J. Konieczny, *Automatic sequences and generalised polynomials*, §1.
* G. Christol, T. Kamae, M. Mendès France, G. Rauzy, *Suites algébriques, automates et
  substitutions*, Bull. Soc. Math. France 108 (1980), §§2–3.
-/

public section

namespace TauCeti

/-- The Thue–Morse sequence, starting at index zero, is the parity of the binary digit sum. -/
def thueMorse (n : ℕ) : ZMod 2 := (Nat.digits 2 n).sum

theorem thueMorse_def (n : ℕ) : thueMorse n = ((Nat.digits 2 n).sum : ZMod 2) := (rfl)

@[simp]
theorem thueMorse_zero : thueMorse 0 = 0 := by simp [thueMorse_def]

/-- Thue–Morse is a fixed point of the substitution `0 ↦ 01`, `1 ↦ 10`. -/
theorem isUniformFixedPoint_thueMorse :
    IsUniformFixedPoint (fun (x : ZMod 2) (r : Fin 2) ↦ x + (r : ℕ)) thueMorse := by
  rw [isUniformFixedPoint_iff]
  intro n r
  rw [thueMorse_def, add_comm, Nat.sum_digits_add_mul r.isLt]
  simp [thueMorse_def, add_comm]

@[simp]
theorem thueMorse_two_mul (n : ℕ) : thueMorse (2 * n) = thueMorse n := by
  simpa using isUniformFixedPoint_thueMorse.apply_mul n

@[simp]
theorem thueMorse_two_mul_add_one (n : ℕ) :
    thueMorse (2 * n + 1) = 1 + thueMorse n := by
  simpa [add_comm] using isUniformFixedPoint_thueMorse.apply_mul_add_of_lt n one_lt_two

@[simp]
theorem thueMorse_one : thueMorse 1 = 1 := by
  simpa using thueMorse_two_mul_add_one 0

@[simp]
theorem thueMorse_two_pow (j : ℕ) : thueMorse (2 ^ j) = 1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', thueMorse_two_mul, ih]

/-- The binary kernel consists of the sequence and its complement. -/
theorem kernel_thueMorse : kernel 2 thueMorse = {thueMorse, 1 + thueMorse} := by
  apply Set.Subset.antisymm
  · apply kernel_subset_of_mem_of_forall (by simp)
    intro b hb d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    obtain rfl | rfl := hb <;> obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    all_goals simp [funext_iff, CharTwo.add_cancel_left]
  · refine Set.insert_subset (self_mem_kernel ..) (Set.singleton_subset_iff.mpr ?_)
    have h : 1 + thueMorse = fun n ↦ thueMorse (2 * n + 1) := by ext; simp
    rw [h]
    exact apply_mul_add_mem_kernel one_lt_two

/-- The binary kernel of Thue–Morse has exactly two states. -/
@[simp]
theorem ncard_kernel_thueMorse : (kernel 2 thueMorse).ncard = 2 := by
  rw [kernel_thueMorse, Set.ncard_pair]
  intro h
  simpa using congrFun h 0

/-- The Thue–Morse word is binary automatic. -/
theorem isAutomatic_thueMorse : IsAutomatic 2 thueMorse :=
  isUniformFixedPoint_thueMorse.isAutomatic le_rfl

/-- Thue–Morse admits no positive period on any tail. -/
theorem not_exists_periodic_tail_thueMorse :
    ¬∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → thueMorse (n + p) = thueMorse n := by
  rintro ⟨N, p, hp, h⟩
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' p
    · -- Restricting to even indices halves an even period.
      apply ih q (by omega) (by omega)
      intro n hn
      simpa only [← mul_add, thueMorse_two_mul] using h (2 * n) (by omega)
    · -- An odd period equates adjacent letters on a tail.
      have heq (n : ℕ) (hn : N ≤ n) : thueMorse (n + 1) = thueMorse n := by
        have h₀ := h (2 * (n + 1)) (by omega)
        have h₁ := h (2 * n + 1) (by omega)
        rw [show 2 * (n + 1) + (2 * q + 1) = 2 * (n + q + 1) + 1 by omega,
          thueMorse_two_mul_add_one, thueMorse_two_mul] at h₀
        rw [show 2 * n + 1 + (2 * q + 1) = 2 * (n + q + 1) by omega,
          thueMorse_two_mul, thueMorse_two_mul_add_one] at h₁
        rw [← h₀, h₁, CharTwo.add_cancel_left]
      simpa using heq (2 * N) (by omega)

/-- The first eight letters are `01101001`. -/
example : (List.range 8).map thueMorse = [0, 1, 1, 0, 1, 0, 0, 1] := by
  decide

/-- The initial letter picks out Thue–Morse among the fixed points. -/
example {s : ℕ → ZMod 2}
    (hs : IsUniformFixedPoint (fun (x : ZMod 2) (r : Fin 2) ↦ x + (r : ℕ)) s)
    (h0 : s 0 = 0) : IsAutomatic 2 s ∧ s = thueMorse :=
  ⟨hs.isAutomatic le_rfl,
    hs.eq_of_apply_zero_eq le_rfl isUniformFixedPoint_thueMorse (by simp [h0])⟩

/-- The fixed point starting at one is automatic too. -/
example : IsAutomatic 2 (1 + thueMorse) := isAutomatic_thueMorse.map (1 + ·)

end TauCeti
