/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Linear independence from a lowering operator

Let `T` be an endomorphism of a module and `v (n, j)` vectors, for `n : ℕ` and `j : J`, such that
`T` kills every `v (0, j)` and sends `v (n + 1, j)` to a multiple of `v (n, j)` by a scalar `c n j`
that is not a zero divisor. If the vectors `v (0, j)` are linearly independent, then so are all the
vectors `v (n, j)`.

## Main results

* `TauCeti.linearIndependent_of_lowering`: linear independence of the vectors `v (n, j)`.
-/

public section

namespace TauCeti

variable {R M J : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Linear independence from a lowering operator.** If `T` kills every `v (0, j)`, sends
`v (n + 1, j)` to `c n j • v (n, j)` where `c n j` is not a zero divisor, and the `v (0, j)` are
linearly independent, then the `v (n, j)` are linearly independent. -/
theorem linearIndependent_of_lowering {T : M →ₗ[R] M} {v : ℕ × J → M} {c : ℕ → J → R}
    (hc : ∀ n j, c n j ∈ nonZeroDivisors R) (h0 : ∀ j, T (v (0, j)) = 0)
    (hs : ∀ n j, T (v (n + 1, j)) = c n j • v (n, j))
    (hv : LinearIndependent R fun j => v (0, j)) :
    LinearIndependent R v := by
  classical
  have hT (m n : ℕ) (j : J) :
      (T ^ m) (v (m + n, j)) = (∏ k ∈ Finset.range m, c (n + k) j) • v (n, j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, show m + 1 + n = m + n + 1 by omega, hs, map_smul, ih,
        smul_smul, Finset.prod_range_succ, mul_comm, add_comm n m]
  have hT0 (m n : ℕ) (j : J) (h : n < m) : (T ^ m) (v (n, j)) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 := hT n 0 j
    rw [add_zero] at h1
    rw [show n + k + 1 = (k + 1) + n by omega, pow_add, mul_apply_eq_comp, h1, map_smul, pow_succ,
      mul_apply_eq_comp, h0, map_zero, smul_zero]
  rw [linearIndependent_iff']
  intro s g hg
  obtain ⟨N, hN⟩ : ∃ N, ∀ p ∈ s, p.1 < N :=
    ⟨s.sup Prod.fst + 1, fun p hp => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)⟩
  suffices h : ∀ m ≤ N, ∀ p ∈ s, N - m ≤ p.1 → g p = 0 from fun p hp => h N le_rfl p hp (by omega)
  intro m
  induction m with
  | zero => exact fun _ p hp h => absurd (hN p hp) (by omega)
  | succ m ih =>
    intro hm p hp hle
    rcases hle.lt_or_eq with hlt | heq
    · exact ih (by omega) p hp (by omega)
    have hli : LinearIndependent R fun p : {p : ℕ × J // p.1 = N - (m + 1)} => v (0, p.val.2) :=
      hv.comp (fun p : {p : ℕ × J // p.1 = N - (m + 1)} => p.val.2) fun a b hab =>
        Subtype.ext (Prod.ext (a.property.trans b.property.symm) hab)
    let C (j : J) : R := ∏ k ∈ Finset.range (N - (m + 1)), c (0 + k) j
    have hsum : ∑ q ∈ s.subtype (fun p => p.1 = N - (m + 1)),
        (g q.val * C q.val.2) • v (0, q.val.2) = 0 := by
      have h := congrArg (T ^ (N - (m + 1))) hg
      rw [map_sum, map_zero] at h
      rw [Finset.sum_subtype_eq_sum_filter (s := s) (p := fun p => p.1 = N - (m + 1))
        (f := fun q => (g q * C q.2) • v (0, q.2)), Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      rintro ⟨n, j⟩ hq
      dsimp only
      rw [map_smul]
      rcases lt_trichotomy n (N - (m + 1)) with h1 | h1 | h1
      · rw [ite_eq_right h1.ne, hT0 _ _ j h1, smul_zero]
      · have h2 := hT (N - (m + 1)) 0 j
        rw [add_zero, ← h1] at h2
        rw [ite_eq_left h1, ← h1, h2, smul_smul]
        simp only [C, h1]
      · rw [ite_eq_right h1.ne', ih (by omega) (n, j) hq (by dsimp only; omega), zero_smul]
    have h := linearIndependent_iff'.1 hli _ (fun q => g q.val * C q.val.2) hsum ⟨p, heq.symm⟩
      (Finset.mem_subtype.2 hp)
    exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (prod_mem fun k _ => hc _ _)).1 h

end TauCeti
