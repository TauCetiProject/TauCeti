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

Let `T` be an endomorphism of a left module over a ring, and let `v (n, j)` be vectors, for `n : ℕ`
and `j : J`, such that `T` kills every `v (0, j)` and sends `v (n + 1, j)` to `c n j • v (n, j)`.
Suppose that `x * c n j = 0` implies `x = 0`. If the vectors `v (0, j)` are linearly independent,
then so are all the vectors `v (n, j)`.

The ring need not be commutative. A relation between the vectors is sent by `T` to a relation with
the coefficients multiplied by `c n j` on the right, so only this one-sided condition is needed.

## Main results

* `TauCeti.linearIndependent_of_lowering`: linear independence of the vectors `v (n, j)`.
-/

public section

namespace TauCeti

variable {R M J : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Linear independence from a lowering operator.** If `T` kills every `v (0, j)`, sends
`v (n + 1, j)` to `c n j • v (n, j)`, where `x * c n j = 0` implies `x = 0`, and the `v (0, j)` are
linearly independent, then the `v (n, j)` are linearly independent. -/
theorem linearIndependent_of_lowering {T : M →ₗ[R] M} {v : ℕ × J → M} {c : ℕ → J → R}
    (hc : ∀ n j, c n j ∈ nonZeroDivisorsRight R) (h0 : ∀ j, T (v (0, j)) = 0)
    (hs : ∀ n j, T (v (n + 1, j)) = c n j • v (n, j))
    (hv : LinearIndependent R fun j => v (0, j)) :
    LinearIndependent R v := by
  rw [linearIndependent_iff']
  -- Induction on a strict bound `N` for the first indices in a relation.
  suffices h : ∀ (N : ℕ) (s : Finset (ℕ × J)) (g : ℕ × J → R), (∀ p ∈ s, p.1 < N) →
      ∑ p ∈ s, g p • v p = 0 → ∀ p ∈ s, g p = 0 from fun s g hg =>
    h (s.sup Prod.fst + 1) s g
      (fun p hp => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)) hg
  intro N
  induction N with
  | zero => exact fun s g hN _ p hp => absurd (hN p hp) (Nat.not_lt_zero _)
  | succ N ih =>
    intro s g hN hg
    -- Applying `T` gives a relation with smaller first indices.
    have hT : ∑ p ∈ s.preimage (Prod.map Nat.succ id)
        (Nat.succ_injective.prodMap Function.injective_id).injOn,
          (g (p.1 + 1, p.2) * c p.1 p.2) • v p = 0 := by
      have h := Finset.sum_preimage (Prod.map Nat.succ id) s
        (Nat.succ_injective.prodMap Function.injective_id).injOn (fun p => g p • T (v p)) ?_
      · refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (h.trans ?_)
        · rw [mul_smul, ← hs]
          rfl
        · simpa only [map_sum, map_smul, map_zero] using congrArg T hg
      · rintro ⟨_ | n, j⟩ _ hn
        · simp [h0]
        · exact absurd ⟨(n, j), rfl⟩ hn
    have hsucc (n : ℕ) (j : J) (hp : (n + 1, j) ∈ s) : g (n + 1, j) = 0 :=
      hc n j _ (ih _ _ (fun p hp => Nat.lt_of_succ_lt_succ (hN _ (Finset.mem_preimage.1 hp))) hT
        (n, j) (Finset.mem_preimage.2 hp))
    -- What remains is a relation between the `v (0, j)`.
    have hzero : ∑ j ∈ s.preimage (Prod.mk 0) (Prod.mk_right_injective 0).injOn,
        g (0, j) • v (0, j) = 0 := by
      refine (Finset.sum_preimage (Prod.mk 0) s _ (fun p => g p • v p) ?_).trans hg
      rintro ⟨_ | n, j⟩ hp hn
      · exact absurd ⟨j, rfl⟩ hn
      · simp [hsucc n j hp]
    rintro ⟨_ | n, j⟩ hp
    · exact linearIndependent_iff'.1 hv _ (fun j => g (0, j)) hzero j (Finset.mem_preimage.2 hp)
    · exact hsucc n j hp

end TauCeti
