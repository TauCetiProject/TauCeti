/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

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
  -- It suffices to treat the vectors with first index less than `N`, by induction on `N`.
  suffices h : ∀ N : ℕ, LinearIndepOn R v {p | p.1 < N} from
    linearIndepOn_univ_iff.1 <| (linearIndepOn_iUnion_of_directed
      (Monotone.directed_le fun _ _ hmn _ hp => lt_of_lt_of_le hp hmn) h).mono
        fun p _ => Set.mem_iUnion.2 ⟨p.1 + 1, Nat.lt_succ_self _⟩
  intro N
  induction N with
  | zero => exact (linearIndepOn_empty R v).mono fun p hp => absurd hp (Nat.not_lt_zero _)
  | succ N ih =>
    -- `T` sends the vectors with positive first index to right-regular multiples of earlier ones.
    have hT : (T ∘ v) ∘ Prod.map Nat.succ id = fun p => c p.1 p.2 • v p :=
      funext fun p => hs p.1 p.2
    have ht : LinearIndepOn R (T ∘ v) (Prod.map Nat.succ id '' {p : ℕ × J | p.1 < N}) := by
      refine LinearIndepOn.image_of_comp _ _ ?_
      rw [hT]
      exact LinearIndependent.smul_of_isRightRegular ih (w := fun p => c p.val.1 p.val.2)
        fun _ => isRightRegular_iff_mem_nonZeroDivisorsRight.2 (hc _ _)
    -- The span of those vectors meets the kernel of `T` trivially, and `T` kills the `v (0, j)`.
    have hdisj : Disjoint (Submodule.span R (v '' Set.range (Prod.mk 0)))
        (Submodule.span R (v '' (Prod.map Nat.succ id '' {p : ℕ × J | p.1 < N}))) := by
      rw [Set.image_eq_range v (Prod.map Nat.succ id '' _)]
      refine ((Submodule.range_ker_disjoint ht).mono_right (Submodule.span_le.2 ?_)).symm
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact h0 j
    refine (((linearIndepOn_range_iff (Prod.mk_right_injective 0) v).2 hv).union
      (ht.of_comp T) hdisj).mono ?_
    rintro ⟨_ | n, j⟩ hp
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨(n, j), Nat.lt_of_succ_lt_succ hp, rfl⟩

end TauCeti
