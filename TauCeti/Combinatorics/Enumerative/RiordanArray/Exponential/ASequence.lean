/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.RiordanArray.ASequence
public import TauCeti.Combinatorics.Enumerative.RiordanArray.Exponential.Group

/-!
# The `A`-sequence of an exponential Riordan array

If `f = t B(f)` for a power series `B = ∑ bⱼ tʲ`, the ordinary Riordan array `(g, f)` satisfies the
recurrence `d_{n+1,k+1} = ∑ⱼ bⱼ d_{n,k+j}`. Conjugation by the factorials turns this into a
recurrence for the exponential Riordan array `[g, f]`, whose coefficients now depend on the column:
`[g, f]_{n+1,k+1} = (n + 1)/(k + 1) ∑ⱼ (k + j choose j) j! bⱼ [g, f]_{n,k+j}`.

## Main results

* `TauCeti.expRiordanArray_succ_succ`: the recurrence when `f = t B(f)`.
* `TauCeti.RiordanGroup.toExpMatrix_succ_succ`: the recurrence for the exponential matrix of an
  element of the Riordan group, with its `A`-sequence `TauCeti.RiordanGroup.aSeries`.

## References

* L. Shapiro, R. Sprugnoli, P. Barry, G.-S. Cheon, T.-X. He, D. Merlini, W. Wang,
  *The Riordan Group and Applications*, Springer, 2022, Corollary 6.2, (6.2.16), p. 137.
-/

public section

open PowerSeries Finset

open scoped Nat

namespace TauCeti

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **The `A`-sequence recurrence of an exponential Riordan array** (Shapiro et al., (6.2.16)): if
`f = t B(f)`, which forces `f(0) = 0`, then
`[g, f]_{n+1,k+1} = (n + 1)/(k + 1) ∑_{j ≤ n} (k + j choose j) j! bⱼ [g, f]_{n,k+j}`, where
`B = ∑ bⱼ tʲ`. -/
theorem expRiordanArray_succ_succ (g B : A⟦X⟧) {f : A⟦X⟧} (hB : f = X * B.subst f) (n k : ℕ) :
    expRiordanArray g f (n + 1) (k + 1) =
      algebraMap ℚ A ((n + 1) / (k + 1)) *
        ∑ j ∈ range (n + 1),
          (k + j).choose j * j ! * coeff j B * expRiordanArray g f n (k + j) := by
  rw [expRiordanArray_apply, ← riordanArray_apply, riordanArray_succ_succ g B hB, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hchoose : ((k + j).choose j * j ! * k ! : ℚ) = (k + j)! := by
    rw [mul_right_comm]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k j
  have hfac : (((n + 1)! : ℚ) / (k + 1)!) =
      (n + 1) / (k + 1) * ((k + j).choose j * j !) * (n ! / (k + j)!) := by
    rw [← hchoose, Nat.factorial_succ, Nat.factorial_succ]
    have := (Nat.choose_pos (Nat.le_add_left j k)).ne'
    push_cast
    field_simp
  rw [expRiordanArray_apply, ← riordanArray_apply, hfac]
  simp only [map_mul, map_natCast]
  ring

/-- The exponential matrix of an element of the Riordan group satisfies the recurrence of its
`A`-sequence (Shapiro et al., (6.2.16)). -/
theorem RiordanGroup.toExpMatrix_succ_succ (x : RiordanGroup A) (n k : ℕ) :
    x.toExpMatrix (n + 1) (k + 1) =
      algebraMap ℚ A ((n + 1) / (k + 1)) *
        ∑ j ∈ range (n + 1),
          (k + j).choose j * j ! * coeff j x.aSeries * x.toExpMatrix n (k + j) := by
  simp only [toExpMatrix_def]
  exact expRiordanArray_succ_succ x.d x.aSeries x.h_eq_X_mul_subst_aSeries n k

end TauCeti
