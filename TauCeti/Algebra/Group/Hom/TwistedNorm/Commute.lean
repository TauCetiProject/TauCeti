/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic

/-!
# Twisted norms of elements with commuting iterates

Let `τ : M →* M` be an endomorphism of a monoid and write `N_n(δ) = δ * τ δ * ⋯ * τ^(n - 1) δ`
for the twisted norm `MonoidHom.twistedNorm τ n δ`. This file records what commutation between
the iterates `τ^i δ` gives.

## Main results

* `MonoidHom.twistedNorm_succ'`: the recurrence `N_(n + 1)(δ) = N_n(δ) * τ^n δ` at the last
  factor.
* `MonoidHom.commute_twistedNorm_right`: an element commuting with `τ^i δ` for all `i < n`
  commutes with `N_n(δ)`.
* `MonoidHom.twistedNorm_mul_of_commute`: `N_n(δ * ε) = N_n(δ) * N_n(ε)` when `τ^i δ` commutes
  with `τ^j ε` for all `j < i < n`.
* `MonoidHom.apply_twistedNorm`: in a group, `τ (N_n(δ)) = δ⁻¹ * N_n(δ) * τ^n δ`.
* `MonoidHom.apply_twistedNorm_eq_self`: in a group, `τ` fixes `N_n(δ)` when `τ^n δ = δ` and `δ`
  commutes with its iterates `τ^i δ`, `i < n`.

The last statement is how fixed points of an endomorphism are produced from an orbit of pairwise
commuting subgroups: the twisted norm of an element of one of them, taken over the length of the
orbit, is fixed.
-/

public section

namespace MonoidHom

variable {M : Type*} [Monoid M]

/-- The twisted norm satisfies the recurrence `N_(n + 1)(δ) = N_n(δ) * τ^n δ` at its last
factor. -/
theorem twistedNorm_succ' (τ : M →* M) (n : ℕ) (δ : M) :
    τ.twistedNorm (n + 1) δ = τ.twistedNorm n δ * (⇑τ)^[n] δ := by
  simp only [twistedNorm_eq_list_prod_iterate, List.prod_range_succ]

/-- An element commuting with the iterates `τ^i δ`, `i < n`, commutes with the twisted norm
`N_n(δ)`. -/
theorem commute_twistedNorm_right (τ : M →* M) {n : ℕ} {x δ : M}
    (h : ∀ i < n, Commute x ((⇑τ)^[i] δ)) : Commute x (τ.twistedNorm n δ) := by
  rw [twistedNorm_eq_list_prod_iterate]
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  exact h i (List.mem_range.mp hi)

/-- The twisted norm is multiplicative on a pair of elements whose iterates commute:
`N_n(δ * ε) = N_n(δ) * N_n(ε)` when `τ^i δ` commutes with `τ^j ε` for all `j < i < n`. -/
theorem twistedNorm_mul_of_commute (τ : M →* M) {n : ℕ} {δ ε : M}
    (h : ∀ i < n, ∀ j < i, Commute ((⇑τ)^[i] δ) ((⇑τ)^[j] ε)) :
    τ.twistedNorm n (δ * ε) = τ.twistedNorm n δ * τ.twistedNorm n ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hε : Commute ε (τ (τ.twistedNorm n δ)) := by
      rw [map_twistedNorm τ (fun _ => rfl)]
      exact commute_twistedNorm_right τ fun i hi => by
        simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
          (h (i + 1) (Nat.succ_lt_succ hi) 0 (Nat.succ_pos i)).symm
    rw [twistedNorm_succ, twistedNorm_succ, twistedNorm_succ,
      ih fun i hi j hj => h i (Nat.lt_succ_of_lt hi) j hj, map_mul, mul_assoc δ, mul_assoc δ,
      ← mul_assoc ε, hε.eq, mul_assoc]

variable {G : Type*} [Group G]

/-- An endomorphism `τ` of a group moves the twisted norm `N_n(δ)` to
`δ⁻¹ * N_n(δ) * τ^n δ`. -/
theorem apply_twistedNorm (τ : G →* G) (n : ℕ) (δ : G) :
    τ (τ.twistedNorm n δ) = δ⁻¹ * τ.twistedNorm n δ * (⇑τ)^[n] δ := by
  rw [mul_assoc, ← twistedNorm_succ', twistedNorm_succ, inv_mul_cancel_left]

/-- If `τ^n δ = δ` and `δ` commutes with its iterates `τ^i δ` for `i < n`, then `τ` fixes the
twisted norm `N_n(δ)`. -/
theorem apply_twistedNorm_eq_self (τ : G →* G) {n : ℕ} {δ : G} (hδ : (⇑τ)^[n] δ = δ)
    (hcomm : ∀ i < n, Commute δ ((⇑τ)^[i] δ)) :
    τ (τ.twistedNorm n δ) = τ.twistedNorm n δ := by
  rw [apply_twistedNorm, hδ, mul_assoc, ← (commute_twistedNorm_right τ hcomm).eq,
    inv_mul_cancel_left]

end MonoidHom
