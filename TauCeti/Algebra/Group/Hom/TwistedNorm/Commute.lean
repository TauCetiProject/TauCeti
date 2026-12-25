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

* `MonoidHom.commute_twistedNorm_right`: an element commuting with `τ^i δ` for all `i < n`
  commutes with `N_n(δ)`.
* `MonoidHom.twistedNorm_mul_of_commute`: `N_n(δ * ε) = N_n(δ) * N_n(ε)` when `τ^i δ` commutes
  with `τ^j ε` for all `j < i < n`.
* `MonoidHom.apply_twistedNorm_eq_self`: `τ` fixes `N_n(δ)` when `τ^n δ = δ` and `δ` commutes
  with its iterates `τ^i δ`, `i < n`.
* `MonoidHom.exists_mul_pow_mul_inv_apply_eq_twistedNorm`: in a commutative group, `δ ^ n` and
  `N_n(δ)` are `τ`-conjugate.

The third statement is how fixed points of an endomorphism are produced from an orbit of pairwise
commuting subgroups: the twisted norm of an element of one of them, taken over the length of the
orbit, is fixed.
-/

public section

namespace MonoidHom

variable {M : Type*} [Monoid M]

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

/-- If `τ^n δ = δ` and `δ` commutes with its iterates `τ^i δ` for `i < n`, then `τ` fixes the
twisted norm `N_n(δ)`. -/
theorem apply_twistedNorm_eq_self (τ : M →* M) {n : ℕ} {δ : M} (hδ : (⇑τ)^[n] δ = δ)
    (hcomm : ∀ i < n, Commute δ ((⇑τ)^[i] δ)) :
    τ (τ.twistedNorm n δ) = τ.twistedNorm n δ := by
  cases n with
  | zero => simp
  | succ n =>
    -- `δ` commutes with `τ (N_n(δ))`, the product of the iterates `τ^i δ` with `0 < i ≤ n`.
    have h : Commute δ (τ (τ.twistedNorm n δ)) := by
      rw [map_twistedNorm τ (fun _ => rfl)]
      exact commute_twistedNorm_right τ fun i hi => by
        simpa only [Function.iterate_succ_apply] using hcomm (i + 1) (Nat.succ_lt_succ hi)
    calc τ (τ.twistedNorm (n + 1) δ) = τ (τ.twistedNorm n δ) * (⇑τ)^[n + 1] δ := by
          rw [twistedNorm_succ', map_mul, Function.iterate_succ_apply']
      _ = τ.twistedNorm (n + 1) δ := by rw [hδ, ← h.eq, twistedNorm_succ]

/-- In a commutative group the power `δ ^ n` and the twisted norm `N_n(δ)` are `τ`-conjugate: they
differ by an element of the form `y * (τ y)⁻¹`. -/
theorem exists_mul_pow_mul_inv_apply_eq_twistedNorm {G : Type*} [CommGroup G] (τ : G →* G) (n : ℕ)
    (δ : G) : ∃ y, y * δ ^ n * (τ y)⁻¹ = τ.twistedNorm n δ := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨y * (τ.twistedNorm n δ)⁻¹, ?_⟩
    rw [twistedNorm_succ, pow_succ, map_mul, map_inv, mul_inv, inv_inv]
    calc _ = y * δ ^ n * (τ y)⁻¹ * (τ.twistedNorm n δ)⁻¹ * (δ * τ (τ.twistedNorm n δ)) := by
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = _ := by rw [hy, mul_inv_cancel, one_mul]

end MonoidHom
