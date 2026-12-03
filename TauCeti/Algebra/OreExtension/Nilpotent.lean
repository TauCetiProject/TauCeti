/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Basic

/-!
# Nilpotence of skew derivations on products

Let `δ` be a skew derivation of a `k`-algebra `R` for an algebra endomorphism `σ`, so that
`δ (x y) = σ(x) δ(y) + δ(x) y`, and suppose that `σ` commutes with `δ` up to a scalar `c`:
`σ (δ x) = c δ (σ x)`. If `δ^a` kills every `σ^k x` and `δ^b` kills every `σ^k y`, then
`δ^(a + b)` kills `x y`. Consequently the elements on which `δ` is nilpotent in this uniform sense
form a subalgebra, which is how local nilpotence of a braided adjoint action is proved from its
values on generators.

## Main results

* `TauCeti.SigmaDerivation.iterate_map_smul`: iterates of a skew derivation commute with scalars.
* `TauCeti.SigmaDerivation.iterate_apply_iterate_eq_smul`: `σ^k (δ x) = c^k δ (σ^k x)`.
* `TauCeti.SigmaDerivation.iterate_mul_eq_zero`: `δ^(a + b) (x y) = 0` under the hypotheses above.
-/

public section

namespace TauCeti

namespace SigmaDerivation

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

/-- Iterates of a skew derivation commute with scalars. -/
theorem iterate_map_smul (δ : SigmaDerivation σ) (n : ℕ) (c : k) (x : R) :
    δ^[n] (c • x) = c • δ^[n] x := by
  rw [← coe_toLinearMap, ← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate]

/-- If `σ (δ x) = c δ (σ x)` for all `x`, then `σ^k (δ x) = c^k δ (σ^k x)`. -/
theorem iterate_apply_iterate_eq_smul (δ : SigmaDerivation σ) {c : k}
    (hc : ∀ x, σ (δ x) = c • δ (σ x)) (n : ℕ) (x : R) :
    σ^[n] (δ x) = c ^ n • δ (σ^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, hc, smul_smul, pow_succ,
      Function.iterate_succ_apply']

/-- The induction behind `iterate_mul_eq_zero`, on the total order `n = a + b`. -/
private theorem iterate_mul_eq_zero_aux (δ : SigmaDerivation σ) {c : k}
    (hc : ∀ x, σ (δ x) = c • δ (σ x)) (n : ℕ) :
    ∀ a b (x y : R), a + b = n → (∀ k, δ^[a] (σ^[k] x) = 0) → (∀ k, δ^[b] (σ^[k] y) = 0) →
      δ^[n] (x * y) = 0 := by
  -- `δ` lowers the nilpotency order, and `σ` keeps it.
  have hδ : ∀ a (z : R), (∀ k, δ^[a + 1] (σ^[k] z) = 0) → ∀ k, δ^[a] (σ^[k] (δ z)) = 0 :=
    fun a z hz k => by
      rw [iterate_apply_iterate_eq_smul δ hc, iterate_map_smul, ← Function.iterate_succ_apply,
        hz, smul_zero]
  have hσ : ∀ a (z : R), (∀ k, δ^[a] (σ^[k] z) = 0) → ∀ k, δ^[a] (σ^[k] (σ z)) = 0 :=
    fun a z hz k => by rw [← Function.iterate_succ_apply]; exact hz (k + 1)
  induction n with
  | zero =>
    intro a b x y hab hx _
    obtain ⟨rfl, -⟩ : a = 0 ∧ b = 0 := by omega
    have h0 : x = 0 := by simpa using hx 0
    simp [h0]
  | succ n ih =>
    intro a b x y hab hx hy
    rcases a with _ | a
    · have h0 : x = 0 := by simpa using hx 0
      simp [h0]
    rcases b with _ | b
    · have h0 : y = 0 := by simpa using hy 0
      simp [h0]
    rw [Function.iterate_succ_apply, leibniz, iterate_map_add,
      ih (a + 1) b _ _ (by omega) (hσ _ x hx) (hδ b y hy),
      ih a (b + 1) _ _ (by omega) (hδ a x hx) hy, add_zero]

/-- **Nilpotence of a skew derivation on products.** Let `σ (δ x) = c δ (σ x)` for all `x`. If
`δ^a` kills every `σ^k x` and `δ^b` kills every `σ^k y`, then `δ^(a + b)` kills `x y`. -/
theorem iterate_mul_eq_zero (δ : SigmaDerivation σ) {c : k} (hc : ∀ x, σ (δ x) = c • δ (σ x))
    {a b : ℕ} {x y : R} (hx : ∀ k, δ^[a] (σ^[k] x) = 0) (hy : ∀ k, δ^[b] (σ^[k] y) = 0) :
    δ^[a + b] (x * y) = 0 :=
  iterate_mul_eq_zero_aux δ hc (a + b) a b x y rfl hx hy

end SigmaDerivation

end TauCeti
