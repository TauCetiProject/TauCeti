/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Adjoin.Basic
public import TauCeti.Algebra.OreExtension.Basic

import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Nilpotence of skew derivations on products

Let `δ` be a skew derivation of a `k`-algebra `R` for an algebra endomorphism `σ`, so that
`δ (x y) = σ(x) δ(y) + δ(x) y`, and suppose that `σ` commutes with `δ` up to a scalar `c`:
`σ (δ x) = c δ (σ x)`. If `δ^a` kills every `σ^k x` and `δ^b` kills every `σ^k y`, then
`δ^(a + b)` kills `x y`. Consequently the elements on which `δ` is nilpotent in this uniform sense
form a subalgebra, which is how local nilpotence of a braided adjoint action is proved from its
values on generators.

## Main results

* `TauCeti.SigmaDerivation.iterate_apply_iterate_eq_smul`: `σ^k (δ x) = c^k δ (σ^k x)`.
* `TauCeti.SigmaDerivation.iterate_mul_eq_zero`: `δ^(a + b) (x y) = 0` under the hypotheses above.
* `TauCeti.SigmaDerivation.apply_mem_adjoin`: if `σ` and `δ` map a set `s` into the subalgebra it
  generates, then `δ` preserves that subalgebra.
* `TauCeti.SigmaDerivation.exists_iterate_eq_zero_of_mem_adjoin`: if `δ` is nilpotent, uniformly
  in the powers of `σ`, on every element of `s`, then it is so on the subalgebra `s` generates.
-/

public section

namespace TauCeti

namespace SigmaDerivation

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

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
      rw [iterate_apply_iterate_eq_smul δ hc, TauCeti.iterate_map_smul,
        ← Function.iterate_succ_apply, hz, smul_zero]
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

/-- If `σ` and a skew derivation `δ` map a set `s` into the subalgebra it generates, then `δ`
preserves that subalgebra. -/
theorem apply_mem_adjoin (δ : SigmaDerivation σ) {s : Set R}
    (hσ : ∀ x ∈ s, σ x ∈ Algebra.adjoin k s) (hδ : ∀ x ∈ s, δ x ∈ Algebra.adjoin k s) {x : R}
    (hx : x ∈ Algebra.adjoin k s) : δ x ∈ Algebra.adjoin k s := by
  have hσ' : Algebra.adjoin k s ≤ (Algebra.adjoin k s).comap σ :=
    Algebra.adjoin_le fun y hy => hσ y hy
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hδ y hy
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z hy' _ hy hz =>
    rw [leibniz]
    exact add_mem (mul_mem (hσ' hy') hz) (mul_mem hy ‹_›)

/-- Once `δ^n` kills every `σ^k x`, so does every higher power of `δ`. -/
private theorem iterate_eq_zero_of_le (δ : SigmaDerivation σ) {x : R} {m n : ℕ} (hmn : m ≤ n)
    (hx : ∀ l, δ^[m] (σ^[l] x) = 0) (l : ℕ) : δ^[n] (σ^[l] x) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, Function.iterate_add_apply, hx, iterate_map_zero]

/-- **Local nilpotence on a generated subalgebra.** Let `σ (δ x) = c δ (σ x)` for all `x`. If for
each `x ∈ s` some power of `δ` kills every `σ^k x`, then the same holds for every element of the
subalgebra generated by `s`. -/
theorem exists_iterate_eq_zero_of_mem_adjoin (δ : SigmaDerivation σ) {c : k}
    (hc : ∀ x, σ (δ x) = c • δ (σ x)) {s : Set R}
    (hs : ∀ x ∈ s, ∃ n, ∀ l, δ^[n] (σ^[l] x) = 0) {x : R} (hx : x ∈ Algebra.adjoin k s) :
    ∃ n, ∀ l, δ^[n] (σ^[l] x) = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap r =>
    refine ⟨1, fun l => ?_⟩
    rw [Function.iterate_fixed (σ.commutes r), Function.iterate_one,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_zero]
  | add y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨max m n, fun l => ?_⟩
    rw [iterate_map_add σ, iterate_map_add, iterate_eq_zero_of_le δ (le_max_left m n) hm,
      iterate_eq_zero_of_le δ (le_max_right m n) hn, add_zero]
  | mul y z _ _ hy hz =>
    obtain ⟨m, hm⟩ := hy
    obtain ⟨n, hn⟩ := hz
    refine ⟨m + n, fun l => ?_⟩
    rw [iterate_map_mul σ]
    exact iterate_mul_eq_zero δ hc (fun l' => by rw [← Function.iterate_add_apply]; exact hm _)
      (fun l' => by rw [← Function.iterate_add_apply]; exact hn _)

end SigmaDerivation

end TauCeti
