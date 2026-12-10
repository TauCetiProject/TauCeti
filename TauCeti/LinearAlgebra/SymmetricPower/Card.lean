/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Basis
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Data.Nat.Choose.Bounds

/-!
# Counting coordinates of products of symmetric powers

If the coordinate space `I → R` of a finite type `I` is linearly equivalent to a symmetric power
`Sym[R]^d M` of a free module `M` of rank `k`, then `I` has `k.multichoose d` elements. For a
product of such coordinate types with degrees `a v`, the number of coordinates is
`∏ v, k.multichoose (a v)`; when only the places of a finite set `S` have nonzero degree and every
degree satisfies `a v + 1 ≤ b ^ 2`, it is at most `b ^ (2 (k - 1) #S)`.

## Main results

* `SymmetricPower.card_eq_multichoose_of_linearEquiv`: `#I = k.multichoose d`.
* `SymmetricPower.card_pi_eq_prod_multichoose`: `#(∀ v, I v) = ∏ v, k.multichoose (a v)`.
* `SymmetricPower.card_pi_le_pow`: `#(∀ v, I v) ≤ b ^ (2 (k - 1) #S)`.

These counts bound the number of coordinates of a product of local Bessel systems whose local
spaces are symmetric powers of the standard module, as in `New.Data.card_besselCoord_le_pow` in
`grh/src/New/Spanning/Unfolding/FillingAdmissible.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1` (Apache 2.0).
-/

public section

open scoped TensorProduct

namespace SymmetricPower

variable {R M : Type*} [CommSemiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]
  [Module.Free R M]

/-- If `I → R` is linearly equivalent to `Sym[R]^d M` for a free module `M`, then `I` has
`(finrank R M).multichoose d` elements. -/
theorem card_eq_multichoose_of_linearEquiv {I : Type*} [Fintype I] {d : ℕ}
    (e : (I → R) ≃ₗ[R] Sym[R]^d M) : Fintype.card I = (Module.finrank R M).multichoose d := by
  rw [← Module.finrank_fintype_fun_eq_card (R := R), e.finrank_eq, finrank_eq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Type*} [∀ v, Fintype (I v)] {a : ι → ℕ}

/-- A product of coordinate types of symmetric-power type has
`∏ v, (finrank R M).multichoose (a v)` elements. -/
theorem card_pi_eq_prod_multichoose (e : ∀ v, (I v → R) ≃ₗ[R] Sym[R]^(a v)M) :
    Fintype.card (∀ v, I v) = ∏ v, (Module.finrank R M).multichoose (a v) := by
  simp only [Fintype.card_pi, card_eq_multichoose_of_linearEquiv (e _)]

/-- If only the places of `S` have nonzero degree and each degree satisfies `a v + 1 ≤ b ^ 2`,
a product of coordinate types of symmetric-power type over a free module of rank `k` has at most
`b ^ (2 (k - 1) #S)` elements. -/
theorem card_pi_le_pow (e : ∀ v, (I v → R) ≃ₗ[R] Sym[R]^(a v)M) {S : Finset ι}
    (hS : ∀ v ∉ S, a v = 0) {b : ℕ} (hb : ∀ v ∈ S, a v + 1 ≤ b ^ 2) :
    Fintype.card (∀ v, I v) ≤ b ^ (2 * (Module.finrank R M - 1) * S.card) := by
  set k := Module.finrank R M
  calc Fintype.card (∀ v, I v) = ∏ v, k.multichoose (a v) := card_pi_eq_prod_multichoose e
    _ = ∏ v ∈ S, k.multichoose (a v) := (Finset.prod_subset (Finset.subset_univ S)
        fun v _ hv ↦ by simp [hS v hv]).symm
    _ ≤ ∏ _v ∈ S, b ^ (2 * (k - 1)) := Finset.prod_le_prod fun v hv ↦
        (Nat.multichoose_le_add_one_pow k (a v)).trans <| by
          rw [pow_mul]; exact Nat.pow_le_pow_left (hb v hv) _
    _ = b ^ (2 * (k - 1) * S.card) := by rw [Finset.prod_const, ← pow_mul]

end SymmetricPower
