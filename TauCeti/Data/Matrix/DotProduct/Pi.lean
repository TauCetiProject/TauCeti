/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul

/-!
# Dot products of product vectors

The dot product of two product vectors `c ↦ ∏ k, v k (c k)` on a finite product of index types is
the product of the dot products on the factors. In particular `(v ⬝ᵥ w) ^ p` is the dot product of
the `p`-th tensor powers of `v` and `w`. The case of two factors is `Matrix.mul_dotProduct_mul`.

## Main results

* `Matrix.prod_dotProduct_prod`: the dot product of product vectors on `∀ k, n k`.
* `Matrix.dotProduct_pow`: the power of a dot product, as a sum over `Fin p → n`.
-/

public section

namespace Matrix

/-- The dot product of two product vectors `c ↦ ∏ k, v k (c k)` and `c ↦ ∏ k, w k (c k)` on a
finite product `∀ k, n k` is the product of the dot products on the factors. -/
theorem prod_dotProduct_prod {κ R : Type*} [Fintype κ] [DecidableEq κ] {n : κ → Type*}
    [∀ k, Fintype (n k)] [CommSemiring R] (v w : ∀ k, n k → R) :
    (fun c : ∀ k, n k ↦ ∏ k, v k (c k)) ⬝ᵥ (fun c ↦ ∏ k, w k (c k)) = ∏ k, v k ⬝ᵥ w k := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- **The `p`-th power of a dot product** is the dot product of the `p`-th tensor powers
`c ↦ ∏ k, v (c k)` and `c ↦ ∏ k, w (c k)`, indexed by the tuples `c : Fin p → n`. -/
theorem dotProduct_pow {n R : Type*} [Fintype n] [CommSemiring R] (v w : n → R) (p : ℕ) :
    (v ⬝ᵥ w) ^ p = (fun c : Fin p → n ↦ ∏ k, v (c k)) ⬝ᵥ (fun c ↦ ∏ k, w (c k)) := by
  rw [prod_dotProduct_prod (fun _ ↦ v) (fun _ ↦ w), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end Matrix
