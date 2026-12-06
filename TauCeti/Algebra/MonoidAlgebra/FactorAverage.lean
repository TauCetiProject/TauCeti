/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Averaging tensor coefficients in one factor

For coefficients that factor as a product of functions, a sum over a coset in one factor
reduces to a sum for that factor. Cyclic invariance of the coefficient at the chosen factor
turns right-coset vanishing into vanishing for arbitrary left and right translates. This is
useful for products of finite-group characters with a cuspidal factor.
-/

public section

namespace MonoidAlgebra

/-- Suppose the coefficients of `e` are the products of functions `c j`. A finite sum over
`d` in coordinate `x` vanishes on all translates of `e` when `c x` is cyclically invariant
and its sum over `d` vanishes on all right translates. -/
theorem finsum_coeff_mul_mulSingle_eq_zero {R σ α : Type*} [CommSemiring R] [Fintype σ]
    [DecidableEq σ] [Finite α] {G : σ → Type*} [∀ j, Monoid (G j)]
    (e : R[(j : σ) → G j]) (c : (j : σ) → G j → R) (he : ∀ y, e.coeff y = ∏ j, c j (y j))
    {x : σ} (d : α → G x) (hcyc : ∀ u v, c x (u * v) = c x (v * u))
    (hvan : ∀ t, ∑ᶠ z, c x (d z * t) = 0) (y : (j : σ) → G j) (t : G x) :
    ∑ᶠ z, e.coeff (y * Pi.mulSingle x (d z * t)) = 0 := by
  calc
    _ = ∑ᶠ z, c x (d z * (t * y x)) * (∏ j ∈ Finset.univ.erase x, c j (y j)) := by
      refine finsum_congr fun z ↦ ?_
      rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
      simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
      rw [hcyc (y x), mul_assoc]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), mul_one]
    _ = 0 := by rw [← finsum_mul' _ _ (Set.toFinite _), hvan, zero_mul]

end MonoidAlgebra
