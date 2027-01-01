/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Counting the `N`th roots of unity

For `N ≥ 2`, the set `{x : ℂ | x^N = 1}` of `N`th roots of unity has cardinality `N`, and it is
exactly the image of `Finset.range N` under `i ↦ ζ^i`, where `ζ = exp (2πi/N)` is a primitive
`N`th root of unity. Thus the roots are distinct and there are `N` of them.

Combined with the pole-set identification of the companion `PivotPole.lean` PR (unmerged, not
imported here), this gives the cardinality `N` of the pole set of the pivot rational expression
`z ↦ z^N/(z^N - 1)` for `N ≥ 2`. This file only proves the root-count and distinctness statements.

## Main results

* `TauCeti.ncard_pow_eq_one`: for `N ≥ 2`, `{x : ℂ | x^N = 1}.ncard = N`.
* `TauCeti.card_primitiveRoot_pow_image`: for `N ≥ 2`, the image of `range N` under
  `i ↦ (exp (2πi/N))^i` has cardinality `N`.
* `TauCeti.image_primitiveRoot_pow_eq_rootSet`: for `N ≥ 2`, that image is exactly
  `Polynomial.nthRootsFinset N 1`.
-/

public section

noncomputable section

open Complex Finset Polynomial
open scoped Nat Topology

namespace TauCeti

/-- The set of `N`th roots of unity has cardinality `N` (`N ≥ 2`). -/
theorem ncard_pow_eq_one {N : ℕ} (hN : 2 ≤ N) :
    {x : ℂ | x ^ N = 1}.ncard = N := by
  have hNpos : 0 < N := by omega
  have hζ : IsPrimitiveRoot (Complex.exp (Complex.I * (2 * Real.pi) / N)) N := by
    have h := Complex.isPrimitiveRoot_exp N (by omega)
    convert h using 2
    ring
  have hset : {x : ℂ | x ^ N = 1} = (Polynomial.nthRootsFinset N (1 : ℂ) : Set ℂ) := by
    rw [← Polynomial.nthRootsFinset_toSet hNpos (1 : ℂ)]
  rw [hset, Set.ncard_coe_finset]
  exact hζ.card_nthRootsFinset

/-- The image of `range N` under `i ↦ ζ^i` has cardinality `N`, where `ζ = exp (2πi/N)`. -/
theorem card_primitiveRoot_pow_image {N : ℕ} (hN : 2 ≤ N) :
    #((Finset.range N).image fun i : ℕ =>
      (Complex.exp (Complex.I * (2 * Real.pi) / N)) ^ i) = N := by
  have hζ : IsPrimitiveRoot (Complex.exp (Complex.I * (2 * Real.pi) / N)) N := by
    have h := Complex.isPrimitiveRoot_exp N (by omega)
    convert h using 2
    ring
  rw [Finset.card_image_of_injOn hζ.injOn_pow]
  simp

/-- For `N ≥ 2`, the powers `ζ^i` (`i < N`) of `ζ = exp (2πi/N)` are exactly the `N`th roots of
unity. -/
theorem image_primitiveRoot_pow_eq_rootSet {N : ℕ} (hN : 2 ≤ N) :
    (Finset.range N).image (fun i : ℕ => (Complex.exp (Complex.I * (2 * Real.pi) / N)) ^ i) =
      Polynomial.nthRootsFinset N (1 : ℂ) := by
  have hNpos : 0 < N := by omega
  have hζ : IsPrimitiveRoot (Complex.exp (Complex.I * (2 * Real.pi) / N)) N := by
    have h := Complex.isPrimitiveRoot_exp N (by omega)
    convert h using 2
    ring
  have hζpow (i : ℕ) : ((Complex.exp (Complex.I * (2 * Real.pi) / N)) ^ i) ^ N = 1 := by
    calc ((Complex.exp (Complex.I * (2 * Real.pi) / N)) ^ i) ^ N
        = (Complex.exp (Complex.I * (2 * Real.pi) / N)) ^ (i * N) := by rw [pow_mul]
      _ = (Complex.exp (Complex.I * (2 * Real.pi) / N)) ^ (N * i) := by rw [mul_comm i N]
      _ = ((Complex.exp (Complex.I * (2 * Real.pi) / N)) ^ N) ^ i := by rw [pow_mul]
      _ = 1 := by rw [hζ.pow_eq_one, one_pow]
  have hsub : (Finset.range N).image
      (fun i : ℕ => (Complex.exp (Complex.I * (2 * Real.pi) / N)) ^ i) ⊆
      Polynomial.nthRootsFinset N (1 : ℂ) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rw [Polynomial.mem_nthRootsFinset hNpos]
    exact hζpow i
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [card_primitiveRoot_pow_image hN, hζ.card_nthRootsFinset]

end TauCeti
