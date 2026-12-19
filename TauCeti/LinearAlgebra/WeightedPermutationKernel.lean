/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Kernel and injectivity of a weighted permutation map

Let `σ : I → J` be a surjective map, let `w : I → R` be a family of weights in a ring `R`,
and let `T : (I → R) →ₗ[R] (J → R)` be a linear map with `T c (σ i) = w i * c i` for all
`c` and `i`. The kernel of `T` consists of the vectors `c` with `w i * c i = 0` for every `i`.
The map `T` is injective exactly when, for every `i`, multiplication by `w i` is injective
on `R`.

## Main definitions

No new definitions are introduced.

## Main results

* `TauCeti.WeightedPermutation.mem_ker_iff`: the kernel of a weighted permutation map.
* `TauCeti.WeightedPermutation.injective_iff`: injectivity of a weighted permutation map.

## References

* No external source. The results use only the definitions of the kernel and of injectivity.
-/

public section

namespace TauCeti.WeightedPermutation

variable {R I J : Type*} [Ring R]

/-- A vector lies in the kernel of a weighted permutation map exactly when each weighted
coordinate vanishes. -/
theorem mem_ker_iff {σ : I → J} (hσ : Function.Surjective σ) {w : I → R}
    {T : (I → R) →ₗ[R] (J → R)} (hT : ∀ c i, T c (σ i) = w i * c i) (c : I → R) :
    c ∈ LinearMap.ker T ↔ ∀ i, w i * c i = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    rw [← hT c i]
    exact congrFun h (σ i)
  · intro h
    funext j
    obtain ⟨i, rfl⟩ := hσ j
    exact (hT c i).trans (h i)

/-- A weighted permutation map is injective exactly when multiplication by each weight is
injective on the coefficient ring. -/
theorem injective_iff {σ : I → J} (hσ : Function.Surjective σ) {w : I → R}
    {T : (I → R) →ₗ[R] (J → R)} (hT : ∀ c i, T c (σ i) = w i * c i) :
    Function.Injective T ↔ ∀ i, IsLeftRegular (w i) := by
  classical
  have hker : ∀ c : I → R, c ∈ LinearMap.ker T ↔ ∀ i, w i * c i = 0 :=
    mem_ker_iff hσ hT
  constructor
  · intro hinj i r r' h
    have h' : w i * (r - r') = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact h
    have hc : (Pi.single i (r - r') : I → R) ∈ LinearMap.ker T := by
      rw [hker]
      intro j
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]
        exact h'
      · rw [Pi.single_eq_of_ne hj, mul_zero]
    have hz : (Pi.single i (r - r') : I → R) = 0 := by
      apply hinj
      rw [map_zero]
      exact LinearMap.mem_ker.mp hc
    have hs : (Pi.single i (r - r') : I → R) i = 0 := congrFun hz i
    rw [Pi.single_eq_same] at hs
    exact sub_eq_zero.mp hs
  · intro hinj
    refine (injective_iff_map_eq_zero T).mpr fun c hc => ?_
    have hw : ∀ j, w j * c j = 0 := (hker c).mp (LinearMap.mem_ker.mpr hc)
    funext j
    have hj : c j = 0 := hinj j (show w j * c j = w j * 0 by rw [hw j, mul_zero])
    exact hj

end TauCeti.WeightedPermutation
