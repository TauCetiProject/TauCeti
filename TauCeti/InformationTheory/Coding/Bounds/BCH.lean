/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.InformationTheory.Coding.ReedSolomon

/-!
# The BCH bound

Let `β` be a primitive `n`-th root of unity in a field `K`. A nonzero word `c : Fin n → K` with
the `δ - 1` consecutive roots `β ^ b, β ^ (b + 1), …, β ^ (b + δ - 2)`, in the sense that
`∑ i, c i * β ^ (i * (b + j)) = 0` for `j < δ - 1`, has weight at least `δ`. This is the bound
of Bose and Ray-Chaudhuri and of Hocquenghem on the minimum distance of BCH codes; for `b = 1` and
`β` a generator of the multiplicative group of a finite field it is the distance of the
Reed–Solomon code.

The word `x i = c i * β ^ (i * b)` has the weight of `c`, and the hypothesis says that it is
orthogonal to the Reed–Solomon code with the distinct points `β ^ i` and parameter `δ - 1`. By
the duality of generalized Reed–Solomon codes (`TauCeti.euclideanDual_grsCode`), `x` is the word
of a nonzero polynomial of degree less than `n - (δ - 1)` at these points, which vanishes at fewer
than `n - (δ - 1)` of them.

## Main results

* `TauCeti.le_hammingNorm_of_isPrimitiveRoot`: **the BCH bound**.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Exercises 5.9 and 5.11.
* R. C. Bose and D. K. Ray-Chaudhuri, *On a class of error correcting binary group codes*,
  Information and Control 3 (1960).
* A. Hocquenghem, *Codes correcteurs d'erreurs*, Chiffres 2 (1959).
-/

public section

open Polynomial

namespace TauCeti

/-- **The BCH bound.** Let `β` be a primitive `n`-th root of unity in a field. A nonzero word
`c : Fin n → K` with `∑ i, c i * β ^ (i * (b + j)) = 0` for every `j < δ - 1` has weight at
least `δ`. -/
theorem le_hammingNorm_of_isPrimitiveRoot {K : Type*} [Field K] [DecidableEq K] {n : ℕ} {β : K}
    (hβ : IsPrimitiveRoot β n) {b δ : ℕ} {c : Fin n → K} (hc : c ≠ 0)
    (h : ∀ j < δ - 1, ∑ i : Fin n, c i * β ^ ((i : ℕ) * (b + j)) = 0) :
    δ ≤ hammingNorm c := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hc (Subsingleton.elim _ _)
  have hβ0 : β ≠ 0 := hβ.ne_zero hn
  -- The points `β ^ i` are distinct.
  have ha : Function.Injective fun i : Fin n ↦ β ^ (i : ℕ) := fun i j hij ↦
    Fin.ext (hβ.injOn_pow (Finset.mem_range.2 i.isLt) (Finset.mem_range.2 j.isLt) hij)
  -- The word `x i = c i * β ^ (i * b)` has the weight of `c`.
  set x : Fin n → K := fun i ↦ c i * β ^ ((i : ℕ) * b) with hx
  have hxc : hammingNorm x = hammingNorm c := by
    simp [hammingNorm, hx, hβ0]
  -- It is orthogonal to the Reed–Solomon code with points `β ^ i` and parameter `δ - 1`.
  have hmem : x ∈ (grsCode (fun i : Fin n ↦ β ^ (i : ℕ)) 1 (δ - 1)).euclideanDual := by
    refine Submodule.mem_euclideanDual.2 fun _ hy ↦ ?_
    obtain ⟨p, hp, rfl⟩ := mem_grsCode_iff.1 hy
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    have hpδ := (natDegree_lt_iff_degree_lt hp0).2 (mem_degreeLT.1 hp)
    simp_rw [dotProduct, grsEval_apply, Pi.one_apply, one_mul, eval_eq_sum_range' hpδ,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← mul_zero (p.coeff j), ← h j (Finset.mem_range.1 hj), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx, mul_add, pow_add, ← pow_mul, mul_comm (i : ℕ) j]
    ring
  -- So it is the word of a nonzero polynomial of degree less than `n - (δ - 1)`.
  rw [euclideanDual_grsCode (v := 1) ha fun _ ↦ one_ne_zero, Fintype.card_fin] at hmem
  simp only [Pi.one_apply, inv_one, one_mul] at hmem
  obtain ⟨r, hr, hrx⟩ := mem_grsCode_iff.1 hmem
  rw [← hrx] at hxc
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, hammingNorm_zero, eq_comm, hammingNorm_eq_zero] at hxc
    exact hc hxc
  -- Such a word vanishes at fewer than `n - (δ - 1)` coordinates.
  have hz := card_filter_grsEval_eq_zero_lt (s := Finset.univ) ha.injOn
    (fun i _ ↦ Lagrange.nodalWeight_ne_zero ha.injOn (Finset.mem_univ i)) hr hr0
  generalize grsEval _ _ r = y at hz hxc
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i ↦ y i = 0
  simp only [Finset.card_univ, Fintype.card_fin, ← ne_eq] at hsum
  rw [← hxc, hammingNorm]
  omega

end TauCeti
