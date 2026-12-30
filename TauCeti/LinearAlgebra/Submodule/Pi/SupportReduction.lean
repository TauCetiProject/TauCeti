/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-!
# Sign-preserving support reduction in submodules

Let `S` be a submodule of `ι → R` for a linearly ordered commutative ring `R`, such as the kernel of
a matrix. If `S` contains a vector `y` of finite support and a nonzero vector of strictly smaller
support, then it contains a nonzero `w` of strictly smaller support than `y` with `0 ≤ y j * w j`
for every `j` (`Submodule.exists_mem_support_ssubset_mul_nonneg`). Repeated use leads from a nonzero
`y` of finite support to a nonzero vector of minimal support in `S`.
-/

public section

open Function

namespace Submodule

/-- **Sign-preserving support reduction.** Let `S` be a submodule of `ι → R` for a linearly ordered
commutative ring `R`. If `y ∈ S` has finite support and some nonzero vector of `S` has strictly
smaller support than `y`, then some nonzero vector `w` of `S` has strictly smaller support than `y`
and satisfies `0 ≤ y j * w j` for every `j`. -/
theorem exists_mem_support_ssubset_mul_nonneg {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {S : Submodule R (ι → R)} {y z : ι → R} (hfin : (support y).Finite)
    (hy : y ∈ S) (hz0 : z ≠ 0) (hz : z ∈ S) (hzy : support z ⊂ support y) :
    ∃ w ∈ S, w ≠ 0 ∧ support w ⊂ support y ∧ ∀ j, 0 ≤ y j * w j := by
  -- Among the nonzero vectors of `S` of smaller support, let `w` have a minimal set of wrong signs.
  obtain ⟨w, ⟨hw, hw0, hwy⟩, hmin⟩ := Set.Finite.exists_minimalFor' (fun u => {j | y j * u j < 0})
    {u | u ∈ S ∧ u ≠ 0 ∧ support u ⊂ support y} (hfin.finite_subsets.subset <|
      Set.image_subset_iff.2 fun u _ j hj => left_ne_zero_of_mul (ne_of_lt hj)) ⟨z, hz, hz0, hzy⟩
  refine ⟨w, hw, hw0, hwy, fun j => not_lt.1 fun hj => ?_⟩
  obtain ⟨k, hky, hkw⟩ := Set.exists_of_ssubset hwy
  -- If `j` has the wrong sign, this combination `u` vanishes at `j` and has no new wrong sign.
  let u : ι → R := (y j * y j) • w - (y j * w j) • y
  have hyu (i : ι) : y i * u i = y j * y j * (y i * w i) - y j * w j * (y i * y i) := by
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have huj : y j * u j = 0 := (hyu j).trans (by ring)
  have hyj : y j ≠ 0 := left_ne_zero_of_mul hj.ne
  refine (Set.mem_ofPred.1 <| hmin (j := u) ⟨S.sub_mem (S.smul_mem _ hw) (S.smul_mem _ hy),
    ne_iff.2 ⟨k, ?_⟩, ?_⟩ (fun i hi => ?_) (Set.mem_ofPred.2 hj)).ne huj
  · simpa [u, notMem_support.1 hkw, hj.ne] using hky
  · refine (Set.ssubset_iff_of_subset <| support_subset_iff'.2 fun i hi => ?_).2
      ⟨j, hyj, notMem_support.2 ((mul_eq_zero.1 huj).resolve_left hyj)⟩
    simp [u, notMem_support.1 hi, support_subset_iff'.1 hwy.subset i hi]
  · exact Set.mem_ofPred.2 <| lt_of_not_ge fun hwi => (Set.mem_ofPred.1 hi).not_ge <|
      (hyu i).ge.trans' <| sub_nonneg.2 <| (mul_nonpos_of_nonpos_of_nonneg hj.le
        (mul_self_nonneg _)).trans (mul_nonneg (mul_self_nonneg _) hwi)

end Submodule
