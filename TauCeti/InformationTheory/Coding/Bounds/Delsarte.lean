/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.DistanceDistribution
public import TauCeti.InformationTheory.Coding.Krawtchouk
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Delsarte's inequalities and linear-programming bound

For each degree `k`, the matrix with entries `Kₖ(d(x,y))` on words is positive semidefinite.
Indeed, the one-coordinate factor in `TauCeti.krawtchouk_hammingDist_eq_sum` is the Laplacian
of the complete graph on the alphabet. Pull these Laplacians back to words, take Schur products
(`TauCeti.posSemidef_schur_finset_prod`), then sum over the `k`-subsets of coordinates.
This works without any algebraic structure on the alphabet, even when it is empty.

Summing the entries on a code gives `Finset.sum_distanceDistribution_mul_krawtchouk_nonneg`.
For a nonempty code with separation at least `d`, `Finset.card_nsmul_le_of_krawtchouk`
bounds `#C • f 0` by the value at zero of a feasible Krawtchouk expansion. Over the reals,
a positive constant coefficient `f 0` lets us divide to obtain an upper bound on `#C`.

## References

For the Hamming scheme idempotents, see C. Godsil, *Association Schemes* (2010), §4.4,
pp. 38–39. In the symmetric power construction for `q ≥ 2`, scaling the one-coordinate
projections `J/q` and `I - J/q` by `q` gives the all-ones matrix and the complete-graph
Laplacian, respectively.

These inequalities and the linear-programming method are due to Philippe Delsarte. For the
binary case see Guruswami, Rudra and Sudan, *Essential Coding Theory* (August 2025), §8.2,
constraint (8.4) and inequalities (8.8)–(8.10), pp. 165–166.
-/

public section

open Finset TauCeti

namespace TauCeti

/-- The Krawtchouk kernel on Hamming space is positive semidefinite in every degree
over any star-ordered `ℚ`-algebra. -/
theorem posSemidef_krawtchouk_hammingDist (ι α F : Type*) [Fintype ι] [Fintype α] [DecidableEq α]
    [Ring F] [PartialOrder F] [StarRing F] [StarOrderedRing F] [Algebra ℚ F] (k : ℕ) :
    Matrix.PosSemidef (Matrix.of fun x y : ι → α ↦
      (krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) : F)) := by
  -- The kernel has integer entries. Check positivity over ℝ, then transfer it through ℚ.
  let M := Matrix.of fun x y : ι → α ↦
    (krawtchouk (Fintype.card α) (Fintype.card ι) k (hammingDist x y) : ℚ)
  suffices h : M.PosSemidef by
    have hmono : Monotone (algebraMap ℚ F) := by
      intro a b hab
      simpa only [StarAlgHom.ofId_apply] using OrderHomClass.mono (StarAlgHom.ofId ℚ F) hab
    refine (congrArg Matrix.PosSemidef ?_).mp (h.map _ hmono algebraMap_star_comm)
    ext x y
    simp [M, Matrix.map_apply]
  rw [← Matrix.posSemidef_map_ratCast_iff (F := ℝ)]
  let L (i : ι) : Matrix (ι → α) (ι → α) ℝ :=
    (SimpleGraph.lapMatrix ℝ (⊤ : SimpleGraph α)).submatrix (fun x ↦ x i) (fun y ↦ y i)
  have hL (i : ι) : Matrix.PosSemidef (L i) :=
    (SimpleGraph.posSemidef_lapMatrix ℝ (⊤ : SimpleGraph α)).submatrix (fun x : ι → α ↦ x i)
  let P (s : Finset ι) := Matrix.of fun x y ↦ ∏ i ∈ s, L i x y
  have hP (s : Finset ι) : (P s).PosSemidef := by
    -- Identify the function-valued Schur product with `P s` entry by entry.
    refine (congrArg Matrix.PosSemidef ?_).mp
      (posSemidef_schur_finset_prod (K := L) (s := s) fun i _ ↦ hL i)
    ext x y
    simp only [P, Matrix.of_apply]
  suffices M.map ((↑) : ℚ → ℝ) = ∑ s ∈ univ.powersetCard k, P s by
    rw [this]
    exact Matrix.posSemidef_sum _ fun s _ ↦ hP s
  ext x y
  simp only [M, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast]
  rw [krawtchouk_hammingDist_eq_sum, Int.cast_sum, Matrix.sum_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [Int.cast_prod, P, Matrix.of_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i <;> simp [L, Matrix.submatrix_apply, Matrix.natCast_apply, h]

end TauCeti

namespace Finset

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (C : Finset (ι → α))

/-- **Delsarte's inequalities**: every Krawtchouk transform coefficient of a code's
unnormalized distance distribution is nonnegative. -/
theorem sum_distanceDistribution_mul_krawtchouk_nonneg (k : ℕ) :
    0 ≤ ∑ i ∈ range (Fintype.card ι + 1),
      (C.distanceDistribution i : ℤ) * krawtchouk (Fintype.card α) (Fintype.card ι) k i := by
  simp_rw [← nsmul_eq_mul, C.sum_distanceDistribution_nsmul, ← C.sum_coe_sort]
  have h := ((posSemidef_krawtchouk_hammingDist ι α ℚ k).submatrix
    (fun x : C ↦ x.val)).sum_entries_nonneg
  simp only [Matrix.submatrix_apply, Matrix.of_apply] at h
  exact_mod_cast h

/-- **Delsarte's linear-programming bound** in dual form. Let `C` be a nonempty code whose
distinct words have Hamming distance at least `d`. If the Krawtchouk expansion with coefficients
`f` is nonpositive at distances from `d` to the length and its positive-degree coefficients are
nonnegative, then its value at zero bounds `#C • f 0`. -/
theorem card_nsmul_le_of_krawtchouk {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R]
    (hC : C.Nonempty) {d : ℕ} (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (f : ℕ → R) (hf : ∀ k, 1 ≤ k → k ≤ Fintype.card ι → 0 ≤ f k)
    (hneg : ∀ i, d ≤ i → i ≤ Fintype.card ι → ∑ k ∈ range (Fintype.card ι + 1),
      krawtchouk (Fintype.card α) (Fintype.card ι) k i • f k ≤ 0) :
    #C • f 0 ≤ ∑ k ∈ range (Fintype.card ι + 1),
      krawtchouk (Fintype.card α) (Fintype.card ι) k 0 • f k := by
  let I := range (Fintype.card ι + 1)
  let K := krawtchouk (Fintype.card α) (Fintype.card ι)
  have hI : {0} ⊆ I := singleton_subset_iff.mpr (mem_range.mpr (Nat.succ_pos _))
  -- Multiply by the code size. All factors acting on the coefficients are integers.
  apply (nsmul_le_nsmul_iff_right hC.card_ne_zero).mp
  calc
    #C • #C • f 0 = ∑ k ∈ ({0} : Finset ℕ),
        (∑ i ∈ I, (C.distanceDistribution i : ℤ) * K k i) • f k := by
      have hmass : ∑ i ∈ I, (C.distanceDistribution i : ℤ) = (#C : ℤ) ^ 2 := by
        exact_mod_cast C.sum_distanceDistribution
      simp only [sum_singleton, K, krawtchouk_zero, mul_one, hmass]
      rw [sq, mul_smul]
      simp
    _ ≤ ∑ k ∈ I, (∑ i ∈ I, (C.distanceDistribution i : ℤ) * K k i) • f k := by
      refine sum_le_sum_of_subset_of_nonneg hI fun k hk hk0 ↦
        zsmul_nonneg (hf k ?_ (Nat.le_of_lt_succ (mem_range.mp hk)))
          (C.sum_distanceDistribution_mul_krawtchouk_nonneg k)
      exact Nat.one_le_iff_ne_zero.mpr (mt mem_singleton.mpr hk0)
    _ = ∑ i ∈ I, C.distanceDistribution i • ∑ k ∈ I, K k i • f k := by
      simp only [sum_smul, mul_smul, natCast_zsmul, smul_sum]
      rw [sum_comm]
    _ ≤ ∑ i ∈ ({0} : Finset ℕ), C.distanceDistribution i • ∑ k ∈ I, K k i • f k := by
      refine sum_le_sum_of_subset_of_nonpos hI fun i _ hi0 ↦ ?_
      by_cases h : C.distanceDistribution i = 0
      · simp [h]
      obtain ⟨x, hx, y, hy, rfl⟩ := C.distanceDistribution_ne_zero_iff.mp h
      have hxy : x ≠ y := by simpa [hammingDist_eq_zero] using hi0
      exact smul_nonpos_of_nonneg_of_nonpos (Nat.zero_le _)
        (hneg _ (hd x hx y hy hxy) hammingDist_le_card_fintype)
    _ = #C • ∑ k ∈ I, K k 0 • f k := by simp

end Finset
