/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Minor
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Matrix.DeterminantBound
import TauCeti.LinearAlgebra.Matrix.Determinant.AddSmulOne

/-!
# Infinite determinants with absolutely summable entries

Let `B` be a square matrix over a complete seminormed commutative ring (for instance `ℂ`, or a
commutative Banach algebra of functions), indexed by an arbitrary type `ι`, whose entries are
absolutely summable: `∑_{i, j} ‖B i j‖ < ∞`. Its principal minors form a summable
family, and the determinants of `1 + B` on the finite sets of indices converge, along the
filter of finite sets ordered by inclusion, to the sum of all principal minors of `B`, the empty
minor counting `1`. In particular, for `ι = ℤ`, the determinants of `1 + B` on `[-N, N]²`
converge as `N → ∞` (Whittaker–Watson §§2.8–2.82; the infinite determinants of Hill's method).

The proof bounds each nonempty principal minor by the product of the row sums
`r i = ∑_j ‖B i j‖` (Hadamard's bound `Matrix.norm_det_le_prod_sum_norm_of_nonempty`); these
products are summable over the finite sets of indices
(`summable_finsetProd_of_summable_nonneg`). The finite expansion of `det (1 + B_S)` into the
principal minors supported in `S` is the case `t = 1` of the expansion of `det (B_S + t • 1)`
(`Matrix.det_submatrix_add_smul_one_eq_sum_principalMinor`).

If the entries depend holomorphically on a complex parameter and are bounded, locally uniformly in
the parameter, by a summable family, then the infinite determinant is holomorphic in the parameter,
by the same bound.

## Main results

* `Matrix.norm_principalMinor_le_prod_of_nonempty`: Hadamard's bound of a nonempty principal minor
  by a product of bounds of the row sums.
* `Matrix.summable_principalMinor_of_summable_norm`: the principal minors of a matrix with
  absolutely summable entries form a summable family.
* `Matrix.det_one_add_submatrix_eq_sum_principalMinor`: for a finite set `S` of indices,
  `det (1 + B_S)` is the sum of the principal minors of `B` on the subsets of `S`.
* `Matrix.tendsto_det_one_add_submatrix_of_summable_norm`: the determinants `det (1 + B_S)`
  converge along the finite sets `S` to the sum of all principal minors.
* `Matrix.differentiableOn_tsum_principalMinor`: the sum of all principal minors is holomorphic in
  a complex parameter.
* `TauCeti.tendsto_det_one_add_of_summable`: for `B` indexed by `ℤ × ℤ`, the determinants of
  `1 + B` on `[-N, N]²` converge, and the limit is the sum of all principal minors of `B`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge
  University Press, 1927, §§2.8–2.82, pp. 36–38.

The summability, the finite expansion and the convergence for general `ι` are adapted from
`DLMFMathlib/Analysis/Matrix/InfiniteDeterminant.lean` in B. Braams' lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Finset Filter Topology

namespace Matrix

variable {ι R : Type*} [DecidableEq ι]

/-- **Hadamard's bound for principal minors.** If `r i` bounds the sums of the norms of finitely
many entries in the row `i` of `A`, then a nonempty principal minor `A.principalMinor s` is at most
`∏ i ∈ s, r i` in norm. -/
theorem norm_principalMinor_le_prod_of_nonempty [SeminormedCommRing R] (A : Matrix ι ι R)
    {r : ι → ℝ} (hr : ∀ i, ∀ t : Finset ι, ∑ j ∈ t, ‖A i j‖ ≤ r i) {s : Finset ι}
    (hs : s.Nonempty) : ‖A.principalMinor s‖ ≤ ∏ i ∈ s, r i := by
  have : Nonempty s := hs.to_subtype
  rw [principalMinor_def]
  refine (norm_det_le_prod_sum_norm_of_nonempty _).trans ?_
  rw [← prod_coe_sort s r]
  refine prod_le_prod₀ (fun i _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  simp only [submatrix_apply]
  rw [sum_coe_sort s fun j ↦ ‖A i j‖]
  exact hr i s

/-- **Summability of principal minors.** Over a complete seminormed commutative ring, if the
entries of a matrix `A` are absolutely summable, then its principal minors `A.principalMinor s`,
indexed by the finite sets `s` of indices, form a summable family. -/
theorem summable_principalMinor_of_summable_norm [SeminormedCommRing R] [CompleteSpace R]
    (A : Matrix ι ι R) (hA : Summable fun ij : ι × ι ↦ ‖A ij.1 ij.2‖) :
    Summable fun s : Finset ι ↦ A.principalMinor s := by
  let r : ι → ℝ := fun i ↦ ∑' j, ‖A i j‖
  have hr₀ (i : ι) : 0 ≤ r i := tsum_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨hrow, hr⟩ := (summable_prod_of_nonneg fun ij ↦ norm_nonneg (A ij.1 ij.2)).mp hA
  -- The products of row sums are summable over the finite sets of indices, and they bound
  -- every principal minor except possibly the empty one.
  refine (summable_finsetProd_of_summable_nonneg hr₀ hr).of_norm_bounded_eventually <|
    eventually_cofinite.2 <| (Set.finite_singleton ∅).subset fun s hs ↦ ?_
  by_contra h
  exact hs (A.norm_principalMinor_le_prod_of_nonempty
    (fun i t ↦ (hrow i).sum_le_tsum t fun _ _ ↦ norm_nonneg _) (ne_empty_iff_nonempty.1 h))

/-- **Infinite determinants are holomorphic in parameters.** Let the entries of a matrix `A z` over
a commutative Banach algebra depend holomorphically on `z` in an open set `U ⊆ ℂ`, and let them be
bounded, near each point of `U`, by a summable family that does not depend on `z`. Then the sum of
all principal minors of `A z` is holomorphic in `U`. By
`Matrix.tendsto_det_one_add_submatrix_of_summable_norm` this sum is the infinite determinant of
`1 + A z`. -/
theorem differentiableOn_tsum_principalMinor [NormedCommRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {U : Set ℂ} (hU : IsOpen U) {A : ℂ → Matrix ι ι R}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z ↦ A z i j) U)
    (hb : ∀ z ∈ U, ∃ u : ι × ι → ℝ, Summable u ∧ ∀ᶠ w in 𝓝 z, ∀ i j, ‖A w i j‖ ≤ u (i, j)) :
    DifferentiableOn ℂ (fun z ↦ ∑' s : Finset ι, (A z).principalMinor s) U := by
  intro z hz
  obtain ⟨u, hu, huA⟩ := hb z hz
  obtain ⟨V, hVsub, hV, hzV⟩ := mem_nhds_iff.1 (huA.and (hU.mem_nhds hz))
  have hu₀ (p : ι × ι) : 0 ≤ u p := (norm_nonneg _).trans ((hVsub hzV).1 p.1 p.2)
  obtain ⟨hrow, hr⟩ := (summable_prod_of_nonneg hu₀).mp hu
  -- On `V` the minors are bounded by a summable family: products of row sums of `u`, and `‖1‖` for
  -- the empty minor.
  have hsum : Summable fun s : Finset ι ↦
      ∏ i ∈ s, ∑' j, u (i, j) + if s = ∅ then ‖(1 : R)‖ else 0 :=
    (summable_finsetProd_of_summable_nonneg (fun i ↦ tsum_nonneg fun _ ↦ hu₀ _) hr).add
      (hasSum_ite_eq ∅ ‖(1 : R)‖).summable
  refine (Complex.differentiableOn_tsum_of_summable_norm hsum (fun s ↦ ?_) hV
    fun s w hw ↦ ?_).differentiableAt (hV.mem_nhds hzV) |>.differentiableWithinAt
  · simp only [principalMinor_def, det_apply, submatrix_apply]
    exact .fun_sum fun σ _ ↦ .const_smul (.fun_finsetProd fun i _ ↦
      (hA _ _).mono fun w hw ↦ (hVsub hw).2) _
  · obtain rfl | hs := s.eq_empty_or_nonempty
    · simp
    · rw [ite_eq_right hs.ne_empty, add_zero]
      exact (A w).norm_principalMinor_le_prod_of_nonempty (fun i t ↦
        (sum_le_sum fun j _ ↦ (hVsub hw).1 i j).trans
          ((hrow i).sum_le_tsum t fun _ _ ↦ hu₀ _)) hs

/-- **Finite principal-minor expansion.** For a finite set `S` of indices, the determinant of
`1 + A_S`, where `A_S` is the restriction of `A` to the rows and columns in `S`, is the sum of the
principal minors of `A` on the subsets of `S` (the empty minor being `1`). -/
theorem det_one_add_submatrix_eq_sum_principalMinor [CommRing R] (A : Matrix ι ι R)
    (S : Finset ι) :
    (1 + A.submatrix (Subtype.val : S → ι) Subtype.val).det =
      ∑ s ∈ S.powerset, A.principalMinor s := by
  rw [add_comm, ← one_smul R (1 : Matrix S S R),
    det_submatrix_add_smul_one_eq_sum_principalMinor]
  simp only [one_pow, one_mul]

/-- **Infinite determinants.** Over a complete seminormed commutative ring, if the entries of `A`
are absolutely summable, then the determinants of `1 + A_S` on the finite sets `S` of indices
converge, along the finite sets ordered by inclusion, to the sum of all principal minors of
`A`. -/
theorem tendsto_det_one_add_submatrix_of_summable_norm [SeminormedCommRing R] [CompleteSpace R]
    (A : Matrix ι ι R) (hA : Summable fun ij : ι × ι ↦ ‖A ij.1 ij.2‖) :
    Tendsto (fun S : Finset ι ↦ (1 + A.submatrix (Subtype.val : S → ι) Subtype.val).det)
      atTop (𝓝 (∑' s : Finset ι, A.principalMinor s)) := by
  have h := (summable_principalMinor_of_summable_norm A hA).hasSum.comp
    tendsto_finset_powerset_atTop_atTop
  simpa only [Function.comp_def, det_one_add_submatrix_eq_sum_principalMinor] using h

end Matrix

namespace TauCeti

/-- **Infinite determinants indexed by `ℤ`.** Over a complete seminormed commutative ring, if
`∑_{m, n ∈ ℤ} ‖B m n‖ < ∞`, then the determinants of `1 + B` restricted to `[-N, N]²` converge as
`N → ∞`, and the limit is the sum of all principal minors of `B`, the empty minor counting
`1`. -/
theorem tendsto_det_one_add_of_summable {R : Type*} [SeminormedCommRing R] [CompleteSpace R]
    (B : ℤ → ℤ → R) (hB : Summable fun p : ℤ × ℤ ↦ ‖B p.1 p.2‖) :
    ∃ D : R, Tendsto (fun N : ℕ ↦ Matrix.det (Matrix.of fun i j : Finset.Icc (-(N : ℤ)) N ↦
        (if i = j then 1 else 0) + B i j)) atTop (𝓝 D) ∧
      HasSum (fun s : Finset ℤ ↦ Matrix.det (Matrix.of fun i j : s ↦ B i j)) D := by
  have hminor (s : Finset ℤ) :
      (Matrix.of B).principalMinor s = Matrix.det (Matrix.of fun i j : s ↦ B i j) := by
    rw [Matrix.principalMinor_def]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
  refine ⟨∑' s : Finset ℤ, (Matrix.of B).principalMinor s, ?_, ?_⟩
  · convert (Matrix.tendsto_det_one_add_submatrix_of_summable_norm (Matrix.of B) hB).comp
      Finset.tendsto_Icc_neg using 2 with N
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Subtype.ext_iff]
  · simpa only [hminor] using
      (Matrix.summable_principalMinor_of_summable_norm (Matrix.of B) hB).hasSum

end TauCeti
