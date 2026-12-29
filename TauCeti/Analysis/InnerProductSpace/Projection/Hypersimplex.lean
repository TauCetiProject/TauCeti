/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Diagonal
import TauCeti.Analysis.InnerProductSpace.SchurHorn

/-!
# Projector diagonals fill the hypersimplex

The diagonal of the orthogonal projector onto an `n`-dimensional subspace of `EuclideanSpace 𝕜 ι`
has entries in `[0, 1]` with sum `n`. Horn's lemma is the converse: every such vector is the
diagonal of the projector onto some `n`-dimensional subspace. So the projector diagonals of the
`n`-dimensional subspaces are exactly the points of the hypersimplex
`{d ∈ [0, 1]^ι | ∑ᵢ dᵢ = n}`, over `ℝ` as well as over `ℂ`.

For the proof, a coordinate subspace has the indicator of its coordinates as projector diagonal,
and this indicator majorizes every point of the hypersimplex. Rotating a subspace in a coordinate
plane realizes the Robin Hood transfers of its projector diagonal, and these lead from a vector to
every vector it majorizes.

If only an upper bound `∑ᵢ dᵢ ≤ n` is known, then `d` is still dominated by the projector diagonal
of a subspace of dimension at most `n`.

## Main results

* `Submodule.exists_finrank_eq_projectorDiagonal_eq_iff`: the projector diagonals of the
  `n`-dimensional subspaces are the vectors in `[0, 1]^ι` with sum `n`.
* `Submodule.exists_finrank_le_le_projectorDiagonal`: a vector in `[0, 1]^ι` with sum at most `n`
  is dominated by the projector diagonal of a subspace of dimension at most `n`.

## References

* A. Horn, *Doubly stochastic matrices and the diagonal of a rotation matrix*, Amer. J. Math.
  **76** (1954), 620–630.
* A. Pinkus, *n-Widths in Approximation Theory*, Springer (1985), Chapter VI, Lemma 2.8.
-/

public section

open Finset Module TauCeti

namespace Submodule

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The projector diagonals of the `n`-dimensional subspaces are closed under Robin Hood
transfers. -/
private theorem exists_projectorDiagonal_eq_robinHood (U : Submodule 𝕜 (EuclideanSpace 𝕜 ι))
    (i j : ι) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ U.projectorDiagonal i - U.projectorDiagonal j) :
    ∃ V : Submodule 𝕜 (EuclideanSpace 𝕜 ι), finrank 𝕜 V = finrank 𝕜 U ∧
      V.projectorDiagonal = robinHood U.projectorDiagonal i j δ := by
  have hdiag (e : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (k : ι) :
      RCLike.re (inner 𝕜 (U.starProjection.toLinearMap (e k)) (e k)) =
        ‖U.starProjection (e k)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), U.inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (U.starProjection_apply_mem _), ← inner_re_symm]
    rfl
  have hstd : (fun k ↦ ‖U.starProjection (EuclideanSpace.basisFun ι 𝕜 k)‖ ^ 2) =
      U.projectorDiagonal := by
    ext k
    rw [projectorDiagonal_eq_norm_sq, EuclideanSpace.basisFun_apply]
  obtain ⟨e, he⟩ :=
    U.starProjection_isSymmetric.exists_orthonormalBasis_re_inner_apply_self_eq_robinHood
    (EuclideanSpace.basisFun ι 𝕜) i j hδ (by simpa only [hdiag, congrFun hstd] using hδ')
  simp only [hdiag, hstd] at he
  -- Carry the rotated basis back to the standard one.
  refine ⟨U.map (e.repr.toLinearEquiv : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι),
    LinearEquiv.finrank_map_eq _ _, ?_⟩
  rw [← he]
  ext k
  rw [projectorDiagonal_eq_norm_sq, starProjection_map_apply, LinearIsometryEquiv.norm_map,
    e.repr_symm_single]

omit [DecidableEq ι] in
/-- A vector in `[0, 1]^ι` whose entries sum to `#s` is majorized by the indicator of `s`. -/
private theorem majorizes_indicator_one {d : ι → ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) {s : Finset ι}
    (hd : ∑ i, d i = #s) : Majorizes d ((s : Set ι).indicator 1) := by
  classical
  have hsum (t : Finset ι) : ∑ i ∈ t, (s : Set ι).indicator (1 : ι → ℝ) i = #(t ∩ s) := by
    simp [Set.indicator_apply]
  refine majorizes_iff.2 ⟨by rw [hd, hsum, univ_inter], fun m ↦ maxSubsetSum_le_iff.2 fun t ht ↦ ?_⟩
  -- Compare with a set of the same size that is contained in `s` or contains `s`.
  obtain ⟨u, hu, hle⟩ : ∃ u : Finset ι, #u = #t ∧ ∑ i ∈ t, d i ≤ #(u ∩ s) := by
    rcases le_total #t #s with h | h
    · obtain ⟨u, hus, hu⟩ := exists_subset_card_eq h
      refine ⟨u, hu, ?_⟩
      rw [inter_eq_left.2 hus, hu]
      simpa using sum_le_card_nsmul t d 1 fun i _ ↦ h1 i
    · obtain ⟨u, hsu, hu⟩ := exists_superset_card_eq h t.card_le_univ
      refine ⟨u, hu, ?_⟩
      rw [inter_eq_right.2 hsu, ← hd]
      exact sum_le_univ_sum_of_nonneg h0
  exact (hle.trans_eq (hsum u).symm).trans (sum_le_maxSubsetSum (hu.trans ht))

/-- **Horn's lemma.** A real vector `d` is the diagonal of the orthogonal projector onto some
`n`-dimensional subspace of `EuclideanSpace 𝕜 ι` exactly when its entries lie in `[0, 1]` and sum
to `n`. -/
theorem exists_finrank_eq_projectorDiagonal_eq_iff {n : ℕ} {d : ι → ℝ} :
    (∃ U : Submodule 𝕜 (EuclideanSpace 𝕜 ι), finrank 𝕜 U = n ∧ U.projectorDiagonal = d) ↔
      0 ≤ d ∧ d ≤ 1 ∧ ∑ i, d i = n := by
  refine ⟨?_, fun ⟨h0, h1, hd⟩ ↦ ?_⟩
  · rintro ⟨U, rfl, rfl⟩
    exact ⟨U.projectorDiagonal_nonneg, U.projectorDiagonal_le_one, U.sum_projectorDiagonal⟩
  have hn : n ≤ #(univ : Finset ι) := by
    have h := sum_le_card_nsmul univ d 1 fun i _ ↦ h1 i
    rw [hd, nsmul_one] at h
    exact_mod_cast h
  obtain ⟨s, -, rfl⟩ := exists_subset_card_eq hn
  refine (majorizes_indicator_one h0 h1 hd).mem_of_forall_robinHood_mem
    (K := {d | ∃ U : Submodule 𝕜 (EuclideanSpace 𝕜 ι), finrank 𝕜 U = #s ∧
      U.projectorDiagonal = d}) ?_ ⟨_, finrank_span_image_single s, projectorDiagonal_span_single _⟩
  rintro _ ⟨U, hU, rfl⟩ i j δ hδ hδ'
  obtain ⟨V, hV, h⟩ := U.exists_projectorDiagonal_eq_robinHood i j hδ hδ'
  exact ⟨V, hV.trans hU, h⟩

/-- A vector with entries in `[0, 1]` and sum at most `n` is dominated by the diagonal of the
orthogonal projector onto some subspace of dimension at most `n`. -/
theorem exists_finrank_le_le_projectorDiagonal {n : ℕ} {d : ι → ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1)
    (hd : ∑ i, d i ≤ n) :
    ∃ U : Submodule 𝕜 (EuclideanSpace 𝕜 ι), finrank 𝕜 U ≤ n ∧ d ≤ U.projectorDiagonal := by
  rcases le_or_gt (Fintype.card ι) n with hn | hn
  · exact ⟨⊤, by simpa using hn, by simpa using h1⟩
  -- Move `d` towards the constant vector `1` until the sum is `n`.
  have hN : (n : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hpos : 0 < (Fintype.card ι : ℝ) - ∑ i, d i := by linarith
  set c := (n - ∑ i, d i) / (Fintype.card ι - ∑ i, d i)
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hpos.le
  have hc1 : c ≤ 1 := (div_le_one hpos).2 (by linarith)
  have hle (i : ι) : d i ≤ d i + c * (1 - d i) :=
    le_add_of_nonneg_right (mul_nonneg hc0 (sub_nonneg.2 (h1 i)))
  obtain ⟨U, hU, h⟩ := (exists_finrank_eq_projectorDiagonal_eq_iff (𝕜 := 𝕜) (n := n)
    (d := fun i ↦ d i + c * (1 - d i))).2 ⟨fun i ↦ (h0 i).trans (hle i), fun i ↦ by
      have : d i ≤ 1 := h1 i
      change d i + c * (1 - d i) ≤ 1
      nlinarith, by
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_one, card_univ,
      div_mul_cancel₀ _ hpos.ne']
    ring⟩
  exact ⟨U, hU.le, h ▸ hle⟩

end Submodule
