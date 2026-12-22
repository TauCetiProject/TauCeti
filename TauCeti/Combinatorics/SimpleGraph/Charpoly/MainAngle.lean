/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.MainEigenvalue
import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Charpoly.Complement
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The characteristic polynomial of the complement from the main angles

Let `G` be a simple graph on `n` vertices with adjacency matrix `A`, and let `β_θ` be the main
angle of `θ`. Off the spectrum the sum of the entries of the resolvent `(z - A)⁻¹` is
`n ∑_θ β_θ² / (z - θ)`, the sum over the distinct eigenvalues. Hence the characteristic polynomial
of the complement is determined by the characteristic polynomial of `G` and its main angles:
`p_{Gᶜ}(t) = (-1)ⁿ p_G(-t-1) (1 - n ∑_θ β_θ² / (t + 1 + θ))`. This holds whenever `-t - 1` is not a
main eigenvalue of `G`; at an eigenvalue that is not main both sides are `0`.

## Main results

* `SimpleGraph.sum_inv_smul_one_sub_adjMatrix_apply`: the sum of the entries of the resolvent, from
  the main angles.
* `SimpleGraph.neg_sub_one_mem_adjSpectrum_compl`: an eigenvalue `θ` that is not main gives the
  eigenvalue `-θ - 1` of the complement.
* `SimpleGraph.eval_charpoly_compl`: the characteristic polynomial of the complement.
* `SimpleGraph.adjSpectrum_compl_eq_of_mainAngle_eq`: two graphs with the same adjacency spectrum
  and the same main angles have complements with the same adjacency spectrum.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press (2010),
  Proposition 2.1.3, p. 25.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Off the spectrum, the sum of the entries of the resolvent `(z - A)⁻¹` of the adjacency matrix
is `n ∑_θ β_θ² / (z - θ)`, the sum over the distinct eigenvalues `θ`. -/
theorem sum_inv_smul_one_sub_adjMatrix_apply {z : ℝ} (hz : z ∉ G.adjSpectrum) :
    ∑ x, ∑ y, (z • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ x y =
      Fintype.card V * ∑ θ ∈ G.adjSpectrum.toFinset, G.mainAngle θ ^ 2 / (z - θ) := by
  have key : ∑ x, ∑ y, (G.adjMatrix ℝ - z • (1 : Matrix V V ℝ))⁻¹ x y =
      inner ℝ onesVec (toEuclideanLin (G.adjMatrix ℝ - z • 1)⁻¹ onesVec) := by
    simp [toLpLin_apply, mulVec, dotProduct]
  have hneg : (z • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)⁻¹ = -(G.adjMatrix ℝ - z • 1)⁻¹ := by
    rw [← neg_sub, ← neg_one_smul ℝ (G.adjMatrix ℝ - z • 1), nonsing_inv_smul, inv_neg_one,
      neg_one_smul]
  rw [hneg]
  simp only [Matrix.neg_apply, sum_neg_distrib]
  rw [key, (G.isHermitian_adjMatrix ℝ).toEuclideanLin_inv_sub_smul_one_apply_eq_sum
    (fun x ↦ Multiset.mem_toFinset.mpr (G.eigenvalues_mem_adjSpectrum x))
    (mt G.mem_adjSpectrum_iff.mpr hz), inner_sum, ← sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [inner_smul_right, RCLike.ofReal_real_eq_id, id_eq, ← adjEigenspace_def,
    inner_onesVec_starProjection_adjEigenspace, ← neg_sub z θ, inv_neg]
  -- with `(θ - z)⁻¹ = -(z - θ)⁻¹` the rest is a ring identity
  ring

/-- If `θ` is an adjacency eigenvalue that is not main, then `-θ - 1` is an adjacency eigenvalue of
the complement. -/
theorem neg_sub_one_mem_adjSpectrum_compl {θ : ℝ} (hθ : θ ∈ G.adjSpectrum)
    (hm : ¬ G.IsMainEigenvalue θ) : -θ - 1 ∈ Gᶜ.adjSpectrum := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (G.adjEigenspace_ne_bot_iff.mpr hθ)
  refine Gᶜ.adjEigenspace_ne_bot_iff.mp ((Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv0⟩)
  have hsum : ∑ x, v x = 0 := by
    by_contra h
    exact hm (isMainEigenvalue_iff.mpr ⟨v, hv, by rwa [inner_onesVec_right]⟩)
  rw [mem_adjEigenspace_iff] at hv ⊢
  rw [adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix, sub_mulVec, sub_mulVec, one_mulVec, hv]
  ext x
  simp only [Pi.sub_apply, mulVec, dotProduct, of_apply, Pi.one_apply, one_mul, hsum, zero_sub,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **The characteristic polynomial of the complement.** If `-t - 1` is not a main eigenvalue of
`G`, then `p_{Gᶜ}(t) = (-1)ⁿ p_G(-t-1) (1 - n ∑_θ β_θ² / (t + 1 + θ))`, the sum over the distinct
adjacency eigenvalues `θ` of `G`. -/
theorem eval_charpoly_compl (t : ℝ) (ht : ∀ θ, G.IsMainEigenvalue θ → t + 1 + θ ≠ 0) :
    (Gᶜ.adjMatrix ℝ).charpoly.eval t =
      (-1) ^ Fintype.card V * (G.adjMatrix ℝ).charpoly.eval (-t - 1) *
        (1 - Fintype.card V * ∑ θ ∈ G.adjSpectrum.toFinset, G.mainAngle θ ^ 2 / (t + 1 + θ)) := by
  by_cases hz : -t - 1 ∈ G.adjSpectrum
  · -- At an eigenvalue that is not main, both characteristic polynomials vanish.
    have hc := G.neg_sub_one_mem_adjSpectrum_compl hz fun h ↦ ht _ h (by ring)
    rw [show -(-t - 1) - 1 = t by ring, adjSpectrum_eq_roots_charpoly] at hc
    rw [adjSpectrum_eq_roots_charpoly] at hz
    rw [Polynomial.isRoot_of_mem_roots hc, Polynomial.isRoot_of_mem_roots hz, mul_zero, zero_mul]
  · have h := G.neg_one_pow_mul_eval_charpoly_adjMatrix_compl (mt G.mem_adjSpectrum_iff.mpr hz)
    rw [show -(-t - 1) - 1 = t by ring, G.sum_inv_smul_one_sub_adjMatrix_apply hz] at h
    have hs (θ : ℝ) : G.mainAngle θ ^ 2 / (-t - 1 - θ) = -(G.mainAngle θ ^ 2 / (t + 1 + θ)) := by
      rw [← div_neg]; congr 1; ring
    simp only [hs, sum_neg_distrib, mul_neg, ← sub_eq_add_neg] at h
    -- multiply `h` by `(-1)ⁿ`, using `(-1)ⁿ (-1)ⁿ = 1`
    rw [mul_assoc, ← h, ← mul_assoc, ← mul_pow]
    norm_num

variable {G} in
/-- **The spectrum and the main angles determine the spectrum of the complement.** If `G` and `H`
have the same adjacency spectrum and the same main angles at its elements, then their complements
have the same adjacency spectrum. -/
theorem adjSpectrum_compl_eq_of_mainAngle_eq {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hs : G.adjSpectrum = H.adjSpectrum)
    (hβ : ∀ θ ∈ G.adjSpectrum, G.mainAngle θ = H.mainAngle θ) :
    Gᶜ.adjSpectrum = Hᶜ.adjSpectrum := by
  have hcard : Fintype.card V = Fintype.card W := by
    rw [← G.card_adjSpectrum, hs, H.card_adjSpectrum]
  have hchar : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
    rw [charpoly_adjMatrix_eq_prod, charpoly_adjMatrix_eq_prod, hs]
  rw [adjSpectrum_eq_roots_charpoly, adjSpectrum_eq_roots_charpoly]
  congr 1
  -- The two polynomials agree off the finitely many poles of the formula.
  refine Polynomial.eq_of_infinite_eval_eq _ _ <|
    (G.adjSpectrum.toFinset.image fun θ ↦ -θ - 1).finite_toSet.infinite_compl.mono fun t ht ↦ ?_
  have hpole (θ : ℝ) (hθ : θ ∈ G.adjSpectrum) : t + 1 + θ ≠ 0 := fun h ↦ ht <| by
    simp only [coe_image, Set.mem_image, SetLike.mem_coe, Multiset.mem_toFinset]
    exact ⟨θ, hθ, by linarith⟩
  rw [Set.mem_ofPred_eq, G.eval_charpoly_compl t fun θ h ↦ hpole θ h.mem_adjSpectrum,
    H.eval_charpoly_compl t fun θ h ↦ hpole θ (hs ▸ h.mem_adjSpectrum), hcard, hchar, hs,
    Finset.sum_congr rfl fun θ hθ ↦ by rw [hβ θ (hs ▸ Multiset.mem_toFinset.mp hθ)]]

end SimpleGraph
