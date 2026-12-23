/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Matrix.SpectralMeasure.Vector
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# Support of a scalar matrix spectral measure

`Matrix.IsHermitian.mem_support_vectorSpectralMeasure_iff` characterizes the support of
`Matrix.IsHermitian.vectorSpectralMeasure` as the eigenvalues whose eigenspaces are not orthogonal
to the given vector. Its finite support counts the contributing eigenvalues without multiplicity.
-/

public section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- A point belongs to the support of the scalar spectral measure exactly when it is an
eigenvalue with a nonzero coordinate of `b` in the corresponding part of the eigenbasis. -/
theorem mem_support_vectorSpectralMeasure_iff_exists_eigenvectorBasis_repr_ne_zero
    (hA : A.IsHermitian) (b : ι → 𝕜) {t : ℝ} :
    t ∈ (hA.vectorSpectralMeasure b).support ↔
      ∃ i, hA.eigenvalues i = t ∧ hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i ≠ 0 := by
  classical
  rw [hA.vectorSpectralMeasure_eq_sum, Measure.support_finset_sum]
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
  refine exists_congr fun i ↦ ?_
  by_cases hi : hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i = 0
  · simp [hi]
  · have hweight : ENNReal.ofReal (‖hA.eigenvectorBasis.repr (WithLp.toLp 2 b) i‖ ^ 2) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (norm_pos_iff.mpr hi) _)
    rw [Measure.support_smul_measure _ _ hweight, Measure.support_dirac, closure_singleton]
    simp [hi, eq_comm]

/-- The support of the scalar spectral measure consists of the real eigenvalues of `A`
whose eigenspaces are not orthogonal to `b`. -/
theorem mem_support_vectorSpectralMeasure_iff (hA : A.IsHermitian) (b : ι → 𝕜) {t : ℝ} :
    t ∈ (hA.vectorSpectralMeasure b).support ↔
      ∃ v : ι → 𝕜, A *ᵥ v = (t : 𝕜) • v ∧ star v ⬝ᵥ b ≠ 0 := by
  rw [hA.mem_support_vectorSpectralMeasure_iff_exists_eigenvectorBasis_repr_ne_zero]
  let B := hA.eigenvectorBasis
  constructor
  · rintro ⟨i, hit, hi⟩
    refine ⟨⇑(B i), ?_, ?_⟩
    · rw [← hit, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact hA.mulVec_eigenvectorBasis i
    · simpa only [B, OrthonormalBasis.repr_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, dotProduct_comm] using hi
  · rintro ⟨v, hv, hinner⟩
    let x : EuclideanSpace 𝕜 ι := WithLp.toLp 2 v
    let y : EuclideanSpace 𝕜 ι := WithLp.toLp 2 b
    have hx : A.toEuclideanLin x = (t : 𝕜) • x := by
      apply WithLp.ofLp_injective 2
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, x] using hv
    have hsum : (∑ i, conj (B.repr x i) * B.repr y i) ≠ 0 := by
      rw [← B.inner_eq_sum_repr]
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, x, y, WithLp.ofLp_toLp, dotProduct_comm]
        using hinner
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    obtain ⟨hxi, hyi⟩ := mul_ne_zero_iff.mp hi
    have hxi' : B.repr x i ≠ 0 := by simpa only [starRingEnd_apply, star_ne_zero] using hxi
    exact ⟨i, RCLike.ofReal_injective
      (B.eq_of_repr_ne_zero_of_apply_eq_smul hA.toEuclideanLin_eigenvectorBasis hx hxi'), hyi⟩

/-- Every point in the support of a scalar spectral measure is an eigenvalue of the matrix. -/
theorem support_vectorSpectralMeasure_subset_range_eigenvalues (hA : A.IsHermitian) (b : ι → 𝕜) :
    (hA.vectorSpectralMeasure b).support ⊆ Set.range hA.eigenvalues := by
  intro t ht
  obtain ⟨i, hi, -⟩ :=
    (hA.mem_support_vectorSpectralMeasure_iff_exists_eigenvectorBasis_repr_ne_zero b).mp ht
  exact ⟨i, hi⟩

/-- Any set containing all eigenvalues contains the support of every scalar spectral measure. -/
theorem support_vectorSpectralMeasure_subset (hA : A.IsHermitian) {s : Set ℝ}
    (hs : ∀ i, hA.eigenvalues i ∈ s) (b : ι → 𝕜) :
    (hA.vectorSpectralMeasure b).support ⊆ s :=
  (hA.support_vectorSpectralMeasure_subset_range_eigenvalues b).trans (Set.range_subset_iff.mpr hs)

/-- The scalar spectral measure of a Hermitian matrix has finite support. -/
theorem finite_support_vectorSpectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜) :
    (hA.vectorSpectralMeasure b).support.Finite :=
  (Set.finite_range hA.eigenvalues).subset
    (hA.support_vectorSpectralMeasure_subset_range_eigenvalues b)

end Matrix.IsHermitian
