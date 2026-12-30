/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.RCLike.Basic
public import TauCeti.LinearAlgebra.Matrix.Realify
public import Mathlib.Analysis.Matrix.Order
import TauCeti.Data.Finset.Sum

/-!
# Positivity, norms and functional calculus of realified matrices

Realification preserves and reflects positive semidefiniteness. This allows Hermitian
covariance matrices to be used as real covariance matrices after splitting coordinates
into real and imaginary parts. The quadratic form of the realification is the real part
of the original Hermitian quadratic form. Positivity is transported using Mathlib's
`CStarAlgebra.nonneg_iff_eq_star_mul_self` and recovered from the quadratic form.

For an arbitrary `𝕜`-matrix `A`, we also record that `A.realify` has twice the squared Frobenius
norm (`Matrix.sum_sq_realify`) and the same Euclidean `ℓ²` operator norm
(`Matrix.l2_opNorm_realify`) as `A`.

After realification, the induced row-sum infinity norm of a rectangular matrix over an `RCLike`
field is the largest row sum of absolute real and imaginary parts of the original matrix
(`Matrix.linfty_opNNNorm_realify`, taken in `ℝ≥0` so that an empty row index type is covered, and
its real-valued form `Matrix.linfty_opNorm_realify`). It therefore lies between the original norm
and `√2` times that norm (`Matrix.linfty_opNorm_le_linfty_opNorm_realify`,
`Matrix.linfty_opNorm_realify_le_sqrt_two_mul`, with the `ℝ≥0` counterparts
`Matrix.linfty_opNNNorm_le_linfty_opNNNorm_realify` and
`Matrix.linfty_opNNNorm_realify_le_sqrt_two_mul`).

A square matrix and its realification have the same real spectrum (`Matrix.spectrum_realify`),
since realification preserves and reflects invertibility. As realification is a continuous
homomorphism of `ℝ`-algebras with involution (`Matrix.realifyStarAlgHom`), it commutes with the
continuous functional calculus, `(f A).realify = f A.realify` for every real function `f`
(`Matrix.realify_cfc`), and in particular with real powers and square roots
(`Matrix.realify_rpow`, `Matrix.realify_sqrt`). These identities need no hypotheses, because the
two sides vanish together outside the domain of the functional calculus.
-/

public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-- Realification preserves and reflects positive semidefiniteness. The index type may be
infinite. -/
@[simp]
theorem posSemidef_realify_iff {A : Matrix n n 𝕜} :
    A.realify.PosSemidef ↔ A.PosSemidef := by
  classical
  wlog hn : Finite n generalizing n
  · -- Compare the finite principal blocks of `A` with the blocks of its realification.
    rw [posSemidef_iff_submatrix_finset (M := A),
      posSemidef_iff_submatrix_of_forall_finset
        (fun t : Finset n ↦ Sum.map ((↑) : t → n) ((↑) : t → n))
        Finset.exists_subset_range_sumMap_val]
    refine forall_congr' fun t ↦ ?_
    rw [← realify_submatrix]
    exact this inferInstance
  let : Fintype n := Fintype.ofFinite n
  constructor
  · intro h
    have hA : A.IsHermitian := by
      apply realify_injective
      rw [realify_conjTranspose, ← conjTranspose_eq_transpose_of_trivial, h.isHermitian.eq]
    refine .of_dotProduct_mulVec_nonneg hA fun z ↦ ?_
    rw [RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · rw [← dotProduct_realify_mulVec]
      simpa using h.dotProduct_mulVec_nonneg
        (Sum.elim (fun i ↦ RCLike.re (z i)) (fun i ↦ RCLike.im (z i)))
    · exact RCLike.conj_eq_iff_im.mp (hA.star_dotProduct_mulVec_comm z z)
  · intro h
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    rw [hB, star_eq_conjTranspose, realify_mul, realify_conjTranspose,
      ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _

/-- Realification preserves and reflects positive definiteness. The index type may be
infinite. -/
@[simp]
theorem posDef_realify_iff {A : Matrix n n 𝕜} :
    A.realify.PosDef ↔ A.PosDef := by
  classical
  wlog hn : Finite n generalizing n
  · rw [posDef_iff_submatrix_finset (M := A),
      posDef_iff_submatrix_of_forall_finset
        (fun t : Finset n ↦ Sum.map ((↑) : t → n) ((↑) : t → n))
        (fun t ↦ Sum.map_injective.2 ⟨Subtype.coe_injective, Subtype.coe_injective⟩)
        Finset.exists_subset_range_sumMap_val]
    refine forall_congr' fun t ↦ ?_
    rw [← realify_submatrix]
    exact this inferInstance
  let _ := Fintype.ofFinite n
  constructor
  · intro hR
    have hA : A.PosSemidef := posSemidef_realify_iff.mp hR.posSemidef
    refine PosDef.of_dotProduct_mulVec_pos hA.isHermitian fun z hz ↦ ?_
    rw [RCLike.pos_iff]
    refine ⟨?_, RCLike.conj_eq_iff_im.mp (hA.isHermitian.star_dotProduct_mulVec_comm z z)⟩
    let y : n ⊕ n → ℝ :=
      Sum.elim (fun i ↦ RCLike.re (z i)) (fun i ↦ RCLike.im (z i))
    have hy : y ≠ 0 := by
      intro hy
      apply hz
      funext i
      apply RCLike.ext
      · simpa [y] using congr_fun hy (Sum.inl i)
      · simpa [y] using congr_fun hy (Sum.inr i)
    rw [← dotProduct_realify_mulVec]
    exact hR.dotProduct_mulVec_pos hy
  · intro hA
    have hR : A.realify.PosSemidef := posSemidef_realify_iff.mpr hA.posSemidef
    exact hR.posDef_iff_isUnit.mpr (isUnit_realify_iff.mpr hA.isUnit)

/-- Realification preserves and reflects nonnegativity in the Loewner order. -/
@[simp]
theorem realify_nonneg_iff {A : Matrix n n 𝕜} : 0 ≤ A.realify ↔ 0 ≤ A := by
  rw [nonneg_iff_posSemidef, nonneg_iff_posSemidef, posSemidef_realify_iff]

/-- The sum of squared entries of `A.realify` is twice the sum of squared norms of `A`. -/
theorem sum_sq_realify {m : Type*} [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    (∑ p, ∑ q, A.realify p q ^ 2) = 2 * ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, realify_apply_inl_inl, realify_apply_inl_inr,
    realify_apply_inr_inl, realify_apply_inr_inr, neg_sq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  linarith [(RCLike.normSq_eq_def' (A i j)).symm.trans (RCLike.normSq_apply (A i j))]

private noncomputable def reImToLp {α : Type*} (v : α → 𝕜) : EuclideanSpace ℝ (α ⊕ α) :=
  WithLp.toLp 2 (Sum.elim (fun j ↦ RCLike.re (v j)) (fun j ↦ RCLike.im (v j)))

private theorem norm_reImToLp {α : Type*} [Fintype α] (v : α → 𝕜) :
    ‖reImToLp v‖ = ‖(WithLp.toLp 2 v : EuclideanSpace 𝕜 α)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [reImToLp, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
  rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]; ring

private theorem toEuclideanLin_realify_reImToLp {m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (z : n → 𝕜) :
    A.realify.toEuclideanLin (reImToLp z) = reImToLp (A *ᵥ z) := by
  ext (i | i) <;>
  · simp only [reImToLp, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, realify_apply_inl_inl, realify_apply_inl_inr, realify_apply_inr_inl,
      realify_apply_inr_inr, neg_mul, Finset.sum_neg_distrib, map_sum, RCLike.mul_re,
      RCLike.mul_im, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring

/-- Realification preserves the `ℓ²` operator norm of rectangular matrices. -/
@[simp]
theorem l2_opNorm_realify {m : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A.realify‖ = ‖A‖ := by
  rw [Matrix.l2_opNorm_def A.realify, Matrix.l2_opNorm_def A]
  set TR := (toEuclideanLin (𝕜 := ℝ) (m := m ⊕ m) (n := n ⊕ n)).trans
    LinearMap.toContinuousLinearMap A.realify
  set TK := (toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A
  have hTR_apply (w : EuclideanSpace ℝ (n ⊕ n)) : TR w = A.realify.toEuclideanLin w := by
    simp [TR]
  have hTK_apply (z : EuclideanSpace 𝕜 n) : TK z = WithLp.toLp 2 (A *ᵥ z.ofLp) := by
    simp [TK, toLpLin_apply]
  refine le_antisymm (TR.opNorm_le_bound (norm_nonneg TK) fun w ↦ ?_)
    (TK.opNorm_le_bound (norm_nonneg TR) fun z ↦ ?_)
  · obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
    · let w₁ : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j ↦ (w.ofLp (.inl j) : 𝕜)
      let w₂ : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j ↦ (w.ofLp (.inr j) : 𝕜)
      have hw_sq : ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 = ‖w‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, w₁, w₂, sq_abs]
      have hsq_eq (u : EuclideanSpace 𝕜 m) (i : m) :
          ‖u.ofLp i‖ ^ 2 = (RCLike.re (u.ofLp i)) ^ 2 := by
        rw [← RCLike.normSq_eq_def', RCLike.normSq_apply, RCLike.im_eq_zero hI]; ring
      have hTR_sq : ‖TR w‖ ^ 2 = ‖TK w₁‖ ^ 2 + ‖TK w₂‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
        · have hinl : (TR w).ofLp (.inl i) = RCLike.re ((TK w₁).ofLp i) := by
            simp [hTR_apply, hTK_apply, toLpLin_apply, w₁, mulVec, dotProduct,
              Fintype.sum_sum_type, RCLike.im_eq_zero hI]
          rw [hsq_eq, hinl, Real.norm_eq_abs, sq_abs]
        · have hinr : (TR w).ofLp (.inr i) = RCLike.re ((TK w₂).ofLp i) := by
            simp [hTR_apply, hTK_apply, toLpLin_apply, w₂, mulVec, dotProduct,
              Fintype.sum_sum_type, RCLike.im_eq_zero hI]
          rw [hsq_eq, hinr, Real.norm_eq_abs, sq_abs]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hTR_sq.trans_le ?_)
      exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (TK.le_opNorm w₁) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (TK.le_opNorm w₂) 2)).trans_eq
        (by simp_rw [mul_pow, ← hw_sq]; ring)
    · let z : n → 𝕜 := fun j ↦ (w.ofLp (.inl j) : 𝕜) + (w.ofLp (.inr j) : 𝕜) * RCLike.I
      have hw : w = reImToLp z := by
        ext (j | j) <;> simp [reImToLp, z, RCLike.mul_re, RCLike.mul_im, hI]
      have hnorm_eq : ‖TR w‖ = ‖TK (WithLp.toLp 2 z)‖ := by
        simpa [hTR_apply, hTK_apply, hw, toEuclideanLin_realify_reImToLp] using
          norm_reImToLp (A *ᵥ z)
      rw [hnorm_eq, hw, norm_reImToLp]
      exact TK.le_opNorm (WithLp.toLp 2 z)
  · rw [hTK_apply, ← norm_reImToLp (A *ᵥ z.ofLp), ← toEuclideanLin_realify_reImToLp A z.ofLp,
      ← hTR_apply, ← norm_reImToLp z.ofLp]
    exact TR.le_opNorm (reImToLp z.ofLp)

end Matrix

/-! ### Spectra and the continuous functional calculus -/

namespace Matrix

section FunctionalCalculus

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]

section Unital

variable [DecidableEq ι]

/-- A square matrix and its realification have the same real spectrum. -/
@[simp]
theorem spectrum_realify (A : Matrix ι ι 𝕜) : spectrum ℝ A.realify = spectrum ℝ A := by
  ext r
  have h : (algebraMap ℝ (Matrix ι ι 𝕜) r - A).realify = algebraMap ℝ _ r - A.realify := by
    rw [← realifyAlgHom_apply, map_sub, AlgHom.commutes, realifyAlgHom_apply]
  rw [spectrum.mem_iff, spectrum.mem_iff, ← h, isUnit_realify_iff]

/-- **Realification commutes with the continuous functional calculus**: for every real function
`f`, `f(A)` realifies to `f(A_ℝ)`. This holds without hypotheses: if `A` is not self-adjoint, or
`f` is not continuous on its spectrum, both sides are zero. -/
@[simp]
theorem realify_cfc (f : ℝ → ℝ) (A : Matrix ι ι 𝕜) : (cfc f A).realify = cfc f A.realify := by
  by_cases hA : IsSelfAdjoint A
  · by_cases hf : ContinuousOn f (spectrum ℝ A)
    · -- Realification is a star-algebra homomorphism, continuous since it is linear between
      -- finite-dimensional spaces.
      have hc : Continuous (realifyStarAlgHom ι 𝕜) :=
        (realifyStarAlgHom ι 𝕜).toAlgHom.toLinearMap.continuous_of_finiteDimensional
      simpa using (realifyStarAlgHom ι 𝕜).map_cfc f A hf hc hA (by simpa using hA)
    · rw [cfc_apply_of_not_continuousOn A hf,
        cfc_apply_of_not_continuousOn _ (by rwa [spectrum_realify]), realify_zero]
  · rw [cfc_apply_of_not_predicate A hA,
      cfc_apply_of_not_predicate _ (by rwa [isSelfAdjoint_realify_iff]), realify_zero]

/-- Realification commutes with real powers. Both sides are zero when `A` is not positive
semidefinite. -/
@[simp]
theorem realify_rpow (A : Matrix ι ι 𝕜) (y : ℝ) : (A ^ y).realify = A.realify ^ y := by
  by_cases hA : 0 ≤ A
  · rw [CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real (realify_nonneg_iff.2 hA), realify_cfc]
  · rw [CFC.rpow_def, CFC.rpow_def, cfc_apply_of_not_predicate A hA,
      cfc_apply_of_not_predicate _ (realify_nonneg_iff.not.2 hA), realify_zero]

end Unital

open scoped Classical in
/-- Realification commutes with square roots. Both sides are zero when `A` is not positive
semidefinite. -/
@[simp]
theorem realify_sqrt (A : Matrix ι ι 𝕜) : (CFC.sqrt A).realify = CFC.sqrt A.realify := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, realify_rpow]

end FunctionalCalculus

end Matrix

namespace Matrix

section LinftyRealify

open scoped Matrix.Norms.Operator

/-- The induced row-sum infinity norm of a realification, as the largest row sum of absolute real
and imaginary parts of the original matrix. The supremum is taken in `ℝ≥0`, so the formula also
covers an empty row index type, where both sides are `0`. -/
theorem linfty_opNNNorm_realify
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖A.realify‖₊ =
      Finset.univ.sup fun i : m ↦ ∑ j, (‖RCLike.re (A i j)‖₊ + ‖RCLike.im (A i j)‖₊) := by
  have hinl (i : m) : (∑ q, ‖A.realify (Sum.inl i) q‖₊) =
      ∑ j, (‖RCLike.re (A i j)‖₊ + ‖RCLike.im (A i j)‖₊) := by
    simp [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hinr (i : m) : (∑ q, ‖A.realify (Sum.inr i) q‖₊) =
      ∑ j, (‖RCLike.re (A i j)‖₊ + ‖RCLike.im (A i j)‖₊) := by
    simp [Fintype.sum_sum_type, Finset.sum_add_distrib, add_comm]
  rw [linfty_opNNNorm_def, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  simp only [hinl, hinr, sup_idem]

/-- The induced row-sum infinity norm of a realification, in `ℝ`. -/
theorem linfty_opNorm_realify
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖A.realify‖ =
      ↑(Finset.univ.sup fun i : m ↦ ∑ j, (‖RCLike.re (A i j)‖₊ + ‖RCLike.im (A i j)‖₊)) := by
  rw [← coe_nnNorm, linfty_opNNNorm_realify]

/-- The nonnegative row-sum operator norm does not decrease under realification. -/
theorem linfty_opNNNorm_le_linfty_opNNNorm_realify
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖A‖₊ ≤ ‖A.realify‖₊ := by
  rw [linfty_opNNNorm_def, linfty_opNNNorm_realify]
  refine Finset.sup_mono_fun fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have := RCLike.norm_le_abs_re_add_abs_im (A i j)
  simpa only [← NNReal.coe_le_coe, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs] using this

/-- The induced row-sum infinity norm does not decrease under rectangular realification. -/
theorem linfty_opNorm_le_linfty_opNorm_realify
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖A‖ ≤ ‖A.realify‖ := by
  exact_mod_cast linfty_opNNNorm_le_linfty_opNNNorm_realify A

/-- Rectangular realification increases the nonnegative induced infinity norm by at most a factor
of `√2`. -/
theorem linfty_opNNNorm_realify_le_sqrt_two_mul
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖A.realify‖₊ ≤ NNReal.sqrt 2 * ‖A‖₊ := by
  rw [linfty_opNNNorm_realify, linfty_opNNNorm_def, NNReal.mul_finset_sup]
  refine Finset.sup_mono_fun fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have := RCLike.abs_re_add_abs_im_le_sqrt_two_mul_norm (A i j)
  simpa only [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, Real.coe_sqrt,
    NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs] using this

/-- Rectangular realification increases the induced infinity norm by at most a factor of `√2`:
`‖A.realify‖ ≤ √2 * ‖A‖`. -/
theorem linfty_opNorm_realify_le_sqrt_two_mul
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖A.realify‖ ≤ Real.sqrt 2 * ‖A‖ := by
  have := NNReal.coe_le_coe.mpr (linfty_opNNNorm_realify_le_sqrt_two_mul A)
  simpa only [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_ofNat, coe_nnNorm] using this

end LinftyRealify

end Matrix
