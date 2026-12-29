/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Gram
public import TauCeti.LinearAlgebra.Matrix.Compound
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Finset.Sort

/-!
# Compound matrices over the real and complex numbers

The compound matrices of a positive semidefinite matrix are positive semidefinite
(`Matrix.PosSemidef.compound`), and the compound of a real power is the real power of the compound
(`Matrix.PosSemidef.compound_rpow`).

The operator norm of the matrix of all minors of size `r` is the product of the `r`
largest singular values of the original matrix. This provides a norm bound for each
exterior-power factor in estimates for Schur matrices. The proof uses Cauchy–Binet on the
source Gram matrix, then diagonalizes that square matrix; it does not require the original
matrix to be square or to have full rank. For a diagram of columns, the product of the
compound norms is regrouped by rows, so each singular value is raised to the length of its row.

For the classical compound matrix identities see Horn and Johnson, *Matrix Analysis*,
second edition. The application to Schur matrix growth is as in `New.weylNormSq_schur_le`
in [lsernau/grh-lean, `Lib/GLn/SchurModule/SchurNorm.lean`][schur-norm].

[schur-norm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/SchurNorm.lean
-/

public section

open Finset Set.powersetCard
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]
variable {m n : Type*} [Fintype m] [Fintype n] [LinearOrder m] [LinearOrder n]

/-- The diagonal compound has operator norm given by the product of the `r` largest
entry norms, read in the decreasing enumeration `e`. -/
theorem l2_opNorm_compound_diagonal (e : Fin (Fintype.card n) ≃ n) (d : n → 𝕜)
    (hd : Antitone fun i ↦ ‖d (e i)‖) {r : ℕ} (hr : r ≤ Fintype.card n) :
    ‖(diagonal d).compound r‖ = ∏ i : Fin r, ‖d (e (i.castLE hr))‖ := by
  rw [compound_diagonal, l2_opNorm_diagonal]
  apply le_antisymm
  · -- Every increasing list of indices is pointwise at least the initial segment.
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun S ↦ ?_
    let T := Set.powersetCard.map r e.symm.toEmbedding S
    have hprod : ∏ i ∈ (T : Finset _), ‖d (e i)‖ = ∏ i ∈ (S : Finset _), ‖d i‖ := by
      simp [T, Set.powersetCard.map, Finset.prod_map]
    rw [norm_prod, ← hprod, ← prod_comp_ofFinEmbEquiv_symm T]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hd ?_
    exact T.val.val_le_val_orderEmbOfFin T.prop i
  · let S := Set.powersetCard.ofFinEmb r n (Fin.castLEEmb hr |>.trans e.toEmbedding)
    calc
      _ = ‖∏ i ∈ (S : Finset n), d i‖ := by
        simp [S, Set.powersetCard.val_ofFinEmb, Finset.prod_map, norm_prod]
      _ ≤ _ := norm_le_pi_norm (fun S : Set.powersetCard n r ↦ ∏ i ∈ (S : Finset n), d i) S

/-- The Euclidean operator norm of the compound of a Hermitian matrix is unchanged by
passing to the diagonal matrix of its eigenvalues. -/
theorem IsHermitian.l2_opNorm_compound_eq_diagonal {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (r : ℕ) :
    ‖A.compound r‖ = ‖(diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix n n 𝕜).compound r‖ := by
  let U := hA.eigenvectorUnitary
  have hU : (U : Matrix n n 𝕜).compound r ∈ unitaryGroup _ 𝕜 :=
    compound_mem_unitaryGroup U.property r
  let V : unitaryGroup (Set.powersetCard n r) 𝕜 := ⟨_, hU⟩
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    compound_mul, compound_mul, compound_conjTranspose, ← star_eq_conjTranspose]
  exact CStarRing.norm_unitary_conj V _

/-- The Euclidean operator norm of the `r`-th compound matrix is the product of the first `r`
singular values in decreasing order. For `r = 0` this is `1`; for `r` greater than either
matrix dimension it is `0`, using the zero tail of `LinearMap.singularValues`. -/
theorem l2_opNorm_compound (A : Matrix m n 𝕜) (r : ℕ) :
    ‖A.compound r‖ = ∏ i ∈ range r, (toEuclideanLin A).singularValues i := by
  by_cases hr : r ≤ Fintype.card n
  · -- The compound of the source Gram matrix has the squared compound norm.
    let T := toEuclideanLin A
    let hG := isHermitian_conjTranspose_mul_self A
    let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
    have he (i : Fin (Fintype.card n)) :
        ‖(RCLike.ofReal (hG.eigenvalues (e i)) : 𝕜)‖ = T.singularValues i ^ 2 := by
      rw [RCLike.norm_ofReal, hG.eigenvalues_apply_equivOfCardEq,
        eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues, abs_sq]
    have hd : Antitone fun i ↦ ‖(RCLike.ofReal (hG.eigenvalues (e i)) : 𝕜)‖ := by
      intro i j hij
      dsimp only
      rw [he, he]
      exact pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hij) _
    apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ T.singularValues_nonneg i)).mp
    rw [pow_two ‖A.compound r‖, ← l2_opNorm_conjTranspose_mul_self,
      ← compound_conjTranspose, ← compound_mul, hG.l2_opNorm_compound_eq_diagonal,
      l2_opNorm_compound_diagonal e _ hd hr, ← Finset.prod_pow, ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ he (i.castLE hr)
  · have : IsEmpty (Set.powersetCard n r) := ⟨fun S ↦ hr (Set.powersetCard.le_card S)⟩
    rw [Subsingleton.elim (A.compound r) 0, norm_zero]
    symm
    apply Finset.prod_eq_zero (i := Fintype.card n) (mem_range.mpr (lt_of_not_ge hr))
    exact (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).2
      ((LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace)

/-- For a collection of column heights `h`, the product of the associated compound norms
is a product over rows: the singular value at index `i` occurs once for each column with
height greater than `i`. The cutoff `k` may be any common upper bound on the heights. -/
theorem prod_l2_opNorm_compound {ι : Type*} (A : Matrix m n 𝕜) (s : Finset ι) (h : ι → ℕ)
    {k : ℕ} (hk : ∀ j ∈ s, h j ≤ k) :
    ∏ j ∈ s, ‖A.compound (h j)‖ =
      ∏ i ∈ range k, (toEuclideanLin A).singularValues i ^ (s.filter fun j ↦ i < h j).card := by
  let σ := (toEuclideanLin A).singularValues
  calc
    _ = ∏ j ∈ s, ∏ i ∈ range k with i < h j, σ i := by
      refine prod_congr rfl fun j hj ↦ ?_
      simp only [← mem_range, filter_mem_eq_inter, range_inter_range,
        min_eq_right (hk j hj), l2_opNorm_compound, σ]
    _ = _ := prod_prod_filter_eq_prod_pow_card s (range k) σ (fun i j ↦ i < h j)

section PosSemidef

open scoped MatrixOrder ComplexOrder

variable {A : Matrix n n 𝕜}

omit [Fintype n] in
/-- The compound matrices of a positive semidefinite matrix are positive semidefinite. -/
theorem PosSemidef.compound [Finite n] (hA : A.PosSemidef) (r : ℕ) :
    (A.compound r).PosSemidef := by
  have := Fintype.ofFinite n
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  rw [star_eq_conjTranspose, compound_mul, compound_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

/-- **Compounds commute with real powers.** For a positive semidefinite matrix `A` and every real
`s`, the `r`-th compound of `A ^ s` is the `s`-th power of the `r`-th compound of `A`. -/
theorem PosSemidef.compound_rpow (hA : A.PosSemidef) (r : ℕ) (s : ℝ) :
    (A ^ s).compound r = A.compound r ^ s := by
  let U := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  let e : Set.powersetCard n r → ℝ := fun S ↦ ∏ i ∈ (S : Finset n), d i
  -- The compound of the eigenvector unitary `U` diagonalizes both sides.
  have hV : (U : Matrix n n 𝕜).compound r * ((U : Matrix n n 𝕜).compound r)ᴴ = 1 :=
    mem_unitaryGroup_iff.1 (compound_mem_unitaryGroup U.property r)
  have hAU : A * (U : Matrix n n 𝕜) = U * diagonal fun i ↦ (d i : 𝕜) := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one, Function.comp_def]
  have hdiag (f : n → ℝ) : (diagonal fun i ↦ (f i : 𝕜)).compound r =
      diagonal fun S : Set.powersetCard n r ↦ ((∏ i ∈ (S : Finset n), f i : ℝ) : 𝕜) := by
    simp [compound_diagonal]
  have hAs : A ^ s * (U : Matrix n n 𝕜) = U * diagonal fun i ↦ ((d i ^ s : ℝ) : 𝕜) := by
    rw [CFC.rpow_eq_cfc_real hA.nonneg,
      hA.isHermitian.cfc_mul_eq_mul_cfc (isHermitian_diagonal_ofReal d) hAU, cfc_diagonal_ofReal]
  have hcAs : A.compound r ^ s * (U : Matrix n n 𝕜).compound r =
      (U : Matrix n n 𝕜).compound r * diagonal fun S ↦ ((e S ^ s : ℝ) : 𝕜) := by
    rw [CFC.rpow_eq_cfc_real (hA.compound r).nonneg,
      (hA.compound r).isHermitian.cfc_mul_eq_mul_cfc (isHermitian_diagonal_ofReal e)
        (by rw [← compound_mul, hAU, compound_mul, hdiag]), cfc_diagonal_ofReal]
  calc (A ^ s).compound r
      = (A ^ s * (U : Matrix n n 𝕜)).compound r * ((U : Matrix n n 𝕜).compound r)ᴴ := by
        rw [compound_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
    _ = A.compound r ^ s * (U : Matrix n n 𝕜).compound r *
          ((U : Matrix n n 𝕜).compound r)ᴴ := by
        rw [hAs, compound_mul, hdiag, hcAs]
        have he (S : Set.powersetCard n r) : ∏ i ∈ (S : Finset n), d i ^ s = e S ^ s :=
          Real.finsetProd_rpow _ _ (fun i _ ↦ hA.eigenvalues_nonneg i) s
        simp only [he]
    _ = A.compound r ^ s := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]

end PosSemidef

end Matrix
