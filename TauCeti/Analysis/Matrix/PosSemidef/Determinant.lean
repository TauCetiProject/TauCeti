/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.LinearAlgebra.Matrix.PosSemidef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive

import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Determinant inequalities for positive-semidefinite matrices

The determinant is monotone on the positive-semidefinite cone. Hadamard--Fischer
bounds a block determinant by the product of its diagonal-block determinants, including
for the Gram matrix of concatenated columns and for principal minors on disjoint sets of indices
(`Matrix.PosSemidef.principalMinor_union_le`); in the other direction, adding a
positive-semidefinite `T` to the lower-right block of `fromBlocks A B Bᴴ D` gives a
determinant at least `det A * det T` (`Matrix.PosSemidef.det_mul_det_le_det_fromBlocks_add`).
For equal-sized blocks `fromBlocks A B Bᴴ D`,
the off-diagonal determinant satisfies the Cauchy--Schwarz bound `‖det B‖² ≤ ‖det A‖ · ‖det D‖`
(`Matrix.PosSemidef.norm_det_sq_le_of_fromBlocks`), specializing to Gram pairings
in matrix (`Matrix.PosSemidef.norm_det_conjTranspose_mul_mul_sq_le`) and vector-family
(`Matrix.PosSemidef.norm_det_pairing_sq_le`) forms.
By the parallelogram bound `(A - B)ᴴ G (A - B) ≤ 2 (Aᴴ G A + Bᴴ G B)`
(`Matrix.PosSemidef.conjTranspose_sub_mul_mul_sub_le`), if `A` and `B` have the same Gram
matrix, the Gram determinant of `A - B` is at most `4 ^ n` times that of `A`
(`Matrix.PosSemidef.norm_det_conjTranspose_sub_mul_mul_sub_le`).
The overlapping-block version is the local Gram determinant inequality used
when comparing the Euclidean volumes of an intersection and a sum of subspaces.
The monotonicity and block statements include singular matrices and empty blocks,
over either real or complex scalars.

For a positive-semidefinite `B` with eigenvalues `λ j` and a real `c`, `c * re (tr B) ≤ 1` gives
`1 - c * re (tr B) ≤ ∏ j, (1 - c * λ j)` (`Matrix.PosSemidef.one_sub_mul_re_trace_le_prod`).

For positive-semidefinite `n × n` matrices `A` and `B` over `ℝ` or `ℂ`, the inequality of
arithmetic and geometric means for the eigenvalues (`Real.geom_mean_le_arith_mean_weighted`)
gives `n * (Re det A) ^ (1 / n) ≤ Re tr A`, with equality exactly for real multiples of `1`
(`Real.geom_mean_eq_arith_mean_weighted_iff_of_pos`, with
`Matrix.IsHermitian.eq_smul_one_of_eigenvalues_eq` from the spectral theorem), and the mixed
form `n * (Re (det A * det B)) ^ (1 / n) ≤ Re tr (A * B)`, applied to `√A * B * √A`. For
positive-definite `A` equality holds exactly when `B` is a real multiple of `A⁻¹`. The mixed
bound turns a lower bound on `det A * det B` into a lower bound on the trace pairing
`Re tr (A * B)`, as in the complex Hessian equation estimates. Determinants and traces of
Hermitian matrices are real; the statements take their real parts. With
`(1 + x / n) ^ n ≤ exp x`, the determinant–trace inequality gives the exponential form
`Re det A ≤ exp (Re tr A - n)`
(`Matrix.PosSemidef.re_det_le_exp_re_trace_sub_card`). Over `ℝ` the power forms
`det A ≤ (tr A / n) ^ n` and `det A * det B ≤ (tr (A * B) / n) ^ n` follow; the latter is the
pointwise step of the Aleksandrov–Bakelman–Pucci maximum principle. Read through the standard
basis of `ℝⁿ`, it bounds `det T det A` by `(∑ᵢⱼ Aᵢⱼ (T eⱼ)ᵢ / n)ⁿ` for a positive operator `T`
(`LinearMap.IsPositive.det_mul_det_le_sum_mul_apply_div_card_pow`), where the principal part
`∑ᵢⱼ Aᵢⱼ (T eⱼ)ᵢ = tr (A M_T)` (`LinearMap.IsSymmetric.trace_mul_toMatrix`) is nonnegative
(`LinearMap.IsPositive.sum_mul_apply_nonneg`).

In particular, a positive-semidefinite `n × n` matrix with `Re det A = 1` and `Re tr A ≤ n` is the
identity (`Matrix.PosSemidef.eq_one_of_re_det_eq_one_of_re_trace_le_card`). It follows that a
positive-definite `B` has the largest determinant, strictly, among the positive-semidefinite `A`
with `Re tr (A * B⁻¹) ≤ n` (`Matrix.PosSemidef.re_det_lt_of_re_trace_mul_inv_le_card`).

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, §7.8.
* B. Guo, D. H. Phong and F. Tong, *On L^∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), for the trace–determinant inequality and its equality case.
* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative
  Subspace Theorem*, §6.1, (6.12), for the subspace-height application.
* Gram-determinant Cauchy--Schwarz theorems adapted from `New.norm_det_pairing_sq_le` in
  `src/Lib/General/LinearAlgebra/GramDeterminant.lean` of `grh-lean`
  (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC).
* Block, principal-submatrix, and diagonal Hadamard inequalities (`det_le_det_toBlocks`,
  `det_toBlock_le_mul`, their norm forms, and `norm_det_le_prod_norm_diag`) adapted from
  `New.fischer_det_inequality`, `New.fischer_inequality`, and `New.hadamard_det_inequality` in
  `grh/src/Lib/General/LinearAlgebra/MinorProducts.lean` of `grh-lean`
  (<https://github.com/lsernau/grh-lean>, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
* The bound for the Gram determinant of a difference (`norm_det_conjTranspose_sub_mul_mul_sub_le`)
  is the place-wise step of `New.Filling.abs_norm_det_gram_sub_le` in
  `src/New/Spanning/RemainingTerms/Gain.lean` of leanprover-community/riemann-hypothesis at
  `bc0e48a9c6` (<https://github.com/leanprover-community/riemann-hypothesis>, Apache 2.0,
  Copyright 2026 Anthropic, PBC, descended from <https://github.com/lsernau/grh-lean>).
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 m n p : Type*} [RCLike 𝕜]

section Monotonicity

variable [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

/-- For a positive-semidefinite matrix, one plus its trace is at most the determinant of
its sum with the identity, taking real parts. -/
theorem PosSemidef.one_add_re_trace_le_re_det_one_add (hB : B.PosSemidef) :
    1 + RCLike.re B.trace ≤ RCLike.re (1 + B).det := by
  have hpencil : 1 + B = 1 - (-1 : 𝕜) • B := by simp
  rw [hpencil, hB.isHermitian.det_one_sub_smul, hB.isHermitian.re_trace_eq_sum_eigenvalues]
  have hprod : (∏ j, (1 - (-1 : 𝕜) * (hB.isHermitian.eigenvalues j : 𝕜))) =
      ((∏ j, (1 + hB.isHermitian.eigenvalues j) : ℝ) : 𝕜) := by
    simp [RCLike.ofReal_add]
  rw [hprod, RCLike.ofReal_re]
  exact Finset.one_add_sum_le_prod Finset.univ _ fun i _ ↦ hB.eigenvalues_nonneg i

/-- For a positive-semidefinite matrix `B` with eigenvalues `λ j` and a real `c` with
`c * re (tr B) ≤ 1`, the product of the `1 - c * λ j` is at least `1 - c * re (tr B)`. -/
theorem PosSemidef.one_sub_mul_re_trace_le_prod (hB : B.PosSemidef) {c : ℝ}
    (hc : c * RCLike.re B.trace ≤ 1) :
    1 - c * RCLike.re B.trace ≤ ∏ j, (1 - c * hB.isHermitian.eigenvalues j) := by
  rw [hB.isHermitian.re_trace_eq_sum_eigenvalues, Finset.mul_sum]
  rcases le_or_gt 0 c with hc₀ | hc₀
  · exact Finset.one_sub_sum_le_prod _ _ (fun j _ ↦ mul_nonneg hc₀ (hB.eigenvalues_nonneg j))
      fun j _ ↦ (mul_le_mul_of_nonneg_left (hB.eigenvalues_le_re_trace j) hc₀).trans hc
  · simpa only [Finset.sum_neg_distrib, ← sub_eq_add_neg] using
      Finset.one_add_sum_le_prod Finset.univ (fun j ↦ -(c * hB.isHermitian.eigenvalues j))
        fun j _ ↦ neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hc₀.le (hB.eigenvalues_nonneg j))

/-- Adding a positive-semidefinite matrix to the identity cannot decrease its determinant. -/
theorem PosSemidef.one_le_det_one_add (hB : B.PosSemidef) : 1 ≤ (1 + B).det := by
  have hpencil : 1 + B = 1 - (-1 : 𝕜) • B := by simp
  rw [hpencil, hB.isHermitian.det_one_sub_smul]
  simpa using Finset.one_le_prod₀ (s := Finset.univ)
    (f := fun i ↦ (1 : 𝕜) + (hB.isHermitian.eigenvalues i : 𝕜))
    (fun i _ ↦ le_add_of_nonneg_right (RCLike.ofReal_nonneg.mpr
      (hB.eigenvalues_nonneg i)))

/-- Adding a positive-semidefinite matrix cannot decrease the determinant of a
positive-semidefinite matrix, including when the first matrix is singular. -/
theorem PosSemidef.det_le_det_add (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det := by
  by_cases hdet : A.det = 0
  · rw [hdet]
    exact (hA.add hB).det_nonneg
  let N := CFC.sqrt B * A⁻¹ * CFC.sqrt B
  have hroot : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hN : N.PosSemidef := by
    simpa only [hroot.eq] using hA.inv.mul_mul_conjTranspose_same (CFC.sqrt B)
  have hpencil : (1 + N).det = (1 + A⁻¹ * B).det := by
    simpa using hB.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul A⁻¹ (-1)
  have hfactor : A + B = A * (1 + A⁻¹ * B) := by
    simp [mul_add, ← Matrix.mul_assoc, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]
  calc
    A.det = A.det * 1 := (mul_one _).symm
    _ ≤ A.det * (1 + N).det :=
      mul_le_mul_of_nonneg_left hN.one_le_det_one_add hA.det_nonneg
    _ = (A + B).det := by rw [hpencil, hfactor, det_mul]

/-- The determinant is monotone for the Loewner order on positive-semidefinite matrices. -/
theorem PosSemidef.det_le_det (hA : A.PosSemidef) (hAB : A ≤ B) : A.det ≤ B.det := by
  simpa only [add_sub_cancel] using hA.det_le_det_add (Matrix.le_iff.mp hAB)

end Monotonicity

section Blocks

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Hadamard--Fischer inequality.** The determinant of a positive-semidefinite
block matrix is at most the product of the diagonal-block determinants. -/
theorem PosSemidef.det_fromBlocks_le {A : Matrix m m 𝕜} {B : Matrix m n 𝕜}
    {D : Matrix n n 𝕜} (h : (fromBlocks A B Bᴴ D).PosSemidef) :
    (fromBlocks A B Bᴴ D).det ≤ A.det * D.det := by
  have hA : A.PosSemidef := by simpa using h.toBlocks₁₁
  have hD : D.PosSemidef := by simpa using h.toBlocks₂₂
  by_cases hdet : (fromBlocks A B Bᴴ D).det = 0
  · rw [hdet]
    exact mul_nonneg hA.det_nonneg hD.det_nonneg
  have hA' : A.PosDef := by
    simpa only [← toBlocks₁₁_eq_submatrix, toBlocks_fromBlocks₁₁] using
      (h.posDef_iff_det_ne_zero.mpr hdet).submatrix Sum.inl_injective
  cases hA'.isUnit.nonempty_invertible
  have hS : (D - Bᴴ * A⁻¹ * B).PosSemidef :=
    h.schur_complement₁₁ hA.inv.isHermitian (by simp)
  have hbound : (D - Bᴴ * A⁻¹ * B).det ≤ D.det := by
    simpa only [sub_add_cancel] using
      hS.det_le_det_add (hA.inv.conjTranspose_mul_mul_same B)
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact mul_le_mul_of_nonneg_left hbound hA.det_nonneg

/-- Adding a positive-semidefinite matrix `T` to the lower-right block of a positive-semidefinite
block matrix `fromBlocks A B Bᴴ D` gives a determinant at least `A.det * T.det`, including when
`A` is singular. -/
theorem PosSemidef.det_mul_det_le_det_fromBlocks_add {A : Matrix m m 𝕜} {B : Matrix m n 𝕜}
    {D T : Matrix n n 𝕜} (h : (fromBlocks A B Bᴴ D).PosSemidef) (hT : T.PosSemidef) :
    A.det * T.det ≤ (fromBlocks A B Bᴴ (D + T)).det := by
  have hA : A.PosSemidef := by simpa using h.toBlocks₁₁
  have hsum : (fromBlocks A B Bᴴ (D + T)).PosSemidef := by
    simpa [fromBlocks_add] using h.add (PosSemidef.zero.fromBlocks_zero_zero hT)
  by_cases hdet : A.det = 0
  · rw [hdet, zero_mul]
    exact hsum.det_nonneg
  have hA' : A.PosDef := hA.posDef_iff_det_ne_zero.2 hdet
  cases hA'.isUnit.nonempty_invertible
  have hS : (D - Bᴴ * A⁻¹ * B).PosSemidef := (PosDef.fromBlocks₁₁ _ _ hA').1 h
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  refine mul_le_mul_of_nonneg_left ?_ hA.det_nonneg
  rw [add_sub_right_comm, add_comm]
  exact hT.det_le_det_add hS

/-- **Fischer's inequality** for a `2 × 2` block positive-semidefinite matrix over `ℝ` or `ℂ`:
`z.det ≤ z.toBlocks₁₁.det * z.toBlocks₂₂.det`. -/
theorem PosSemidef.det_le_det_toBlocks {z : Matrix (m ⊕ n) (m ⊕ n) 𝕜} (hz : z.PosSemidef) :
    z.det ≤ z.toBlocks₁₁.det * z.toBlocks₂₂.det := by
  have hblk := hz.isHermitian.fromBlocks_toBlocks
  rw [← hblk] at hz ⊢
  exact hz.det_fromBlocks_le

omit [Fintype m] [DecidableEq m] in
/-- **Fischer's inequality** for principal submatrices: if `r` is the disjoint union of `p` and `q`,
then `(z.toBlock r r).det ≤ (z.toBlock p p).det * (z.toBlock q q).det`
for any positive-semidefinite matrix `z` over `ℝ` or `ℂ`. -/
theorem PosSemidef.det_toBlock_le_mul {z : Matrix n n 𝕜} (hz : z.PosSemidef)
    {p q r : n → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hdisj : ∀ i : n, p i → ¬q i) (hunion : ∀ i : n, r i ↔ p i ∨ q i) :
    (z.toBlock r r).det ≤
      (z.toBlock p p).det * (z.toBlock q q).det := by
  let σ : {i // r i} ≃ {i // p i} ⊕ {i // q i} :=
    (Equiv.subtypeEquivRight hunion).trans
      (subtypeOrEquiv p q (Pi.disjoint_iff.mpr fun i ↦ by simpa using hdisj i))
  have hre : (reindex σ σ (z.toBlock r r)).PosSemidef := hz.submatrix _
  have h1 : (reindex σ σ (z.toBlock r r)).toBlocks₁₁ = z.toBlock p p := by
    ext i j; simp [σ, Matrix.toBlocks₁₁, subtypeOrEquiv_symm_inl]
  have h2 : (reindex σ σ (z.toBlock r r)).toBlocks₂₂ = z.toBlock q q := by
    ext i j; simp [σ, Matrix.toBlocks₂₂, subtypeOrEquiv_symm_inr]
  rw [← det_reindex_self σ (z.toBlock r r), ← h1, ← h2]
  exact hre.det_le_det_toBlocks

/-- Norm form of `Matrix.PosSemidef.det_le_det_toBlocks`:
`‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖`. -/
theorem PosSemidef.norm_det_le_norm_det_toBlocks {z : Matrix (m ⊕ n) (m ⊕ n) 𝕜}
    (hz : z.PosSemidef) : ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.ofReal_mul,
    RCLike.norm_of_nonneg' hz.det_nonneg,
    RCLike.norm_of_nonneg' hz.toBlocks₁₁.det_nonneg,
    RCLike.norm_of_nonneg' hz.toBlocks₂₂.det_nonneg]
  exact hz.det_le_det_toBlocks

omit [Fintype m] [DecidableEq m] in
/-- Norm form of `Matrix.PosSemidef.det_toBlock_le_mul`:
`‖(z.toBlock r r).det‖ ≤ ‖(z.toBlock p p).det‖ * ‖(z.toBlock q q).det‖`. -/
theorem PosSemidef.norm_det_toBlock_le_mul {z : Matrix n n 𝕜} (hz : z.PosSemidef)
    {p q r : n → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hdisj : ∀ i : n, p i → ¬q i) (hunion : ∀ i : n, r i ↔ p i ∨ q i) :
    ‖(z.toBlock r r).det‖ ≤
      ‖(z.toBlock p p).det‖ * ‖(z.toBlock q q).det‖ := by
  have hsub (s : n → Prop) : (z.toBlock s s).PosSemidef := hz.submatrix Subtype.val
  rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.ofReal_mul,
    RCLike.norm_of_nonneg' (hsub r).det_nonneg,
    RCLike.norm_of_nonneg' (hsub p).det_nonneg,
    RCLike.norm_of_nonneg' (hsub q).det_nonneg]
  exact hz.det_toBlock_le_mul hdisj hunion

omit [Fintype m] [DecidableEq m] [Fintype n] in
/-- **Fischer's inequality for principal minors**: for disjoint sets `s`, `t` of indices, the
principal minor on `s ∪ t` is at most the product of those on `s` and on `t`. -/
theorem PosSemidef.principalMinor_union_le [Finite n] {z : Matrix n n 𝕜} (hz : z.PosSemidef)
    {s t : Finset n} (hst : Disjoint s t) :
    z.principalMinor (s ∪ t) ≤ z.principalMinor s * z.principalMinor t := by
  have := Fintype.ofFinite n
  have h_block (r : Finset n) [Fintype {i // i ∈ r}] :
      (z.toBlock (· ∈ r) (· ∈ r)).det = z.principalMinor r := by
    rw [principalMinor_def, toBlock_def]
    -- the two sides differ only in the `Fintype` instance on the indices in `r`
    congr!
  simpa only [h_block] using hz.det_toBlock_le_mul (p := (· ∈ s)) (q := (· ∈ t))
    (r := (· ∈ s ∪ t)) (fun i hs ht ↦ Finset.disjoint_left.1 hst hs ht) fun i ↦ Finset.mem_union

omit [Fintype m] [DecidableEq m] [Fintype n] in
/-- Norm form of `Matrix.PosSemidef.principalMinor_union_le`. -/
theorem PosSemidef.norm_principalMinor_union_le [Finite n] {z : Matrix n n 𝕜} (hz : z.PosSemidef)
    {s t : Finset n} (hst : Disjoint s t) :
    ‖z.principalMinor (s ∪ t)‖ ≤ ‖z.principalMinor s‖ * ‖z.principalMinor t‖ := by
  have h_nonneg (r : Finset n) : 0 ≤ z.principalMinor r := by
    rw [principalMinor_def]
    exact (hz.submatrix Subtype.val).det_nonneg
  rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.ofReal_mul, RCLike.norm_of_nonneg' (h_nonneg _),
    RCLike.norm_of_nonneg' (h_nonneg _), RCLike.norm_of_nonneg' (h_nonneg _)]
  exact hz.principalMinor_union_le hst

omit [Fintype m] [DecidableEq m] in
/-- Norm form of `Matrix.PosSemidef.det_le_prod_diag`:
`‖z.det‖ ≤ ∏ i, ‖z i i‖`. -/
theorem PosSemidef.norm_det_le_prod_norm_diag {z : Matrix n n 𝕜} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ∏ i : n, ‖z i i‖ := by
  rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.ofReal_prod,
    RCLike.norm_of_nonneg' hz.det_nonneg]
  simpa only [RCLike.norm_of_nonneg' hz.diag_nonneg] using hz.det_le_prod_diag

omit [Fintype m] [DecidableEq m] in
/-- **Off-diagonal determinant Cauchy--Schwarz inequality.** For a positive-semidefinite `2 × 2`
block matrix `fromBlocks A B Bᴴ D` with square blocks of the same size over `ℝ` or `ℂ`,
`‖B.det‖ ^ 2 ≤ ‖A.det‖ * ‖D.det‖`. -/
theorem PosSemidef.norm_det_sq_le_of_fromBlocks {A B D : Matrix n n 𝕜}
    (h : (fromBlocks A B Bᴴ D).PosSemidef) :
    ‖B.det‖ ^ 2 ≤ ‖A.det‖ * ‖D.det‖ := by
  have hA : A.PosSemidef := by simpa using h.toBlocks₁₁
  have hD : D.PosSemidef := by simpa using h.toBlocks₂₂
  by_cases hdet : A.det = 0
  · obtain ⟨x, hx0, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have hBx : Bᴴ *ᵥ x = 0 := by simpa using h.toBlocks₂₁_mulVec_eq_zero (by simpa using hAx)
    have hBdet : B.det = 0 := by
      have h' : Bᴴ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, hx0, hBx⟩
      simpa using h'
    simp [hBdet, hdet]
  have hA' : A.PosDef := hA.posDef_iff_det_ne_zero.mpr hdet
  cases hA'.isUnit.nonempty_invertible
  have hS : (D - Bᴴ * A⁻¹ * B).PosSemidef := h.schur_complement₁₁ hA.inv.isHermitian (by simp)
  have hle : (Bᴴ * A⁻¹ * B).det ≤ D.det :=
    (hA.inv.conjTranspose_mul_mul_same B).det_le_det (Matrix.le_iff.2 hS)
  have h_lhs : (Bᴴ * A⁻¹ * B).det = ((‖B.det‖ ^ 2 / ‖A.det‖ : ℝ) : 𝕜) := by
    simp only [det_mul, det_conjTranspose, det_nonsing_inv, Ring.inverse_eq_inv', RCLike.star_def]
    rw [mul_right_comm, RCLike.conj_mul]
    push_cast
    rw [RCLike.norm_of_nonneg' hA.det_nonneg, div_eq_mul_inv]
  have hle_real : ‖B.det‖ ^ 2 / ‖A.det‖ ≤ ‖D.det‖ := by
    rw [← RCLike.ofReal_le_ofReal (K := 𝕜), ← h_lhs, RCLike.norm_of_nonneg' hD.det_nonneg]
    exact hle
  exact ((div_le_iff₀ (norm_pos_iff.2 hdet)).1 hle_real).trans_eq (mul_comm _ _)

omit [DecidableEq m] in
/-- **Cauchy--Schwarz inequality for Gram determinants (matrix form).** For a positive-semidefinite
matrix `G : Matrix m m 𝕜` and matrices `A B : Matrix m n 𝕜` over `ℝ` or `ℂ`,
`‖(Aᴴ * G * B).det‖ ^ 2 ≤ ‖(Aᴴ * G * A).det‖ * ‖(Bᴴ * G * B).det‖`. -/
theorem PosSemidef.norm_det_conjTranspose_mul_mul_sq_le {G : Matrix m m 𝕜} (hG : G.PosSemidef)
    (A B : Matrix m n 𝕜) :
    ‖(Aᴴ * G * B).det‖ ^ 2 ≤ ‖(Aᴴ * G * A).det‖ * ‖(Bᴴ * G * B).det‖ := by
  have h := hG.conjTranspose_mul_mul_same (fromCols A B)
  rw [hG.isHermitian.conjTranspose_fromCols_mul_mul_fromCols A B] at h
  exact h.norm_det_sq_le_of_fromBlocks

omit [DecidableEq m] in
/-- **Cauchy--Schwarz inequality for Gram determinants (vector-family form).** For a
positive-semidefinite matrix `G : Matrix m m 𝕜` and two families `v w : n → m → 𝕜` of vectors over
`ℝ` or `ℂ`, `‖det (star (v i) ⬝ᵥ G *ᵥ w k)‖ ^ 2 ≤`
`‖det (star (v i) ⬝ᵥ G *ᵥ v k)‖ * ‖det (star (w i) ⬝ᵥ G *ᵥ w k)‖`. -/
theorem PosSemidef.norm_det_pairing_sq_le {G : Matrix m m 𝕜} (hG : G.PosSemidef)
    (v w : n → m → 𝕜) :
    ‖(of fun i k : n ↦ star (v i) ⬝ᵥ G *ᵥ w k).det‖ ^ 2 ≤
      ‖(of fun i k : n ↦ star (v i) ⬝ᵥ G *ᵥ v k).det‖ *
        ‖(of fun i k : n ↦ star (w i) ⬝ᵥ G *ᵥ w k).det‖ := by
  have h_eq (x y : n → m → 𝕜) :
      (of x)ᵀᴴ * G * (of y)ᵀ = of fun i k : n ↦ star (x i) ⬝ᵥ G *ᵥ y k := by
    ext i k
    rw [Matrix.conjTranspose_mul_mul_apply]
    rfl
  simpa only [h_eq] using hG.norm_det_conjTranspose_mul_mul_sq_le (of v)ᵀ (of w)ᵀ

omit [DecidableEq m] in
/-- **Gram determinant of a difference.** If `A` and `B` have the same Gram matrix for a
positive-semidefinite `G` (for instance `B = U A` with `U` unitary for `G`), then the norm of the
Gram determinant of `A - B` is at most `4 ^ n` times that of `A`, where `n` is the number of
columns. -/
theorem PosSemidef.norm_det_conjTranspose_sub_mul_mul_sub_le {G : Matrix m m 𝕜}
    (hG : G.PosSemidef) {A B : Matrix m n 𝕜} (h : Bᴴ * G * B = Aᴴ * G * A) :
    ‖((A - B)ᴴ * G * (A - B)).det‖ ≤ 4 ^ Fintype.card n * ‖(Aᴴ * G * A).det‖ := by
  have hle := hG.conjTranspose_sub_mul_mul_sub_le A B
  rw [h, ← two_smul 𝕜 (Aᴴ * G * A), smul_smul] at hle
  have hD := hG.conjTranspose_mul_mul_same (A - B)
  have hA := hG.conjTranspose_mul_mul_same A
  rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.ofReal_mul,
    RCLike.norm_of_nonneg' hD.det_nonneg, RCLike.norm_of_nonneg' hA.det_nonneg,
    RCLike.ofReal_pow, RCLike.ofReal_ofNat]
  exact (hD.det_le_det hle).trans_eq (by rw [det_smul]; norm_num)

variable [Fintype p] [DecidableEq p]

omit [DecidableEq m] in
/-- **Fischer's inequality for concatenated columns.** For a positive-semidefinite form `G`,
the Gram determinant norm of the concatenation is at most the product of the two individual
Gram determinant norms. -/
theorem PosSemidef.norm_det_conjTranspose_fromCols_mul_mul_fromCols_le {G : Matrix m m 𝕜}
    (hG : G.PosSemidef) (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) :
    ‖((fromCols A B)ᴴ * G * fromCols A B).det‖ ≤
      ‖(Aᴴ * G * A).det‖ * ‖(Bᴴ * G * B).det‖ := by
  have hAB := hG.conjTranspose_mul_mul_same (fromCols A B)
  have hblock := hG.isHermitian.conjTranspose_fromCols_mul_mul_fromCols A B
  rw [← RCLike.ofReal_le_ofReal (K := 𝕜), RCLike.ofReal_mul,
    RCLike.norm_of_nonneg' hAB.det_nonneg,
    RCLike.norm_of_nonneg' (hG.conjTranspose_mul_mul_same A).det_nonneg,
    RCLike.norm_of_nonneg' (hG.conjTranspose_mul_mul_same B).det_nonneg, hblock]
  rw [hblock] at hAB
  exact hAB.det_fromBlocks_le

/-- **Koteljanskii's inequality for overlapping blocks.** The product of the
principal minors on the common block and on all three blocks is bounded by the
product of the two intermediate principal minors. No block need be nonsingular. -/
theorem PosSemidef.det_mul_det_fromBlocks_le
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {C : Matrix m p 𝕜}
    {D : Matrix n n 𝕜} {E : Matrix n p 𝕜} {F : Matrix p p 𝕜}
    (h : (fromBlocks A (fromCols B C) (fromCols B C)ᴴ
      (fromBlocks D E Eᴴ F)).PosSemidef) :
    A.det * (fromBlocks A (fromCols B C) (fromCols B C)ᴴ
      (fromBlocks D E Eᴴ F)).det ≤
      (fromBlocks A B Bᴴ D).det * (fromBlocks A C Cᴴ F).det := by
  have hA : A.PosSemidef := by simpa using h.toBlocks₁₁
  obtain ⟨hAB, hAC⟩ := h.overlapping_blocks
  by_cases hdet : A.det = 0
  · rw [hdet, zero_mul]
    exact mul_nonneg hAB.det_nonneg hAC.det_nonneg
  -- Eliminate the common block; Fischer's inequality applies to the two residual blocks.
  cases (hA.posDef_iff_det_ne_zero.mpr hdet).isUnit.nonempty_invertible
  have hS := h.schur_complement₁₁ hA.inv.isHermitian (by simp)
  have hblock : fromBlocks D E Eᴴ F - (fromCols B C)ᴴ * A⁻¹ * fromCols B C =
      fromBlocks (D - Bᴴ * A⁻¹ * B) (E - Bᴴ * A⁻¹ * C)
        (E - Bᴴ * A⁻¹ * C)ᴴ (F - Cᴴ * A⁻¹ * C) := by
    rw [hA.inv.isHermitian.conjTranspose_fromCols_mul_mul_fromCols B C, conjTranspose_sub,
      sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp only [sub_eq_add_neg]
  rw [hblock] at hS
  have hbound := hS.det_fromBlocks_le
  rw [det_fromBlocks₁₁, det_fromBlocks₁₁, det_fromBlocks₁₁,
    invOf_eq_nonsing_inv, hblock]
  calc
    A.det * (A.det * (fromBlocks (D - Bᴴ * A⁻¹ * B) (E - Bᴴ * A⁻¹ * C)
        (E - Bᴴ * A⁻¹ * C)ᴴ (F - Cᴴ * A⁻¹ * C)).det) =
        (A.det * A.det) * (fromBlocks (D - Bᴴ * A⁻¹ * B) (E - Bᴴ * A⁻¹ * C)
          (E - Bᴴ * A⁻¹ * C)ᴴ (F - Cᴴ * A⁻¹ * C)).det := by ring
    _ ≤ (A.det * A.det) * ((D - Bᴴ * A⁻¹ * B).det * (F - Cᴴ * A⁻¹ * C).det) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hA.det_nonneg hA.det_nonneg)
    _ = (A.det * (D - Bᴴ * A⁻¹ * B).det) *
        (A.det * (F - Cᴴ * A⁻¹ * C).det) := by ring

end Blocks

section ArithmeticMean

variable [Fintype n] [DecidableEq n]

/-- **The determinant–trace inequality.** For a positive-semidefinite `n × n` matrix `N`,
`n * (Re det N) ^ (1 / n) ≤ Re tr N`. For `n = 0` both sides are `0`. -/
theorem PosSemidef.card_mul_re_det_rpow_le_re_trace {N : Matrix n n 𝕜} (hN : N.PosSemidef) :
    Fintype.card n * RCLike.re N.det ^ (Fintype.card n : ℝ)⁻¹ ≤ RCLike.re N.trace := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  set μ := hN.isHermitian.eigenvalues
  have hμ := hN.eigenvalues_nonneg
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => (Fintype.card n : ℝ)⁻¹) μ (fun _ _ => by positivity)
    (by simp [Finset.card_univ, hcard]) fun i _ => hμ i
  rw [Real.finsetProd_rpow _ _ fun i _ => hμ i, ← Finset.mul_sum] at hamgm
  rw [hN.isHermitian.re_det_eq_prod_eigenvalues, hN.isHermitian.re_trace_eq_sum_eigenvalues]
  calc (Fintype.card n : ℝ) * (∏ i, μ i) ^ (Fintype.card n : ℝ)⁻¹
      ≤ Fintype.card n * ((Fintype.card n : ℝ)⁻¹ * ∑ i, μ i) := by gcongr
    _ = ∑ i, μ i := by field_simp

/-- **The exponential determinant–trace inequality.** For a positive-semidefinite `n × n` matrix
`N`, `Re det N ≤ exp (Re tr N - n)`. For `n = 0` both sides are `1`.

It follows from the power form `Re det N ≤ (Re tr N / n) ^ n` of the determinant–trace
inequality and `(1 + x / n) ^ n ≤ exp x`.

This generalizes `New.DiscreteSeries.norm_det_sq_le_exp`, stated there for Gram matrices `Yᴴ * Y`
over `ℂ` and proved through their eigenvalues, in the formal proof of the Riemann hypothesis for
Dirichlet `L`-functions (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/OneMinor.lean -/
theorem PosSemidef.re_det_le_exp_re_trace_sub_card {N : Matrix n n 𝕜} (hN : N.PosSemidef) :
    RCLike.re N.det ≤ Real.exp (RCLike.re N.trace - Fintype.card n) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine (Real.le_div_pow_of_mul_rpow_inv_le Fintype.card_ne_zero
    (RCLike.nonneg_iff.mp hN.det_nonneg).1 hN.card_mul_re_det_rpow_le_re_trace).trans ?_
  convert Real.one_add_div_pow_le_exp (m := Fintype.card n)
    (x := RCLike.re N.trace - Fintype.card n) ?_ using 2
  · field_simp
    ring
  · linarith [(RCLike.nonneg_iff.mp hN.trace_nonneg).1]

/-- **The equality case of the determinant–trace inequality.** For a positive-semidefinite
`n × n` matrix `N`, `n * (Re det N) ^ (1 / n) = Re tr N` exactly when `N` is a real multiple
of `1`. -/
theorem PosSemidef.card_mul_re_det_rpow_eq_re_trace_iff {N : Matrix n n 𝕜}
    (hN : N.PosSemidef) :
    Fintype.card n * RCLike.re N.det ^ (Fintype.card n : ℝ)⁻¹ = RCLike.re N.trace ↔
      ∃ c : ℝ, N = c • (1 : Matrix n n 𝕜) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => by simp⟩
  have i₀ : n := Classical.arbitrary n
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun h => ?_, ?_⟩
  · set μ := hN.isHermitian.eigenvalues
    have hμ := hN.eigenvalues_nonneg
    have hamgm := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
      (fun _ => (Fintype.card n : ℝ)⁻¹) μ (fun _ _ => by positivity)
      (by simp [Finset.card_univ, hcard]) fun i _ => hμ i
    rw [Real.finsetProd_rpow _ _ fun i _ => hμ i, ← Finset.mul_sum] at hamgm
    rw [hN.isHermitian.re_det_eq_prod_eigenvalues, hN.isHermitian.re_trace_eq_sum_eigenvalues]
      at h
    have hμc := hamgm.1 (by rw [← h]; field_simp)
    exact ⟨μ i₀, hN.isHermitian.eq_smul_one_of_eigenvalues_eq fun i =>
      hμc i (Finset.mem_univ _) i₀ (Finset.mem_univ _)⟩
  · rintro ⟨c, rfl⟩
    have hc : 0 ≤ c := by
      simpa [RCLike.real_smul_eq_coe_mul] using hN.diag_nonneg (i := i₀)
    simp only [det_smul_of_tower, det_one, trace_smul, trace_one, RCLike.smul_re, RCLike.one_re,
      mul_one, RCLike.natCast_re]
    rw [Real.pow_rpow_inv_natCast hc Fintype.card_ne_zero, mul_comm]

/-- A positive-semidefinite `n × n` matrix whose determinant has real part one and whose trace has
real part at most `n` is the identity. -/
theorem PosSemidef.eq_one_of_re_det_eq_one_of_re_trace_le_card {N : Matrix n n 𝕜}
    (hN : N.PosSemidef) (hdet : RCLike.re N.det = 1)
    (htr : RCLike.re N.trace ≤ Fintype.card n) : N = 1 := by
  have hle := hN.card_mul_re_det_rpow_le_re_trace
  have hiff := hN.card_mul_re_det_rpow_eq_re_trace_iff
  rw [hdet, Real.one_rpow, mul_one] at hle hiff
  have heq := hle.antisymm htr
  obtain ⟨c, hc⟩ := hiff.1 heq
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  rw [hc, trace_smul, trace_one, RCLike.smul_re, RCLike.natCast_re] at heq
  have hc₁ : c = 1 :=
    mul_right_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (by rw [← heq, one_mul])
  rw [hc, hc₁, one_smul]

/-- **A trace bound forces a determinant bound.** If `B` is positive definite of size `n` and
`A ≠ B` is positive semidefinite with `Re tr (A * B⁻¹) ≤ n`, then `Re det A < Re det B`. -/
theorem PosSemidef.re_det_lt_of_re_trace_mul_inv_le_card {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosDef)
    (htr : RCLike.re (A * B⁻¹).trace ≤ Fintype.card n) (hne : A ≠ B) :
    RCLike.re A.det < RCLike.re B.det := by
  have hBdet := (RCLike.pos_iff.1 hB.det_pos).1
  -- the congruence `N` of `A` by `B^(-1/2)` has trace at most `n` and determinant `det A / det B`
  set N := (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹
  have hN : N.PosSemidef := by
    simpa only [(isHermitian_inv_sqrt B).eq] using hA.conjTranspose_mul_mul_same (CFC.sqrt B)⁻¹
  have hNtr : RCLike.re N.trace ≤ Fintype.card n := by
    rwa [hB.posSemidef.trace_inv_sqrt_mul_mul_inv_sqrt]
  have hNdet : RCLike.re N.det = RCLike.re A.det / RCLike.re B.det := by
    rw [hB.posSemidef.det_inv_sqrt_mul_mul_inv_sqrt, ← hB.isHermitian.ofReal_re_det,
      RCLike.div_re_ofReal, RCLike.ofReal_re]
  have hle : RCLike.re N.det ≤ 1 := hN.re_det_le_exp_re_trace_sub_card.trans <| by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (sub_nonpos.2 hNtr)
  rw [← div_lt_one hBdet, ← hNdet]
  exact hle.lt_of_ne fun h ↦ hne ((hB.inv_sqrt_mul_mul_inv_sqrt_eq_one_iff A).1
    (hN.eq_one_of_re_det_eq_one_of_re_trace_le_card h hNtr)).symm

/-- **The trace–determinant inequality.** For positive-semidefinite `n × n` matrices `A` and `B`,
`n * (Re (det A * det B)) ^ (1 / n) ≤ Re tr (A * B)`. -/
theorem PosSemidef.card_mul_re_det_mul_det_rpow_le_re_trace_mul {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Fintype.card n * RCLike.re (A.det * B.det) ^ (Fintype.card n : ℝ)⁻¹ ≤
      RCLike.re (A * B).trace := by
  rw [← hA.det_sqrt_mul_mul_sqrt, ← trace_mul_comm, ← hA.trace_sqrt_mul_mul_sqrt]
  exact (hB.sqrt_mul_mul_sqrt A).card_mul_re_det_rpow_le_re_trace

/-- **The equality case of the trace–determinant inequality.** For a positive-definite `A` and a
positive-semidefinite `B`, `n * (Re (det A * det B)) ^ (1 / n) = Re tr (A * B)` exactly when `B`
is a real multiple of `A⁻¹`. -/
theorem PosDef.card_mul_re_det_mul_det_rpow_eq_re_trace_mul_iff {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    Fintype.card n * RCLike.re (A.det * B.det) ^ (Fintype.card n : ℝ)⁻¹ =
      RCLike.re (A * B).trace ↔ ∃ c : ℝ, B = c • A⁻¹ := by
  rw [← hA.posSemidef.det_sqrt_mul_mul_sqrt, ← trace_mul_comm,
    ← hA.posSemidef.trace_sqrt_mul_mul_sqrt,
    (hB.sqrt_mul_mul_sqrt A).card_mul_re_det_rpow_eq_re_trace_iff]
  set S := CFC.sqrt A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSu : IsUnit S.det := hA.isUnit_det_sqrt
  have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, mul_inv_rev]
  -- `X ↦ S⁻¹ * X * S⁻¹` inverts the conjugation `B ↦ S * B * S`.
  have hconj (X : Matrix n n 𝕜) : S⁻¹ * (S * X * S) * S⁻¹ = X := by
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSu, Matrix.mul_one]
  refine ⟨fun ⟨c, hc⟩ => ⟨c, ?_⟩, fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
  · have h := congrArg (fun X => S⁻¹ * X * S⁻¹) hc
    simp only [hconj] at h
    simp [h, hAinv]
  · simp [hc, hAinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSu,
      Matrix.nonsing_inv_mul _ hSu]

/-- **The determinant–trace inequality in power form.** The determinant of a real
positive-semidefinite `n × n` matrix is at most the `n`-th power of the mean of its eigenvalues,
`det A ≤ (tr A / n) ^ n`. For `n = 0` both sides are `1`. -/
theorem PosSemidef.det_le_trace_div_card_pow {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    A.det ≤ (A.trace / Fintype.card n) ^ Fintype.card n := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  exact Real.le_div_pow_of_mul_rpow_inv_le Fintype.card_ne_zero hA.det_nonneg
    (by simpa only [RCLike.re_to_real] using hA.card_mul_re_det_rpow_le_re_trace)

/-- **The mixed determinant–trace inequality in power form.** For real positive-semidefinite
`n × n` matrices `A` and `B`, `det A * det B ≤ (tr (A * B) / n) ^ n`. -/
theorem PosSemidef.det_mul_det_le_trace_mul_div_card_pow {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * B.det ≤ ((A * B).trace / Fintype.card n) ^ Fintype.card n := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  exact Real.le_div_pow_of_mul_rpow_inv_le Fintype.card_ne_zero
    (mul_nonneg hA.det_nonneg hB.det_nonneg)
    (by simpa only [RCLike.re_to_real] using hA.card_mul_re_det_mul_det_rpow_le_re_trace_mul hB)

end ArithmeticMean

end Matrix

namespace LinearMap

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a symmetric operator `T` on `ℝⁿ`, the trace of `A` times the matrix of `T` is
`∑ᵢⱼ Aᵢⱼ (T eⱼ)ᵢ`. -/
theorem IsSymmetric.trace_mul_toMatrix {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hT : T.IsSymmetric) (A : Matrix ι ι ℝ) :
    (A * LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis T).trace =
      ∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i := by
  have hsym (i j : ι) :
      T (EuclideanSpace.single i 1) j = T (EuclideanSpace.single j 1) i := by
    simpa [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] using
      hT (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, hsym]

/-- **The principal part of a positive operator.** If `T` is a positive operator on `ℝⁿ` and `A`
is positive semidefinite, then `0 ≤ ∑ᵢⱼ Aᵢⱼ (T eⱼ)ᵢ`. -/
theorem IsPositive.sum_mul_apply_nonneg
    {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} (hT : T.IsPositive) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : 0 ≤ ∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i := by
  rw [← hT.isSymmetric.trace_mul_toMatrix]
  simpa using
    hA.trace_transpose_mul_mul_mul_nonneg ((LinearMap.posSemidef_toMatrix_iff _).2 hT)
      (1 : Matrix ι ι ℝ)

/-- **The determinant bound for a positive operator.** If `T` is a positive operator on `ℝⁿ` and
`A` is positive semidefinite, then `det T det A ≤ (∑ᵢⱼ Aᵢⱼ (T eⱼ)ᵢ / n)ⁿ`: the determinant–trace
inequality `Matrix.PosSemidef.det_mul_det_le_trace_mul_div_card_pow` for `A` and the matrix of
`T`. Applied to `T = -D²u` on the upper contact set, it bounds the Hessian determinant by the
elliptic operator. -/
theorem IsPositive.det_mul_det_le_sum_mul_apply_div_card_pow
    {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} (hT : T.IsPositive) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) :
    LinearMap.det T * A.det ≤
      ((∑ i, ∑ j, A i j * T (EuclideanSpace.single j 1) i) / Fintype.card ι) ^
        Fintype.card ι := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis, mul_comm,
    ← hT.isSymmetric.trace_mul_toMatrix]
  exact hA.det_mul_det_le_trace_mul_div_card_pow ((LinearMap.posSemidef_toMatrix_iff _).2 hT)

end LinearMap
