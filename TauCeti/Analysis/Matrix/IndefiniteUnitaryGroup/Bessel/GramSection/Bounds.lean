/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Isometry
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# Norm bounds for the Bessel Gram frame and section

Let `J = TauCeti.splitGram r (TauCeti.middleGram 1)` be the split form on the basis
`e₀, …, e_{r-1}, x_i (i ∈ κ), z, e*₀, …, e*_{r-1}`. The normalized frame
`N = TauCeti.besselNormalizedFrame k a t` is the sum of `t` at `(x_k, r)`, the matrix sending the
basis vector of index `j < r` to `e*_j` and the last one to `-z`, and the rank-one part
`-ā_j a_l w_l` in the rows `e_j`, with `w_l = 1/2` for `l < r` and `w_r = 1`. These pieces have
operator norms at most `|t|`, `1` and `‖a‖₂²`, so `‖N‖ ≤ 1 + |t| + ‖a‖₂²`. The Bessel Gram frame
`TauCeti.besselGramFrame k Z` is `N Z` for `a` the last row of `Z⁻¹` and
`t = (1 - |a_r|²) ^ (1/2)`, so `|t| ≤ 1` and `‖besselGramFrame k Z‖ ≤ (2 + ‖Z⁻¹‖²) ‖Z‖`.

On `TauCeti.Matrix.besselOpenCell ℂ r`, `TauCeti.besselGramSectionMatrix k Z` agrees with an
explicit holomorphic function of `(Z, W)` at `W = Zᴴ`, giving real differentiability, the bound
`‖γ_Z‖ ≤ P ^ 12` when `Z` is bounded in the cell by `P ≥ 8`, and by the Schwarz lemma
`‖fderiv ℝ γ Z‖ ≤ 2 * P ^ 12 / ρ` on any ball of radius `ρ > 0` in the bounded locus.

Norms of matrices are `ℓ²` operator norms: the results are stated in the scope
`Matrix.Norms.L2Operator`, which users must open.

## Main results

* `TauCeti.norm_besselNormalizedFrame_le`: `‖besselNormalizedFrame k a t‖ ≤ 1 + ‖t‖ + ‖a‖₂²`.
* `TauCeti.norm_besselGramFrame_le`: `‖besselGramFrame k Z‖ ≤ (2 + ‖Z⁻¹‖²) ‖Z‖`, for every `Z`.
* `TauCeti.differentiableAt_besselGramSectionMatrix`: real differentiability on the open cell.
* `TauCeti.norm_besselGramSectionMatrix_le`, `TauCeti.norm_fderiv_besselGramSectionMatrix_le`:
  operator-norm (`≤ P ^ 12`) and Fréchet derivative (`≤ 2 * P ^ 12 / ρ`) bounds on the open cell.

## References

Adapted from `grh/src/New/Spanning/Bessel/GramSection.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC): `New.RealPlace.norm_sectionCoeff_le`,
`New.RealPlace.norm_diagLast_le`, `New.RealPlace.differentiableAt_sectionMatrix`,
`New.RealPlace.IsBoundedInCell.norm_sectionMatrix_le_pow`, and
`New.RealPlace.norm_fderiv_sectionMatrix_le`.
-/

public section

open Matrix Fin TauCeti.Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {r : ℕ} {κ : Type*} [DecidableEq κ]

/-- **The normalized Bessel frame is bounded**:
`‖besselNormalizedFrame k a t‖ ≤ 1 + ‖t‖ + ‖a‖₂²` in the `ℓ²` operator norm, for all `a`, `t`. -/
theorem norm_besselNormalizedFrame_le [Fintype κ] (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ) :
    ‖besselNormalizedFrame k a t‖ ≤ 1 + ‖t‖ + ‖WithLp.toLp 2 a‖ ^ 2 := by
  have hdiag {v : Fin (r + 1) → ℂ} (hv : ∀ l, ‖v l‖ ≤ 1) : ‖diagonal v‖ ≤ 1 :=
    l2_opNorm_diagonal_le zero_le_one hv
  have hg : Function.Injective (snoc (α := fun _ ↦ BesselIndex r κ) (fun j ↦ .inr (.inr j))
      (BesselIndex.z r κ)) := by
    intro a b h
    induction a using lastCases <;> induction b using lastCases <;> simp_all
  have h₁ := hdiag (v := snoc (1 : Fin r → ℂ) (-1)) fun l ↦ by induction l using lastCases <;> simp
  have h₂ := hdiag (v := snoc (1 : Fin r → ℂ) 0) fun l ↦ by induction l using lastCases <;> simp
  have h₃ := hdiag (v := snoc (fun _ : Fin r ↦ (2⁻¹ : ℂ)) 1) fun l ↦ by
    induction l using lastCases <;> norm_num
  have hstar : ‖WithLp.toLp 2 (star a)‖ = ‖WithLp.toLp 2 a‖ := by
    simp [EuclideanSpace.norm_eq]
  rw [besselNormalizedFrame_eq]
  grw [norm_sub_le, norm_add_le, l2_opNorm_single, l2_opNorm_mul,
    l2_opNorm_submatrix_one_le (Equiv.refl _).injective hg, h₁,
    l2_opNorm_mul, l2_opNorm_mul, l2_opNorm_mul, h₃,
    l2_opNorm_submatrix_one_le (Equiv.refl _).injective besselFrame_injective, h₂,
    l2_opNorm_vecMulVec, hstar]
  linarith

/-- **The Bessel Gram frame is bounded**: `‖besselGramFrame k Z‖ ≤ (2 + ‖Z⁻¹‖²) ‖Z‖` in the
`ℓ²` operator norm, for every square matrix `Z`. -/
theorem norm_besselGramFrame_le [Fintype κ] (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    ‖besselGramFrame k Z‖ ≤ (2 + ‖Z⁻¹‖ ^ 2) * ‖Z‖ := by
  have ht : ‖((Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 (by linarith [sq_nonneg ‖Z⁻¹ (last r) (last r)‖])
  rw [besselGramFrame_def]
  grw [l2_opNorm_mul, norm_besselNormalizedFrame_le, ht,
    pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_row_le_l2_opNorm Z⁻¹ (last r)) 2]
  norm_num

/-! ### Holomorphic two-variable extension of the Gram section -/

local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
  (Equiv.refl _) (besselFrame (ϱ := r) (κ := κ))

private abbrev FrameMat (r : ℕ) := Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
private def diagLast (s : ℂ) : FrameMat r := diagonal (snoc 1 s)
private def dualFrame (k : κ) : Fin (r + 1) → BesselIndex r κ :=
  snoc (fun j ↦ .inr (.inr j)) (.inr (.inl (.inl k)))
private def dualFrameCols (k : κ) : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix (Equiv.refl _) (dualFrame k)
private noncomputable def sectionCoeff (Z W : FrameMat r) : FrameMat r :=
  diagLast 0 - 1 - diagLast 0 * W⁻¹ * (1 - diagLast 2⁻¹) * Z⁻¹ * diagLast 2
private noncomputable def sectionSqrt (Z W : FrameMat r) : ℂ :=
  (1 - Z⁻¹ (last r) (last r) * W⁻¹ (last r) (last r)) ^ (2⁻¹ : ℂ)
private noncomputable def sectionFrame (k : κ) (Z W : FrameMat r) :
    Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  (E * sectionCoeff Z W + dualFrameCols k * diagLast (sectionSqrt Z W)) * Z
private noncomputable def sectionMatrix (k : κ) (Z W : FrameMat r) :
    Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ :=
  1 + (sectionFrame k Z W - E) * Eᴴ +
    ((E * W⁻¹ - sectionFrame k Z W * sectionCoeff W Z) *
      diagLast (sectionSqrt Z W)⁻¹ - dualFrameCols k) * (dualFrameCols k)ᴴ

omit [DecidableEq κ] in
private theorem dualFrame_injective (k : κ) : Function.Injective (dualFrame (r := r) k) := by
  intro a b h; induction a using lastCases <;> induction b using lastCases <;> simp_all [dualFrame]

private theorem conjTranspose_submatrix_one_mul_self [Fintype κ]
    {f : Fin (r + 1) → BesselIndex r κ} (hf : Function.Injective f) :
    ((1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix (Equiv.refl _) f)ᴴ *
      (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ).submatrix (Equiv.refl _) f = 1 := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff]

private theorem conjTranspose_frame_mul_dualFrameCols [Fintype κ] (k : κ) :
    Eᴴ * dualFrameCols (r := r) k = 0 := by
  ext i j
  have hne : besselFrame (ϱ := r) (κ := κ) i ≠ dualFrame k j := by
    induction i using lastCases <;> induction j using lastCases <;> simp [dualFrame]
  simp [dualFrameCols, Matrix.mul_apply, Matrix.one_apply, hne]

private theorem conjTranspose_dualFrameCols_mul_frame [Fintype κ] (k : κ) :
    (dualFrameCols (r := r) k)ᴴ * E = 0 := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
    congrArg conjTranspose (conjTranspose_frame_mul_dualFrameCols (r := r) k)

private theorem diagLast_mul_inv {s : ℂ} (hs : s ≠ 0) :
    diagLast (r := r) s * diagLast s⁻¹ = 1 := by
  rw [diagLast, diagLast, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  induction i using lastCases <;> simp [hs]

private theorem sectionSqrt_conjTranspose {Z : FrameMat r} (hZ : Z ∈ besselOpenCell ℂ r) :
    sectionSqrt Z Zᴴ = (openCellNu Z : ℂ) := by
  have hle : 0 ≤ 1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2 :=
    sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (mem_besselOpenCell_iff.1 hZ).2.le)
  have h1 : 1 - Z⁻¹ (last r) (last r) * Zᴴ⁻¹ (last r) (last r) =
      ((1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← conjTranspose_nonsing_inv, conjTranspose_apply, Complex.star_def, Complex.mul_conj',
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  rw [sectionSqrt, h1, openCellNu_def, Real.sqrt_eq_rpow, Complex.ofReal_cpow hle]; norm_num
private theorem sectionFrame_conjTranspose (k : κ) {Z : FrameMat r}
    (hZ : Z ∈ besselOpenCell ℂ r) : sectionFrame k Z Zᴴ = besselGramFrame k Z := by
  rw [sectionFrame, besselGramFrame_def, sectionSqrt_conjTranspose hZ, besselNormalizedFrame_eq]
  congr 1; ext i j
  rcases i with i | ((i | ⟨⟩) | i) <;> induction j using lastCases <;>
    simp [dualFrameCols, dualFrame, sectionCoeff, diagLast, openCellNu_def, Matrix.mul_apply,
      Matrix.one_apply, diagonal_apply, Matrix.single_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_castSucc, (Fin.castSucc_ne_last _).symm, ← conjTranspose_nonsing_inv,
      conjTranspose_apply, eq_comm (a := k)] <;> grind

private theorem sectionMatrix_mul_cols [Fintype κ] (k : κ) {Z : FrameMat r}
    (hZ : Z ∈ besselOpenCell ℂ r) :
    sectionMatrix k Z Zᴴ * E = besselGramFrame k Z ∧
      sectionMatrix k Z Zᴴ * dualFrameCols k = besselGramSectionMatrix k Z * dualFrameCols k := by
  have hZh := conjTranspose_mem_besselOpenCell_iff.2 hZ
  have hZu : IsUnit Zᴴ.det := (isUnit_iff_isUnit_det _).1 (mem_besselOpenCell_iff.1 hZh).1
  have hs_ne : sectionSqrt Z Zᴴ ≠ 0 := by
    rw [sectionSqrt_conjTranspose hZ]; exact Complex.ofReal_ne_zero.2 (openCellNu_pos hZ).ne'
  have hFF : Eᴴ * E = 1 := conjTranspose_submatrix_one_mul_self besselFrame_injective
  have hDD : (dualFrameCols (r := r) k)ᴴ * dualFrameCols (r := r) k = 1 :=
    conjTranspose_submatrix_one_mul_self (dualFrame_injective k)
  have hFD : Eᴴ * dualFrameCols (r := r) k = 0 := conjTranspose_frame_mul_dualFrameCols k
  have hDF : (dualFrameCols (r := r) k)ᴴ * E = 0 := conjTranspose_dualFrameCols_mul_frame k
  have hcomm : diagLast (r := r) (sectionSqrt Z Zᴴ) * diagLast (sectionSqrt Z Zᴴ)⁻¹ = 1 :=
    diagLast_mul_inv hs_ne
  have hdual_M : sectionMatrix k Z Zᴴ * dualFrameCols k =
      (E * Zᴴ⁻¹ - besselGramFrame k Z * sectionCoeff Zᴴ Z) * diagLast (sectionSqrt Z Zᴴ)⁻¹ := by
    simp only [sectionMatrix, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, hFD, hDD,
      sectionFrame_conjTranspose k hZ, Matrix.mul_zero, add_zero, Matrix.mul_one, add_sub_cancel]
  have hdual_eq : dualFrameCols k = (besselGramFrame k Zᴴ * Zᴴ⁻¹ - E * sectionCoeff Zᴴ Z) *
      diagLast (sectionSqrt Z Zᴴ)⁻¹ := by
    have hPhiH : besselGramFrame k Zᴴ =
        (E * sectionCoeff Zᴴ Z + dualFrameCols k * diagLast (sectionSqrt Z Zᴴ)) * Zᴴ := by
      simpa [sectionFrame, show sectionSqrt Zᴴ Z = sectionSqrt Z Zᴴ by simp [sectionSqrt, mul_comm]]
        using (sectionFrame_conjTranspose k hZh).symm
    rw [hPhiH, Matrix.mul_assoc, mul_nonsing_inv _ hZu, Matrix.mul_one, add_sub_cancel_left,
      Matrix.mul_assoc, hcomm, Matrix.mul_one]
  refine ⟨by simp only [sectionMatrix, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, hFF, hDF,
    sectionFrame_conjTranspose k hZ, Matrix.mul_one, Matrix.mul_zero, add_zero, add_sub_cancel], ?_⟩
  rw [hdual_M, hdual_eq, ← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    besselGramSectionMatrix_mul_besselGramFrame_conjTranspose k hZ,
    besselGramSectionMatrix_mul_frame k hZ]

private theorem sectionMatrix_conjTranspose_eq [Fintype κ] (k : κ) {Z : FrameMat r}
    (hZ : Z ∈ besselOpenCell ℂ r) : sectionMatrix k Z Zᴴ = besselGramSectionMatrix k Z := by
  obtain ⟨hframe_M, hdual_M⟩ := sectionMatrix_mul_cols k hZ
  have hframe_eq := hframe_M.trans (besselGramSectionMatrix_mul_frame k hZ).symm
  ext i j
  rcases j with j | ((j | ⟨⟩) | j)
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hframe_eq i j.castSucc
  · by_cases hjk : j = k
    · subst hjk; simpa [dualFrameCols, dualFrame, Matrix.mul_apply, Matrix.one_apply] using
        congrFun₂ hdual_M i (last r)
    · have hF : ∀ a, Eᴴ a (.inr (.inl (.inl j))) = 0 := fun a ↦ by
        induction a using lastCases <;> simp
      have hF' : ∀ a, (dualFrameCols (r := r) k)ᴴ a (.inr (.inl (.inl j))) = 0 := fun a ↦ by
        induction a using lastCases <;> simp [dualFrameCols, dualFrame, hjk]
      have hXJ : ∀ b, ((fromCols (besselGramFrame k Zᴴ) E)ᴴ *
          splitGram r (middleGram (κ := κ) (1 : ℂ))) b (.inr (.inl (.inl j))) = 0 := fun b ↦ by
        have hJ : ∀ a, splitGram r (middleGram (κ := κ) (1 : ℂ)) a (.inr (.inl (.inl j))) =
            if a = .inr (.inl (.inl j)) then 1 else 0 := fun a ↦ by
          rcases a with a | ((a | ⟨⟩) | a) <;> simp [Matrix.one_apply, eq_comm]
        simp only [Matrix.mul_apply, hJ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        cases b with
        | inl b => simp [besselGramFrame_apply_x, hjk]
        | inr b =>
          rw [conjTranspose_apply, fromCols_apply_inr, ← conjTranspose_apply]
          exact hF b
      rw [besselGramSectionMatrix_def, frameTransport_def, Matrix.mul_assoc ((_ - _) * _)]
      simp only [sectionMatrix, Matrix.add_apply, Matrix.mul_apply, hF, hF', hXJ, mul_zero,
        Finset.sum_const_zero, add_zero]
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hframe_eq i (last r)
  · simpa [dualFrameCols, dualFrame, Matrix.mul_apply, Matrix.one_apply] using
      congrFun₂ hdual_M i j.castSucc

private theorem differentiableAt_sectionMatrix_uncurry (k : κ)
    {Z W : FrameMat r} (hZ : Z ∈ besselOpenCell ℂ r) (hW : W ∈ besselOpenCell ℂ r) :
    DifferentiableAt ℂ (Function.uncurry (sectionMatrix k)) (Z, W) := by
  have hZ_inv : DifferentiableAt ℂ (fun p : FrameMat r × FrameMat r ↦ p.1⁻¹) (Z, W) := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using
      differentiableAt_fst.inverse (mem_besselOpenCell_iff.1 hZ).1
  have hW_inv : DifferentiableAt ℂ (fun p : FrameMat r × FrameMat r ↦ p.2⁻¹) (Z, W) := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using
      differentiableAt_snd.inverse (mem_besselOpenCell_iff.1 hW).1
  have heval := (Matrix.entryLinearMap ℂ ℂ (last r) (last r) :
    FrameMat r →ₗ[ℂ] ℂ).toContinuousLinearMap.differentiable
  have hdiag : Differentiable ℂ (diagLast (r := r)) := by
    have hdiag_eq : diagLast (r := r) =
        fun s : ℂ ↦ diagLast 0 + s • Matrix.single (last r) (last r) 1 := by
      funext s; ext i j; induction i using lastCases <;> induction j using lastCases <;>
        simp [diagLast, diagonal_apply, (Fin.castSucc_ne_last _).symm]
    rw [hdiag_eq]; exact (differentiable_const _).add (differentiable_id.smul_const _)
  have hslit : 1 - Z⁻¹ (last r) (last r) * W⁻¹ (last r) (last r) ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]; refine Complex.mem_slitPlane_of_norm_lt_one ?_
    grw [norm_neg, norm_mul, (mem_besselOpenCell_iff.1 hW).2.le, mul_one,
      (mem_besselOpenCell_iff.1 hZ).2]
  have hsqrt : DifferentiableAt ℂ (fun p : FrameMat r × FrameMat r ↦ sectionSqrt p.1 p.2) (Z, W) :=
    ((differentiableAt_const (1 : ℂ)).sub ((heval.differentiableAt.comp _ hZ_inv).mul
      (heval.differentiableAt.comp _ hW_inv))).cpow_const (Complex.mem_slitPlane_iff.1 hslit)
  have hcoeff {f g : FrameMat r × FrameMat r → FrameMat r}
      (hf : DifferentiableAt ℂ f (Z, W)) (hg : DifferentiableAt ℂ g (Z, W)) :
      DifferentiableAt ℂ (fun p ↦ diagLast 0 - 1 -
        diagLast 0 * g p * (1 - diagLast 2⁻¹) * f p * diagLast 2) (Z, W) :=
    (differentiableAt_const _).sub ((((((differentiableAt_const _).mul hg).mul
      (differentiableAt_const _)).mul hf).mul (differentiableAt_const _)))
  have hframe : DifferentiableAt ℂ (fun p : FrameMat r × FrameMat r ↦ sectionFrame k p.1 p.2)
      (Z, W) :=
    (((differentiableAt_const _).matrix_mul (hcoeff hZ_inv hW_inv)).add
      ((differentiableAt_const _).matrix_mul
        (hdiag.differentiableAt.comp _ hsqrt))).matrix_mul differentiableAt_fst
  have hdual := (((differentiableAt_const E).matrix_mul hW_inv).sub
    (hframe.matrix_mul (hcoeff hW_inv hZ_inv))).matrix_mul
    (hdiag.differentiableAt.comp _
      (hsqrt.inv (Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.slitPlane_ne_zero hslit)))))
  unfold Function.uncurry sectionMatrix
  exact ((differentiableAt_const _).add
    ((hframe.sub (differentiableAt_const _)).matrix_mul (differentiableAt_const _))).add
    ((hdual.sub (differentiableAt_const _)).matrix_mul (differentiableAt_const _))

/-- **The Gram section matrix is real differentiable on the open cell.** -/
theorem differentiableAt_besselGramSectionMatrix [Fintype κ] (k : κ)
    {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hZ : Z ∈ besselOpenCell ℂ r) :
    DifferentiableAt ℝ (besselGramSectionMatrix k) Z := by
  have hconj : DifferentiableAt ℝ (fun Y : FrameMat r ↦ (Y, Yᴴ)) Z :=
    differentiableAt_id.prodMk ((differentiableAt_id (𝕜 := ℝ) (x := Z)).star.congr_of_eventuallyEq
      (.of_forall fun Y ↦ (star_eq_conjTranspose Y).symm))
  have hsec : DifferentiableAt ℝ
      (Function.uncurry (sectionMatrix k) ∘ fun Y : FrameMat r ↦ (Y, Yᴴ)) Z :=
    ((differentiableAt_sectionMatrix_uncurry k hZ
      (conjTranspose_mem_besselOpenCell_iff.2 hZ)).restrictScalars ℝ).comp Z hconj
  refine hsec.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_besselOpenCell.mem_nhds hZ] with Y hY
  exact (sectionMatrix_conjTranspose_eq k hY).symm

private theorem norm_diagLast_le (s : ℂ) : ‖diagLast (r := r) s‖ ≤ 1 + ‖s‖ :=
  l2_opNorm_diagonal_le (by positivity) fun l ↦ by
    induction l using lastCases <;> simp [norm_nonneg]
private theorem norm_sectionCoeff_le {Z W : FrameMat r} {P : ℝ}
    (hZ : ‖Z⁻¹‖ ≤ P) (hW : ‖W⁻¹‖ ≤ P) : ‖sectionCoeff Z W‖ ≤ 2 + 8 * P ^ 2 := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hZ
  have h1 : ‖diagLast (r := r) 0 - 1‖ ≤ 2 := by
    grw [norm_sub_le, norm_diagLast_le, l2_opNorm_one_le]; norm_num
  have h2 : ‖(1 : FrameMat r) - diagLast 2⁻¹‖ ≤ 5 / 2 := by
    grw [norm_sub_le, l2_opNorm_one_le, norm_diagLast_le]; norm_num
  calc ‖sectionCoeff Z W‖
      ≤ 2 + (1 + ‖(0 : ℂ)‖) * P * (5 / 2) * P * (1 + ‖(2 : ℂ)‖) := by
        grw [sectionCoeff, norm_sub_le, h1, l2_opNorm_mul, l2_opNorm_mul, l2_opNorm_mul,
          l2_opNorm_mul, norm_diagLast_le, hW, h2, hZ, norm_diagLast_le]
    _ = 2 + 15 / 2 * P ^ 2 := by simp only [norm_zero, Complex.norm_ofNat]; ring
    _ ≤ 2 + 8 * P ^ 2 := by linarith [sq_nonneg P]
private theorem norm_sectionMatrix_le_pow [Fintype κ] (k : κ) {Z W : FrameMat r} {P : ℝ}
    (hP : 8 ≤ P) (hZ : Z.IsBoundedInCell P) (hWh : Wᴴ.IsBoundedInCell P) :
    ‖sectionMatrix k Z W‖ ≤ P ^ 12 := by
  obtain ⟨hZ_mem, hZ_norm, hZ_inv, hZ_nu⟩ := isBoundedInCell_iff.1 hZ
  obtain ⟨hWh_mem, -, hWh_inv, -⟩ := isBoundedInCell_iff.1 hWh
  have hW : W ∈ besselOpenCell ℂ r := conjTranspose_mem_besselOpenCell_iff.1 hWh_mem
  have hW_inv : ‖W⁻¹‖ ≤ P := by
    simpa only [← conjTranspose_nonsing_inv, l2_opNorm_conjTranspose] using hWh_inv
  have hF : ‖E‖ ≤ 1 := l2_opNorm_submatrix_one_le (Equiv.refl _).injective besselFrame_injective
  have hF' : ‖dualFrameCols (r := r) k‖ ≤ 1 :=
    l2_opNorm_submatrix_one_le (Equiv.refl _).injective (dualFrame_injective k)
  have hsqrt_norm (z : ℂ) : ‖z ^ (2⁻¹ : ℂ)‖ = √‖z‖ := by
    simp [Complex.norm_cpow_of_imp, Real.sqrt_eq_rpow]
  have hs : ‖sectionSqrt Z W‖ ≤ 2 := by
    rw [sectionSqrt, hsqrt_norm, Real.sqrt_le_left zero_le_two]
    grw [norm_sub_le, norm_mul, (mem_besselOpenCell_iff.1 hZ_mem).2,
      (mem_besselOpenCell_iff.1 hW).2]; norm_num
  have hs_inv : ‖(sectionSqrt Z W)⁻¹‖ ≤ 2 * P := by
    have hlow : (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2) / 2 ^ 2 ≤
        ‖1 - Z⁻¹ (last r) (last r) * W⁻¹ (last r) (last r)‖ := by
      grw [← norm_sub_norm_le, norm_mul, (mem_besselOpenCell_iff.1 hW).2, norm_one]
      nlinarith [(mem_besselOpenCell_iff.1 hZ_mem).2]
    have hpos : 0 < 1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2 :=
      sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (mem_besselOpenCell_iff.1 hZ_mem).2 two_ne_zero)
    exact (show ‖(sectionSqrt Z W)⁻¹‖ ≤ 2 * (openCellNu Z)⁻¹ by
      rw [sectionSqrt, norm_inv, hsqrt_norm, openCellNu_def]; grw [← hlow]
      simp [div_eq_mul_inv]).trans (by grw [hZ_nu])
  have hframe : ‖sectionFrame k Z W‖ ≤ (5 + 8 * P ^ 2) * P := by
    grw [sectionFrame, l2_opNorm_mul, norm_add_le, l2_opNorm_mul, l2_opNorm_mul, hF, hF',
      norm_sectionCoeff_le hZ_inv hW_inv, norm_diagLast_le, hs, hZ_norm]; linarith
  have hdual : ‖(E * W⁻¹ - sectionFrame k Z W * sectionCoeff W Z) *
      diagLast (sectionSqrt Z W)⁻¹‖ ≤
      (P + (5 + 8 * P ^ 2) * P * (2 + 8 * P ^ 2)) * (1 + 2 * P) := by
    grw [l2_opNorm_mul, norm_sub_le, l2_opNorm_mul, l2_opNorm_mul, hframe, hF,
      norm_sectionCoeff_le hW_inv hZ_inv, hW_inv, norm_diagLast_le, hs_inv, one_mul]
  calc ‖sectionMatrix k Z W‖
      ≤ 3 + (5 + 8 * P ^ 2) * P +
          (P + (5 + 8 * P ^ 2) * P * (2 + 8 * P ^ 2)) * (1 + 2 * P) := by
        grw [sectionMatrix, norm_add_le, norm_add_le, l2_opNorm_mul, l2_opNorm_mul, norm_sub_le,
          norm_sub_le, hdual, l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, hframe, hF, hF,
          hF', hF', l2_opNorm_one_le]; linarith
    _ ≤ P ^ 12 := by
        obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hP; rw [← sub_nonneg]; ring_nf; positivity

/-- **Operator-norm bound for the Gram section matrix**: `‖besselGramSectionMatrix k Z‖ ≤ P ^ 12`
when `Z` is bounded in the open cell by `P ≥ 8`. -/
theorem norm_besselGramSectionMatrix_le [Fintype κ] (k : κ)
    {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} {P : ℝ} (hZ : Z.IsBoundedInCell P) (hP : 8 ≤ P) :
    ‖besselGramSectionMatrix k Z‖ ≤ P ^ 12 := by
  rw [← sectionMatrix_conjTranspose_eq k (isBoundedInCell_iff.1 hZ).1]
  exact norm_sectionMatrix_le_pow k hP hZ (by simpa only [conjTranspose_conjTranspose] using hZ)

/-- **Derivative bound for the Gram section matrix**: if `ρ > 0`, `P ≥ 8`, and every matrix within
`ρ` of `Z` is bounded in the open cell by `P`, then
`‖fderiv ℝ (besselGramSectionMatrix k) Z‖ ≤ 2 * P ^ 12 / ρ`. -/
theorem norm_fderiv_besselGramSectionMatrix_le [Fintype κ] (k : κ)
    {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} {P ρ : ℝ} (hρ : 0 < ρ) (hP : 8 ≤ P)
    (hball : ∀ Y ∈ Metric.ball Z ρ, Y.IsBoundedInCell P) :
    ‖fderiv ℝ (besselGramSectionMatrix k) Z‖ ≤ 2 * P ^ 12 / ρ := by
  have hdist_pair (X W : FrameMat r) :
      dist (X, W) (Z, Zᴴ) = max (dist X Z) (dist Wᴴ Z) := by
    rw [Prod.dist_eq, dist_eq_norm W Zᴴ, dist_eq_norm Wᴴ Z, ← l2_opNorm_conjTranspose (W - Zᴴ),
      conjTranspose_sub, conjTranspose_conjTranspose]
  have hpair : ∀ p ∈ Metric.ball (Z, Zᴴ) ρ,
      DifferentiableAt ℂ (Function.uncurry (sectionMatrix k)) p ∧
        ‖Function.uncurry (sectionMatrix k) p‖ ≤ P ^ 12 := by
    rintro ⟨X, W⟩ hp
    rw [Metric.mem_ball, hdist_pair, max_lt_iff, ← Metric.mem_ball, ← Metric.mem_ball] at hp
    obtain ⟨hX, hW⟩ := hp
    have hW_mem := conjTranspose_mem_besselOpenCell_iff.1 (isBoundedInCell_iff.1 (hball Wᴴ hW)).1
    exact ⟨differentiableAt_sectionMatrix_uncurry k (isBoundedInCell_iff.1 (hball X hX)).1 hW_mem,
      norm_sectionMatrix_le_pow k hP (hball X hX) (hball Wᴴ hW)⟩
  have hmaps : Set.MapsTo (Function.uncurry (sectionMatrix k)) (Metric.ball (Z, Zᴴ) ρ)
      (Metric.closedBall (sectionMatrix k Z Zᴴ) (2 * P ^ 12)) := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h0 : ‖sectionMatrix k Z Zᴴ‖ ≤ P ^ 12 := (hpair (Z, Zᴴ) (Metric.mem_ball_self hρ)).2
    linarith [norm_sub_le (Function.uncurry (sectionMatrix k) p) (sectionMatrix k Z Zᴴ),
      (hpair p hp).2]
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [Metric.ball_mem_nhds Z hρ] with Y hY
  rw [← sectionMatrix_conjTranspose_eq k (isBoundedInCell_iff.1 (hball Y hY)).1,
    ← sectionMatrix_conjTranspose_eq k
      (isBoundedInCell_iff.1 (hball Z (Metric.mem_ball_self hρ))).1]
  have hY_dist : dist (Y, Yᴴ) (Z, Zᴴ) = dist Y Z := by
    rw [hdist_pair, conjTranspose_conjTranspose, max_self]
  have hY_pair : (Y, Yᴴ) ∈ Metric.ball (Z, Zᴴ) ρ := by
    rwa [Metric.mem_ball, hY_dist]
  have hlip := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun p hp ↦ (hpair p hp).1.differentiableWithinAt) hmaps hY_pair
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hY_dist,
    dist_eq_norm, dist_eq_norm] at hlip
  exact hlip

end TauCeti
