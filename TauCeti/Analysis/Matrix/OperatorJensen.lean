/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.Block.Spectrum
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Operator Jensen and Davis isometry compression

Let `V` be an isometry, a rectangular matrix with `Vᴴ * V = 1`, and let `f` be operator concave:
`A ↦ cfc f A` is concave on a set `S` of square matrices closed under unitary conjugation. Then
compressing by `V` lowers the functional calculus,

`Vᴴ * cfc f A * V ≤ cfc f (Vᴴ * A * V)` for Hermitian `A ∈ S`,

`Matrix.conjTranspose_mul_cfc_mul_le_cfc_conjTranspose_mul_mul`. For the logarithm, which Mathlib
proves operator concave on the strictly positive elements (`CFC.concaveOn_log`), this is the
compression inequality `-log (Vᴴ * A * V) ≤ Vᴴ * (-log A) * V` for positive definite `A`,
`Matrix.PosDef.conjTranspose_mul_log_mul_le_log`. Applied to the partial-trace isometry and the
relative modular operator, this compression inequality is the operator inequality behind the
monotonicity of the relative entropy under partial traces, and so behind the strong subadditivity
of the von Neumann entropy.

For the native operator-convex predicate, the same reflection gives the reversed inequality.
Davis's criterion is the converse, obtained by compressing a two-block diagonal matrix
by the column formed by the two square roots of the scalar interpolation weights.
Stacking a finite family of Kraus operators extends the inequality to their sum.
Adding the square root of the defect `1 - Kᴴ * K` gives the contraction inequality with
its explicit `f 0` term and hence the Hansen–Pedersen inequality.

## Main results

* `TauCeti.isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le` is
  Davis's isometry criterion.
* `TauCeti.IsOperatorConvexOn.cfc_sum_conjTranspose_mul_mul_le`: finite Kraus Jensen.
* `TauCeti.IsOperatorConvexOn.cfc_conjTranspose_mul_mul_le_add_of_conjTranspose_mul_self_le_one`
  gives the inequality with its correction term.
* `TauCeti.IsOperatorConcaveOn.conjTranspose_mul_cfc_mul_add_le_of_conjTranspose_mul_self_le_one`
  gives the concave inequality with its correction term, for either sign of `f 0`.
* `TauCeti.IsOperatorConcaveOn.conjTranspose_mul_cfc_mul_le_cfc_of_conjTranspose_mul_self_le_one`
  gives the concave Hansen–Pedersen inequality when `0 ≤ f 0`.
* `TauCeti.isOperatorConvexOn_and_apply_zero_nonpos_iff_forall_cfc_conjTranspose_mul_mul_le`
  gives the contraction criterion.

## The argument

Let `P = V * Vᴴ` be the projection onto the range of `V` and `U = 2 • P - 1` the reflection
across it, a self-adjoint unitary with `U * V = V`. The pinching `C = (A + U * A * U) / 2` of `A`
is `P * A * P + (1 - P) * A * (1 - P)`, so the range of `V` is invariant,
`C * V = V * (Vᴴ * A * V)`. The functional calculus preserves intertwiners
(`Matrix.IsHermitian.cfc_mul_eq_mul_cfc`), hence `Vᴴ * cfc f C * V = cfc f (Vᴴ * A * V)` and
`cfc f (U * A * U) = U * cfc f A * U`. Concavity at the midpoint gives
`(cfc f A + U * cfc f A * U) / 2 ≤ cfc f C`, and compressing both sides by `V` gives the
inequality, since `U * V = V`.

## References

* F. Hansen, G. K. Pedersen, *Jensen's inequality for operators and Löwner's theorem*, Math. Ann.
  **258** (1982), 229–241.
* F. Hansen, G. K. Pedersen, *Jensen's operator inequality*, Bull. London Math. Soc. **35**
  (2003), 553–564.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), Section V.2
  (operator convex functions and Jensen's inequality for compressions).
* Axiom Math, [square root in a stacked matrix congruence](https://github.com/AxiomMath/AreaLaw2D/blob/7768136b2e90d736e5de25a6d857b2ea4fdea7b2/AreaLawForMathlib/Analysis/Matrix/OperatorJensen.lean#L74-L92)
  (Apache-2.0 proof-method reference for the contraction block calculation).
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Reflect across the range of an isometry. The reflection compresses to the same value,
and the functional calculus of the pinching compresses to the calculus of the compression. -/
private theorem exists_reflected_cfc_compression (f : ℝ → ℝ)
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) :
    ∃ U ∈ unitary (Matrix m m 𝕜),
      (U * A * star U).IsHermitian ∧
        Vᴴ * ((1 / 2 : ℝ) • cfc f A + (1 / 2 : ℝ) • cfc f (U * A * star U)) * V =
          Vᴴ * cfc f A * V ∧
        Vᴴ * cfc f ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (U * A * star U)) * V =
          cfc f (Vᴴ * A * V) := by
  set U : Matrix m m 𝕜 := 2 • (V * Vᴴ) - 1 with hU_def
  have hP := V.isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one hV
  have hUh : Uᴴ = U := by
    simpa only [hU_def, star_eq_conjTranspose, two_mul, two_nsmul] using
      hP.isSelfAdjoint.two_mul_sub_one.star_eq
  have hU : U ∈ unitary (Matrix m m 𝕜) := by
    simpa only [hU_def, two_mul, two_nsmul] using hP.two_mul_sub_one_mem_unitary
  have hUU : U * U = 1 := by
    simpa only [star_eq_conjTranspose, hUh] using Unitary.star_mul_self_of_mem hU
  have hUV : U * V = V := by
    rw [hU_def, V.two_nsmul_mul_conjTranspose_sub_one_mul_eq_self hV]
  have hVU : Vᴴ * U = Vᴴ := by simpa [hUh] using congrArg conjTranspose hUV
  -- the reflected matrix `B = U A U` and the pinching `C = (A + B) / 2`
  set B := U * A * U with hB_def
  have hB : B.IsHermitian := by simpa only [hUh] using isHermitian_conjTranspose_mul_mul U hA
  set C := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B with hC_def
  have hC : C.IsHermitian := (hA.smul (IsSelfAdjoint.all _)).add (hB.smul (IsSelfAdjoint.all _))
  -- `U` intertwines `A` with `B`, and `V` intertwines `Vᴴ A V` with `C`
  have hBU : cfc f B * U = U * cfc f A :=
    hB.cfc_mul_eq_mul_cfc hA (by rw [hB_def, Matrix.mul_assoc, hUU, Matrix.mul_one]) f
  have hCV : cfc f C * V = V * cfc f (Vᴴ * A * V) := by
    refine hC.cfc_mul_eq_mul_cfc (isHermitian_conjTranspose_mul_mul V hA) ?_ f
    have hBV : B * V = 2 • (V * (Vᴴ * A * V)) - A * V := by
      rw [hB_def, Matrix.mul_assoc, hUV, hU_def]
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [hC_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hBV, two_nsmul]
    module
  -- Compute the two congruences used at the midpoint.
  have hBcomp : Vᴴ * cfc f B * V = Vᴴ * cfc f A * V := by
    have h : Vᴴ * cfc f B * V = Vᴴ * (cfc f B * U) * V := by
      rw [← Matrix.mul_assoc Vᴴ (cfc f B) U, Matrix.mul_assoc (Vᴴ * cfc f B) U V, hUV]
    rw [h, hBU, ← Matrix.mul_assoc, hVU]
  have hCcomp : Vᴴ * cfc f C * V = cfc f (Vᴴ * A * V) := by
    rw [Matrix.mul_assoc, hCV, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  refine ⟨U, hU, ?_⟩
  rw [star_eq_conjTranspose, hUh, ← hB_def]
  refine ⟨hB, ?_, hCcomp⟩
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hBcomp]
  module

/-- **Jensen's operator inequality for isometries.** Let `f` be operator concave on a set `S` of
matrices closed under unitary conjugation, in the sense that `A ↦ cfc f A` is concave on `S`. For
a Hermitian `A ∈ S` and an isometry `V`, that is `Vᴴ * V = 1`, compressing by `V` lowers the
functional calculus: `Vᴴ * cfc f A * V ≤ cfc f (Vᴴ * A * V)`. -/
theorem conjTranspose_mul_cfc_mul_le_cfc_conjTranspose_mul_mul {f : ℝ → ℝ}
    {S : Set (Matrix m m 𝕜)} (hf : ConcaveOn ℝ S (cfc f))
    (hS : ∀ a ∈ S, ∀ u ∈ unitary (Matrix m m 𝕜), u * a * star u ∈ S)
    {A : Matrix m m 𝕜} (hAS : A ∈ S) (hA : A.IsHermitian) {V : Matrix m n 𝕜}
    (hV : Vᴴ * V = 1) :
    Vᴴ * cfc f A * V ≤ cfc f (Vᴴ * A * V) := by
  obtain ⟨U, hU, _, hmean, hcalc⟩ := exists_reflected_cfc_compression f hA hV
  have hm := hf.2 hAS (hS A hAS U hU) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [hmean, hcalc] using V.conjTranspose_mul_mul_le_conjTranspose_mul_mul hm

-- the C⋆-algebra structure of `Matrix m m ℂ`, needed for `CFC.concaveOn_log`, is scoped
open scoped Matrix.Norms.L2Operator in
/-- **The compression inequality for the logarithm.** For a positive definite complex matrix `A`
and an isometry `V`, that is `Vᴴ * V = 1`, `Vᴴ * log A * V ≤ log (Vᴴ * A * V)`; equivalently,
`-log (Vᴴ * A * V) ≤ Vᴴ * (-log A) * V`. -/
theorem PosDef.conjTranspose_mul_log_mul_le_log {A : Matrix m m ℂ} (hA : A.PosDef)
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) :
    Vᴴ * CFC.log A * V ≤ CFC.log (Vᴴ * A * V) :=
  conjTranspose_mul_cfc_mul_le_cfc_conjTranspose_mul_mul CFC.concaveOn_log
    (fun _ ha _ hu ↦
      (Unitary.isUnit_coe (U := ⟨_, hu⟩)).isStrictlyPositive_star_right_conjugate_iff.mpr ha)
    hA.isStrictlyPositive hA.isHermitian hV

end Matrix

namespace TauCeti

open _root_.Matrix Set

variable {f : ℝ → ℝ} {I : Set ℝ}
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- An operator-convex function satisfies Jensen's inequality for any rectangular isometry. -/
theorem IsOperatorConvexOn.cfc_conjTranspose_mul_mul_le (hf : IsOperatorConvexOn f I)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) :
    cfc f (Vᴴ * A * V) ≤ Vᴴ * cfc f A * V := by
  obtain ⟨U, hU, hB, hmean, hcalc⟩ := exists_reflected_cfc_compression f hA hV
  have hBI : spectrum ℝ (U * A * star U) ⊆ I := by
    have hu := Unitary.spectrum_star_right_conjugate (R := ℝ)
      (U := (⟨U, hU⟩ : unitary (Matrix m m ℂ))) (a := A)
    exact hu.trans_subset hAI
  have hm := hf.cfc_one_sub_smul_add_smul_le hA hB hAI hBI
    (t := 1 / 2) (by norm_num)
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hm
  simpa only [hmean, hcalc] using V.conjTranspose_mul_mul_le_conjTranspose_mul_mul hm

/-- A real scalar times the identity in both congruence factors scales the matrix by its
square. -/
private theorem real_smul_one_compress (r : ℝ) (A : Matrix n n ℂ) :
    (r • (1 : Matrix n n ℂ))ᴴ * A * (r • (1 : Matrix n n ℂ)) = (r * r) • A := by
  simp [conjTranspose_smul, smul_smul]

/-- The isometry inequality for finite Hermitian matrices with spectrum in `I` characterizes
operator convexity on `I`. -/
theorem isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le :
    IsOperatorConvexOn f I ↔
      ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        {A : Matrix m m ℂ}, A.IsHermitian → spectrum ℝ A ⊆ I →
        ∀ {V : Matrix m n ℂ}, Vᴴ * V = 1 → cfc f (Vᴴ * A * V) ≤ Vᴴ * cfc f A * V := by
  refine ⟨fun hf _ _ _ _ _ _ _ hA hAI _ hV ↦ hf.cfc_conjTranspose_mul_mul_le hA hAI hV, ?_⟩
  intro hi
  rw [isOperatorConvexOn_iff]
  intro d
  rw [isMatrixConvexOn_iff]
  intro A B hA hB hAI hBI t ht
  let V : Matrix (Fin d) (Fin d) ℂ := Real.sqrt (1 - t) • (1 : Matrix (Fin d) (Fin d) ℂ)
  let W : Matrix (Fin d) (Fin d) ℂ := Real.sqrt t • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hc (X Y : Matrix (Fin d) (Fin d) ℂ) :
      Vᴴ * X * V + Wᴴ * Y * W = (1 - t) • X + t • Y := by
    simp only [V, W, real_smul_one_compress, Real.mul_self_sqrt (sub_nonneg.mpr ht.2),
      Real.mul_self_sqrt ht.1]
  have hVW : (fromRows V W)ᴴ * fromRows V W = 1 := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simpa only [Matrix.mul_one, ← add_smul, sub_add_cancel, one_smul] using hc 1 1
  have hs : spectrum ℝ (fromBlocks A 0 0 B) ⊆ I := by
    rw [spectrum_fromBlocks_zero₂₁]
    exact union_subset hAI hBI
  have H := hi (hA.fromBlocks conjTranspose_zero hB) hs hVW
  rw [cfc_fromBlocks_zero₁₂_zero₂₁ hA hB f, conjTranspose_fromRows_mul_fromBlocks_mul_fromRows,
    conjTranspose_fromRows_mul_fromBlocks_mul_fromRows, hc, hc] at H
  exact H

/-- Jensen's inequality for a finite family of rectangular Kraus matrices with
`∑ j, (K j)ᴴ * K j = 1`. -/
theorem IsOperatorConvexOn.cfc_sum_conjTranspose_mul_mul_le {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsOperatorConvexOn f I) {m n ι : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype ι]
    {A : ι → Matrix m m ℂ} (hA : ∀ j, (A j).IsHermitian)
    (hAI : ∀ j, spectrum ℝ (A j) ⊆ I)
    {K : ι → Matrix m n ℂ} (hK : ∑ j, (K j)ᴴ * K j = 1) :
    cfc f (∑ j, (K j)ᴴ * A j * K j) ≤ ∑ j, (K j)ᴴ * cfc f (A j) * K j := by
  classical
  have hV : (rowStack K)ᴴ * rowStack K = 1 :=
    (conjTranspose_rowStack_mul_rowStack K K).trans hK
  have hsub : spectrum ℝ (blockDiagonal A) ⊆ I :=
    (spectrum_blockDiagonal_subset A).trans (iUnion_subset hAI)
  have H := hf.cfc_conjTranspose_mul_mul_le (isHermitian_blockDiagonal_iff.mpr hA) hsub hV
  simpa only [cfc_blockDiagonal hA, conjTranspose_rowStack_mul_blockDiagonal_mul_rowStack]
    using H

/-- For an operator-convex function on a spectral set containing zero and a contraction
`K` with `Kᴴ * K ≤ 1`,
`cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K + f 0 • (1 - Kᴴ * K)`. -/
theorem IsOperatorConvexOn.cfc_conjTranspose_mul_mul_le_add_of_conjTranspose_mul_self_le_one
    {f : ℝ → ℝ} {I : Set ℝ} (hf : IsOperatorConvexOn f I) (h0 : 0 ∈ I)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K + f 0 • (1 - Kᴴ * K) := by
  let D := CFC.sqrt (1 - Kᴴ * K)
  have hDs : Dᴴ = D := (CFC.sqrt_nonneg (1 - Kᴴ * K)).isSelfAdjoint.isHermitian.eq
  have hDD : Dᴴ * D = 1 - Kᴴ * K := by
    rw [hDs]
    exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hK)
  let V : Matrix (m ⊕ n) n ℂ := fromRows K D
  have hV : Vᴴ * V = 1 := by
    simp only [V, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, hDD]
    abel
  have hBZ : (fromBlocks A 0 0 (0 : Matrix n n ℂ)).IsHermitian :=
    hA.fromBlocks conjTranspose_zero isHermitian_zero
  have hBI : spectrum ℝ (fromBlocks A 0 0 (0 : Matrix n n ℂ)) ⊆ I := by
    rw [spectrum_fromBlocks_zero₂₁]
    exact union_subset hAI (spectrum.zero_subset.trans (singleton_subset_iff.mpr h0))
  have H := hf.cfc_conjTranspose_mul_mul_le hBZ hBI hV
  have hzero : Dᴴ * cfc f (0 : Matrix n n ℂ) * D = f 0 • (1 - Kᴴ * K) := by
    rw [cfc_apply_zero, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hDD]
  dsimp only [V] at H
  simpa only [cfc_fromBlocks_zero₁₂_zero₂₁ hA isHermitian_zero,
    conjTranspose_fromRows_mul_fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    hzero] using H

/-- The Hansen–Pedersen inequality for an operator-convex function on a spectral set `I`.
If `0 ∈ I`, `f 0 ≤ 0`, and `Kᴴ * K ≤ 1`, then for Hermitian `A` with spectrum in `I`,
`cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K`. -/
theorem IsOperatorConvexOn.cfc_conjTranspose_mul_mul_le_of_conjTranspose_mul_self_le_one
    {f : ℝ → ℝ} {I : Set ℝ} (hf : IsOperatorConvexOn f I) (h0 : 0 ∈ I) (hf0 : f 0 ≤ 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K := by
  exact (hf.cfc_conjTranspose_mul_mul_le_add_of_conjTranspose_mul_self_le_one h0 hA hAI hK).trans
    (add_le_of_nonpos_right (smul_nonpos_of_nonpos_of_nonneg hf0 (sub_nonneg.mpr hK)))

/-- For an operator-concave function on a spectral set containing zero and a contraction
`K` with `Kᴴ * K ≤ 1`,
`Kᴴ * cfc f A * K + f 0 • (1 - Kᴴ * K) ≤ cfc f (Kᴴ * A * K)`, whatever the sign of `f 0`. -/
theorem IsOperatorConcaveOn.conjTranspose_mul_cfc_mul_add_le_of_conjTranspose_mul_self_le_one
    {f : ℝ → ℝ} {I : Set ℝ} (hf : IsOperatorConcaveOn f I) (h0 : 0 ∈ I)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    Kᴴ * cfc f A * K + f 0 • (1 - Kᴴ * K) ≤ cfc f (Kᴴ * A * K) := by
  have h := (isOperatorConcaveOn_iff.1 hf
    ).cfc_conjTranspose_mul_mul_le_add_of_conjTranspose_mul_self_le_one h0 hA hAI hK
  simp only [cfc_neg, Matrix.mul_neg, Matrix.neg_mul, neg_smul, ← neg_add] at h
  exact neg_le_neg_iff.1 h

/-- The Hansen–Pedersen inequality for an operator-concave function on a spectral set `I`.
If `0 ∈ I`, `0 ≤ f 0`, and `Kᴴ * K ≤ 1`, then for Hermitian `A` with spectrum in `I`,
`Kᴴ * cfc f A * K ≤ cfc f (Kᴴ * A * K)`. -/
theorem IsOperatorConcaveOn.conjTranspose_mul_cfc_mul_le_cfc_of_conjTranspose_mul_self_le_one
    {f : ℝ → ℝ} {I : Set ℝ} (hf : IsOperatorConcaveOn f I) (h0 : 0 ∈ I) (hf0 : 0 ≤ f 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    Kᴴ * cfc f A * K ≤ cfc f (Kᴴ * A * K) :=
  (le_add_of_nonneg_right (smul_nonneg hf0 (sub_nonneg.mpr hK))).trans
    (hf.conjTranspose_mul_cfc_mul_add_le_of_conjTranspose_mul_self_le_one h0 hA hAI hK)

/-- For a spectral set containing zero, operator convexity with `f 0 ≤ 0` is equivalent to
`cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K` for all rectangular `K` with `Kᴴ * K ≤ 1` and
finite Hermitian `A` with spectrum in the set. -/
theorem isOperatorConvexOn_and_apply_zero_nonpos_iff_forall_cfc_conjTranspose_mul_mul_le
    {f : ℝ → ℝ} {I : Set ℝ} (h0 : 0 ∈ I) :
    IsOperatorConvexOn f I ∧ f 0 ≤ 0 ↔
      ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        {A : Matrix m m ℂ}, A.IsHermitian → spectrum ℝ A ⊆ I →
        ∀ {K : Matrix m n ℂ}, Kᴴ * K ≤ 1 → cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K := by
  constructor
  · intro ⟨hf, hf0⟩ m n _ _ _ _ A hA hAI K hK
    exact hf.cfc_conjTranspose_mul_mul_le_of_conjTranspose_mul_self_le_one h0 hf0 hA hAI hK
  · intro h
    refine ⟨isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le.mpr ?_, ?_⟩
    · intro m n _ _ _ _ A hA hAI V hV
      exact h hA hAI hV.le
    · have hAI : spectrum ℝ (0 : Matrix (Fin 1) (Fin 1) ℂ) ⊆ I :=
        spectrum.zero_subset.trans (singleton_subset_iff.mpr h0)
      have H := h (K := (0 : Matrix (Fin 1) (Fin 1) ℂ)) isHermitian_zero hAI
        (by simp)
      simp only [conjTranspose_zero, Matrix.zero_mul, cfc_apply_zero] at H
      exact algebraMap_le_algebraMap.mp (H.trans_eq (map_zero _).symm)

end TauCeti
