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
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.Block.Spectrum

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

* `TauCeti.isOperatorConvexOn_iff_isometry`: Davis's isometry criterion.
* `TauCeti.IsOperatorConvexOn.cfc_sum_conjTranspose_mul_le`: finite Kraus Jensen.
* `TauCeti.IsOperatorConvexOn.cfc_conjTranspose_mul_le_add_of_contraction`: the contraction
  inequality with its correction term.
* `TauCeti.isOperatorConvexOn_and_apply_zero_nonpos_iff_contraction`: the contraction criterion.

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

/-- The reflection across an isometry is self-adjoint, fixes the isometry,
and squares to the identity. -/
private theorem reflection_properties {R : Type*} [Ring R] [StarRing R]
    {V : Matrix m n R} (hV : Vᴴ * V = 1) :
    let U : Matrix m m R := 2 • (V * Vᴴ) - 1
    Uᴴ = U ∧ U * V = V ∧ U * U = 1 := by
  dsimp only
  set U : Matrix m m R := 2 • (V * Vᴴ) - 1 with hU_def
  have hUh : Uᴴ = U := by
    rw [hU_def, conjTranspose_sub, conjTranspose_nsmul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_one]
  have hUV : U * V = V := by
    simp only [hU_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hV, Matrix.mul_one,
      Matrix.one_mul]
    module
  -- `P = V Vᴴ` is idempotent
  have hP : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have hUU : U * U = 1 := by
    simp only [hU_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP,
      Matrix.one_mul, Matrix.mul_one]
    module
  exact ⟨hUh, hUV, hUU⟩

/-- Reflect across the range of an isometry. The reflection compresses to the same value,
and the functional calculus of the pinching compresses to the calculus of the compression. -/
private theorem exists_reflected_cfc_compression (f : ℝ → ℝ)
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1) :
    ∃ U ∈ unitary (Matrix m m 𝕜),
      let B := U * A * star U
      B.IsHermitian ∧
        Vᴴ * ((1 / 2 : ℝ) • cfc f A + (1 / 2 : ℝ) • cfc f B) * V = Vᴴ * cfc f A * V ∧
        Vᴴ * cfc f ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) * V = cfc f (Vᴴ * A * V) := by
  set U : Matrix m m 𝕜 := 2 • (V * Vᴴ) - 1 with hU_def
  obtain ⟨hUh, hUV, hUU⟩ := reflection_properties hV
  change Uᴴ = U at hUh
  change U * V = V at hUV
  change U * U = 1 at hUU
  have hVU : Vᴴ * U = Vᴴ := by simpa [hUh] using congrArg conjTranspose hUV
  -- the reflected matrix `B = U A U` and the pinching `C = (A + B) / 2`
  set B := U * A * U with hB_def
  have hU : U ∈ unitary (Matrix m m 𝕜) :=
    Unitary.mem_iff.mpr (by rw [star_eq_conjTranspose, hUh, hUU, and_self])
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
  rw [star_eq_conjTranspose, hUh]
  refine ⟨hB, ?_, hCcomp⟩
  change Vᴴ * ((1 / 2 : ℝ) • cfc f A + (1 / 2 : ℝ) • cfc f B) * V = Vᴴ * cfc f A * V
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hBcomp]
  module

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- Rectangular congruence by a fixed matrix preserves the Loewner order. -/
private theorem conjTranspose_mul_mul_mono {A B : Matrix m m 𝕜} (h : A ≤ B) (V : Matrix m n 𝕜) :
    Vᴴ * A * V ≤ Vᴴ * B * V := by
  simpa only [le_iff, Matrix.mul_sub, Matrix.sub_mul] using
    (le_iff.mp h).conjTranspose_mul_mul_same V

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
  simpa only [hmean, hcalc] using conjTranspose_mul_mul_mono hm V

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

open Matrix Set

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
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hm
  simpa only [hmean, hcalc] using conjTranspose_mul_mul_mono hm V

omit [DecidableEq m] [DecidableEq n] in
/-- Compressing a block diagonal matrix by a stacked pair adds the two congruences. -/
private theorem fromRows_compress_blockDiagonal {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    {j : Type*} (V : Matrix m j ℂ) (W : Matrix n j ℂ) :
    (fromRows V W)ᴴ * fromBlocks A 0 0 B * fromRows V W = Vᴴ * A * V + Wᴴ * B * W := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp

/-- A real scalar times the identity in both congruence factors scales the matrix by its
square. -/
private theorem real_smul_one_compress (r : ℝ) (A : Matrix n n ℂ) :
    (r • (1 : Matrix n n ℂ))ᴴ * A * (r • (1 : Matrix n n ℂ)) = (r * r) • A := by
  rw [conjTranspose_smul, star_trivial, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul]

/-- The isometry inequality for all finite complex matrices characterizes operator convexity.
The matrix predicate only uses spectral containment for the two inputs. -/
theorem isOperatorConvexOn_iff_isometry :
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
  rw [cfc_fromBlocks_zero₁₂_zero₂₁ hA hB f, fromRows_compress_blockDiagonal,
    fromRows_compress_blockDiagonal, hc, hc] at H
  exact H

private theorem spectrum_blockDiagonal_subset
    {R S m ι : Type*} [CommSemiring R] [Ring S] [Algebra R S]
    [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix m m S) :
    spectrum R (blockDiagonal A) ⊆ ⋃ j, spectrum R (A j) := by
  intro x hx
  by_contra hn
  have hu : IsUnit (((x • 1 : ι → Matrix m m S) - A)) := Pi.isUnit_iff.mpr fun j ↦ by
    change IsUnit (x • (1 : Matrix m m S) - A j)
    rw [← Algebra.algebraMap_eq_smul_one]
    exact not_not.mp fun hj ↦ hn (mem_iUnion.2 ⟨j, spectrum.mem_iff.2 hj⟩)
  have hu' := hu.map (blockDiagonalRingHom m ι S)
  change IsUnit (blockDiagonal ((x • 1 : ι → Matrix m m S) - A)) at hu'
  rw [blockDiagonal_sub, blockDiagonal_smul, blockDiagonal_one,
    ← Algebra.algebraMap_eq_smul_one] at hu'
  exact spectrum.mem_iff.1 hx hu'

private theorem blockDiagonal_mul_stack {S m n ι : Type*} [NonUnitalNonAssocSemiring S]
    [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix m m S) (K : ι → Matrix m n S) (p : m × ι) (j : n) :
    (blockDiagonal A * (of fun q j ↦ K q.2 q.1 j : Matrix (m × ι) n S)) p j =
      (A p.2 * K p.2) p.1 j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro j' _ hj'
    simp [hj'.symm]
  · simp

private theorem stack_conjTranspose_mul_stack {S m n ι : Type*}
    [AddCommMonoid S] [Mul S] [Star S] [Fintype m] [Fintype ι]
    (K L : ι → Matrix m n S) :
    (of fun q j ↦ K q.2 q.1 j : Matrix (m × ι) n S)ᴴ *
      (of fun q j ↦ L q.2 q.1 j : Matrix (m × ι) n S) = ∑ j, (K j)ᴴ * L j := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    of_apply]
  rw [Finset.sum_comm]

private theorem stack_conjTranspose_mul_blockDiagonal_mul_stack
    {S m n ι : Type*} [NonUnitalSemiring S] [Star S] [Fintype m] [Fintype ι] [DecidableEq ι]
    (A : ι → Matrix m m S) (K : ι → Matrix m n S) :
    (of fun q j ↦ K q.2 q.1 j : Matrix (m × ι) n S)ᴴ * blockDiagonal A *
      (of fun q j ↦ K q.2 q.1 j : Matrix (m × ι) n S) = ∑ j, (K j)ᴴ * A j * K j := by
  have hblock : blockDiagonal A * (of fun q j ↦ K q.2 q.1 j : Matrix (m × ι) n S) =
      (of fun q j ↦ (A q.2 * K q.2) q.1 j : Matrix (m × ι) n S) := by
    ext p j
    exact blockDiagonal_mul_stack A K p j
  rw [Matrix.mul_assoc, hblock]
  simpa only [Matrix.mul_assoc] using stack_conjTranspose_mul_stack K (fun j ↦ A j * K j)

/-- Jensen's inequality for a finite family of rectangular Kraus matrices with
`∑ j, (K j)ᴴ * K j = 1`. -/
theorem IsOperatorConvexOn.cfc_sum_conjTranspose_mul_le {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsOperatorConvexOn f I) {m n ι : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype ι]
    {A : ι → Matrix m m ℂ} (hA : ∀ j, (A j).IsHermitian)
    (hAI : ∀ j, spectrum ℝ (A j) ⊆ I)
    {K : ι → Matrix m n ℂ} (hK : ∑ j, (K j)ᴴ * K j = 1) :
    cfc f (∑ j, (K j)ᴴ * A j * K j) ≤ ∑ j, (K j)ᴴ * cfc f (A j) * K j := by
  classical
  let V : Matrix (m × ι) n ℂ := of fun q j ↦ K q.2 q.1 j
  have hV : Vᴴ * V = 1 := (stack_conjTranspose_mul_stack K K).trans hK
  have hsub : spectrum ℝ (blockDiagonal A) ⊆ I :=
    (spectrum_blockDiagonal_subset A).trans (iUnion_subset hAI)
  have H := hf.cfc_conjTranspose_mul_mul_le (isHermitian_blockDiagonal_iff.mpr hA) hsub hV
  dsimp only [V] at H
  simpa only [cfc_blockDiagonal hA, stack_conjTranspose_mul_blockDiagonal_mul_stack] using H

private theorem spectrum_zero_subset {R S : Type*} [Semifield R] [Ring S] [Algebra R S] :
    spectrum R (0 : S) ⊆ ({0} : Set R) := by
  intro x hx
  refine mem_singleton_iff.mpr (by_contra fun hn ↦ ?_)
  rw [spectrum.mem_iff, sub_zero] at hx
  exact hx ((isUnit_iff_ne_zero.mpr hn).map (algebraMap R S))

/-- The contraction inequality with the explicit contribution of the zero block. -/
theorem IsOperatorConvexOn.cfc_conjTranspose_mul_le_add_of_contraction
    {f : ℝ → ℝ} {I : Set ℝ} (hf : IsOperatorConvexOn f I) (h0 : 0 ∈ I)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K + f 0 • (1 - Kᴴ * K) := by
  let D := CFC.sqrt (1 - Kᴴ * K)
  have hDs : Dᴴ = D := by
    exact (CFC.sqrt_nonneg (1 - Kᴴ * K)).isSelfAdjoint.star_eq
  have hDD : Dᴴ * D = 1 - Kᴴ * K := by
    rw [hDs]
    exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hK)
  let V : Matrix (m ⊕ n) n ℂ := fromRows K D
  have hV : Vᴴ * V = 1 := by
    rw [show V = fromRows K D from rfl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, hDD]
    abel
  have hBZ : (fromBlocks A 0 0 (0 : Matrix n n ℂ)).IsHermitian :=
    hA.fromBlocks conjTranspose_zero isHermitian_zero
  have hBI : spectrum ℝ (fromBlocks A 0 0 (0 : Matrix n n ℂ)) ⊆ I := by
    rw [spectrum_fromBlocks_zero₂₁]
    exact union_subset hAI (spectrum_zero_subset.trans (singleton_subset_iff.mpr h0))
  have H := hf.cfc_conjTranspose_mul_mul_le hBZ hBI hV
  have hzero : Dᴴ * cfc f (0 : Matrix n n ℂ) * D = f 0 • (1 - Kᴴ * K) := by
    rw [cfc_apply_zero, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hDD]
  dsimp only [V] at H
  simpa only [cfc_fromBlocks_zero₁₂_zero₂₁ hA isHermitian_zero,
    fromRows_compress_blockDiagonal, Matrix.mul_zero, Matrix.zero_mul, add_zero, hzero] using H

/-- The Hansen–Pedersen inequality for rectangular contractions. -/
theorem IsOperatorConvexOn.cfc_conjTranspose_mul_le_of_contraction
    {f : ℝ → ℝ} {I : Set ℝ} (hf : IsOperatorConvexOn f I) (h0 : 0 ∈ I) (hf0 : f 0 ≤ 0)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ I)
    {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K := by
  exact (hf.cfc_conjTranspose_mul_le_add_of_contraction h0 hA hAI hK).trans
    (add_le_of_nonpos_right (smul_nonpos_of_nonpos_of_nonneg hf0 (sub_nonneg.mpr hK)))

/-- The contraction inequality for all finite complex matrices characterizes operator
convexity with `f 0 ≤ 0` on a spectral set containing zero. -/
theorem isOperatorConvexOn_and_apply_zero_nonpos_iff_contraction
    {f : ℝ → ℝ} {I : Set ℝ} (h0 : 0 ∈ I) :
    IsOperatorConvexOn f I ∧ f 0 ≤ 0 ↔
      ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        {A : Matrix m m ℂ}, A.IsHermitian → spectrum ℝ A ⊆ I →
        ∀ {K : Matrix m n ℂ}, Kᴴ * K ≤ 1 → cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K := by
  constructor
  · intro ⟨hf, hf0⟩ m n _ _ _ _ A hA hAI K hK
    exact hf.cfc_conjTranspose_mul_le_of_contraction h0 hf0 hA hAI hK
  · intro h
    refine ⟨isOperatorConvexOn_iff_isometry.mpr ?_, ?_⟩
    · intro m n _ _ _ _ A hA hAI V hV
      exact h hA hAI hV.le
    · have hAI : spectrum ℝ (0 : Matrix (Fin 1) (Fin 1) ℂ) ⊆ I :=
        spectrum_zero_subset.trans (singleton_subset_iff.mpr h0)
      have H := h (K := (0 : Matrix (Fin 1) (Fin 1) ℂ)) isHermitian_zero hAI
        (by simp)
      simp only [conjTranspose_zero, Matrix.zero_mul, cfc_apply_zero] at H
      exact algebraMap_le_algebraMap.mp (H.trans_eq (map_zero _).symm)

end TauCeti
