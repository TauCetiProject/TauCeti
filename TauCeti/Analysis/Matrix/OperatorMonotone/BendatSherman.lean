/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.OperatorJensen
import TauCeti.Analysis.Matrix.OperatorMonotone.Inverse
import TauCeti.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.StarProjection

/-!
# The Bendat–Sherman criterion

For a function `f` on `[0, ∞)`, operator convexity together with `f 0 ≤ 0` is equivalent to
operator monotonicity of `t ↦ f t / t` on `(0, ∞)`. This is how the operator convex powers
`t ^ r`, `1 ≤ r ≤ 2`, and the operator convexity of `t log t` are reduced to operator
monotonicity of `t ^ (r - 1)` and of `log`.

## Main results

* `TauCeti.IsOperatorConvexOn.isOperatorMonotoneOn_div`: if `f` is operator convex on a set `I`
  containing `0` with `f 0 ≤ 0`, then `t ↦ f t / t` is operator monotone on the positive part of
  `I`. No continuity is needed.
* `TauCeti.isOperatorConvexOn_Ici_iff`: **the Bendat–Sherman criterion**. For `f` continuous on
  `[0, ∞)`, `f` is operator convex on `[0, ∞)` with `f 0 ≤ 0` if and only if `t ↦ f t / t` is
  operator monotone on `(0, ∞)`.

## The argument

Write `g t = f t / t`. For positive definite `A ≤ B`, the matrix `K = B^(-1/2) A^(1/2)` is a
contraction with `Kᴴ B K = A`, since `B⁻¹ ≤ A⁻¹`. The Hansen–Pedersen inequality
`f (Kᴴ B K) ≤ Kᴴ f(B) K` and congruence by `A^(-1/2)` give `g(A) ≤ g(B)`.

Conversely, let `P` be the range projection of an isometry `V` and `A` positive definite. For
`0 < s < 1` the matrix `K = (1 - s) P + s` has `K² = (1 - s²) P + s²` invertible and `≤ 1`, so
`Y = A^(1/2) K` has `Y Yᴴ ≤ A`, and monotonicity of `g` gives `g(Y Yᴴ) ≤ g(A)`. Compressing by
`Y`, the left side becomes `Yᴴ g(Y Yᴴ) Y = (Yᴴ Y) g(Yᴴ Y)`, which dominates `f (K A K)` because
`f 0 ≤ 0`, and the right side becomes `K f(A) K`. Letting `s → 0` (and shifting a positive
semidefinite `A` by `s`) gives `f (P A P) ≤ P f(A) P`, and compressing by `V` gives Davis's
inequality `f (Vᴴ A V) ≤ Vᴴ f(A) V`, which characterizes operator convexity.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.2.9, p. 122.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Springer (2019), Theorem 9.9,
  p. 99.
* J. Bendat, S. Sherman, *Monotone and convex operator functions*, Trans. Amer. Math. Soc. **79**
  (1955), 58–71.
-/

public section

open Filter Matrix Set Topology
open scoped MatrixOrder ComplexOrder

namespace TauCeti

variable {f : ℝ → ℝ}
variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- Congruence by `A^(1/2)` multiplies the scalar function by the identity:
`A^(1/2) u(A) A^(1/2) = cfc (fun x ↦ x * u x) A` for `A` with spectrum in `[0, ∞)`. -/
private theorem cfc_sqrt_mul_cfc_mul_cfc_sqrt {A : Matrix m m ℂ} (hA : spectrum ℝ A ⊆ Ici 0)
    (u : ℝ → ℝ) : cfc Real.sqrt A * cfc u A * cfc Real.sqrt A = cfc (fun x ↦ x * u x) A := by
  have hc (v : ℝ → ℝ) : ContinuousOn v (spectrum ℝ A) := A.finite_real_spectrum.continuousOn _
  rw [← cfc_mul _ _ A (hc _) (hc _), ← cfc_mul _ _ A (hc _) (hc _)]
  refine cfc_congr fun x hx ↦ ?_
  rw [mul_comm, ← mul_assoc, Real.mul_self_sqrt (hA hx)]

/-- Congruence by `A^(-1/2)` divides the scalar function by the identity:
`A^(-1/2) u(A) A^(-1/2) = cfc (fun x ↦ u x / x) A` for `A` with spectrum in `[0, ∞)`. -/
private theorem cfc_inv_sqrt_mul_cfc_mul_cfc_inv_sqrt {A : Matrix m m ℂ}
    (hA : spectrum ℝ A ⊆ Ici 0) (u : ℝ → ℝ) :
    cfc (fun x ↦ (Real.sqrt x)⁻¹) A * cfc u A * cfc (fun x ↦ (Real.sqrt x)⁻¹) A =
      cfc (fun x ↦ u x / x) A := by
  have hc (v : ℝ → ℝ) : ContinuousOn v (spectrum ℝ A) := A.finite_real_spectrum.continuousOn _
  rw [← cfc_mul _ _ A (hc _) (hc _), ← cfc_mul _ _ A (hc _) (hc _)]
  refine cfc_congr fun x hx ↦ ?_
  rw [mul_comm, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hA hx), div_eq_inv_mul]

/-- For Hermitian `A ≤ B` with spectra in `(0, ∞)`, the matrix `K = B^(-1/2) A^(1/2)` is a
contraction with `Kᴴ B K = A`, since `B⁻¹ ≤ A⁻¹`. -/
private theorem conjTranspose_mul_self_le_one_and_eq_of_le {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hA0 : spectrum ℝ A ⊆ Ioi 0)
    (hB0 : spectrum ℝ B ⊆ Ioi 0) (hAB : A ≤ B) :
    (cfc (fun x ↦ (Real.sqrt x)⁻¹) B * cfc Real.sqrt A)ᴴ *
        (cfc (fun x ↦ (Real.sqrt x)⁻¹) B * cfc Real.sqrt A) ≤ 1 ∧
      (cfc (fun x ↦ (Real.sqrt x)⁻¹) B * cfc Real.sqrt A)ᴴ * B *
        (cfc (fun x ↦ (Real.sqrt x)⁻¹) B * cfc Real.sqrt A) = A := by
  have hSS : cfc Real.sqrt A * cfc Real.sqrt A = A := by
    have hA0' : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isSelfAdjoint).2
      (hA0.trans Ioi_subset_Ici_self)
    rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt A hA0', CFC.sqrt_mul_sqrt_self A hA0']
  set S := cfc Real.sqrt A
  set R' := cfc (fun x ↦ (Real.sqrt x)⁻¹) B
  have hSh : Sᴴ = S := IsSelfAdjoint.cfc.isHermitian.eq
  have hR'h : R'ᴴ = R' := IsSelfAdjoint.cfc.isHermitian.eq
  refine ⟨?_, ?_⟩
  · have hinv := isOperatorMonotoneOn_neg_inv_Ioi.cfc_le_cfc hA0 hB0 hAB
    rw [cfc_neg, cfc_neg, neg_le_neg_iff] at hinv
    have hRR : R' * R' = cfc (fun x : ℝ ↦ x⁻¹) B := by
      simpa only [cfc_const_one ℝ B, Matrix.mul_one, one_div] using
        cfc_inv_sqrt_mul_cfc_mul_cfc_inv_sqrt (hB0.trans Ioi_subset_Ici_self) fun _ ↦ 1
    have hA1 : S * cfc (fun x : ℝ ↦ x⁻¹) A * S = 1 := by
      have h : cfc (fun x : ℝ ↦ x * x⁻¹) A = cfc (fun _ : ℝ ↦ (1 : ℝ)) A :=
        cfc_congr fun x hx ↦ mul_inv_cancel₀ (hA0 hx).ne'
      rw [cfc_sqrt_mul_cfc_mul_cfc_sqrt (hA0.trans Ioi_subset_Ici_self), h, cfc_const_one ℝ A]
    rw [← hA1, show (R' * S)ᴴ * (R' * S) = S * (R' * R') * S by
      simp only [conjTranspose_mul, hSh, hR'h, Matrix.mul_assoc], hRR]
    simpa only [hSh] using conjTranspose_mul_mul_le_conjTranspose_mul_mul S hinv
  · have hB' : R' * B * R' = 1 := by
      have h : cfc (fun x : ℝ ↦ x / x) B = cfc (fun _ : ℝ ↦ (1 : ℝ)) B :=
        cfc_congr fun x hx ↦ div_self (hB0 hx).ne'
      conv_lhs => rw [← cfc_id' ℝ B hB.isSelfAdjoint]
      rw [cfc_inv_sqrt_mul_cfc_mul_cfc_inv_sqrt (hB0.trans Ioi_subset_Ici_self), h,
        cfc_const_one ℝ B]
    calc (R' * S)ᴴ * B * (R' * S) = S * (R' * B * R') * S := by
          simp only [conjTranspose_mul, hSh, hR'h, Matrix.mul_assoc]
      _ = A := by rw [hB', Matrix.mul_one, hSS]

/-- **The forward Bendat–Sherman implication.** If `f` is operator convex on a set `I` containing
`0` and `f 0 ≤ 0`, then `t ↦ f t / t` is operator monotone on `I ∩ (0, ∞)` (Bhatia,
Theorem V.2.9). -/
theorem IsOperatorConvexOn.isOperatorMonotoneOn_div {I : Set ℝ} (hf : IsOperatorConvexOn f I)
    (h0 : 0 ∈ I) (hf0 : f 0 ≤ 0) : IsOperatorMonotoneOn (fun t ↦ f t / t) (I ∩ Ioi 0) :=
    isOperatorMonotoneOn_iff.2 fun _ ↦ isMatrixMonotoneOn_iff.2 fun A B hA hB hAI hBI hAB ↦ by
  have hA0 : spectrum ℝ A ⊆ Ioi 0 := hAI.trans inter_subset_right
  have hB0 : spectrum ℝ B ⊆ Ioi 0 := hBI.trans inter_subset_right
  obtain ⟨hK, hKBK⟩ := conjTranspose_mul_self_le_one_and_eq_of_le hA hB hA0 hB0 hAB
  -- `S' = A^(-1/2)`, `R' = B^(-1/2)` and the contraction `K = R' A^(1/2)`
  set S' := cfc (fun x ↦ (Real.sqrt x)⁻¹) A
  set R' := cfc (fun x ↦ (Real.sqrt x)⁻¹) B
  set K := R' * cfc Real.sqrt A
  -- Hansen–Pedersen for `K` gives `f(A) ≤ Kᴴ f(B) K`; congruence by `A^(-1/2)` finishes
  have hHP := hf.cfc_conjTranspose_mul_mul_le_of_conjTranspose_mul_self_le_one h0 hf0 hB
    (hBI.trans inter_subset_left) hK
  rw [hKBK] at hHP
  have hKS' : K * S' = R' := by
    have h : cfc (fun x ↦ Real.sqrt x * (Real.sqrt x)⁻¹) A = cfc (fun _ : ℝ ↦ (1 : ℝ)) A :=
      cfc_congr fun x hx ↦ mul_inv_cancel₀ (Real.sqrt_pos.2 (hA0 hx)).ne'
    rw [Matrix.mul_assoc, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _), h, cfc_const_one ℝ A, Matrix.mul_one]
  have h := conjTranspose_mul_mul_le_conjTranspose_mul_mul S' hHP
  rwa [show S'ᴴ * (Kᴴ * cfc f B * K) * S' = (K * S')ᴴ * cfc f B * (K * S') by
      simp only [conjTranspose_mul, Matrix.mul_assoc], hKS', IsSelfAdjoint.cfc.isHermitian.eq,
    IsSelfAdjoint.cfc.isHermitian.eq,
    cfc_inv_sqrt_mul_cfc_mul_cfc_inv_sqrt (hA0.trans Ioi_subset_Ici_self),
    cfc_inv_sqrt_mul_cfc_mul_cfc_inv_sqrt (hB0.trans Ioi_subset_Ici_self)] at h

/-- **Bhatia's compression step.** If `t ↦ f t / t` is operator monotone on `(0, ∞)` and
`f 0 ≤ 0`, then `f (Kᴴ A K) ≤ Kᴴ f(A) K` for strictly positive `A` and every `K` for which
`K Kᴴ` is strictly positive and at most `1`. -/
private theorem cfc_conjTranspose_mul_mul_le_of_mul_conjTranspose_le_one
    (hg : IsOperatorMonotoneOn (fun t ↦ f t / t) (Ioi 0)) (hf0 : f 0 ≤ 0)
    {A : Matrix m m ℂ} (hA : IsStrictlyPositive A) {K : Matrix m k ℂ} (hK : K * Kᴴ ≤ 1)
    (hKpos : IsStrictlyPositive (K * Kᴴ)) :
    cfc f (Kᴴ * A * K) ≤ Kᴴ * cfc f A * K := by
  have hAh : A.IsHermitian := hA.isSelfAdjoint.isHermitian
  have hSS : cfc Real.sqrt A * cfc Real.sqrt A = A := by
    rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt A hA.nonneg, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  -- `S = A^(1/2)` and `Y = S K`, with `Y Yᴴ = S (K Kᴴ) S ≤ A` and `Yᴴ Y = Kᴴ A K`
  set S := cfc Real.sqrt A
  have hSh : Sᴴ = S := IsSelfAdjoint.cfc.isHermitian.eq
  have hSpos : IsStrictlyPositive S :=
    (cfc_isStrictlyPositive_iff _ A (A.finite_real_spectrum.continuousOn _)
      hAh.isSelfAdjoint).2 fun x hx ↦ Real.sqrt_pos.2 (hA.spectrum_pos hx)
  set Y := S * K
  have hYY : Y * Yᴴ = S * (K * Kᴴ) * S := by
    simp only [Y, conjTranspose_mul, hSh, Matrix.mul_assoc]
  have hYYpos : IsStrictlyPositive (Y * Yᴴ) := by
    have h := hSpos.isUnit.isStrictlyPositive_star_right_conjugate_iff.2 hKpos
    rwa [star_eq_conjTranspose, hSh, ← hYY] at h
  have hYYA : Y * Yᴴ ≤ A := by
    rw [hYY, ← hSS]
    simpa only [hSh, Matrix.mul_one] using conjTranspose_mul_mul_le_conjTranspose_mul_mul S hK
  have hYY' : Yᴴ * Y = Kᴴ * A * K := by
    simp only [Y, conjTranspose_mul, hSh, ← hSS, Matrix.mul_assoc]
  -- monotonicity of `g`, compressed by `Y`
  have hmono := conjTranspose_mul_mul_le_conjTranspose_mul_mul Y
    (hg.cfc_le_cfc (fun _ hx ↦ hYYpos.spectrum_pos hx) (fun _ hx ↦ hA.spectrum_pos hx) hYYA)
  -- the right side is `Kᴴ f(A) K`
  have hR : Yᴴ * cfc (fun t ↦ f t / t) A * Y = Kᴴ * cfc f A * K := by
    have h : S * cfc (fun t ↦ f t / t) A * S = cfc f A := by
      rw [cfc_sqrt_mul_cfc_mul_cfc_sqrt fun x hx ↦ (hA.spectrum_pos hx).le]
      exact cfc_congr fun x hx ↦ mul_div_cancel₀ _ (hA.spectrum_pos hx).ne'
    simp only [Y, conjTranspose_mul, hSh, ← h, Matrix.mul_assoc]
  -- the left side is `(Yᴴ Y) g(Yᴴ Y)`, which dominates `f (Yᴴ Y)` since `f 0 ≤ 0`
  have hL : Yᴴ * cfc (fun t ↦ f t / t) (Y * Yᴴ) * Y =
      cfc (fun t ↦ t * (f t / t)) (Kᴴ * A * K) := by
    have hint := (isHermitian_mul_conjTranspose_self Y).cfc_mul_eq_mul_cfc
      (isHermitian_conjTranspose_mul_self Y) (Matrix.mul_assoc _ _ _) (fun t ↦ f t / t)
    rw [Matrix.mul_assoc, hint, ← Matrix.mul_assoc, hYY',
      (isHermitian_conjTranspose_mul_mul K hAh).mul_cfc]
  have hKAK : 0 ≤ Kᴴ * A * K := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact (Matrix.nonneg_iff_posSemidef.1 hA.nonneg).conjTranspose_mul_mul_same K
  have hf : cfc f (Kᴴ * A * K) ≤ cfc (fun t ↦ t * (f t / t)) (Kᴴ * A * K) := by
    refine cfc_mono (fun x hx ↦ ?_) ((Kᴴ * A * K).finite_real_spectrum.continuousOn _)
      ((Kᴴ * A * K).finite_real_spectrum.continuousOn _)
    rcases (spectrum_nonneg_of_nonneg hKAK hx).eq_or_lt with h | h
    · rw [← h]
      simpa using hf0
    · rw [mul_div_cancel₀ _ h.ne']
  rw [hL, hR] at hmono
  exact hf.trans hmono

/-- The compression step at `K = (1 - s) P + s` for a projection `P` and `0 < s < 1`, applied to
the strictly positive `A + s`: here `K² = (1 - s²) P + s²` is strictly positive and at most `1`. -/
private theorem cfc_mul_mul_le_of_isStarProjection_of_mem_Ioo
    (hg : IsOperatorMonotoneOn (fun t ↦ f t / t) (Ioi 0)) (hf0 : f 0 ≤ 0) {P : Matrix m m ℂ}
    (hP : IsStarProjection P) {A : Matrix m m ℂ} (hA0 : 0 ≤ A) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    cfc f (((1 - s) • P + s • 1) * (A + s • 1) * ((1 - s) • P + s • 1)) ≤
      ((1 - s) • P + s • 1) * cfc f (A + s • 1) * ((1 - s) • P + s • 1) := by
  set K : Matrix m m ℂ := (1 - s) • P + s • 1
  have hKh : Kᴴ = K := ((hP.isSelfAdjoint.isHermitian.smul (.all _)).add
    (isHermitian_one.smul (.all _))).eq
  have hKK : K * Kᴴ = (1 - s ^ 2) • P + s ^ 2 • 1 := by
    simp only [hKh, K, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hP.isIdempotentElem.eq, Matrix.mul_one, Matrix.one_mul]
    module
  have hs2 : 0 < s ^ 2 := pow_pos hs.1 2
  have hs2' : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  open scoped Matrix.Norms.L2Operator in
  have hApos : IsStrictlyPositive (A + s • 1) :=
    IsStrictlyPositive.nonneg_add hA0 (isStrictlyPositive_one.smul hs.1)
  open scoped Matrix.Norms.L2Operator in
  have hKpos : IsStrictlyPositive (K * Kᴴ) := by
    rw [hKK]
    exact IsStrictlyPositive.nonneg_add (smul_nonneg hs2' hP.nonneg)
      (isStrictlyPositive_one.smul hs2)
  have hKle : K * Kᴴ ≤ 1 := by
    rw [hKK]
    calc (1 - s ^ 2) • P + s ^ 2 • 1 ≤ (1 - s ^ 2) • (1 : Matrix m m ℂ) + s ^ 2 • 1 :=
          add_le_add_left (smul_le_smul_of_nonneg_left hP.le_one hs2') _
      _ = 1 := by module
  simpa only [hKh] using
    cfc_conjTranspose_mul_mul_le_of_mul_conjTranspose_le_one hg hf0 hApos hKle hKpos

/-- **Bhatia's projection inequality.** If `f` is continuous on `[0, ∞)`, `f 0 ≤ 0` and
`t ↦ f t / t` is operator monotone on `(0, ∞)`, then `f (P A P) ≤ P f(A) P` for every projection
`P` and Hermitian `A` with spectrum in `[0, ∞)`. -/
private theorem cfc_mul_mul_le_mul_cfc_mul_of_isStarProjection
    (hfc : ContinuousOn f (Ici 0)) (hg : IsOperatorMonotoneOn (fun t ↦ f t / t) (Ioi 0))
    (hf0 : f 0 ≤ 0) {P : Matrix m m ℂ} (hP : IsStarProjection P) {A : Matrix m m ℂ}
    (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ Ici 0) :
    cfc f (P * A * P) ≤ P * cfc f A * P := by
  have hPh : Pᴴ = P := hP.isSelfAdjoint.isHermitian.eq
  have hA0 : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isSelfAdjoint).2 hAI
  have hcongr {X : Matrix m m ℂ} (hX : 0 ≤ X) (K : Matrix m m ℂ) (hK : Kᴴ = K) :
      0 ≤ K * X * K := by
    rw [Matrix.nonneg_iff_posSemidef]
    simpa only [hK] using (Matrix.nonneg_iff_posSemidef.1 hX).conjTranspose_mul_mul_same K
  -- `F` is a continuous function agreeing with `f` on `[0, ∞)`, so `cfc F` is continuous
  set F : ℝ → ℝ := fun x ↦ f (max x 0)
  have hF : Continuous F :=
    hfc.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hFf {X : Matrix m m ℂ} (hX : 0 ≤ X) : cfc F X = cfc f X :=
    cfc_congr fun x hx ↦ by simp only [F, max_eq_left (spectrum_nonneg_of_nonneg hX hx)]
  have hcfc {X : ℝ → Matrix m m ℂ} {X₀ : Matrix m m ℂ} (hX : Tendsto X (𝓝[>] 0) (𝓝 X₀))
      (hXh : ∀ s, (X s).IsHermitian) (hX₀ : X₀.IsHermitian) :
      Tendsto (fun s ↦ cfc F (X s)) (𝓝[>] 0) (𝓝 (cfc F X₀)) :=
    ((continuousOn_matrix_cfc hF).continuousWithinAt hX₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hX, Eventually.of_forall hXh⟩)
  -- let `s → 0⁺` in the compression step at `K s = (1 - s) P + s` and `A + s`
  set K : ℝ → Matrix m m ℂ := fun s ↦ (1 - s) • P + s • 1
  have hKh (s : ℝ) : (K s)ᴴ = K s := ((hP.isSelfAdjoint.isHermitian.smul (.all _)).add
    (isHermitian_one.smul (.all _))).eq
  have hKt : Tendsto K (𝓝[>] 0) (𝓝 P) := by
    have h : Continuous K := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    simpa [K] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hAt : Tendsto (fun s : ℝ ↦ A + s • (1 : Matrix m m ℂ)) (𝓝[>] 0) (𝓝 A) := by
    have h : Continuous fun s : ℝ ↦ A + s • (1 : Matrix m m ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hAsh (s : ℝ) : (A + s • 1).IsHermitian := hA.add (isHermitian_one.smul (.all _))
  have hMh (s : ℝ) : (K s * (A + s • 1) * K s).IsHermitian := by
    simpa only [hKh] using isHermitian_conjTranspose_mul_mul (K s) (hAsh s)
  have hPAP := hcongr hA0 P hPh
  rw [← hFf hPAP, ← hFf hA0]
  refine le_of_tendsto_of_tendsto
    (hcfc (X := fun s ↦ K s * (A + s • 1) * K s) ((hKt.mul hAt).mul hKt) hMh
      hPAP.isSelfAdjoint.isHermitian)
    ((hKt.mul (hcfc hAt hAsh hA)).mul hKt) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  have hAs : 0 ≤ A + s • (1 : Matrix m m ℂ) := add_nonneg hA0 (smul_nonneg hs.1.le zero_le_one)
  simpa only [hFf (hcongr hAs (K s) (hKh s)), hFf hAs] using
    cfc_mul_mul_le_of_isStarProjection_of_mem_Ioo hg hf0 hP hA0 hs

/-- **Davis's inequality from monotonicity of `t ↦ f t / t`.** If `f` is continuous on
`[0, ∞)`, `f 0 ≤ 0` and `t ↦ f t / t` is operator monotone on `(0, ∞)`, then
`f (Vᴴ A V) ≤ Vᴴ f(A) V` for every isometry `V` and Hermitian `A` with spectrum in `[0, ∞)`. -/
private theorem cfc_conjTranspose_mul_mul_le_of_isOperatorMonotoneOn_div
    (hfc : ContinuousOn f (Ici 0)) (hg : IsOperatorMonotoneOn (fun t ↦ f t / t) (Ioi 0))
    (hf0 : f 0 ≤ 0) {A : Matrix m m ℂ} (hA : A.IsHermitian) (hAI : spectrum ℝ A ⊆ Ici 0)
    {V : Matrix m k ℂ} (hV : Vᴴ * V = 1) :
    cfc f (Vᴴ * A * V) ≤ Vᴴ * cfc f A * V := by
  -- compress `f (P A P) ≤ P f(A) P` by `V`, where `P A P` acts as `Vᴴ A V` on the range of `V`
  set P := V * Vᴴ
  have hP := V.isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one hV
  have hVP : Vᴴ * P = Vᴴ := by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hPV : P * V = V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hint : cfc f (P * A * P) * V = V * cfc f (Vᴴ * A * V) := by
    refine IsHermitian.cfc_mul_eq_mul_cfc ?_ (isHermitian_conjTranspose_mul_mul V hA) ?_ f
    · have hPh : Pᴴ = P := hP.isSelfAdjoint.isHermitian.eq
      have h := isHermitian_conjTranspose_mul_mul P hA
      rwa [hPh] at h
    · rw [Matrix.mul_assoc, hPV]
      simp only [P, Matrix.mul_assoc]
  calc cfc f (Vᴴ * A * V) = Vᴴ * cfc f (P * A * P) * V := by
        rw [Matrix.mul_assoc Vᴴ (cfc f (P * A * P)), hint, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    _ ≤ Vᴴ * (P * cfc f A * P) * V := conjTranspose_mul_mul_le_conjTranspose_mul_mul V
        (cfc_mul_mul_le_mul_cfc_mul_of_isStarProjection hfc hg hf0 hP hA hAI)
    _ = Vᴴ * cfc f A * V := by
        rw [show Vᴴ * (P * cfc f A * P) * V = Vᴴ * P * cfc f A * (P * V) by
          simp only [Matrix.mul_assoc], hVP, hPV]

/-- A function `f` continuous at `0` from the right for which `t ↦ f t / t` is monotone on
`(0, ∞)` has `f 0 ≤ 0`. -/
private theorem apply_zero_nonpos_of_monotoneOn_div (hfc : ContinuousWithinAt f (Ioi 0) 0)
    (hg : MonotoneOn (fun t ↦ f t / t) (Ioi 0)) : f 0 ≤ 0 := by
  have hlin : Tendsto (fun t ↦ t * f 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds (f := fun t : ℝ ↦ t * f 1)
  refine le_of_tendsto_of_tendsto hfc hlin ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have h : f t / t ≤ f 1 / 1 := hg ht.1 (mem_Ioi.2 zero_lt_one) ht.2
  rw [div_one, div_le_iff₀ ht.1] at h
  linarith

/-- **The Bendat–Sherman criterion.** For `f` continuous on `[0, ∞)`, `f` is operator convex on
`[0, ∞)` with `f 0 ≤ 0` if and only if `t ↦ f t / t` is operator monotone on `(0, ∞)` (Bhatia,
Theorem V.2.9; Simon, Theorem 9.9). -/
theorem isOperatorConvexOn_Ici_iff (hfc : ContinuousOn f (Ici 0)) :
    IsOperatorConvexOn f (Ici 0) ∧ f 0 ≤ 0 ↔ IsOperatorMonotoneOn (fun t ↦ f t / t) (Ioi 0) := by
  refine ⟨fun ⟨hf, hf0⟩ ↦ (hf.isOperatorMonotoneOn_div self_mem_Ici hf0).mono
    fun x hx ↦ ⟨mem_Ici.2 (le_of_lt hx), hx⟩, fun hg ↦ ?_⟩
  have hf0 : f 0 ≤ 0 :=
    apply_zero_nonpos_of_monotoneOn_div ((hfc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      hg.monotoneOn
  refine ⟨isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le.2 ?_, hf0⟩
  intro _ _ _ _ _ _ _ hA hAI _ hV
  exact cfc_conjTranspose_mul_mul_le_of_isOperatorMonotoneOn_div hfc hg hf0 hA hAI hV

end TauCeti
