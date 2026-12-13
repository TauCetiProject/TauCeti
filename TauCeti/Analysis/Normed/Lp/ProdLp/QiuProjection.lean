/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Qiu's two-point coordinate projection

On two rows `(a, b)` and `(c, d)`, the coordinate projection replaces the first column by
its average and leaves the second column unchanged. Equip the rows with the ℓ^q norm and
the pair of rows with the ℓᵖ norm. This is the two-point model of the operator `(f,g) ↦ (Ef,g)`
used to detect growth of martingale constants in iterated mixed norms. Normalizing the outer
counting measure to a probability measure does not change the operator norm.

This file constructs the projection for all normed mixed exponents and computes its norm as
`3 / 2` at `(p,q) = (∞,1)` and `(1,∞)`, over both the real and complex scalar fields.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 313–318.
* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*, J. Funct. Anal.
  263 (2012), 2409–2429, §§2–3.
-/

public section

noncomputable section

namespace TauCeti

open WithLp
open scoped ENNReal

variable (p q : ℝ≥0∞) (𝕜 : Type*) [RCLike 𝕜] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Qiu's coordinate projection on the two-row mixed space ℓ^p_2(ℓ^q_2).
The first column is averaged and the second is retained. -/
def qiuProjection :
    WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜)) →L[𝕜]
      WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ toLp p
        (toLp q ((x.fst.fst + x.snd.fst) / 2, x.fst.snd),
          toLp q ((x.fst.fst + x.snd.fst) / 2, x.snd.snd))
      map_add' := by
        intros
        simp [WithLp.ext_iff, Prod.ext_iff, add_div]
        ring
      map_smul' := by
        intros
        simp [WithLp.ext_iff, Prod.ext_iff, smul_eq_mul]
        ring }

/-- The two rows of the coordinate projection. -/
theorem qiuProjection_apply (x : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
    qiuProjection p q 𝕜 x = toLp p
      (toLp q ((x.fst.fst + x.snd.fst) / 2, x.fst.snd),
        toLp q ((x.fst.fst + x.snd.fst) / 2, x.snd.snd)) := (rfl)

/-- The first coordinate of the first row is the average of the first column. -/
@[simp]
theorem qiuProjection_fst_fst
    (x : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
    (qiuProjection p q 𝕜 x).fst.fst = (x.fst.fst + x.snd.fst) / 2 := (rfl)

/-- The second coordinate of the first row is unchanged. -/
@[simp]
theorem qiuProjection_fst_snd
    (x : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
    (qiuProjection p q 𝕜 x).fst.snd = x.fst.snd := (rfl)

/-- The first coordinate of the second row is the average of the first column. -/
@[simp]
theorem qiuProjection_snd_fst
    (x : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
    (qiuProjection p q 𝕜 x).snd.fst = (x.fst.fst + x.snd.fst) / 2 := (rfl)

/-- The second coordinate of the second row is unchanged. -/
@[simp]
theorem qiuProjection_snd_snd
    (x : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
    (qiuProjection p q 𝕜 x).snd.snd = x.snd.snd := (rfl)

/-- Averaging an already averaged column leaves it unchanged. -/
@[simp]
theorem qiuProjection_idempotent
    (x : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
    qiuProjection p q 𝕜 (qiuProjection p q 𝕜 x) = qiuProjection p q 𝕜 x := by
  simp [qiuProjection_apply]

/-- Composing Qiu's projection with itself gives the same operator. -/
@[simp]
theorem qiuProjection_comp_self :
    qiuProjection p q 𝕜 ∘L qiuProjection p q 𝕜 = qiuProjection p q 𝕜 := by
  ext x
  exact qiuProjection_idempotent p q 𝕜 x

/-- The range of the projection consists of matrices with constant first column. -/
@[simp]
theorem qiuProjection_eq_self_iff
    (x : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
    qiuProjection p q 𝕜 x = x ↔ x.fst.fst = x.snd.fst := by
  constructor
  · intro h
    have h₁ := congrArg (fun y ↦ y.fst.fst) h
    have h₂ := congrArg (fun y ↦ y.snd.fst) h
    simp only [qiuProjection_apply, toLp_fst, toLp_snd] at h₁ h₂
    exact h₁.symm.trans h₂
  · intro h
    rw [qiuProjection_apply]
    simp [WithLp.ext_iff, Prod.ext_iff, ← h]

variable {𝕜}

/-- The endpoint estimate on ℓ∞₂(ℓ¹₂), with the sharp factor `3 / 2`. -/
private theorem norm_qiuProjection_top_one_le
    (x : WithLp ∞ (WithLp 1 (𝕜 × 𝕜) × WithLp 1 (𝕜 × 𝕜))) :
    ‖qiuProjection ∞ 1 𝕜 x‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
  have h₁ := le_max_left (‖x.fst.fst‖ + ‖x.fst.snd‖)
    (‖x.snd.fst‖ + ‖x.snd.snd‖)
  have h₂ := le_max_right (‖x.fst.fst‖ + ‖x.fst.snd‖)
    (‖x.snd.fst‖ + ‖x.snd.snd‖)
  simp only [qiuProjection_apply, prod_norm_eq_sup, prod_norm_eq_of_L1, toLp_fst, toLp_snd]
  simp only [norm_div, RCLike.norm_two]
  apply max_le <;> linarith [norm_add_le x.fst.fst x.snd.fst,
    norm_nonneg x.fst.fst, norm_nonneg x.fst.snd,
    norm_nonneg x.snd.fst, norm_nonneg x.snd.snd]

/-- The endpoint estimate on ℓ¹₂(ℓ∞₂), with the sharp factor `3 / 2`. -/
private theorem norm_qiuProjection_one_top_le
    (x : WithLp 1 (WithLp ∞ (𝕜 × 𝕜) × WithLp ∞ (𝕜 × 𝕜))) :
    ‖qiuProjection 1 ∞ 𝕜 x‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
  have h₁ := le_max_left ‖x.fst.fst‖ ‖x.fst.snd‖
  have h₂ := le_max_right ‖x.fst.fst‖ ‖x.fst.snd‖
  have h₃ := le_max_left ‖x.snd.fst‖ ‖x.snd.snd‖
  have h₄ := le_max_right ‖x.snd.fst‖ ‖x.snd.snd‖
  simp only [qiuProjection_apply, prod_norm_eq_of_L1, prod_norm_eq_sup, toLp_fst, toLp_snd]
  rcases le_total ‖x.fst.snd‖ ‖(x.fst.fst + x.snd.fst) / 2‖ with h | h <;>
    rcases le_total ‖x.snd.snd‖ ‖(x.fst.fst + x.snd.fst) / 2‖ with h' | h' <;>
    simp only [max_eq_left h, max_eq_right h, max_eq_left h', max_eq_right h'] <;>
    simp only [norm_div, RCLike.norm_two] at * <;>
    linarith [norm_add_le x.fst.fst x.snd.fst, norm_nonneg x.fst.fst, norm_nonneg x.fst.snd,
      norm_nonneg x.snd.fst, norm_nonneg x.snd.snd]

/-- Qiu's projection has norm `3 / 2` on ℓ∞₂(ℓ¹₂), over ℝ or ℂ.
The rows `(1,0)` and `(0,1)` attain this norm. -/
@[simp]
theorem norm_qiuProjection_top_one : ‖qiuProjection ∞ 1 𝕜‖ = (3 / 2 : ℝ) := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_qiuProjection_top_one_le
  · let x : WithLp ∞ (WithLp 1 (𝕜 × 𝕜) × WithLp 1 (𝕜 × 𝕜)) :=
      toLp ∞ (toLp 1 (1, 0), toLp 1 (0, 1))
    have hx : ‖x‖ = 1 := by
      norm_num [x, prod_norm_eq_of_L1, prod_norm_eq_sup]
    have hTx : ‖qiuProjection ∞ 1 𝕜 x‖ = (3 / 2 : ℝ) := by
      norm_num [qiuProjection_apply, x, prod_norm_eq_of_L1, prod_norm_eq_sup, norm_div]
    simpa only [hx, hTx, mul_one] using (qiuProjection ∞ 1 𝕜).le_opNorm x

/-- Qiu's projection has norm `3 / 2` on ℓ¹₂(ℓ∞₂), over ℝ or ℂ.
The rows `(1,1)` and `(0,0)` attain this norm. -/
@[simp]
theorem norm_qiuProjection_one_top : ‖qiuProjection 1 ∞ 𝕜‖ = (3 / 2 : ℝ) := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_qiuProjection_one_top_le
  · let x : WithLp 1 (WithLp ∞ (𝕜 × 𝕜) × WithLp ∞ (𝕜 × 𝕜)) :=
      toLp 1 (toLp ∞ (1, 1), toLp ∞ (0, 0))
    have hx : ‖x‖ = 1 := by
      norm_num [x, prod_norm_eq_of_L1, prod_norm_eq_sup]
    have hTx : ‖qiuProjection 1 ∞ 𝕜 x‖ = (3 / 2 : ℝ) := by
      norm_num [qiuProjection_apply, x, prod_norm_eq_of_L1, prod_norm_eq_sup, norm_div]
    simpa only [hx, hTx, mul_one] using (qiuProjection 1 ∞ 𝕜).le_opNorm x

end TauCeti
