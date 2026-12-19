/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Norm
public import TauCeti.Analysis.Normed.Module.Stein.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Qiu's projection as a coordinate Stein test

The coordinate Stein constant of the four standard vectors in ℓ^p_2(ℓ^q_2) is at least
the norm of Qiu's projection. In particular it is strictly greater than one whenever
the exponents differ, including the endpoint exponents.

The two-point experiment swaps the two input rows, preserving the input norm. Order
the averaged coordinates before the unchanged ones: trivial conditioning at the first
two coordinates, followed by full information at the last two, is an increasing filtration.
The conditioned sum is Qiu's projection, with its rows swapped at the second point.
Its norm is therefore constant too. This supplies the single-block lower bound for
coordinate Stein constants in iterated mixed norms.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, §§2–3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 316–318.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal

namespace TauCeti

variable (p q : ℝ≥0∞) (𝕜 : Type*) [RCLike 𝕜] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The four standard coordinate vectors, ordered with the first column before the second. -/
def qiuCoordinateFamily : Fin 4 → WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜)) :=
  ![toLp p (toLp q (1, 0), 0), toLp p (0, toLp q (1, 0)),
    toLp p (toLp q (0, 1), 0), toLp p (0, toLp q (0, 1))]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- The coordinate vectors in column order. -/
theorem qiuCoordinateFamily_apply (j : Fin 4) :
    qiuCoordinateFamily p q 𝕜 j =
      ![toLp p (toLp q (1, 0), 0), toLp p (0, toLp q (1, 0)),
        toLp p (toLp q (0, 1), 0), toLp p (0, toLp q (0, 1))] j := (rfl)

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- The coordinate sum in column order reconstructs its two rows. -/
theorem sum_smul_qiuCoordinateFamily (a : Fin 4 → 𝕜) :
    ∑ j, a j • qiuCoordinateFamily p q 𝕜 j =
      toLp p (toLp q (a 0, a 2), toLp q (a 1, a 3)) := by
  simp [qiuCoordinateFamily, Fin.sum_univ_succ, WithLp.ext_iff, Prod.ext_iff]

/-- Every standard coordinate vector has norm one. -/
@[simp]
theorem norm_qiuCoordinateFamily (j : Fin 4) : ‖qiuCoordinateFamily p q 𝕜 j‖ = 1 := by
  fin_cases j <;> simp [qiuCoordinateFamily, norm_toLp_fst, norm_toLp_snd]

/-- Each coefficient in a sum of distinct mixed-block coordinates is bounded by the sum's
norm, independently of the order in which the coordinates were selected. -/
theorem norm_coeff_le_norm_sum_smul_qiuCoordinateFamily {n : ℕ} (i : Fin n ↪ Fin 4)
    (a : Fin n → 𝕜) (j : Fin n) :
    ‖a j‖ ≤ ‖∑ k, a k • qiuCoordinateFamily p q 𝕜 (i k)‖ := by
  let L : Fin 4 →
      WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜)) →L[𝕜] 𝕜 :=
    ![(fstL q 𝕜 𝕜 𝕜).comp (fstL p 𝕜 _ _),
      (fstL q 𝕜 𝕜 𝕜).comp (sndL p 𝕜 _ _),
      (sndL q 𝕜 𝕜 𝕜).comp (fstL p 𝕜 _ _),
      (sndL q 𝕜 𝕜 𝕜).comp (sndL p 𝕜 _ _)]
  have hL (k l : Fin 4) : L k (qiuCoordinateFamily p q 𝕜 l) = if k = l then 1 else 0 := by
    fin_cases k <;> fin_cases l <;> simp [L, qiuCoordinateFamily]
  have hsum : L (i j) (∑ k, a k • qiuCoordinateFamily p q 𝕜 (i k)) = a j := by
    simp [map_sum, map_smul, hL, i.injective.eq_iff]
  have hnorm (k : Fin 4)
      (w : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) : ‖L k w‖ ≤ ‖w‖ := by
    -- Normalize each selected coordinate functional before applying the coordinate bounds.
    fin_cases k <;> dsimp only [L, ContinuousLinearMap.comp_apply, fstL_apply, sndL_apply]
    · exact (WithLp.norm_fst_le _ w.fst).trans (WithLp.norm_fst_le _ w)
    · exact (WithLp.norm_fst_le _ w.snd).trans (WithLp.norm_snd_le _ w)
    · exact (WithLp.norm_snd_le _ w.fst).trans (WithLp.norm_fst_le _ w)
    · exact (WithLp.norm_snd_le _ w.snd).trans (WithLp.norm_snd_le _ w)
  rw [← hsum]
  exact hnorm _ _

/-- The four-coordinate mixed block admits a finite Stein bound. -/
theorem coordinateSteinBound_qiuCoordinateFamily_four :
    CoordinateSteinBound 𝕜 (qiuCoordinateFamily p q 𝕜) 4 := by
  rw [coordinateSteinBound_iff]
  intro N μ _ F n i a
  have hn : n ≤ 4 := by simpa using Fintype.card_le_of_injective i i.injective
  have hterm (j : Fin n) :
      eLpNorm (fun ω ↦ (μ[a j | F j] ω) • qiuCoordinateFamily p q 𝕜 (i j)) 1 μ ≤
        eLpNorm (fun ω ↦ ∑ k, a k ω • qiuCoordinateFamily p q 𝕜 (i k)) ∞ μ := by
    calc
      _ = eLpNorm (μ[a j | F j]) 1 μ :=
        eLpNorm_congr_norm_ae .of_discrete .of_discrete (.of_forall fun ω ↦ by
          simp [norm_smul])
      _ ≤ eLpNorm (a j) 1 μ := eLpNorm_condExp_le_eLpNorm _ le_rfl
      _ ≤ eLpNorm (a j) ∞ μ := eLpNorm_le_eLpNorm_of_exponent_le le_top
      _ ≤ _ := eLpNorm_mono_ae .of_discrete (.of_forall fun ω ↦
        norm_coeff_le_norm_sum_smul_qiuCoordinateFamily p q 𝕜 i (fun k ↦ a k ω) j)
  calc
    _ ≤ ∑ j : Fin n, eLpNorm
        (fun ω ↦ (μ[a j | F j] ω) • qiuCoordinateFamily p q 𝕜 (i j)) 1 μ := by
      simpa only [Finset.sum_fn] using eLpNorm_sum_le (μ := μ) (p := 1) (s := Finset.univ)
        (f := fun (j : Fin n) ω ↦ (μ[a j | F j] ω) • qiuCoordinateFamily p q 𝕜 (i j)) le_rfl
    _ ≤ ∑ _j : Fin n,
        eLpNorm (fun ω ↦ ∑ k, a k ω • qiuCoordinateFamily p q 𝕜 (i k)) ∞ μ :=
      Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast hn) _

private def qiuSteinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) where
  seq k := if k < 2 then ⊥ else inferInstance
  mono' := by
    intro i j hij
    by_cases hj : (j : ℕ) < 2
    · simp [hj, show i < 2 by omega]
    · simp only [hj, ↓reduceIte]
      split <;> simp
  le' k := by split <;> simp

private def qiuSteinCoefficients
    (z : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) : Fin 4 → Fin 2 → 𝕜 :=
  fun j ω ↦ if ω = 0 then ![z.fst.fst, z.snd.fst, z.fst.snd, z.snd.snd] j
    else ![z.snd.fst, z.fst.fst, z.snd.snd, z.fst.snd] j

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
private theorem qiuStein_sum
    (z : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) (ω : Fin 2) :
    ∑ j, qiuSteinCoefficients p q 𝕜 z j ω • qiuCoordinateFamily p q 𝕜 j =
      if ω = 0 then z else toLp p (z.snd, z.fst) := by
  rw [sum_smul_qiuCoordinateFamily]
  split_ifs with h <;> simp [qiuSteinCoefficients, h, WithLp.ext_iff, Prod.ext_iff]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
private theorem qiuStein_condExp
    (z : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) (j : Fin 4) :
    (uniformOn Set.univ : Measure (Fin 2))[qiuSteinCoefficients p q 𝕜 z j | qiuSteinFiltration j] =
      fun ω ↦ if (j : ℕ) < 2 then (z.fst.fst + z.snd.fst) / 2
        else qiuSteinCoefficients p q 𝕜 z j ω := by
  by_cases hj : (j : ℕ) < 2
  · simp only [qiuSteinFiltration, hj, ↓reduceIte]
    rw [condExp_bot]
    funext _
    fin_cases j <;>
      simp [Probability.integral_uniformOn_univ, Fin.sum_univ_two,
        qiuSteinCoefficients, RCLike.real_smul_eq_coe_mul, map_ofNat] at hj ⊢ <;> ring
  · simp only [qiuSteinFiltration, hj, ↓reduceIte]
    exact condExp_of_stronglyMeasurable le_rfl .of_discrete Integrable.of_finite

private theorem qiuStein_condExp_sum
    (z : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) (ω : Fin 2) :
    ∑ j : Fin 4,
      ((uniformOn Set.univ : Measure (Fin 2))[qiuSteinCoefficients p q 𝕜 z j |
        qiuSteinFiltration j] ω) • qiuCoordinateFamily p q 𝕜 j =
      if ω = 0 then qiuProjection p q 𝕜 z
        else toLp p ((qiuProjection p q 𝕜 z).snd, (qiuProjection p q 𝕜 z).fst) := by
  simp_rw [qiuStein_condExp]
  rw [sum_smul_qiuCoordinateFamily]
  by_cases h : ω = 0 <;> simp [qiuSteinCoefficients, h, qiuProjection_apply]

/-- Every coordinate Stein bound for the mixed block bounds Qiu's projection norm. -/
theorem CoordinateSteinBound.norm_qiuProjection_le {C : ℝ≥0}
    (h : CoordinateSteinBound 𝕜 (qiuCoordinateFamily p q 𝕜) C) :
    ‖qiuProjection p q 𝕜‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro z
  let μ : Measure (Fin 2) := uniformOn Set.univ
  have hnorm (w : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) (ω : Fin 2) :
      ‖if ω = 0 then w else toLp p (w.snd, w.fst)‖ = ‖w‖ := by
    split_ifs
    · rfl
    · simpa only [LinearIsometryEquiv.withLpProdComm_apply] using
        (LinearIsometryEquiv.withLpProdComm p 𝕜 _ _).norm_map w
  have hin : eLpNorm (fun ω ↦ ∑ j, qiuSteinCoefficients p q 𝕜 z j ω •
      qiuCoordinateFamily p q 𝕜 j) ∞ μ = ‖z‖ₑ := by
    calc
      _ = eLpNorm (fun _ : Fin 2 ↦ z) ∞ μ :=
        eLpNorm_congr_norm_ae .of_discrete .of_discrete
          (.of_forall fun ω ↦ by rw [qiuStein_sum]; exact hnorm z ω)
      _ = _ := by simp [eLpNorm_const, μ]
  have hout : eLpNorm (fun ω ↦ ∑ j : Fin 4,
      (μ[qiuSteinCoefficients p q 𝕜 z j | qiuSteinFiltration j] ω) •
        qiuCoordinateFamily p q 𝕜 j) 1 μ = ‖qiuProjection p q 𝕜 z‖ₑ := by
    calc
      _ = eLpNorm (fun _ : Fin 2 ↦ qiuProjection p q 𝕜 z) 1 μ :=
        eLpNorm_congr_norm_ae .of_discrete .of_discrete
          (.of_forall fun ω ↦ by
            rw [qiuStein_condExp_sum]
            exact hnorm (qiuProjection p q 𝕜 z) ω)
      _ = _ := by simp [eLpNorm_const, μ]
  have htest := (coordinateSteinBound_iff.mp h) 2 μ qiuSteinFiltration 4
    (Function.Embedding.refl _) (qiuSteinCoefficients p q 𝕜 z)
  simp only [Function.Embedding.refl_apply, hin, hout, eNorm_eq_nnNorm,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe] at htest
  exact_mod_cast htest

/-- The mixed block's coordinate Stein constant is at least Qiu's projection norm,
with no loss from probability normalization. -/
theorem nnnorm_qiuProjection_le_coordinateSteinConstant :
    (‖qiuProjection p q 𝕜‖₊ : ℝ≥0∞) ≤
      coordinateSteinConstant 𝕜 (qiuCoordinateFamily p q 𝕜) := by
  rw [le_coordinateSteinConstant_iff]
  intro C hC
  exact_mod_cast hC.norm_qiuProjection_le p q 𝕜

/-- Off the diagonal the mixed block's coordinate Stein constant is strictly above one. -/
theorem one_lt_coordinateSteinConstant_qiuCoordinateFamily (hpq : p ≠ q) :
    1 < coordinateSteinConstant 𝕜 (qiuCoordinateFamily p q 𝕜) := by
  have h : (1 : ℝ≥0∞) < ‖qiuProjection p q 𝕜‖₊ := by
    exact_mod_cast one_lt_norm_qiuProjection (𝕜 := 𝕜) hpq
  exact h.trans_le (nnnorm_qiuProjection_le_coordinateSteinConstant p q 𝕜)

end TauCeti
