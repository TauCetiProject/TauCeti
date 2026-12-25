/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.ProdLp.QiuProjection.Norm
public import TauCeti.Analysis.Normed.Module.CoordinateStein
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Qiu's projection as a coordinate Stein test

The four standard coordinate vectors of the mixed space `ℓ^p_2(ℓ^q_2)` have coordinate Stein
constant at least the norm of Qiu's projection `TauCeti.qiuProjection`. Since that norm exceeds
one whenever `p ≠ q`, the coordinate Stein constant of this mixed block is then strictly greater
than one, including at the endpoint exponents.

The coordinates are listed column by column: the two entries of the first column, which Qiu's
projection averages, come before the two entries of the second column, which it keeps. The test
runs on the two-point uniform probability space. At the first point it reads off a vector `z`,
at the second point it reads off `z` with its two rows swapped, so the unconditioned sum has
constant norm `‖z‖`. The filtration carries no information while the first column is
conditioned and full information afterwards, which averages the first column and keeps the
second. The conditioned sum is Qiu's projection of `z`, with its rows swapped at the second
point, so it has constant norm `‖qiuProjection p q 𝕜 z‖`.

This is the single-block lower bound that the multiplicativity of coordinate Stein constants
over tensor products turns into exponential growth along iterated mixed norms.

## References

* Y. Qiu, *On the UMD constants for a class of iterated L^p(L^q) spaces*,
  J. Funct. Anal. 263 (2012), 2409–2429, §§2–3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 316–318.
* The coordinate ordering and the two-point test follow the unmerged Tau Ceti draft
  TauCeti#60635.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal

namespace TauCeti

variable (p q : ℝ≥0∞) (𝕜 : Type*) [RCLike 𝕜] [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The four standard coordinate vectors of `ℓ^p_2(ℓ^q_2)`, listed column by column: first the two
entries of the first column, then the two entries of the second column. -/
def qiuCoordinateFamily : Fin 4 → WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜)) :=
  ![toLp p (toLp q (1, 0), 0), toLp p (0, toLp q (1, 0)),
    toLp p (toLp q (0, 1), 0), toLp p (0, toLp q (0, 1))]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- A combination of the coordinate vectors, read row by row. -/
theorem sum_smul_qiuCoordinateFamily (a : Fin 4 → 𝕜) :
    ∑ j, a j • qiuCoordinateFamily p q 𝕜 j =
      toLp p (toLp q (a 0, a 2), toLp q (a 1, a 3)) := by
  simp [qiuCoordinateFamily, Fin.sum_univ_four, WithLp.ext_iff, Prod.ext_iff]

/-- Every coordinate vector of the mixed block has norm one. -/
@[simp]
theorem norm_qiuCoordinateFamily (j : Fin 4) : ‖qiuCoordinateFamily p q 𝕜 j‖ = 1 := by
  fin_cases j <;> simp [qiuCoordinateFamily, norm_toLp_fst, norm_toLp_snd]

/-- The filtration on the two-point space that carries no information at the first two levels,
where the first column is conditioned, and full information from level two on. -/
private def qiuSteinFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) where
  seq n := if n < 2 then ⊥ else inferInstance
  mono' n m hnm := by
    by_cases hm : m < 2
    · simp [hm, show n < 2 by omega]
    · simp only [hm, ↓reduceIte]
      split <;> simp
  le' n := by split <;> simp

/-- The coefficients of the test: `z` read column by column at the first point, and `z` with
its two rows swapped at the second point. -/
private def qiuSteinCoefficients (z : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) :
    Fin 4 → Fin 2 → 𝕜 :=
  fun j ω ↦ if ω = 0 then ![z.fst.fst, z.snd.fst, z.fst.snd, z.snd.snd] j
    else ![z.snd.fst, z.fst.fst, z.snd.snd, z.fst.snd] j

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
private theorem sum_qiuSteinCoefficients_smul
    (z : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) (ω : Fin 2) :
    ∑ j, qiuSteinCoefficients p q 𝕜 z j ω • qiuCoordinateFamily p q 𝕜 j =
      if ω = 0 then z else toLp p (z.snd, z.fst) := by
  rw [sum_smul_qiuCoordinateFamily]
  split_ifs with h <;> simp [qiuSteinCoefficients, h, WithLp.ext_iff, Prod.ext_iff]

private theorem sum_condExp_qiuSteinCoefficients_smul
    (z : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) (ω : Fin 2) :
    ∑ j : Fin 4, (uniformOn Set.univ : Measure (Fin 2))[qiuSteinCoefficients p q 𝕜 z j |
        qiuSteinFiltration j.val] ω • qiuCoordinateFamily p q 𝕜 j =
      if ω = 0 then qiuProjection p q 𝕜 z
        else toLp p ((qiuProjection p q 𝕜 z).snd, (qiuProjection p q 𝕜 z).fst) := by
  -- The first column is replaced by its mean, the second column is kept.
  have hcond (j : Fin 4) :
      (uniformOn Set.univ : Measure (Fin 2))[qiuSteinCoefficients p q 𝕜 z j |
        qiuSteinFiltration j.val] = fun ω ↦
          if j.val < 2 then (z.fst.fst + z.snd.fst) / 2 else qiuSteinCoefficients p q 𝕜 z j ω := by
    by_cases hj : j.val < 2
    · simp only [qiuSteinFiltration, hj, ↓reduceIte, condExp_bot,
        Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
      funext
      fin_cases j <;>
        simp [qiuSteinCoefficients, RCLike.real_smul_eq_coe_mul, map_ofNat] at hj ⊢ <;> ring
    · simp only [qiuSteinFiltration, hj, ↓reduceIte]
      exact condExp_of_stronglyMeasurable le_rfl .of_discrete (Set.integrable_uniformOn _ _)
  simp_rw [hcond]
  rw [sum_smul_qiuCoordinateFamily]
  by_cases h : ω = 0 <;> simp [qiuSteinCoefficients, h, qiuProjection_apply]

/-- Every coordinate Stein bound of the mixed block bounds the norm of Qiu's projection. -/
theorem CoordinateSteinBound.norm_qiuProjection_le {C : ℝ≥0}
    (h : CoordinateSteinBound 𝕜 (qiuCoordinateFamily p q 𝕜) C) :
    ‖qiuProjection p q 𝕜‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun z ↦ ?_
  let μ : Measure (Fin 2) := uniformOn Set.univ
  -- Swapping the two rows is an isometry, so both sums have constant norm.
  have hswap (w : WithLp p (WithLp q (𝕜 × 𝕜) × WithLp q (𝕜 × 𝕜))) (ω : Fin 2) :
      ‖if ω = 0 then w else toLp p (w.snd, w.fst)‖ = ‖w‖ := by
    split_ifs
    · rfl
    · simpa only [LinearIsometryEquiv.withLpProdComm_apply] using
        (LinearIsometryEquiv.withLpProdComm p 𝕜 _ _).norm_map w
  have hin : eLpNorm (fun ω ↦ ∑ j, qiuSteinCoefficients p q 𝕜 z j ω •
      qiuCoordinateFamily p q 𝕜 j) ∞ μ = ‖z‖ₑ := by
    rw [eLpNorm_congr_norm_ae (g := fun _ ↦ z) .of_discrete .of_discrete
      (.of_forall fun ω ↦ by rw [sum_qiuSteinCoefficients_smul, hswap])]
    simp [eLpNorm_const, μ]
  have hout : eLpNorm (fun ω ↦ ∑ j : Fin 4,
      μ[qiuSteinCoefficients p q 𝕜 z j | qiuSteinFiltration j.val] ω •
        qiuCoordinateFamily p q 𝕜 j) 1 μ = ‖qiuProjection p q 𝕜 z‖ₑ := by
    rw [eLpNorm_congr_norm_ae (g := fun _ ↦ qiuProjection p q 𝕜 z) .of_discrete .of_discrete
      (.of_forall fun ω ↦ by rw [sum_condExp_qiuSteinCoefficients_smul, hswap])]
    simp [eLpNorm_const, μ]
  have htest := coordinateSteinBound_iff.mp h 2 μ qiuSteinFiltration 4
    (Function.Embedding.refl _) (qiuSteinCoefficients p q 𝕜 z)
  simp only [Function.Embedding.refl_apply, hin, hout] at htest
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at htest
  exact htest

/-- The coordinate Stein constant of the mixed block is at least the extended operator norm of
Qiu's projection. -/
theorem enorm_qiuProjection_le_coordinateSteinConstant :
    ‖qiuProjection p q 𝕜‖ₑ ≤ coordinateSteinConstant 𝕜 (qiuCoordinateFamily p q 𝕜) := by
  rw [le_coordinateSteinConstant_iff]
  intro C hC
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hC.norm_qiuProjection_le p q 𝕜)

/-- For distinct exponents, including endpoint exponents, the coordinate Stein constant of the
mixed block is strictly greater than one. -/
theorem one_lt_coordinateSteinConstant_qiuCoordinateFamily (hpq : p ≠ q) :
    1 < coordinateSteinConstant 𝕜 (qiuCoordinateFamily p q 𝕜) := by
  refine lt_of_lt_of_le ?_ (enorm_qiuProjection_le_coordinateSteinConstant p q 𝕜)
  have h := one_lt_norm_qiuProjection (𝕜 := 𝕜) hpq
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans h)).mpr h

end TauCeti
