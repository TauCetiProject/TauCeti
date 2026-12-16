/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.FloorHeisenberg
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.DualPoint
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Measure.Lebesgue.GaussianBall
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel

/-!
# The dual-column Gaussian test function for floor Heisenberg convolutions

For `G = Matrix.unitaryGroupOf (TauCeti.splitGram ϱ T)` on `TauCeti.SplitIndex ϱ μ` and `l : ℕ`,
`TauCeti.dualColumnSq l g` is the sum of squares of the free entries of the columns `e*_b` (`b < l`)
of `g`, and `TauCeti.dualColumnGaussian l g = exp (-π * dualColumnSq l g)`. For `μ = κ ⊕ Unit`,
`dualColumnGaussian l` factors floor by floor along the ascending convolution of the floor
Heisenberg measures at `ℂ` (`TauCeti.dualColumnSq_mul_floorHeisenbergParam`), giving integral one
against `η_0 ∗ₘ ⋯ ∗ₘ η_{l-1}` (`TauCeti.lintegral_dualColumnGaussian_ascConv`) and every left
`𝒩_{<l}`-translate (`TauCeti.lintegral_dualColumnGaussian_mul_ascConv`).

## Main definitions and results

* `TauCeti.dualColumnSq`, `TauCeti.dualColumnGaussian`: sum of squares and Gaussian in the free
  entries of columns `e*_b`, `b < l`, with continuity and measurability.
* `TauCeti.dualColumnSq_mul_floorHeisenbergParam`: splitting of `dualColumnSq (a + 1)` on
  `ν * floorHeisenbergParam hT a p` for `ν ∈ 𝒩_{<a}`.
* `TauCeti.lintegral_dualColumnGaussian_ascConv`,
  `TauCeti.lintegral_dualColumnGaussian_mul_ascConv`: integral-one normalization against
  `η_0 ∗ₘ ⋯ ∗ₘ η_{l-1}` and its left `𝒩_{<l}`-translates.

## Provenance

Adapted from [ShortProof] (`lsernau/grh-lean` at `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), `grh/src/New/Spanning/Frames/RealPlaceGauge.lean`:
`New.Floors.dualColumnGaussian`, `New.Floors.dualColumnGaussian_succ_mul_heisenbergElem`, and
`New.Floors.lintegral_dualColumnGaussian_ascConv`.
-/

public section

open Matrix MeasureTheory Measure Finset
open scoped ENNReal Real

namespace TauCeti

section Basic

variable {ϱ : ℕ} {μ : Type*} [Fintype μ] [DecidableEq μ] {T : Matrix μ μ ℂ}

/-- The sum of the squares of the free entries of the columns `e*_b`, `b < l`, of `g`: the entries
in the rows of floor above `b`, and the imaginary part of the entry in row `e_b`. -/
noncomputable def dualColumnSq (l : ℕ) (g : unitaryGroupOf (splitGram ϱ T)) : ℝ :=
  ∑ b : Fin ϱ with b.val < l,
    (∑ i : SplitIndex ϱ μ with b.val < splitFloor i, ‖g.val.val i (.inr (.inr b))‖ ^ 2 +
      (g.val.val (.inl b) (.inr (.inr b))).im ^ 2)

/-- Unfolding lemma for `TauCeti.dualColumnSq`. -/
theorem dualColumnSq_def (l : ℕ) (g : unitaryGroupOf (splitGram ϱ T)) :
    dualColumnSq l g = ∑ b : Fin ϱ with b.val < l,
      (∑ i : SplitIndex ϱ μ with b.val < splitFloor i, ‖g.val.val i (.inr (.inr b))‖ ^ 2 +
        (g.val.val (.inl b) (.inr (.inr b))).im ^ 2) := by rfl

/-- The Gaussian `exp (-π dualColumnSq l g)` in the free entries of the columns `e*_b`, `b < l`. -/
noncomputable def dualColumnGaussian (l : ℕ) (g : unitaryGroupOf (splitGram ϱ T)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * dualColumnSq l g))

/-- Unfolding lemma for `TauCeti.dualColumnGaussian`. -/
theorem dualColumnGaussian_def (l : ℕ) (g : unitaryGroupOf (splitGram ϱ T)) :
    dualColumnGaussian l g = ENNReal.ofReal (Real.exp (-π * dualColumnSq l g)) := by rfl

@[simp]
theorem dualColumnSq_zero (g : unitaryGroupOf (splitGram ϱ T)) : dualColumnSq 0 g = 0 := by
  simp [dualColumnSq]

@[simp]
theorem dualColumnGaussian_zero (g : unitaryGroupOf (splitGram ϱ T)) :
    dualColumnGaussian 0 g = 1 := by
  simp [dualColumnGaussian]

/-- `TauCeti.dualColumnSq l g` is nonnegative. -/
theorem dualColumnSq_nonneg (l : ℕ) (g : unitaryGroupOf (splitGram ϱ T)) :
    0 ≤ dualColumnSq l g :=
  sum_nonneg fun _ _ ↦ add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Above the top floor `ϱ`, `TauCeti.dualColumnSq l` agrees with `dualColumnSq ϱ`. -/
theorem dualColumnSq_of_ge {l : ℕ} (hl : ϱ ≤ l) (g : unitaryGroupOf (splitGram ϱ T)) :
    dualColumnSq l g = dualColumnSq ϱ g := by
  unfold dualColumnSq
  rw [filter_true_of_mem fun b _ ↦ by have := b.isLt; omega,
    filter_true_of_mem fun b _ ↦ b.isLt]

/-- Above the top floor `ϱ`, `TauCeti.dualColumnGaussian l` agrees with `dualColumnGaussian ϱ`. -/
theorem dualColumnGaussian_of_ge {l : ℕ} (hl : ϱ ≤ l) (g : unitaryGroupOf (splitGram ϱ T)) :
    dualColumnGaussian l g = dualColumnGaussian ϱ g := by
  simp only [dualColumnGaussian, dualColumnSq_of_ge hl]

/-- `TauCeti.dualColumnGaussian l g` is strictly positive. -/
theorem dualColumnGaussian_pos (l : ℕ) (g : unitaryGroupOf (splitGram ϱ T)) :
    0 < dualColumnGaussian l g :=
  ENNReal.ofReal_pos.2 (Real.exp_pos _)

/-- `TauCeti.dualColumnGaussian l g` is at most `1`. -/
theorem dualColumnGaussian_le_one (l : ℕ) (g : unitaryGroupOf (splitGram ϱ T)) :
    dualColumnGaussian l g ≤ 1 :=
  ENNReal.ofReal_le_one.2 <| Real.exp_le_one_iff.2 <|
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 Real.pi_pos.le) (dualColumnSq_nonneg l g)

/-- `TauCeti.dualColumnSq l` is continuous. -/
@[fun_prop]
theorem continuous_dualColumnSq (l : ℕ) :
    Continuous (dualColumnSq (ϱ := ϱ) (T := T) l) := by
  have he (i j : SplitIndex ϱ μ) : Continuous fun g : unitaryGroupOf (splitGram ϱ T) ↦
      g.val.val i j := (unitaryGroupOf.continuous_val (A := splitGram ϱ T)).matrix_elem i j
  exact continuous_finsetSum _ fun b _ ↦
    (continuous_finsetSum _ fun i _ ↦ (he i _).norm.pow 2).add
      ((Complex.continuous_im.comp (he _ _)).pow 2)

/-- `TauCeti.dualColumnGaussian l` is continuous. -/
@[fun_prop]
theorem continuous_dualColumnGaussian (l : ℕ) :
    Continuous (dualColumnGaussian (ϱ := ϱ) (T := T) l) :=
  ENNReal.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dualColumnSq l)))

/-- `TauCeti.dualColumnGaussian l` is measurable. -/
@[fun_prop]
theorem measurable_dualColumnGaussian (l : ℕ) :
    Measurable (dualColumnGaussian (ϱ := ϱ) (T := T) l) :=
  (continuous_dualColumnGaussian l).measurable

end Basic

section AscConv

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℂ}

/-- Let `ν ∈ 𝒩_{<a}` and let `n` be the floor Heisenberg element of floor `a` with parameters
`(v, r)`. In the free entries of the columns `e*_b`, `b ≤ a`, the element `ν n` has those of `ν`
in the columns `e*_b`, `b < a`, and `v` and `r` in the column `e*_a`. -/
theorem dualColumnSq_mul_floorHeisenbergParam (hT : T.IsHermitian) {a : Fin ϱ}
    {ν : unitaryGroupOf (splitGram ϱ T)} (hν : ν ∈ unipotentBelow ϱ T a)
    (p : ({i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} → ℂ) × ℝ) :
    dualColumnSq ((a : ℕ) + 1) (ν * floorHeisenbergParam hT a p) =
      (∑ i, ‖p.1 i‖ ^ 2 + p.2 ^ 2) + dualColumnSq a ν := by
  set n := floorHeisenbergParam hT a p
  set v : BesselIndex ϱ κ → ℂ := Function.extend Subtype.val p.1 0
  set c : ℂ := (p.2 : ℂ) * Complex.I - (2 : ℂ)⁻¹ * (star v ⬝ᵥ splitGram ϱ T *ᵥ v)
  have hcol (i j : BesselIndex ϱ κ) :
      (ν * n).val.val i j = (ν.val.val *ᵥ (n.val.val *ᵥ Pi.single j 1)) i := by
    rw [Subgroup.coe_mul, Units.val_mul, mulVec_mulVec, mulVec_single_one, col_apply]
  set col := n.val.val *ᵥ Pi.single (.inr (.inr a)) 1
  have hcol_def : col = dualPoint a (c, p.1) := by
    rw [dualPoint_def]
    exact floorHeisenbergParam_mulVec_single_eStar hT a p
  have hcol_zero (b : Fin ϱ) (hb : (b : ℕ) < a) : col (.inr (.inr b)) = 0 := by
    rw [hcol_def, dualPoint_of_lt a (c, p.1) (by rw [splitFloor_eStar]; exact hb)]
  have hcol_free (i : {i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i}) : col i = p.1 i := by
    rw [hcol_def, dualPoint_of_le a (c, p.1) i.property]
  have hcol_im : (col (.inl a)).im = p.2 := by
    have hreal : (star v ⬝ᵥ splitGram ϱ T *ᵥ v).im = 0 :=
      Complex.conj_eq_iff_im.1 ((isHermitian_splitGram hT).star_dotProduct_mulVec_comm v v)
    rw [hcol_def, dualPoint_inl_self]
    simp [c, hreal]
  have hrow (i : BesselIndex ϱ κ) (hi : (a : ℕ) ≤ splitFloor i) :
      (ν * n).val.val i (.inr (.inr a)) = col i := by
    rw [hcol, mulVec_apply_of_mem_unipotentBelow hν hcol_zero
      ((le_splitFloor_iff_le_besselFloor a.is_lt.le i).1 hi)]
  have hfilter : (univ.filter fun b : Fin ϱ ↦ (b : ℕ) < a + 1) =
      insert a (univ.filter fun b : Fin ϱ ↦ (b : ℕ) < a) := by
    ext b; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  unfold dualColumnSq
  rw [hfilter, sum_insert (by simp)]
  congr 1
  · rw [hrow (.inl a) (by rw [splitFloor_inl]), hcol_im,
      sum_subtype (p := fun i : BesselIndex ϱ κ ↦ a + 1 ≤ splitFloor i)
        _ (fun i ↦ by simp only [mem_filter, mem_univ, true_and]; omega)]
    exact congrArg (· + _) (sum_congr rfl fun i _ ↦ by
      rw [hrow i (by have := i.property; omega), hcol_free])
  · refine sum_congr rfl fun b hb ↦ ?_
    have hfix : n.val.val *ᵥ Pi.single (.inr (.inr b)) 1 = Pi.single (.inr (.inr b)) 1 :=
      Matrix.mulVec_single_one_eq_single_one_iff.2 fun i ↦
        (mem_floorFixingSubgroup ϱ T).1
          (mem_floorUnipotent.1 (floorHeisenbergParam_mem_floorUnipotent hT a p)).1 i _
          (by rw [besselFloor_eStar]; exact (mem_filter.1 hb).2)
    simp only [hcol, hfix, mulVec_single_one, col_apply]

/-- **The Gaussian `dualColumnGaussian l` has integral one against `η_0 ∗ₘ ⋯ ∗ₘ η_{l-1}`**: it
factors into standard Gaussians on the Heisenberg groups of the floors below `l`, and from `l = ϱ`
on both sides stay unchanged. -/
theorem lintegral_dualColumnGaussian_ascConv (hT : T.IsHermitian) (l : ℕ) :
    ∫⁻ g, dualColumnGaussian l g
      ∂ascConv (HermitianPlace.complex.floorHeisenbergMeasureAt ϱ hT) l = 1 := by
  induction l with
  | zero => simp
  | succ a ih =>
    rcases le_or_gt ϱ a with ha | ha
    · simpa only [dualColumnGaussian_of_ge (Nat.le_succ_of_le ha), dualColumnGaussian_of_ge ha,
        ascConv_succ, HermitianPlace.floorHeisenbergMeasureAt_of_ge _ _ _ ha,
        mconv_dirac_one] using ih
    lift a to Fin ϱ using ha
    set η := ascConv (HermitianPlace.complex.floorHeisenbergMeasureAt ϱ hT) a
    have hη : HermitianPlace.complex.floorHeisenbergMeasureAt ϱ hT a =
        volume.map (floorHeisenbergParam hT a) := by
      rw [HermitianPlace.floorHeisenbergMeasureAt_of_lt _ _ _ a.is_lt,
        ← hT.floorHeisenbergMeasure_eq_complex, floorHeisenbergMeasure_def]
    set gauss : ({i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} → ℂ) × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (Real.exp (-π * (∑ i, ‖p.1 i‖ ^ 2 + p.2 ^ 2)))
    have hgauss : ∫⁻ p, gauss p = 1 := by
      simp_rw [gauss, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [volume_eq_prod, lintegral_prod_mul
        (f := fun v : {i : BesselIndex ϱ κ // a + 1 ≤ splitFloor i} → ℂ ↦
          ENNReal.ofReal (Real.exp (-π * ∑ i, ‖v i‖ ^ 2)))
        (g := fun r : ℝ ↦ ENNReal.ofReal (Real.exp (-π * r ^ 2)))
        (ENNReal.continuous_ofReal.comp (by fun_prop)).aemeasurable
        (ENNReal.continuous_ofReal.comp (by fun_prop)).aemeasurable,
        lintegral_ofReal_exp_neg_pi_mul_sum_sq_norm]
      simpa only [one_mul, Real.norm_eq_abs, sq_abs] using
        lintegral_ofReal_exp_neg_pi_mul_sq_norm (E := ℝ)
    have hae :=
      HermitianPlace.complex.ae_ascConv_floorHeisenbergMeasureAt_mem_unipotentBelow ϱ hT a
    have hmeas : Measurable fun y ↦ ∫⁻ x, dualColumnGaussian ((a : ℕ) + 1) (x * y) ∂η :=
      ((measurable_dualColumnGaussian _).comp measurable_mul).lintegral_prod_left'
    calc ∫⁻ g, dualColumnGaussian ((a : ℕ) + 1) g ∂ascConv _ ((a : ℕ) + 1)
        = ∫⁻ p, ∫⁻ ν, dualColumnGaussian ((a : ℕ) + 1) (ν * floorHeisenbergParam hT a p) ∂η := by
          rw [ascConv_succ, lintegral_mconv_symm (by fun_prop), hη,
            lintegral_map hmeas (continuous_floorHeisenbergParam hT a).measurable]
      _ = ∫⁻ p, gauss p * ∫⁻ ν, dualColumnGaussian a ν ∂η := by
          refine lintegral_congr fun p ↦ ?_
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ν hν
          rw [dualColumnGaussian, dualColumnSq_mul_floorHeisenbergParam hT hν, mul_add,
            Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
          -- the first factor is `gauss p` and the second `dualColumnGaussian a ν`, by definition
          rfl
      _ = 1 := by
        rw [lintegral_mul_const _ (by simp only [gauss]; fun_prop), hgauss, ih, one_mul]

/-- Every left translate `x ↦ dualColumnGaussian l (s * x)`, `s ∈ 𝒩_{<l}`, of the Gaussian has
integral one against `η_0 ∗ₘ ⋯ ∗ₘ η_{l-1}`, which is invariant under left translation by `s`. -/
theorem lintegral_dualColumnGaussian_mul_ascConv (hT : T.IsHermitian) (l : ℕ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ unipotentBelow ϱ T l) :
    ∫⁻ x, dualColumnGaussian l (s * x)
      ∂ascConv (HermitianPlace.complex.floorHeisenbergMeasureAt ϱ hT) l = 1 := by
  rw [← lintegral_dirac_mconv _ (by fun_prop),
    HermitianPlace.complex.dirac_mconv_ascConv_floorHeisenbergMeasureAt hT l hs,
    lintegral_dualColumnGaussian_ascConv hT l]

end AscConv

end TauCeti
