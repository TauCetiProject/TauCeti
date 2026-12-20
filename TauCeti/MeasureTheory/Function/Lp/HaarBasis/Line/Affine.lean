/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Affine changes of variables for line Haar projections

Cancellative Haar projections commute with orientation-preserving affine changes of
variables. Translation and dilation by an integer power of two also carry compatible
dyadic grids to compatible dyadic grids, with a corresponding shift of generation.
These identities allow finite Haar multiplier tests to be transported between intervals
without changing their constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cancellative Haar projection commutes with every positive affine change of
variables. Neither integrability nor completeness of the fibre is required. -/
theorem haarPiece_comp_add_mul (f : ℝ → E) (a b l : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    haarPiece b l (fun t ↦ f (a + r * t)) x =
      haarPiece (a + r * b) (r * l) f (a + r * x) := by
  let e := (MeasurableEquiv.mulLeft₀ r hr.ne').trans (MeasurableEquiv.addLeft a)
  have he (t : ℝ) : e t = a + r * t := rfl
  have hmap : volume.map e = ENNReal.ofReal r⁻¹ • (volume : Measure ℝ) := by
    rw [funext he]
    simpa only [Module.finrank_self, pow_one, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hr)] using
      Measure.map_addHaar_const_add_smul (volume : Measure ℝ) a hr.ne'
  have hpre (u v : ℝ) : e ⁻¹' Ico (a + r * u) (a + r * v) = Ico u v := by
    ext t
    simp only [mem_preimage, he, mem_Ico, add_le_add_iff_left, add_lt_add_iff_left,
      mul_le_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr]
  have hint (u v : ℝ) :
      ∫ t in Ico u v, f (a + r * t) =
        r⁻¹ • ∫ t in Ico (a + r * u) (a + r * v), f t := by
    simpa only [hpre, he, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le)] using
      setIntegral_comp_preimage_of_map_eq_smul hmap f (Ico (a + r * u) (a + r * v))
  have hmid : a + r * (b + l / 2) = a + r * b + r * l / 2 := by ring
  have hend : a + r * (b + l) = a + r * b + r * l := by ring
  have hleft : a + r * x ∈ Ico (a + r * b) (a + r * b + r * l / 2) ↔
      x ∈ Ico b (b + l / 2) := by
    rw [← hmid]
    simp only [mem_Ico, add_le_add_iff_left, add_lt_add_iff_left,
      mul_le_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr]
  have hright : a + r * x ∈ Ico (a + r * b + r * l / 2) (a + r * b + r * l) ↔
      x ∈ Ico (b + l / 2) (b + l) := by
    rw [← hmid, ← hend]
    simp only [mem_Ico, add_le_add_iff_left, add_lt_add_iff_left,
      mul_le_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr]
  simp only [haarPiece_def, hint, hmid, hend, hleft, hright, ← smul_sub,
    smul_smul, mul_inv_rev]

/-- Positive dyadic dilations and translations preserve compatibility of grid offsets.
The dilation by `2 ^ m` shifts generation `k + m` to generation `k`. -/
theorem IsDyadicOffset.affine {b : ℤ → ℝ} (hb : IsDyadicOffset b) (a : ℝ) (m : ℤ) :
    IsDyadicOffset (fun k ↦ a + (2 : ℝ) ^ m * b (k + m)) := by
  rw [isDyadicOffset_iff] at hb ⊢
  intro k
  obtain ⟨z, hz⟩ := hb (k + m)
  refine ⟨z, ?_⟩
  have hpow : (2 : ℝ) ^ m * 2 ^ (-(k + m + 1)) = 2 ^ (-(k + 1)) := by
    rw [← zpow_add₀ (by norm_num)]
    congr 1
    omega
  rw [hz]
  have hk : k + m + 1 = k + 1 + m := by omega
  rw [hk, mul_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ m) (z : ℝ), mul_assoc,
    ← hk, hpow]
  ring

/-- Grid points are carried to grid points by the affine dyadic normalization. -/
@[simp]
theorem dyadicGridPoint_affine (b : ℤ → ℝ) (a : ℝ) (m k j : ℤ) :
    dyadicGridPoint (fun n ↦ a + (2 : ℝ) ^ m * b (n + m)) k j =
      a + (2 : ℝ) ^ m * dyadicGridPoint b (k + m) j := by
  have hpow : (2 : ℝ) ^ m * 2 ^ (-(k + m)) = 2 ^ (-k) := by
    rw [← zpow_add₀ (by norm_num)]
    congr 1
    omega
  simp only [dyadicGridPoint_def, mul_add, ← mul_assoc]
  rw [mul_comm ((2 : ℝ) ^ m) (j : ℝ), mul_assoc, hpow]
  ring

/-- Pulling a cell in the normalized grid back by `x ↦ a + 2 ^ m * x` gives
the corresponding cell in the original grid. -/
@[simp]
theorem preimage_dyadicGridCell_affine (b : ℤ → ℝ) (a : ℝ) (m k j : ℤ) :
    (fun x ↦ a + (2 : ℝ) ^ m * x) ⁻¹'
      dyadicGridCell (fun n ↦ a + (2 : ℝ) ^ m * b (n + m)) k j =
        dyadicGridCell b (k + m) j := by
  ext x
  simp only [mem_preimage, dyadicGridCell_def, dyadicGridPoint_affine, mem_Ico,
    add_le_add_iff_left, add_lt_add_iff_left,
    mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) ^ m),
    mul_lt_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) ^ m)]

/-- Haar projections on affinely equivalent dyadic grids commute with pullback.
This identity does not require the grid offsets to be compatible. -/
theorem gridPiece_comp_add_two_zpow_mul (b : ℤ → ℝ) (f : ℝ → E)
    (a : ℝ) (m k j : ℤ) (x : ℝ) :
    gridPiece b (k + m, j) (fun t ↦ f (a + (2 : ℝ) ^ m * t)) x =
      gridPiece (fun n ↦ a + (2 : ℝ) ^ m * b (n + m)) (k, j) f
        (a + (2 : ℝ) ^ m * x) := by
  rw [gridPiece_def, haarPiece_comp_add_mul f a _ _ (by positivity), gridPiece_def,
    dyadicGridPoint_affine]
  congr 2
  rw [← zpow_add₀ (by norm_num)]
  congr 1
  omega

/-- Inside any chosen root cell of a compatible grid, the affine normalization of
the standard Haar projections is a family of projections of that grid. The formula
holds on the whole line and at every nonnegative depth, including interval endpoints. -/
theorem IsDyadicOffset.gridPiece_comp_root {b : ℤ → ℝ} (hb : IsDyadicOffset b)
    (f : ℝ → E) (K J : ℤ) (k : ℕ) (j : ℤ) (x : ℝ) :
    gridPiece (fun _ ↦ 0) (k, j)
        (fun t ↦ f (dyadicGridPoint b K J + (2 : ℝ) ^ (-K) * t)) x =
      gridPiece b (K + k,
        dyadicGridIndex b (K + k) (dyadicGridPoint b K J) + j) f
          (dyadicGridPoint b K J + (2 : ℝ) ^ (-K) * x) := by
  have hpoint := hb.dyadicGridPoint_dyadicGridIndex (by omega : K ≤ K + k) J
  have hpow : (2 : ℝ) ^ (-K) * 2 ^ (-(k : ℤ)) = 2 ^ (-(K + k)) := by
    rw [← zpow_add₀ (by norm_num)]
    congr 1
    omega
  have hstart : dyadicGridPoint b (K + k)
      (dyadicGridIndex b (K + k) (dyadicGridPoint b K J) + j) =
      dyadicGridPoint b K J + (2 : ℝ) ^ (-K) * dyadicGridPoint (fun _ ↦ 0) k j := by
    calc
      _ = dyadicGridPoint b (K + k)
          (dyadicGridIndex b (K + k) (dyadicGridPoint b K J)) +
            (j : ℝ) * (2 : ℝ) ^ (-(K + k)) := by
        simp only [dyadicGridPoint_def, Int.cast_add]
        ring
      _ = _ := by
        rw [hpoint, ← hpow]
        simp only [dyadicGridPoint_def, zero_add]
        ring
  rw [gridPiece_def, haarPiece_comp_add_mul f _ _ _ (by positivity), gridPiece_def,
    hstart, hpow]

/-- A finite Haar multiplier test retains exactly its constant under positive dyadic
dilation and translation. The exponent and the extended bound are arbitrary, as are
the scalar coefficients and the finite selection of cells. -/
theorem eLpNorm_sum_smul_gridPiece_le_iff_affine {𝕜 ι : Type*} [SMul 𝕜 E]
    (b : ℤ → ℝ) (f : ℝ → E) (a : ℝ) (m : ℤ) (s : Finset ι)
    (i : ι → ℤ × ℤ) (c : ι → 𝕜) (p C : ℝ≥0∞) :
    (eLpNorm (fun x ↦ ∑ j ∈ s, c j • gridPiece b ((i j).1 + m, (i j).2)
        (fun t ↦ f (a + (2 : ℝ) ^ m * t)) x) p volume ≤
      C * eLpNorm (fun t ↦ f (a + (2 : ℝ) ^ m * t)) p volume) ↔
    eLpNorm (fun x ↦ ∑ j ∈ s, c j •
      gridPiece (fun n ↦ a + (2 : ℝ) ^ m * b (n + m)) (i j) f x) p volume ≤
        C * eLpNorm f p volume := by
  let r : ℝ := (2 : ℝ) ^ m
  have hr : 0 < r := by positivity
  let e := (MeasurableEquiv.mulLeft₀ r hr.ne').trans (MeasurableEquiv.addLeft a)
  have he (t : ℝ) : e t = a + r * t := rfl
  have hmap : volume.map e = ENNReal.ofReal r⁻¹ • (volume : Measure ℝ) := by
    rw [funext he]
    simpa only [Module.finrank_self, pow_one, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hr)] using
      Measure.map_addHaar_const_add_smul (volume : Measure ℝ) a hr.ne'
  have hnorm (g : ℝ → E) :
      eLpNorm (fun t ↦ g (a + r * t)) p volume =
        (ENNReal.ofReal r⁻¹) ^ (1 / p).toReal * eLpNorm g p volume := by
    have h := e.measurableEmbedding.eLpNorm_map_measure (g := g) (p := p) (μ := volume)
    rw [hmap, eLpNorm_smul_measure_of_ne_zero (by positivity)] at h
    simpa only [Function.comp_def, he, smul_eq_mul] using h.symm
  have hsum : (fun x ↦ ∑ j ∈ s, c j • gridPiece b ((i j).1 + m, (i j).2)
      (fun t ↦ f (a + (2 : ℝ) ^ m * t)) x) =
      fun x ↦ (∑ j ∈ s, c j •
        gridPiece (fun n ↦ a + (2 : ℝ) ^ m * b (n + m)) (i j) f (a + r * x)) := by
    funext x
    simp only [gridPiece_comp_add_two_zpow_mul, r]
  have hnormsum := hnorm (fun x ↦ ∑ j ∈ s, c j •
    gridPiece (fun n ↦ a + (2 : ℝ) ^ m * b (n + m)) (i j) f x)
  rw [hsum, hnormsum, hnorm, mul_left_comm C]
  exact ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness)

end TauCeti
