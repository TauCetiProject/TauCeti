/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Digits
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.SMulAdd

import TauCeti.Analysis.SpecialFunctions.Pow.MoranEquation
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DimensionUpperBound
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.ExactOverlap
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Interior
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Schief

/-!
# Examples for Schief's theorem

For a similarity system with `∑ i, F.ratio i ^ s = 1` on a finite-dimensional real normed space, the
open set condition, the strong open set condition and the positivity of the `s`-dimensional
Hausdorff measure of the attractor are equivalent
(`TauCeti.IFS.IsAttractor.tfae_openSetCondition`). If `s` is the dimension of the space and the
measure is positive, the attractor is the closure of its interior
(`TauCeti.IFS.IsAttractor.closure_interior_eq_of_hausdorffMeasure_pos`). This file has systems for
which all three conditions hold, systems for which all three fail, and sets with and without
interior points. Most of the systems consist of maps `z ↦ a i * z + b i` of `ℝ` or `ℂ`
(`TauCeti.smulAddIFS`).

The three conditions hold for

* `x ↦ x/2`, `x ↦ 1 - x/2`, a system with a reflection, whose attractor is `[0, 1]`;
* four maps of `ℂ` that turn the unit square by a right angle and put it onto one of its four
  quarters;
* every system of one map that has an attractor
  (`TauCeti.IFS.strongOpenSetCondition_of_subsingleton`), where `s = 0` and the attractor is a
  point.

They fail for

* `x ↦ x/3`, `x ↦ (x + 1)/3`, `x ↦ (x + 3)/3`, where `s = 1` but two words of length two have the
  same composite, so that the attractor has dimension at most `log 8 / log 9` and no interior point;
* `x ↦ 3x/4`, `x ↦ (3x + 1)/4`, where the attractor is `[0, 1]` and `s > 1`.

The digit system `x ↦ (x + d)/3`, `d = 0, 1, 2`, has the attractor `[0, 1]`
(`TauCeti.isAttractor_digitIFS`). The same interval is the projection to the real axis of a
self-similar set of similarity dimension `1` in the plane.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, section 9.6.
-/

public section

open Function MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Examples

/-! ### A reflection -/

/-- The system `x ↦ x/2`, `x ↦ 1 - x/2` on `ℝ`. -/
noncomputable def reflectionIFS : IFS (Fin 2) ℝ :=
  smulAddIFS (𝕜 := ℝ) ![1 / 2, -1 / 2] ![0, 1] (by simp [Fin.forall_fin_two])
    (by norm_num [Fin.forall_fin_two, abs_of_pos, abs_of_neg])

@[simp]
theorem reflectionIFS_apply (i : Fin 2) (x : ℝ) :
    reflectionIFS i x = ![1 / 2, -1 / 2] i * x + ![0, 1] i := by
  rw [reflectionIFS, smulAddIFS_apply, smul_eq_mul]

@[simp]
theorem reflectionIFS_ratio (i : Fin 2) : reflectionIFS.ratio i = 2⁻¹ := by
  ext
  fin_cases i <;> simp [reflectionIFS]

/-- The maps `x ↦ x/2`, `x ↦ 1 - x/2` form a similarity system. -/
theorem isSimilarity_reflectionIFS : reflectionIFS.IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

/-- The similarity dimension of `x ↦ x/2`, `x ↦ 1 - x/2` is `1`. -/
theorem sum_reflectionIFS_ratio_rpow : ∑ i, reflectionIFS.ratio i ^ (1 : ℝ) = 1 := by
  simp

/-- The attractor of `x ↦ x/2`, `x ↦ 1 - x/2` is `[0, 1]`. -/
theorem isAttractor_reflectionIFS : reflectionIFS.IsAttractor (Icc 0 1) where
  isCompact := isCompact_Icc
  nonempty := by simp
  iUnion_image_eq := by
    have h₀ : reflectionIFS 0 '' Icc 0 1 = Icc 0 (1 / 2) := by
      simpa using image_affine_Icc (one_half_pos (α := ℝ)) 0 0 1
    have h₁ : reflectionIFS 1 '' Icc 0 1 = Icc (1 / 2) 1 := by
      have := image_const_sub_Icc (1 : ℝ) 0 (1 / 2)
      rw [← h₀, image_image] at this
      convert this using 1
      · exact image_congr fun x _ ↦ by simp; ring
      · norm_num
    ext x
    rw [mem_iUnion, Fin.exists_fin_two, h₀, h₁, ← mem_union,
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- The system `x ↦ x/2`, `x ↦ 1 - x/2` satisfies the strong open set condition with the open set
`(0, 1)`. -/
theorem strongOpenSetCondition_reflectionIFS :
    reflectionIFS.StrongOpenSetCondition (Icc 0 1) := by
  refine IFS.strongOpenSetCondition_iff.2 ⟨Ioo 0 1, isOpen_Ioo, ⟨1 / 2, by norm_num⟩,
    fun i ↦ ?_, fun i j hij ↦ disjoint_left.2 ?_⟩
  · simpa only [interior_Icc] using (isSimilarity_reflectionIFS.isOpenMap i).mapsTo_interior
      (isAttractor_reflectionIFS.mapsTo i)
  · rintro _ ⟨x, ⟨-, hx₁⟩, rfl⟩ ⟨y, ⟨-, hy₁⟩, h⟩
    fin_cases i <;> fin_cases j <;> simp at hij h <;> linarith

/-! ### Rotations -/

/-- The system of the four maps `z ↦ (ρ z + d)/2`, `d ∈ {0, 1, i, 1 + i}`, of `ℂ`, where
`ρ z = i z + 1` is the rotation by a right angle about the centre of the unit square. -/
noncomputable def quarterTurnIFS : IFS (Fin 4) ℂ :=
  smulAddIFS (𝕜 := ℂ) (fun _ ↦ Complex.I / 2)
    ![1 / 2, (1 + 1) / 2, (1 + Complex.I) / 2, (1 + (1 + Complex.I)) / 2]
    (fun _ ↦ by simp) (fun _ ↦ by simp; norm_num)

@[simp]
theorem quarterTurnIFS_apply (i : Fin 4) (z : ℂ) :
    quarterTurnIFS i z = Complex.I / 2 * z +
      ![1 / 2, (1 + 1) / 2, (1 + Complex.I) / 2, (1 + (1 + Complex.I)) / 2] i := by
  rw [quarterTurnIFS, smulAddIFS_apply, smul_eq_mul]

@[simp]
theorem quarterTurnIFS_ratio (i : Fin 4) : quarterTurnIFS.ratio i = 2⁻¹ := by
  ext
  simp [quarterTurnIFS]

/-- The four quarter turns form a similarity system. -/
theorem isSimilarity_quarterTurnIFS : quarterTurnIFS.IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

/-- The similarity dimension of the four quarter turns is `2`. -/
theorem sum_quarterTurnIFS_ratio_rpow : ∑ i, quarterTurnIFS.ratio i ^ (2 : ℝ) = 1 := by
  ext
  simp
  norm_num

private theorem quarterTurnIFS_re (i : Fin 4) (z : ℂ) :
    (quarterTurnIFS i z).re = (1 - z.im + ![0, 1, 0, 1] i) / 2 := by
  fin_cases i <;> simp <;> ring

private theorem quarterTurnIFS_im (i : Fin 4) (z : ℂ) :
    (quarterTurnIFS i z).im = (z.re + ![0, 0, 1, 1] i) / 2 := by
  fin_cases i <;> simp <;> ring

/-- The attractor of the four quarter turns is the unit square. -/
theorem isAttractor_quarterTurnIFS : quarterTurnIFS.IsAttractor (Icc 0 1 ×ℂ Icc 0 1) where
  isCompact := isCompact_Icc.reProdIm isCompact_Icc
  nonempty := ⟨0, by simp [Complex.mem_reProdIm]⟩
  iUnion_image_eq := by
    refine (iUnion_subset fun i ↦ ?_).antisymm fun w hw ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [Complex.mem_reProdIm, mem_Icc] at hz
      simp only [Complex.mem_reProdIm, mem_Icc, quarterTurnIFS_re, quarterTurnIFS_im]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> fin_cases i <;> simp <;> linarith
    · simp only [Complex.mem_reProdIm, mem_Icc] at hw
      -- The quarter `i` that contains `w` determines the preimage of `w`.
      suffices ∃ i : Fin 4, 2 * w.im - ![0, 0, 1, 1] i ∈ Icc (0 : ℝ) 1 ∧
          1 + ![0, 1, 0, 1] i - 2 * w.re ∈ Icc (0 : ℝ) 1 by
        obtain ⟨i, hre, him⟩ := this
        refine mem_iUnion.2 ⟨i, ⟨_, _⟩, Complex.mem_reProdIm.2 ⟨hre, him⟩, Complex.ext ?_ ?_⟩
        · rw [quarterTurnIFS_re]; ring
        · rw [quarterTurnIFS_im]; ring
      rcases le_total w.re (1 / 2) with h | h <;> rcases le_total w.im (1 / 2) with h' | h'
      · exact ⟨0, by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩
      · exact ⟨2, by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩
      · exact ⟨1, by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩
      · exact ⟨3, by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩

/-- The four quarter turns satisfy the strong open set condition with the open unit square. -/
theorem strongOpenSetCondition_quarterTurnIFS :
    quarterTurnIFS.StrongOpenSetCondition (Icc 0 1 ×ℂ Icc 0 1) := by
  refine IFS.strongOpenSetCondition_iff.2 ⟨Ioo 0 1 ×ℂ Ioo 0 1, isOpen_Ioo.reProdIm isOpen_Ioo,
    ⟨⟨1 / 2, 1 / 2⟩, by norm_num [Complex.mem_reProdIm]⟩, fun i ↦ ?_,
    fun i j hij ↦ disjoint_left.2 ?_⟩
  · simpa only [Complex.interior_reProdIm, interior_Icc] using
      (isSimilarity_quarterTurnIFS.isOpenMap i).mapsTo_interior
        (isAttractor_quarterTurnIFS.mapsTo i)
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    simp only [Complex.mem_reProdIm, mem_Ioo] at hz hw
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [quarterTurnIFS_re, quarterTurnIFS_re] at hre
    rw [quarterTurnIFS_im, quarterTurnIFS_im] at him
    fin_cases i <;> fin_cases j <;> simp at hij hre him <;> linarith

/-! ### Exact overlaps -/

/-- The system `x ↦ x/3`, `x ↦ (x + 1)/3`, `x ↦ (x + 3)/3` on `ℝ`. -/
noncomputable def overlapIFS : IFS (Fin 3) ℝ :=
  smulAddIFS (𝕜 := ℝ) (fun _ ↦ 1 / 3) ![0, 1 / 3, 1] (by simp) (by norm_num [abs_of_pos])

@[simp]
theorem overlapIFS_apply (i : Fin 3) (x : ℝ) :
    overlapIFS i x = 1 / 3 * x + ![0, 1 / 3, 1] i := by
  rw [overlapIFS, smulAddIFS_apply, smul_eq_mul]

/-- The maps `x ↦ x/3`, `x ↦ (x + 1)/3`, `x ↦ (x + 3)/3` form a similarity system. -/
theorem isSimilarity_overlapIFS : overlapIFS.IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

@[simp]
theorem overlapIFS_ratio (i : Fin 3) : overlapIFS.ratio i = 3⁻¹ := by
  ext
  simp [overlapIFS]

/-- The similarity dimension of `x ↦ x/3`, `x ↦ (x + 1)/3`, `x ↦ (x + 3)/3` is `1`. -/
theorem sum_overlapIFS_ratio_rpow : ∑ i, overlapIFS.ratio i ^ (1 : ℝ) = 1 := by
  simp

/-- The composites of the first map with the third and of the second map with the first are both
`x ↦ x/9 + 1/3`. -/
theorem overlapIFS_wordMap_eq : overlapIFS.wordMap [1, 0] = overlapIFS.wordMap [0, 2] := by
  ext x
  simp
  ring

/-- The attractor of `x ↦ x/3`, `x ↦ (x + 1)/3`, `x ↦ (x + 3)/3` has dimension at most
`log 8 / log 9`: it is an attractor of the eight maps of ratio `1/9` that are the composites of two
of these maps. -/
theorem dimH_le_of_isAttractor_overlapIFS {K : Set ℝ} (hK : overlapIFS.IsAttractor K) :
    dimH K ≤ ENNReal.ofReal (Real.log 8 / Real.log 9) := by
  have hG := hK.wordSystem_not_prefix (v := [1, 0]) (w := [0, 2]) (n := 2) (by decide) (by decide)
    (by rw [overlapIFS_wordMap_eq]) two_pos
  have := hG.nonempty_index
  have hcard : Fintype.card {u : Fin 2 → Fin 3 // ¬[1, 0] <+: List.ofFn u} = 8 := by decide
  refine hG.dimH_le ((NNReal.sum_rpow_eq_one_iff_of_forall_eq (c := 9⁻¹) (by norm_num)
    (inv_lt_one_of_one_lt₀ (by norm_num)) fun u ↦ ?_).2 ?_)
  · rw [IFS.wordSystem_ratio, IFS.wordRatio_ofFn]
    simp
    norm_num
  · rw [hcard]
    simp

/-- The attractor of `x ↦ x/3`, `x ↦ (x + 1)/3`, `x ↦ (x + 3)/3` has dimension less than `1`. -/
theorem dimH_lt_one_of_isAttractor_overlapIFS {K : Set ℝ} (hK : overlapIFS.IsAttractor K) :
    dimH K < 1 := by
  refine (dimH_le_of_isAttractor_overlapIFS hK).trans_lt (ENNReal.ofReal_lt_one.2 ?_)
  rw [div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- The attractor of `x ↦ x/3`, `x ↦ (x + 1)/3`, `x ↦ (x + 3)/3` has length zero, although the
similarity dimension of the system is `1`. -/
theorem hausdorffMeasure_eq_zero_of_isAttractor_overlapIFS {K : Set ℝ}
    (hK : overlapIFS.IsAttractor K) : μH[1] K = 0 := by
  have h : dimH K < (1 : ℝ≥0) := by simpa using dimH_lt_one_of_isAttractor_overlapIFS hK
  simpa using hausdorffMeasure_of_dimH_lt h

/-- The system `x ↦ x/3`, `x ↦ (x + 1)/3`, `x ↦ (x + 3)/3` does not satisfy the open set
condition. -/
theorem not_openSetCondition_overlapIFS : ¬overlapIFS.OpenSetCondition :=
  IFS.not_openSetCondition_of_wordMap_eq isSimilarity_overlapIFS.injective (by decide)
    overlapIFS_wordMap_eq

/-- The attractor of `x ↦ x/3`, `x ↦ (x + 1)/3`, `x ↦ (x + 3)/3` has empty interior. -/
theorem interior_eq_empty_of_isAttractor_overlapIFS {K : Set ℝ} (hK : overlapIFS.IsAttractor K) :
    interior K = ∅ := by
  refine interior_eq_empty_iff_dense_compl.2 (dense_compl_of_dimH_lt_finrank ?_)
  simpa using dimH_lt_one_of_isAttractor_overlapIFS hK

/-! ### A similarity dimension larger than the dimension of the space -/

/-- The system `x ↦ 3x/4`, `x ↦ (3x + 1)/4` on `ℝ`. -/
noncomputable def threeQuartersIFS : IFS (Fin 2) ℝ :=
  smulAddIFS (𝕜 := ℝ) (fun _ ↦ 3 / 4) ![0, 1 / 4] (by simp) (by norm_num [abs_of_pos])

@[simp]
theorem threeQuartersIFS_apply (i : Fin 2) (x : ℝ) :
    threeQuartersIFS i x = 3 / 4 * x + ![0, 1 / 4] i := by
  rw [threeQuartersIFS, smulAddIFS_apply, smul_eq_mul]

@[simp]
theorem threeQuartersIFS_ratio (i : Fin 2) : threeQuartersIFS.ratio i = 3 / 4 := by
  ext
  simp [threeQuartersIFS]

/-- The maps `x ↦ 3x/4`, `x ↦ (3x + 1)/4` form a similarity system. -/
theorem isSimilarity_threeQuartersIFS : threeQuartersIFS.IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

/-- The attractor of `x ↦ 3x/4`, `x ↦ (3x + 1)/4` is `[0, 1]`. -/
theorem isAttractor_threeQuartersIFS : threeQuartersIFS.IsAttractor (Icc 0 1) where
  isCompact := isCompact_Icc
  nonempty := by simp
  iUnion_image_eq := by
    have h₀ : threeQuartersIFS 0 '' Icc 0 1 = Icc 0 (3 / 4) := by
      simpa using image_affine_Icc (show (0 : ℝ) < 3 / 4 by norm_num) 0 0 1
    have h₁ : threeQuartersIFS 1 '' Icc 0 1 = Icc (1 / 4) 1 := by
      convert image_affine_Icc (show (0 : ℝ) < 3 / 4 by norm_num) (1 / 4) 0 1 using 2 <;> norm_num
    ext x
    rw [mem_iUnion, Fin.exists_fin_two, h₀, h₁, ← mem_union,
      Icc_union_Icc' (by norm_num) (by norm_num)]
    norm_num

/-- The similarity dimension of `x ↦ 3x/4`, `x ↦ (3x + 1)/4` is `log 2 / log (4/3)`. -/
theorem sum_threeQuartersIFS_ratio_rpow :
    ∑ i, threeQuartersIFS.ratio i ^ (Real.log 2 / Real.log (4 / 3)) = 1 := by
  refine (NNReal.sum_rpow_eq_one_iff_of_forall_eq (by norm_num)
    (NNReal.coe_lt_coe.1 (by norm_num)) threeQuartersIFS_ratio).2 ?_
  simp

/-- The similarity dimension of `x ↦ 3x/4`, `x ↦ (3x + 1)/4` is larger than `1`. -/
theorem one_lt_log_two_div_log : 1 < Real.log 2 / Real.log (4 / 3) := by
  rw [one_lt_div (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- The interval `[0, 1]` has measure zero in the similarity dimension of the system `x ↦ 3x/4`,
`x ↦ (3x + 1)/4`, of which it is the attractor. -/
theorem hausdorffMeasure_threeQuartersIFS_eq_zero :
    μH[Real.log 2 / Real.log (4 / 3)] (Icc (0 : ℝ) 1) = 0 := by
  have h : (Module.finrank ℝ ℝ : ℝ) < Real.log 2 / Real.log (4 / 3) := by
    simpa using one_lt_log_two_div_log
  simp [Real.hausdorffMeasure_of_finrank_lt h]

/-- The system `x ↦ 3x/4`, `x ↦ (3x + 1)/4` does not satisfy the open set condition. -/
theorem not_openSetCondition_threeQuartersIFS : ¬threeQuartersIFS.OpenSetCondition := fun h ↦ by
  have htfae := isAttractor_threeQuartersIFS.tfae_openSetCondition
    isSimilarity_threeQuartersIFS sum_threeQuartersIFS_ratio_rpow
  have hpos : 0 < μH[Real.log 2 / Real.log (4 / 3)] (Icc (0 : ℝ) 1) := (htfae.out 1 3).1 h
  exact hpos.ne' hausdorffMeasure_threeQuartersIFS_eq_zero

/-! ### Interior points -/

/-- The system of the maps `z ↦ z/3 + 2p/3` of the plane `ℂ`, where `p` is one of the corners `0`,
`1`, `1/2 + (√3/2) i` of an equilateral triangle. -/
noncomputable def thinGasketIFS : IFS (Fin 3) ℂ :=
  smulAddIFS (𝕜 := ℂ) (fun _ ↦ 1 / 3) ![0, 2 / 3, 2 / 3 * ⟨1 / 2, √3 / 2⟩] (by simp) (by norm_num)

@[simp]
theorem thinGasketIFS_apply (i : Fin 3) (z : ℂ) :
    thinGasketIFS i z = 1 / 3 * z + ![0, 2 / 3, 2 / 3 * ⟨1 / 2, √3 / 2⟩] i := by
  rw [thinGasketIFS, smulAddIFS_apply, smul_eq_mul]

@[simp]
theorem thinGasketIFS_ratio (i : Fin 3) : thinGasketIFS.ratio i = 3⁻¹ := by
  ext
  simp [thinGasketIFS]

/-- The maps `z ↦ z/3 + 2p/3` form a similarity system. -/
theorem isSimilarity_thinGasketIFS : thinGasketIFS.IsSimilarity :=
  isSimilarity_smulAddIFS _ _ _ _

/-- The similarity dimension of the maps `z ↦ z/3 + 2p/3` is `1`. -/
theorem sum_thinGasketIFS_ratio_rpow : ∑ i, thinGasketIFS.ratio i ^ (1 : ℝ) = 1 := by
  simp

/-- The projection to the real axis of the attractor of the maps `z ↦ z/3 + 2p/3` is `[0, 1]`: the
projected maps are `t ↦ t/3`, `t ↦ (t + 2)/3` and `t ↦ (t + 1)/3`. -/
theorem re_image_eq_of_isAttractor_thinGasketIFS {K : Set ℂ} (hK : thinGasketIFS.IsAttractor K) :
    Complex.re '' K = Icc 0 1 := by
  refine (hK.image (G := digitIFS (b := 3) (by norm_num)) (π := ![0, 2, 1])
    Complex.continuous_re.continuousOn (by decide) fun i z ↦ ?_).unique
    (isAttractor_digitIFS _)
  fin_cases i <;> simp <;> ring

end TauCeti.Examples
