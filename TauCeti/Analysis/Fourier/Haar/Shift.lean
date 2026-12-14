/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Bochner
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Finite Petermichl Haar shifts

The Petermichl shift sends the unnormalized Haar function `hₙ` to
`h₂ₙ - h₂ₙ₊₁`. Its finite randomized sums have exactly the randomized seminorm of the
original Haar sums: at each spatial point each summand changes only by a real sign.
Both families are martingale differences, for two different samplings of the dyadic
filtration. Consequently their finite shift bound is the product of the lower and upper
randomized martingale constants, without a loss depending on the number of terms.

All randomizations use independent real signs, including for complex Banach fibres
regarded as real spaces. Arbitrary finite supports can be represented by zero coefficients.
The coefficient estimate applies to mean-zero Bochner inputs and retains their full norm.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (Petermichl's shift and its randomized bound).
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} {N : ℕ}

private theorem child_sub_eq_or_eq_neg {n : ℕ} (hn : 0 < n) (x : I) :
    haarFun (2 * n) x - haarFun (2 * n + 1) x = haarFun n x ∨
      haarFun (2 * n) x - haarFun (2 * n + 1) x = -haarFun n x := by
  by_cases hx : x ∈ dyadicCell n
  · rw [dyadicCell_eq_union hn] at hx
    rcases hx with hx | hx
    · have hnot : x ∉ dyadicCell (2 * n + 1) :=
        Set.disjoint_left.mp disjoint_dyadicCell_two_mul hx
      rw [haarFun_eq_one hn hx, haarFun_eq_zero (by omega) hnot, sub_zero]
      rw [dyadicCell_eq_union (by omega : 0 < 2 * n)] at hx
      rcases hx with hx | hx
      · exact Or.inl (haarFun_eq_one (by omega) hx)
      · exact Or.inr (haarFun_eq_neg_one (by omega) hx)
    · have hnot : x ∉ dyadicCell (2 * n) :=
        Set.disjoint_right.mp disjoint_dyadicCell_two_mul hx
      rw [haarFun_eq_neg_one hn hx, haarFun_eq_zero (by omega) hnot, zero_sub]
      rw [dyadicCell_eq_union (by omega : 0 < 2 * n + 1)] at hx
      rcases hx with hx | hx
      · exact Or.inl (by rw [haarFun_eq_one (by omega) hx])
      · exact Or.inr (by rw [haarFun_eq_neg_one (by omega) hx])
  · have hl : x ∉ dyadicCell (2 * n) :=
      fun h ↦ hx (mem_dyadicCell_of_mem_two_mul_add (e := 0) hn two_pos h)
    have hr : x ∉ dyadicCell (2 * n + 1) :=
      fun h ↦ hx (mem_dyadicCell_of_mem_two_mul_add hn one_lt_two h)
    simp [haarFun_eq_zero hn hx, haarFun_eq_zero (by omega : 0 < 2 * n) hl,
      haarFun_eq_zero (by omega : 0 < 2 * n + 1) hr]

/-- Randomized finite Petermichl shifts have exactly the randomized seminorm of the
corresponding Haar sums, at every extended exponent. -/
theorem rademacherELpNorm_child_sub_haarFun_smul (c : Fin N → E) (p : ℝ≥0∞) :
    rademacherELpNorm
      (fun i x ↦ (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i)
      p volume =
    rademacherELpNorm (fun i x ↦ haarFun (i.val + 1) x • c i) p volume := by
  apply rademacherELpNorm_eq_of_ae_eq_or_eq_neg
  · intro i
    exact (measurable_haarFun _).stronglyMeasurable.aestronglyMeasurable.smul_const _
  · intro i
    exact ((measurable_haarFun _).sub (measurable_haarFun _)).stronglyMeasurable
      |>.aestronglyMeasurable.smul_const _
  · exact .of_forall fun x i ↦ (child_sub_eq_or_eq_neg (n := i.val + 1) (by omega) x).imp
      (fun h ↦ by rw [h]) (fun h ↦ by rw [h, neg_smul])

variable [CompleteSpace E]

private theorem haar_lpDifferences (c : Fin N → E) (p : ℝ≥0∞) :
    LpDifferences volume (dyadicFiltration.comp (τ := fun n : ℕ ↦ n + 1)
      (monotone_id.add_const 1)) p
      (fun i x ↦ haarFun (i.val + 1) x • c i) := by
  rw [lpDifferences_iff]
  intro i
  refine ⟨?_, (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (c i)).comp_memLp'
    (memLp_haarFun p (i.val + 1)), fun A hA _ ↦ ?_⟩
  · exact (measurable_haarFun_dyadicFiltration (i.val + 1)).stronglyMeasurable
      |>.mono (Filtration.comp_apply dyadicFiltration (monotone_id.add_const 1) (i.val + 1)).ge
      |>.aestronglyMeasurable.smul_const (c i)
  · refine ⟨((memLp_haarFun 1 _).integrable le_rfl).smul_const (c i) |>.integrableOn, ?_⟩
    have hA' := (Filtration.comp_apply dyadicFiltration (monotone_id.add_const 1) i.val).le A hA
    rw [integral_smul_const,
      setIntegral_haarFun_eq_zero (n := i.val + 1) (k := i.val + 1) (by omega) le_rfl hA',
      zero_smul]

private theorem shift_lpDifferences (c : Fin N → E) (p : ℝ≥0∞) :
    LpDifferences volume (dyadicFiltration.comp (τ := fun n : ℕ ↦ 2 * (n + 1))
      ((monotone_id.add_const 1).const_mul (by norm_num : (0 : ℕ) ≤ 2))) p
      (fun i x ↦ (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i) := by
  rw [lpDifferences_iff]
  intro i
  have hl := (memLp_haarFun 1 (2 * (i.val + 1))).integrable le_rfl
  have hr := (memLp_haarFun 1 (2 * (i.val + 1) + 1)).integrable le_rfl
  refine ⟨?_, (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (c i)).comp_memLp'
    ((memLp_haarFun p (2 * (i.val + 1))).sub
      (memLp_haarFun p (2 * (i.val + 1) + 1))), fun A hA _ ↦ ?_⟩
  · have hl := (measurable_haarFun_dyadicFiltration (2 * (i.val + 1))).mono
      (dyadicFiltration.mono (by omega : 2 * (i.val + 1) + 1 ≤ 2 * (i.val + 1 + 1))) le_rfl
    have hr := measurable_haarFun_dyadicFiltration (2 * (i.val + 1) + 1)
    exact (hl.sub hr).stronglyMeasurable
      |>.mono (Filtration.comp_apply dyadicFiltration
        ((monotone_id.add_const 1).const_mul (by norm_num : (0 : ℕ) ≤ 2)) (i.val + 1)).ge
      |>.aestronglyMeasurable.smul_const (c i)
  · refine ⟨(hl.sub hr).smul_const (c i) |>.integrableOn, ?_⟩
    have hA' := (Filtration.comp_apply dyadicFiltration
      ((monotone_id.add_const 1).const_mul (by norm_num : (0 : ℕ) ≤ 2)) i.val).le A hA
    rw [integral_smul_const, integral_sub hl.integrableOn hr.integrableOn,
      setIntegral_haarFun_eq_zero (n := 2 * (i.val + 1)) (k := 2 * (i.val + 1))
        (by omega) le_rfl hA',
      setIntegral_haarFun_eq_zero (n := 2 * (i.val + 1) + 1) (k := 2 * (i.val + 1))
        (by omega) (by omega) hA', sub_self, zero_smul]

/-- The upper randomized martingale bound controls the randomization of every finite
Petermichl shift by the norm of the original Haar sum, with unchanged constant. -/
theorem rademacherELpNorm_child_sub_haarFun_smul_le {B : ℝ≥0}
    (hB : UMD.RandomBound E true p B) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    rademacherELpNorm
      (fun i x ↦ (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i)
      p volume ≤ B * eLpNorm (fun x ↦ ∑ i, haarFun (i.val + 1) x • c i) p volume := by
  rw [rademacherELpNorm_child_sub_haarFun_smul]
  exact hB.le_of_lpDifferences (haar_lpDifferences c p) hp hp_top

/-- The lower randomized martingale bound controls the norm of the Petermichl shift by
the randomized seminorm of the original Haar sum, with unchanged constant. -/
theorem eLpNorm_sum_child_sub_haarFun_smul_le_rademacherELpNorm {A : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    eLpNorm (fun x ↦ ∑ i,
      (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i) p volume ≤
      A * rademacherELpNorm (fun i x ↦ haarFun (i.val + 1) x • c i) p volume := by
  have h := hA.le_of_lpDifferences (shift_lpDifferences c p) hp hp_top
  simpa only [Bool.false_eq_true, ↓reduceIte, rademacherELpNorm_child_sub_haarFun_smul] using h

/-- The finite Petermichl Haar shift is bounded by the product of the lower and upper
randomized martingale bounds. Both constants use real signs. -/
theorem eLpNorm_sum_child_sub_haarFun_smul_le {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    eLpNorm (fun x ↦ ∑ i,
      (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i) p volume ≤
      (A * B : ℝ≥0) * eLpNorm (fun x ↦ ∑ i, haarFun (i.val + 1) x • c i) p volume := by
  have hl := eLpNorm_sum_child_sub_haarFun_smul_le_rademacherELpNorm hA hp hp_top c
  have hu := hB.le_of_lpDifferences (haar_lpDifferences c p) hp hp_top
  exact hl.trans (by simpa only [↓reduceIte, ENNReal.coe_mul, mul_assoc]
    using mul_le_mul' (le_refl (A : ℝ≥0∞)) hu)

/-- On mean-zero Bochner inputs, every ordered finite Petermichl shift of the Haar
coefficients is bounded by the input seminorm times the two randomized constants. -/
theorem eLpNorm_sum_child_sub_haarFun_smul_haarCoeff_le {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p)
    (hmean : ∫ x, f x = 0) (N : ℕ) :
    eLpNorm (fun x ↦ ∑ i : Fin N,
      (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) •
        haarCoeff f (i.val + 1)) p volume ≤ (A * B : ℝ≥0) * eLpNorm f p volume := by
  have he (x : I) : (∑ i : Fin N, haarFun (i.val + 1) x • haarCoeff f (i.val + 1)) =
      ∑ i ∈ Finset.range (N + 1), haarFun i x • haarCoeff f i := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ haarFun (i + 1) x • haarCoeff f (i + 1)),
      Finset.sum_range_succ']
    simp [hmean]
  refine (eLpNorm_sum_child_sub_haarFun_smul_le hA hB hp hp_top _).trans ?_
  simp_rw [he]
  exact mul_le_mul' le_rfl (eLpNorm_sum_range_haarFun_smul_haarCoeff_le hp hf _)

end TauCeti.unitInterval
