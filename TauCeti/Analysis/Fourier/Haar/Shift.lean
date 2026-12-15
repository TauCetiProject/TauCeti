/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Bochner
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Martingale
import TauCeti.Probability.IndependentSeries.PartialSum
import TauCeti.Probability.Martingale.Difference.Series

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
Ordered partial sums with arbitrary Banach-valued coefficients form a martingale for the
sampled dyadic filtration.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (Petermichl's shift and its randomized bound).
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal unitInterval

namespace TauCeti.unitInterval

/-- The dyadic filtration sampled at `2 * (N + 1)`, revealing the children needed
for the first `N` Petermichl terms. -/
def petermichlFiltration : Filtration ℕ (inferInstance : MeasurableSpace I) :=
  dyadicFiltration.comp (τ := fun n : ℕ ↦ 2 * (n + 1))
    ((monotone_id.add_const 1).const_mul (by norm_num : (0 : ℕ) ≤ 2))

/-- The Petermichl filtration at time `N` is the dyadic filtration at `2 * (N + 1)`. -/
@[simp]
theorem petermichlFiltration_apply (N : ℕ) :
    petermichlFiltration N = dyadicFiltration (2 * (N + 1)) := by
  simp only [petermichlFiltration, Filtration.comp_apply]

section

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The first `N` Petermichl terms, with `c n` the coefficient of the parent Haar
function numbered `n + 1`. The constant Haar function has no shifted term. -/
def petermichlPartialSum (c : ℕ → E) : ℕ → I → E :=
  Probability.partialSum fun n x ↦
    (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • c n

/-- The finite-sum formula for a Petermichl partial sum. -/
theorem petermichlPartialSum_def (c : ℕ → E) (N : ℕ) :
    petermichlPartialSum c N = fun x ↦ ∑ n ∈ Finset.range N,
      (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • c n :=
  funext fun x ↦ Probability.partialSum_apply _ N x

/-- The empty Petermichl sum vanishes. -/
@[simp]
theorem petermichlPartialSum_zero (c : ℕ → E) : petermichlPartialSum c 0 = 0 :=
  Probability.partialSum_zero _

/-- Zero coefficients give the zero Petermichl sum. -/
@[simp]
theorem petermichlPartialSum_zero_left (N : ℕ) :
    petermichlPartialSum (0 : ℕ → E) N = 0 := by
  ext x
  simp [petermichlPartialSum_def]

/-- Successive Petermichl partial sums differ by one shifted Haar term. -/
theorem petermichlPartialSum_succ (c : ℕ → E) (N : ℕ) (x : I) :
    petermichlPartialSum c (N + 1) x = petermichlPartialSum c N x +
      (haarFun (2 * (N + 1)) x - haarFun (2 * (N + 1) + 1) x) • c N :=
  Probability.partialSum_succ _ N x

end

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
theorem rademacherELpNorm_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul
    (c : Fin N → E) (p : ℝ≥0∞) :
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

private theorem shift_lpDifferences (c : Fin N → E) (p : ℝ≥0∞) :
    LpDifferences volume petermichlFiltration p
      (fun i x ↦ (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i) := by
  have h := lpDifferences_sum_Ico_haarFun_smul
    ((monotone_id.add_const 1).const_mul (by norm_num : (0 : ℕ) ≤ 2)) (by decide)
    (fun i k ↦ if k = 2 * (i.val + 1) then c i else -c i) p
  have he (i : Fin N) (x : I) :
      (∑ k ∈ Finset.Ico (2 * (i.val + 1)) (2 * (i.val + 1 + 1)),
        haarFun k x • (if k = 2 * (i.val + 1) then c i else -c i)) =
      (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i := by
    have htop : 2 * (i.val + 1 + 1) = 2 * (i.val + 1) + 1 + 1 := by omega
    rw [htop,
      Finset.sum_Ico_succ_top (by omega), Nat.Ico_succ_singleton, Finset.sum_singleton]
    simp [sub_eq_add_neg, add_smul]
  simpa only [petermichlFiltration, id_eq, he] using h

/-- Ordered Petermichl sums with arbitrary Banach-valued coefficients form a martingale.
At time `N`, all children of the first `N` parent Haar functions have been revealed. -/
theorem martingale_petermichlPartialSum (c : ℕ → E) :
    Martingale (petermichlPartialSum c) petermichlFiltration volume := by
  have hd (n : ℕ) := shift_lpDifferences (fun i : Fin (n + 1) ↦ c i.val) 1
  -- The last index of each prefix has value `n`, for both the time and coefficient.
  have hi (n : ℕ) : Integrable
      (fun x ↦ (haarFun (2 * (n + 1)) x - haarFun (2 * (n + 1) + 1) x) • c n) :=
    memLp_one_iff_integrable.mp (lpDifferences_iff.mp (hd n) (Fin.last n)).2.1
  rw [funext (petermichlPartialSum_def c)]
  apply TauCeti.MeasureTheory.martingale_sum_range
  · intro n
    rw [petermichlFiltration_apply]
    have hm (k : ℕ) (hk : k + 1 ≤ 2 * (n + 1 + 1)) :
        Measurable[dyadicFiltration (2 * (n + 1 + 1))] (haarFun k) :=
      (measurable_haarFun_dyadicFiltration k).mono (dyadicFiltration.mono hk) le_rfl
    exact ((hm (2 * (n + 1)) (by omega)).sub
      (hm (2 * (n + 1) + 1) (by omega))).stronglyMeasurable.smul_const (c n)
  · exact hi
  · intro n
    exact (((hd n).isRelativeCondExp (Fin.last n)).ae_eq_condExp (hi n)).symm

/-- The upper randomized martingale bound controls the randomization of every finite
Petermichl shift by the norm of the original Haar sum, with unchanged constant. -/
theorem rademacherELpNorm_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul_le {B : ℝ≥0}
    (hB : UMD.RandomBound E true p B) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    rademacherELpNorm
      (fun i x ↦ (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i)
      p volume ≤ B * eLpNorm (fun x ↦ ∑ i, haarFun (i.val + 1) x • c i) p volume := by
  rw [rademacherELpNorm_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul]
  exact hB.le_of_lpDifferences (lpDifferences_haarFun_smul c p) hp hp_top

/-- The lower randomized martingale bound controls the norm of the Petermichl shift by
the randomized seminorm of the original Haar sum, with unchanged constant. -/
theorem eLpNorm_sum_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul_le_rademacherELpNorm {A : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    eLpNorm (fun x ↦ ∑ i,
      (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i) p volume ≤
      A * rademacherELpNorm (fun i x ↦ haarFun (i.val + 1) x • c i) p volume := by
  have h := hA.le_of_lpDifferences (shift_lpDifferences c p) hp hp_top
  simpa only [Bool.false_eq_true, ↓reduceIte,
    rademacherELpNorm_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul] using h

/-- The finite Petermichl Haar shift is bounded by the product of the lower and upper
randomized martingale bounds. Both constants use real signs. -/
theorem eLpNorm_sum_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul_le {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    eLpNorm (fun x ↦ ∑ i,
      (haarFun (2 * (i.val + 1)) x - haarFun (2 * (i.val + 1) + 1) x) • c i) p volume ≤
      (A * B : ℝ≥0) * eLpNorm (fun x ↦ ∑ i, haarFun (i.val + 1) x • c i) p volume := by
  have hl := eLpNorm_sum_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul_le_rademacherELpNorm
    hA hp hp_top c
  have hu := hB.le_of_lpDifferences (lpDifferences_haarFun_smul c p) hp hp_top
  exact hl.trans (by simpa only [↓reduceIte, ENNReal.coe_mul, mul_assoc]
    using mul_le_mul' (le_refl (A : ℝ≥0∞)) hu)

/-- On mean-zero Bochner inputs, every ordered finite Petermichl shift of the Haar
coefficients is bounded by the input seminorm times the two randomized constants. -/
theorem eLpNorm_sum_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul_haarCoeff_le {A B : ℝ≥0}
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
  refine (eLpNorm_sum_haarFun_two_mul_sub_haarFun_two_mul_add_one_smul_le
    hA hB hp hp_top _).trans ?_
  simp_rw [he]
  exact mul_le_mul' le_rfl (eLpNorm_sum_range_haarFun_smul_haarCoeff_le hp hf _)

end TauCeti.unitInterval
