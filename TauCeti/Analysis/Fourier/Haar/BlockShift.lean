/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Bochner
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Martingale
import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction
import TauCeti.Probability.Distributions.Rademacher.Moment

/-!
# Haar shifts with bounded generators on one generation

Replace each cancellative Haar function by a linear combination of its descendants at a
fixed depth, with real coefficients of absolute value at most one. These shifts have
randomized upper bound given by the upper real-sign randomized martingale bound, and
finite shift bound at most the product of the lower and upper bounds. The estimates are
independent of the depth and of the choice of coefficients at different parent cells.
These estimates allow unconditional convergence of the associated series in Bochner `Lᵖ`.

Depth zero includes the even Haar generator; depth one includes Petermichl's odd generator.
Real signs are used also for complex fibres regarded as real spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace TauCeti.unitInterval

/-- The replacement for the Haar function at index `n + 1`, using its descendants at depth
`r`. The coefficients may vary freely between parent cells. -/
def haarBlockShift (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : I) : ℝ :=
  ∑ j ∈ Finset.Ico (2 ^ r * (n + 1)) (2 ^ r * (n + 2)), a j * haarFun j x

/-- The descendant expansion of a Haar-shift generator. -/
theorem haarBlockShift_def (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : I) :
    haarBlockShift r a n x =
      ∑ j ∈ Finset.Ico (2 ^ r * (n + 1)) (2 ^ r * (n + 2)), a j * haarFun j x := (rfl)

/-- Zero descendant coefficients give the zero generator. -/
@[simp]
theorem haarBlockShift_zero (r n : ℕ) : haarBlockShift r 0 n = 0 := by
  ext x
  simp [haarBlockShift_def]

/-- A depth-zero shift multiplies each cancellative Haar function by its coefficient. -/
@[simp]
theorem haarBlockShift_zero_depth (a : ℕ → ℝ) (n : ℕ) (x : I) :
    haarBlockShift 0 a n x = a (n + 1) * haarFun (n + 1) x := by
  simp [haarBlockShift_def, Nat.Ico_succ_singleton]

/-- A depth-one block is a linear combination of the two child Haar functions.
Coefficients `1` and `-1` give Petermichl's generator. -/
theorem haarBlockShift_one_depth (a : ℕ → ℝ) (n : ℕ) (x : I) :
    haarBlockShift 1 a n x = a (2 * (n + 1)) * haarFun (2 * (n + 1)) x +
      a (2 * (n + 1) + 1) * haarFun (2 * (n + 1) + 1) x := by
  rw [haarBlockShift_def]
  simp only [pow_one]
  have he : 2 * (n + 2) = 2 * (n + 1) + 1 + 1 := by omega
  rw [he, Finset.sum_Ico_succ_top (by omega), Nat.Ico_succ_singleton, Finset.sum_singleton]

/-- Haar block generators are measurable. -/
@[fun_prop]
theorem measurable_haarBlockShift (r : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (haarBlockShift r a n) := by
  unfold haarBlockShift
  fun_prop

/-- Haar block generators belong to every `Lᵖ` on the unit interval. -/
theorem memLp_haarBlockShift (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (haarBlockShift r a n) p :=
  memLp_finsetSum _ fun j _ ↦ (memLp_haarFun p j).const_mul (a j)

/-- A Haar block generator vanishes outside its parent cell. -/
theorem haarBlockShift_eq_zero_of_notMem (r : ℕ) (a : ℕ → ℝ) (n : ℕ) {x : I}
    (hx : x ∉ dyadicCell (n + 1)) : haarBlockShift r a n x = 0 := by
  rw [haarBlockShift_def]
  apply Finset.sum_eq_zero
  intro j hj
  have hq : 0 < 2 ^ r := by positivity
  have hlow := (Finset.mem_Ico.mp hj).1
  have hhigh := (Finset.mem_Ico.mp hj).2
  have hdiv : j / 2 ^ r = n + 1 := by
    apply Nat.div_eq_of_lt_le <;> nlinarith
  have hnot : x ∉ dyadicCell j := by
    intro h
    have := mem_dyadicCell_div_two_pow (by nlinarith : 2 ^ r ≤ j) h
    exact hx (hdiv ▸ this)
  rw [haarFun_eq_zero (by nlinarith) hnot, mul_zero]

private theorem haarBlockShift_eq_atom (r : ℕ) (a : ℕ → ℝ) (n : ℕ) (x : I) :
    haarBlockShift r a n x =
      if dyadicAtom (2 ^ r * (n + 1)) x ∈
          Finset.Ico (2 ^ r * (n + 1)) (2 ^ r * (n + 2)) then
        a (dyadicAtom (2 ^ r * (n + 1)) x) *
          haarFun (dyadicAtom (2 ^ r * (n + 1)) x) x else 0 := by
  classical
  have hq : 0 < 2 ^ r := by positivity
  rw [haarBlockShift_def]
  have hz (j : ℕ) (hj : j ∈ Finset.Ico (2 ^ r * (n + 1)) (2 ^ r * (n + 2)))
      (hne : j ≠ dyadicAtom (2 ^ r * (n + 1)) x) : a j * haarFun j x = 0 := by
    have hj' : j ∈ Set.Ico (2 ^ r * (n + 1)) (2 * (2 ^ r * (n + 1))) := by
      have := Finset.mem_Ico.mp hj
      constructor <;> nlinarith
    rw [haarFun_eq_zero (by nlinarith [hj'.1])
      (fun hx ↦ hne ((dyadicAtom_eq_iff hj').2 hx).symm), mul_zero]
  split_ifs with hmem
  · exact Finset.sum_eq_single _ hz (by simp [hmem])
  · exact Finset.sum_eq_zero fun j hj ↦ hz j hj (ne_of_mem_of_not_mem hj hmem)

/-- Bounded descendant coefficients give pointwise domination by the parent Haar function.
There is no loss depending on the depth or the number of descendants. -/
theorem norm_haarBlockShift_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (n : ℕ) (x : I) :
    ‖haarBlockShift r a n x‖ ≤ ‖haarFun (n + 1) x‖ := by
  by_cases hx : x ∈ dyadicCell (n + 1)
  · have hh : ‖haarFun (n + 1) x‖ = 1 := by
      rw [dyadicCell_eq_union (by omega : 0 < n + 1)] at hx
      rcases hx with hx | hx
      · simp [haarFun_eq_one (by omega) hx]
      · simp [haarFun_eq_neg_one (by omega) hx]
    rw [hh, haarBlockShift_eq_atom]
    split_ifs
    · rw [norm_mul]
      have hpos : 0 < dyadicAtom (2 ^ r * (n + 1)) x :=
        lt_of_lt_of_le (by positivity) (dyadicAtom_mem_Ico (by positivity) x).1
      exact (mul_le_mul_of_nonneg_right (ha _ hpos) (norm_nonneg _)).trans
        (by simpa using norm_haarFun_le (dyadicAtom (2 ^ r * (n + 1)) x) x)
    · simp
  · simp [haarBlockShift_eq_zero_of_notMem r a n hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} {N : ℕ}

/-- The randomization of bounded Haar block generators is dominated by that of the
original Haar functions, with sharp contraction constant one. -/
theorem rademacherELpNorm_haarBlockShift_smul_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    rademacherELpNorm (fun i x ↦ haarBlockShift r a i.val x • c i) p volume ≤
      rademacherELpNorm (fun i x ↦ haarFun (i.val + 1) x • c i) p volume := by
  have hm (i : Fin N) : AEStronglyMeasurable
      (fun x ↦ haarBlockShift r a i.val x • c i) volume :=
    (measurable_haarBlockShift r a i.val).stronglyMeasurable.aestronglyMeasurable.smul_const _
  have hh (i : Fin N) : AEStronglyMeasurable
      (fun x ↦ haarFun (i.val + 1) x • c i) volume :=
    (measurable_haarFun _).stronglyMeasurable.aestronglyMeasurable.smul_const _
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hm,
    rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hh]
  apply eLpNorm_mono_eNorm
    ((aestronglyMeasurable_sum_units_smul_prod _ volume hm).eLpNorm_prod_left)
  intro x
  simp only [eNorm_eq_self]
  let α (i : Fin N) := haarBlockShift r a i.val x / haarFun (i.val + 1) x
  have hα (i : Fin N) : |α i| ≤ 1 := by
    simpa only [α, ← Real.norm_eq_abs, norm_div] using
      div_le_one_of_le₀ (norm_haarBlockShift_le ha i.val x) (norm_nonneg _)
  have he (i : Fin N) : α i • (haarFun (i.val + 1) x • c i) =
      haarBlockShift r a i.val x • c i := by
    by_cases h : haarFun (i.val + 1) x = 0
    · have hz : haarBlockShift r a i.val x = 0 :=
        norm_le_zero_iff.mp (by simpa [h] using norm_haarBlockShift_le ha i.val x)
      simp [h, hz]
    · simp [α, smul_smul, h]
  have hp' : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hp_top hp
  rw [← ENNReal.ofReal_toReal hp_top]
  simp_rw [eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment (by positivity : 0 < p.toReal),
    ← he]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [one_mul] using
      rademacherMoment_smul_le hp' hα (fun i ↦ haarFun (i.val + 1) x • c i))

variable [CompleteSpace E]

/-- Bounded Haar block outputs are martingale differences, for the filtration sampled at
the descendant block boundaries. -/
theorem lpDifferences_haarBlockShift_smul (r : ℕ) (a : ℕ → ℝ) (c : Fin N → E)
    (p : ℝ≥0∞) :
    LpDifferences volume (dyadicFiltration.comp
      (τ := fun n : ℕ ↦ 2 ^ r * (n + 1))
      ((monotone_id.add_const 1).const_mul (Nat.zero_le _))) p
      (fun i x ↦ haarBlockShift r a i.val x • c i) := by
  simpa only [haarBlockShift_def, Finset.sum_smul, mul_smul, smul_comm (a _) (_ : ℝ),
    id_eq, Nat.add_assoc, one_add_one_eq_two] using
    lpDifferences_sum_Ico_haarFun_smul
      ((monotone_id.add_const 1).const_mul (Nat.zero_le (2 ^ r)))
      (by positivity) (fun i j ↦ a j • c i) p

/-- The upper real-sign randomized martingale bound controls the randomized block shift. -/
theorem rademacherELpNorm_haarBlockShift_smul_le_of_randomBound {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {B : ℝ≥0} (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    rademacherELpNorm (fun i x ↦ haarBlockShift r a i.val x • c i) p volume ≤
      B * eLpNorm (fun x ↦ ∑ i, haarFun (i.val + 1) x • c i) p volume :=
  (rademacherELpNorm_haarBlockShift_smul_le ha hp hp_top c).trans
    (hB.le_of_lpDifferences (lpDifferences_haarFun_smul c p) hp hp_top)

/-- The finite block shift has norm bounded by the product of the lower and upper real-sign
randomized martingale bounds, independently of the depth. -/
theorem eLpNorm_sum_haarBlockShift_smul_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (c : Fin N → E) :
    eLpNorm (fun x ↦ ∑ i, haarBlockShift r a i.val x • c i) p volume ≤
      (A * B : ℝ≥0) * eLpNorm (fun x ↦ ∑ i, haarFun (i.val + 1) x • c i) p volume := by
  have hl := hA.le_of_lpDifferences (lpDifferences_haarBlockShift_smul r a c p) hp hp_top
  have hu := rademacherELpNorm_haarBlockShift_smul_le_of_randomBound (r := r) ha hB hp hp_top c
  exact hl.trans (by
    simpa only [Bool.false_eq_true, ↓reduceIte, ENNReal.coe_mul, mul_assoc] using
      mul_le_mul' (le_refl (A : ℝ≥0∞)) hu)

/-- On mean-zero inputs, ordered finite block shifts satisfy the product estimate
with respect to the full input norm. -/
theorem eLpNorm_sum_haarBlockShift_smul_haarCoeff_le {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) {A B : ℝ≥0}
    (hA : UMD.RandomBound E false p A) (hB : UMD.RandomBound E true p B)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : I → E} (hf : MemLp f p)
    (hmean : ∫ x, f x = 0) (N : ℕ) :
    eLpNorm (fun x ↦ ∑ i : Fin N,
      haarBlockShift r a i.val x • haarCoeff f (i.val + 1)) p volume ≤
      (A * B : ℝ≥0) * eLpNorm f p volume := by
  have he (x : I) : (∑ i : Fin N, haarFun (i.val + 1) x • haarCoeff f (i.val + 1)) =
      ∑ i ∈ Finset.range (N + 1), haarFun i x • haarCoeff f i := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ haarFun (i + 1) x • haarCoeff f (i + 1)),
      Finset.sum_range_succ']
    simp [hmean]
  refine (eLpNorm_sum_haarBlockShift_smul_le ha hA hB hp hp_top _).trans ?_
  simp_rw [he]
  exact mul_le_mul' le_rfl (eLpNorm_sum_range_haarFun_smul_haarCoeff_le hp hf _)

end TauCeti.unitInterval
