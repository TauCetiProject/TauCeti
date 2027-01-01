/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Glue
public import Mathlib.Data.Int.Log
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.LatticeDilation

/-!
# Operator-valued dyadic block symbols

The signed dyadic block index assigns zero to the low interval `(-1, 1)`, and assigns
`n + 1` and `-(n + 1)` to the positive and negative bands with absolute frequencies in
`[2 ^ n, 2 ^ (n + 1))`. At integer frequencies this is exactly
`k.sign * (Nat.log 2 k.natAbs + 1)`, including the zero mode.

An Rademacher-bounded family of operators therefore defines a step symbol in the isotropic
Mihlin class with the same bound. The symbol is constant on every open Whitney interval;
its positive-order derivatives vanish there. This is the Euclidean step symbol used to
transfer dyadic block-coefficient multipliers to Fourier series on the circle.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 5.7.10(1).
-/

public noncomputable section

open Set MeasureTheory Filter
open scoped NNReal Topology

namespace TauCeti

/-- The signed inhomogeneous dyadic band of a real frequency. The low interval `(-1, 1)`
has index zero; outside it the magnitude of the index is one plus the lower binary logarithm. -/
def dyadicBlockIndex (x : ℝ) : ℤ :=
  if |x| < 1 then 0 else if x < 0 then -(Int.log 2 |x| + 1) else Int.log 2 |x| + 1

/-- The signed dyadic block index in terms of the lower binary logarithm. -/
theorem dyadicBlockIndex_def (x : ℝ) :
    dyadicBlockIndex x =
      if |x| < 1 then 0 else if x < 0 then -(Int.log 2 |x| + 1) else Int.log 2 |x| + 1 := (rfl)

/-- Frequencies in the low interval have block index zero. -/
@[simp]
theorem dyadicBlockIndex_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    dyadicBlockIndex x = 0 := by
  simp [dyadicBlockIndex, hx]

/-- The low block consists exactly of the frequencies of absolute value less than one. -/
@[simp]
theorem dyadicBlockIndex_eq_zero_iff (x : ℝ) : dyadicBlockIndex x = 0 ↔ |x| < 1 := by
  constructor
  · intro hx
    by_contra h
    have hx1 : 1 ≤ |x| := le_of_not_gt h
    have hlog : 0 ≤ Int.log 2 |x| :=
      (Int.zpow_le_iff_le_log (by decide : 1 < 2) (zero_lt_one.trans_le hx1)).mp (by simpa)
    rw [dyadicBlockIndex_def, ite_eq_right h] at hx
    split_ifs at hx <;> omega
  · exact dyadicBlockIndex_of_abs_lt_one

/-- Reflection reverses the signed dyadic block index. -/
@[simp]
theorem dyadicBlockIndex_neg (x : ℝ) : dyadicBlockIndex (-x) = -dyadicBlockIndex x := by
  by_cases h : |x| < 1
  · simp [dyadicBlockIndex, h]
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [dyadicBlockIndex, abs_neg, h, hx, not_lt.mpr (neg_pos.mpr hx).le]
    · simp [dyadicBlockIndex]
    · simp [dyadicBlockIndex, abs_neg, h, hx.not_gt, neg_lt_zero.mpr hx]

/-- The positive index `n + 1` characterizes the dyadic band of natural scale `n`.
The inner endpoint is included and the outer endpoint belongs to the next band. -/
@[simp]
theorem dyadicBlockIndex_eq_natCast_add_one_iff {n : ℕ} {x : ℝ} :
    dyadicBlockIndex x = (n : ℤ) + 1 ↔ x ∈ Ico ((2 : ℝ) ^ n) (2 ^ (n + 1)) := by
  constructor
  · intro hx
    have hx1 : 1 ≤ |x| := le_of_not_gt (fun h ↦ by
      rw [dyadicBlockIndex_of_abs_lt_one h] at hx
      omega)
    have hlog : 0 ≤ Int.log 2 |x| :=
      (Int.zpow_le_iff_le_log (by decide : 1 < 2) (zero_lt_one.trans_le hx1)).mp (by simpa)
    have hx0 : 0 ≤ x := by
      by_contra h
      rw [dyadicBlockIndex_def, ite_eq_right (not_lt.mpr hx1), ite_eq_left (lt_of_not_ge h)] at hx
      omega
    rw [abs_of_nonneg hx0] at hx1
    rw [dyadicBlockIndex_def, abs_of_nonneg hx0, ite_eq_right (not_lt.mpr hx1),
      ite_eq_right (not_lt.mpr hx0)] at hx
    have hl : Int.log 2 x = n := by omega
    have hxpos : 0 < x := zero_lt_one.trans_le hx1
    constructor
    · simpa using (Int.zpow_le_iff_le_log (by decide : 1 < 2) hxpos).mpr hl.ge
    · have h := (Int.lt_zpow_iff_log_lt (by decide : 1 < 2) hxpos).mpr
        (show Int.log 2 x < (n : ℤ) + 1 by omega)
      simpa only [← Nat.cast_add_one, zpow_natCast, Nat.cast_ofNat] using h
  · intro hx
    have hx1 : 1 ≤ x := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hx.1
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hl : Int.log 2 x = n := by
      apply le_antisymm
      · have h := (Int.lt_zpow_iff_log_lt (by decide : 1 < 2) hx0).mp
          (show x < (2 : ℝ) ^ ((n : ℤ) + 1) by
            rw [← Nat.cast_add_one, zpow_natCast]
            exact hx.2)
        omega
      · exact (Int.zpow_le_iff_le_log (by decide : 1 < 2) hx0).mp (by simpa using hx.1)
    simp [dyadicBlockIndex, abs_of_pos hx0, not_lt.mpr hx1, hx0.not_gt, hl]

/-- The negative index `-(n + 1)` characterizes the reflection of the positive dyadic band. -/
@[simp↓]
theorem dyadicBlockIndex_eq_neg_natCast_add_one_iff {n : ℕ} {x : ℝ} :
    dyadicBlockIndex x = -((n : ℤ) + 1) ↔ -x ∈ Ico ((2 : ℝ) ^ n) (2 ^ (n + 1)) := by
  rw [← dyadicBlockIndex_eq_natCast_add_one_iff, dyadicBlockIndex_neg]
  omega

/-- Every fibre of the signed block index is an interval. -/
theorem ordConnected_fiber_dyadicBlockIndex (j : ℤ) :
    {ξ : ℝ | dyadicBlockIndex ξ = j}.OrdConnected := by
  match j with
  | 0 =>
    simp only [dyadicBlockIndex_eq_zero_iff, abs_lt]
    exact ordConnected_Ioo
  | .ofNat (n + 1) =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one,
      dyadicBlockIndex_eq_natCast_add_one_iff]
    exact ordConnected_Ico
  | .negSucc n =>
    simp only [Int.negSucc_eq, dyadicBlockIndex_eq_neg_natCast_add_one_iff]
    exact ordConnected_Ico.preimage_anti (f := fun x : ℝ ↦ -x) (fun _ _ h ↦ neg_le_neg h)

/-- Sampling the real block index at integers gives the signed binary-logarithm convention
for dyadic Fourier bands, with the zero block retained. -/
@[simp]
theorem dyadicBlockIndex_intCast (k : ℤ) :
    dyadicBlockIndex k = k.sign * (Nat.log 2 k.natAbs + 1 : ℤ) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by simp
    have h1 : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hk.ne
    rw [dyadicBlockIndex, ite_eq_right (by simpa only [habs] using not_lt.mpr h1), ite_eq_left hk',
      habs, Int.log_natCast, Int.sign_eq_neg_one_of_neg hk, neg_one_mul]
  · simp
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by simp
    have h1 : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hk.ne'
    rw [dyadicBlockIndex, ite_eq_right (by simpa only [habs] using not_lt.mpr h1),
      ite_eq_right hk'.not_gt, habs, Int.log_natCast, Int.sign_eq_one_of_pos hk, one_mul]

private theorem eventually_dyadicBlockIndex_mul_intCast_of_pos {t : ℝ} {a : ℤ}
    (ht : 1 < t) (ha : 0 < a) (hta : (t - 1) * |(a : ℝ)| < 1) :
    ∀ᶠ x in 𝓝 (t * a), dyadicBlockIndex x = dyadicBlockIndex a := by
  let n := Nat.log 2 a.natAbs
  have he : dyadicBlockIndex a = (n : ℤ) + 1 := by
    rw [dyadicBlockIndex_intCast, Int.sign_eq_one_of_pos ha, one_mul]
  have hb := dyadicBlockIndex_eq_natCast_add_one_iff.mp he
  have hlo := hb.1.trans_lt (lt_mul_of_one_lt_left (Int.cast_pos.mpr ha) ht)
  have hhi : t * a < (2 : ℝ) ^ (n + 1) := by
    rw [← zpow_natCast, mul_intCast_lt_two_zpow_iff ht.le hta, zpow_natCast]
    exact hb.2
  filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
  exact (dyadicBlockIndex_eq_natCast_add_one_iff.mpr (Ioo_subset_Ico_self hx)).trans he.symm

/-- A small outward dilation gives a neighbourhood carrying the original signed block
index, even at a positive or negative power of two. The zero mode keeps index zero. -/
theorem eventually_dyadicBlockIndex_mul_intCast {t : ℝ} {a : ℤ}
    (ht : 1 < t) (hta : (t - 1) * |(a : ℝ)| < 1) :
    ∀ᶠ x in 𝓝 (t * a), dyadicBlockIndex x = dyadicBlockIndex a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h := eventually_dyadicBlockIndex_mul_intCast_of_pos ht (neg_pos.mpr ha)
      (by simpa using hta)
    simp only [Int.cast_neg, mul_neg, dyadicBlockIndex_neg] at h
    filter_upwards [continuousAt_neg.tendsto.eventually h] with x hx
    simpa only [dyadicBlockIndex_neg, neg_inj] using hx
  · simp only [Int.cast_zero, mul_zero, dyadicBlockIndex_of_abs_lt_one (by simp : |(0 : ℝ)| < 1)]
    filter_upwards [Ioo_mem_nhds neg_one_lt_zero zero_lt_one] with x hx
    exact dyadicBlockIndex_of_abs_lt_one (abs_lt.mpr hx)
  · exact eventually_dyadicBlockIndex_mul_intCast_of_pos ht ha hta

/-- On an open Whitney interval the block index is constant. Scales below one are combined
into the low block, while the two outer shapes give the two signs at every larger scale. -/
theorem dyadicBlockIndex_of_mem_interior_dyadicCube {k : ℤ} {s : Fin 1 → Fin 4}
    (hs : s ∈ dyadicWhitneyShapes) {ξ : EuclideanSpace ℝ (Fin 1)}
    (hξ : WithLp.ofLp ξ ∈ interior (dyadicCube k (dyadicWhitneyPosition s))) :
    dyadicBlockIndex (ξ 0) =
      if k < 0 then 0 else if s 0 = 0 then -(k + 1) else k + 1 := by
  obtain ⟨i, hi⟩ := mem_dyadicWhitneyShapes.mp hs
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst i
  have h := hξ
  rw [interior_dyadicCube] at h
  specialize h 0 (mem_univ _)
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hband : |ξ 0| ∈ Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    rcases hi with hi | hi <;>
      simp only [dyadicWhitneyPosition_apply, hi] at h <;> norm_num at h
    · rw [abs_of_neg (by linarith [hp] : ξ 0 < 0), zpow_add_one₀ (by norm_num)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith [hp] : 0 < ξ 0), zpow_add_one₀ (by norm_num)]
      constructor <;> linarith
  by_cases hk : k < 0
  · have hsmall : (2 : ℝ) ^ (k + 1) ≤ 1 := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show k + 1 ≤ 0 by omega)
    simp [hk, dyadicBlockIndex_of_abs_lt_one (hband.2.trans_le hsmall)]
  · have he : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_not_gt hk)
    have hb : |ξ 0| ∈ Ico ((2 : ℝ) ^ k.toNat) ((2 : ℝ) ^ (k.toNat + 1)) := by
      simpa only [← zpow_natCast, Nat.cast_add, Nat.cast_one, he] using hband
    rcases hi with hi | hi
    · have hneg : ξ 0 < 0 := by
        simp only [dyadicWhitneyPosition_apply, hi] at h
        norm_num at h
        linarith
      rw [abs_of_neg hneg] at hb
      simp only [dyadicBlockIndex_eq_neg_natCast_add_one_iff.mpr hb, hk, hi, he, ↓reduceIte]
    · have hpos : 0 < ξ 0 := by
        simp only [dyadicWhitneyPosition_apply, hi] at h
        norm_num at h
        linarith
      rw [abs_of_pos hpos] at hb
      simp only [dyadicBlockIndex_eq_natCast_add_one_iff.mpr hb, hk, hi, he, ↓reduceIte]
      norm_num

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The step symbol with coefficient `T j` on signed dyadic band `j`, including `T 0`
on the low-frequency interval. -/
def dyadicBlockSymbol (T : ℤ → X →L[ℂ] Y) (ξ : EuclideanSpace ℝ (Fin 1)) : X →L[ℂ] Y :=
  T (dyadicBlockIndex (ξ 0))

/-- Evaluation of the dyadic block symbol by its band index. -/
theorem dyadicBlockSymbol_apply (T : ℤ → X →L[ℂ] Y) (ξ : EuclideanSpace ℝ (Fin 1)) :
    dyadicBlockSymbol T ξ = T (dyadicBlockIndex (ξ 0)) := (rfl)

/-- The dyadic block symbol sends the constant Fourier mode through the zeroth coefficient. -/
@[simp]
theorem dyadicBlockSymbol_zero (T : ℤ → X →L[ℂ] Y) : dyadicBlockSymbol T 0 = T 0 := by
  simp [dyadicBlockSymbol_apply]

/-- At every lattice point the step symbol has precisely the signed dyadic block coefficient. -/
@[simp]
theorem dyadicBlockSymbol_latticePoint (T : ℤ → X →L[ℂ] Y) (k : Fin 1 → ℤ) :
    dyadicBlockSymbol T (latticePoint k) = T ((k 0).sign * (Nat.log 2 (k 0).natAbs + 1)) := by
  simp [dyadicBlockSymbol_apply]

/-- Near the displaced sample the entire operator symbol agrees with its prescribed
lattice value. The neighbourhood works for all vectors. -/
theorem dyadicBlockSymbol_eventuallyEq_smul_latticePoint (T : ℤ → X →L[ℂ] Y)
    {t : ℝ} {k : Fin 1 → ℤ} (ht : 1 < t) (hk : (t - 1) * |(k 0 : ℝ)| < 1) :
    dyadicBlockSymbol T =ᶠ[𝓝 (t • latticePoint k)]
      fun _ ↦ dyadicBlockSymbol T (latticePoint k) := by
  have hc : ContinuousAt (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ξ 0) (t • latticePoint k) :=
    by fun_prop
  have he := hc.tendsto
  simp only [PiLp.smul_apply, smul_eq_mul, latticePoint_apply] at he
  filter_upwards [he.eventually (eventually_dyadicBlockIndex_mul_intCast ht hk)] with ξ hξ
  simp only [dyadicBlockSymbol_apply, latticePoint_apply, hξ]

/-- Rademacher-bounded block coefficients give an isotropic Mihlin bound with the same
constant. This includes the coefficient of the low block and requires no completeness of
either fibre. -/
theorem mihlinBound_dyadicBlockSymbol {p : ℝ} (hp : 0 < p)
    (T : ℤ → X →L[ℂ] Y) {B : ℝ≥0} (hT : RadBound p (range T) B) :
    MihlinBound p (dyadicBlockSymbol T) B := by
  let c (k : ℤ) (s : Fin 1 → Fin 4) : ℤ :=
    if k < 0 then 0 else if s 0 = 0 then -(k + 1) else k + 1
  refine mihlinBound_of_constant_on_whitneyCubes hp (fun k s ↦ T (c k s))
    (hT.mono ?_ le_rfl) ?_
  · rintro _ ⟨k, s, _, rfl⟩
    exact mem_range_self _
  · intro k s hs ξ hξ
    rw [dyadicBlockSymbol_apply, dyadicBlockIndex_of_mem_interior_dyadicCube hs hξ]

end TauCeti
