/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Circle.BinaryExpansion.Haar
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Random dyadic grids on the line

A sequence of binary digits indexed by the integers determines a nested grid at every
scale `2 ^ k`. The offset at scale `k` reads the digits strictly below `k`; increasing
`k` adds exactly one new digit times `2 ^ k`. Every parent cell is the disjoint union
of its two children, and each generation partitions the whole real line.

Under the product law of independent fair digits, the normalized offset is uniform
on `[0, 1)`. Thus averaging a function of one generation's offset is integration over
one cell with normalized Lebesgue measure. The same exceptional null set suffices
for the offsets at every integer scale to lie in their half-open cells.

These grids provide the translation parameters for averaging dyadic Haar shifts.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace TauCeti

/-- The probability law of independent fair binary digits indexed by all integer scales. -/
abbrev randomDyadicGridLaw : Measure (ℤ → Fin 2) :=
  Measure.infinitePi fun _ : ℤ ↦ (uniformOn univ : Measure (Fin 2))

/-- The offset of a dyadic grid at scale `2 ^ k`, using only digits strictly below `k`. -/
def randomDyadicOffset (ω : ℤ → Fin 2) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ k * Real.ofDigits (fun n : ℕ ↦ ω (k - 1 - n))

/-- The binary expansion formula for the offset. -/
theorem randomDyadicOffset_def (ω : ℤ → Fin 2) (k : ℤ) :
    randomDyadicOffset ω k = (2 : ℝ) ^ k * Real.ofDigits (fun n : ℕ ↦ ω (k - 1 - n)) :=
  (rfl)

/-- The offset is a continuous function of the digits in their product topology. -/
@[fun_prop]
theorem continuous_randomDyadicOffset (k : ℤ) : Continuous (fun ω ↦ randomDyadicOffset ω k) := by
  simp only [randomDyadicOffset_def]
  exact continuous_const.mul (Real.continuous_ofDigits.comp (continuous_pi fun _ ↦
    continuous_apply _))

/-- The deterministic offset always lies in the closed cell, allowing the all-ones expansion. -/
theorem randomDyadicOffset_mem_Icc (ω : ℤ → Fin 2) (k : ℤ) :
    randomDyadicOffset ω k ∈ Icc 0 ((2 : ℝ) ^ k) := by
  rw [randomDyadicOffset_def]
  exact ⟨mul_nonneg (by positivity) (Real.ofDigits_nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)⟩

/-- The next offset adds the newly exposed binary digit at the current scale. -/
theorem randomDyadicOffset_add_one (ω : ℤ → Fin 2) (k : ℤ) :
    randomDyadicOffset ω (k + 1) = randomDyadicOffset ω k + (2 : ℝ) ^ k * (ω k : ℕ) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun n : ℕ ↦ ω (k - n)) 1
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, Nat.cast_ofNat,
    pow_one, Nat.cast_zero, sub_zero] at h
  have htail : (fun i : ℕ ↦ ω (k - (i + 1 : ℕ))) = fun i : ℕ ↦ ω (k - 1 - i) := by
    funext i
    exact congrArg ω (by push_cast; ring)
  rw [htail] at h
  simp only [randomDyadicOffset_def, add_sub_cancel_right, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_one]
  rw [h]
  ring

/-- A family of offsets in the closed cells satisfying the binary digit recursion is uniquely
determined by its digits: it agrees with `randomDyadicOffset` at every integer scale. -/
theorem eq_randomDyadicOffset_of_add_one (a : ℤ → ℝ) (ω : ℤ → Fin 2)
    (ha : ∀ k, a k ∈ Icc 0 ((2 : ℝ) ^ k))
    (hstep : ∀ k, a (k + 1) = a k + (2 : ℝ) ^ k * (ω k : ℕ)) (k : ℤ) :
    a k = randomDyadicOffset ω k := by
  have hdiff (n : ℕ) :
      a k - randomDyadicOffset ω k = a (k - n) - randomDyadicOffset ω (k - n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hstep (k - (n + 1 : ℕ))
      have h' := randomDyadicOffset_add_one ω (k - (n + 1 : ℕ))
      have he : k - (n + 1 : ℕ) + 1 = k - n := by omega
      rw [he] at h h'
      rw [ih, h, h']
      ring
  have hbound (n : ℕ) : |a k - randomDyadicOffset ω k| ≤
      (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ n := by
    rw [hdiff n]
    have hb := abs_sub_le_of_le_of_le (ha (k - n)).1 (ha (k - n)).2
      (randomDyadicOffset_mem_Icc ω (k - n)).1 (randomDyadicOffset_mem_Icc ω (k - n)).2
    simpa only [sub_zero, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      div_eq_mul_inv, inv_pow] using hb
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul ((2 : ℝ) ^ k)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hlim (.of_forall hbound)))

/-- The grids are nested: a coarser offset differs from a finer one by a natural multiple of
the finer cell length. -/
theorem exists_randomDyadicOffset_add_natCast (ω : ℤ → Fin 2) (k : ℤ) (ℓ : ℕ) :
    ∃ M : ℕ, randomDyadicOffset ω (k + ℓ) = randomDyadicOffset ω k + (2 : ℝ) ^ k * M := by
  induction ℓ with
  | zero => exact ⟨0, by simp⟩
  | succ ℓ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M + 2 ^ ℓ * (ω (k + ℓ) : ℕ), ?_⟩
    rw [Nat.cast_succ, ← add_assoc, randomDyadicOffset_add_one, hM,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    push_cast
    ring

/-- The cell with index `j` in the generation of length `2 ^ k`. -/
def randomDyadicCell (ω : ℤ → Fin 2) (k j : ℤ) : Set ℝ :=
  Ico (randomDyadicOffset ω k + (2 : ℝ) ^ k * j)
    (randomDyadicOffset ω k + (2 : ℝ) ^ k * (j + 1))

/-- A random dyadic cell is the half-open interval between its consecutive grid points. -/
theorem randomDyadicCell_def (ω : ℤ → Fin 2) (k j : ℤ) :
    randomDyadicCell ω k j =
      Ico (randomDyadicOffset ω k + (2 : ℝ) ^ k * j)
        (randomDyadicOffset ω k + (2 : ℝ) ^ k * (j + 1)) := (rfl)

/-- Membership in a random dyadic cell is membership in the corresponding half-open interval. -/
@[simp]
theorem mem_randomDyadicCell (ω : ℤ → Fin 2) (k j : ℤ) (x : ℝ) :
    x ∈ randomDyadicCell ω k j ↔
      randomDyadicOffset ω k + (2 : ℝ) ^ k * j ≤ x ∧
        x < randomDyadicOffset ω k + (2 : ℝ) ^ k * (j + 1) := (Iff.rfl)

/-- Every generation covers the whole line. -/
theorem iUnion_randomDyadicCell (ω : ℤ → Fin 2) (k : ℤ) :
    ⋃ j : ℤ, randomDyadicCell ω k j = univ := by
  simpa only [randomDyadicCell, zsmul_eq_mul, mul_comm, Int.cast_add, Int.cast_one] using
    iUnion_Ico_add_zsmul (by positivity : 0 < (2 : ℝ) ^ k) (randomDyadicOffset ω k)

/-- Distinct cells in the same generation are disjoint, including their half-open endpoints. -/
theorem pairwise_disjoint_randomDyadicCell (ω : ℤ → Fin 2) (k : ℤ) :
    Pairwise (fun i j ↦ Disjoint (randomDyadicCell ω k i) (randomDyadicCell ω k j)) := by
  simpa only [randomDyadicCell, zsmul_eq_mul, mul_comm, Int.cast_add, Int.cast_one] using
    pairwise_disjoint_Ico_add_zsmul (randomDyadicOffset ω k) ((2 : ℝ) ^ k)

/-- A parent is exactly the union of the two consecutive cells selected by the new digit.
Disjointness of these children follows from `pairwise_disjoint_randomDyadicCell`. -/
theorem randomDyadicCell_add_one (ω : ℤ → Fin 2) (k j : ℤ) :
    randomDyadicCell ω (k + 1) j =
      randomDyadicCell ω k (2 * j + (ω k : ℕ)) ∪
        randomDyadicCell ω k (2 * j + (ω k : ℕ) + 1) := by
  simp only [randomDyadicCell, randomDyadicOffset_add_one,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_one]
  have hpos : 0 < (2 : ℝ) ^ k := by positivity
  convert (Ico_union_Ico_eq_Ico
    (a := randomDyadicOffset ω k + (2 : ℝ) ^ k * (2 * j + (ω k : ℕ)))
    (b := randomDyadicOffset ω k + (2 : ℝ) ^ k * (2 * j + (ω k : ℕ) + 1))
    (c := randomDyadicOffset ω k + (2 : ℝ) ^ k * (2 * j + (ω k : ℕ) + 2))
    (by linarith) (by linarith)).symm using 1 <;> ring_nf

/-- At every generation the normalized offset has uniform law on the unit cell. -/
theorem measurePreserving_normalized_randomDyadicOffset (k : ℤ) :
    MeasurePreserving (fun ω ↦ randomDyadicOffset ω k / (2 : ℝ) ^ k)
      randomDyadicGridLaw (volume.restrict (Ico 0 1)) := by
  have htail : MeasurePreserving (fun ω n ↦ ω (k - 1 - (n : ℕ)))
      randomDyadicGridLaw fairDigits := by
    refine ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj ?_⟩
    intro i j hij
    have heq : (i : ℤ) = (j : ℤ) := by linarith
    exact_mod_cast heq
  convert measurePreserving_ofDigits.comp htail using 1
  ext ω
  simp [randomDyadicOffset_def, zpow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]

/-- The offset has normalized Lebesgue law on a cell of length `2 ^ k`. -/
@[simp]
theorem map_randomDyadicOffset (k : ℤ) :
    randomDyadicGridLaw.map (fun ω ↦ randomDyadicOffset ω k) =
      ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) • (volume.restrict (Ico 0 ((2 : ℝ) ^ k))) := by
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hpre : (fun x : ℝ ↦ (2 : ℝ) ^ k * x) ⁻¹' Ico 0 ((2 : ℝ) ^ k) = Ico 0 1 := by
    rw [preimage_const_mul_Ico₀ _ _ hp]
    simp [hp.ne']
  calc
    _ = (volume.restrict (Ico (0 : ℝ) 1)).map (fun x ↦ (2 : ℝ) ^ k * x) := by
      rw [← (measurePreserving_normalized_randomDyadicOffset k).map_eq,
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext ω
      simp only [Function.comp_apply]
      field_simp [hp.ne']
    _ = _ := by
      rw [← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ico,
        Real.map_volume_mul_left hp.ne', Measure.restrict_smul, abs_of_pos (inv_pos.mpr hp)]

/-- Averaging any Bochner measurable function of a generation's offset is its normalized
Lebesgue integral over one cell. No integrability assumption is needed for this identity. -/
theorem integral_randomDyadicOffset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℤ) {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Ico 0 ((2 : ℝ) ^ k)))) :
    (∫ ω, f (randomDyadicOffset ω k) ∂randomDyadicGridLaw) =
      ((2 : ℝ) ^ k)⁻¹ • ∫ x in Ico 0 ((2 : ℝ) ^ k), f x := by
  have hm : AEStronglyMeasurable f
      (randomDyadicGridLaw.map (fun ω ↦ randomDyadicOffset ω k)) := by
    rw [map_randomDyadicOffset]
    exact hf.smul_measure _
  have h := (integral_map (continuous_randomDyadicOffset k).measurable.aemeasurable hm).symm
  rw [map_randomDyadicOffset, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- Almost surely, simultaneously at every integer scale, the offset belongs to the half-open
cell. Exceptional binary expansions therefore cause no ambiguity in offset averages. -/
theorem ae_randomDyadicOffset_mem_Ico : ∀ᵐ ω ∂randomDyadicGridLaw,
    ∀ k : ℤ, randomDyadicOffset ω k ∈ Ico 0 ((2 : ℝ) ^ k) := by
  refine ae_all_iff.2 fun k ↦ ?_
  have h := (measurePreserving_normalized_randomDyadicOffset k).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ico)
  filter_upwards [h] with ω hω
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  exact ⟨by simpa using (le_div_iff₀ hp).1 hω.1, (div_lt_one hp).1 hω.2⟩

end TauCeti
