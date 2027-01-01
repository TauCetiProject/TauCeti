/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Defs
public import TauCeti.RepresentationTheory.Compact.BohrSet.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Action
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Group.ProductBall
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.FiniteDimension.Finrank

/-!
# The measure and doubling of Bohr sets of unitary representations

Let `π i` be finitely many irreducible unitary models of a topological group `G`, of dimensions
`d i`, and put `D = ∑ i, (d i) ^ 2`. The Bohr set `TauCeti.unitaryBohrSet π ρ` behaves like a ball
in a space of real dimension at most `2 D`:

* dilating the widths by `t > 0` enlarges it to a set covered by at most `(1 + 2 t) ^ (2 D)` of
  its left translates, so doubling the widths costs a factor of at most `25 ^ D`;
* for a left-invariant probability measure and positive widths, its measure is at least
  `(∏ i, (1 + 2 / ρ i) ^ (2 * (d i) ^ 2))⁻¹`.

Both come from the isometry property `‖π (a⁻¹ * b) - 1‖ = ‖π b - π a‖` of a unitary representation
and a volume comparison in the spaces of operators on the models. No compactness of `G` is needed.
On a compact group the left-invariant probability measure is `TauCeti.haarProb G`, and the lower
bound makes the Bohr sets found inside `A A⁻¹ A A⁻¹` by Bogolyubov's argument quantitatively large.

The exponent `2 * (d i) ^ 2` is the real dimension of the space of operators on a complex model.
For real models that dimension is only `(d i) ^ 2`, and the bounds hold with room to spare.

## Main results

* `TauCeti.exists_finset_unitaryBohrSet_smul_subset`: the covering of a dilate by translates, and
  `TauCeti.exists_finset_unitaryBohrSet_two_smul_subset`, its case `t = 2`.
* `TauCeti.measure_unitaryBohrSet_smul_le`, `TauCeti.measureReal_unitaryBohrSet_two_smul_le`: the
  measure of a dilate, and the doubling bound.
* `TauCeti.inv_prod_le_measureReal_unitaryBohrSet`: the lower bound for the measure, and
  `TauCeti.inv_pow_le_measureReal_unitaryBohrSet`, its case of constant widths.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press 2006, §4.4 (size and
  doubling of Bohr sets of characters).
-/

public section

open MeasureTheory Metric Module
open scoped ENNReal Pointwise

namespace TauCeti

variable {𝕜 G ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [Fintype ι]
  {ρ : ι → ℝ}

/-- The exponent in the bounds below: the operators on a model of dimension `d` have real dimension
at most `2 * d ^ 2`. -/
private theorem finrank_real_operator_le (d : ℕ) :
    finrank ℝ (EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)) ≤ 2 * d ^ 2 := by
  rw [ContinuousLinearMap.finrank_eq_mul, ← finrank_mul_finrank ℝ 𝕜 (EuclideanSpace 𝕜 (Fin d)),
    finrank_euclideanSpace_fin, mul_left_comm, ← sq]
  exact Nat.mul_le_mul_right _ (RCLike.finrank_le_two 𝕜)

/-- **Covering a dilated Bohr set by translates.** For `t > 0`, the Bohr set with widths `t • ρ`
is covered by at most `(1 + 2 t) ^ (2 ∑ i, (dim π i) ^ 2)` left translates, by its own elements,
of the Bohr set with widths `ρ`. -/
theorem exists_finset_unitaryBohrSet_smul_subset (π : ι → IrrepModel 𝕜 G) (ρ : ι → ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∃ F : Finset G, (F : Set G) ⊆ unitaryBohrSet π (t • ρ) ∧
      (F.card : ℝ) ≤ (1 + 2 * t) ^ (2 * ∑ i, (π i).dim ^ 2) ∧
      unitaryBohrSet π (t • ρ) ⊆ F * unitaryBohrSet π ρ := by
  classical
  by_cases hρ : ∀ i, 0 ≤ ρ i
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 hρ
    have h : unitaryBohrSet π (t • ρ) = ∅ :=
      unitaryBohrSet_eq_empty_of_neg (i := i) (mul_neg_of_pos_of_neg ht (not_le.1 hi))
    exact ⟨∅, by simp, by rw [Finset.card_empty, Nat.cast_zero]; positivity, by simp [h]⟩
  -- Rescale each representation by its width, so that all the widths become `1`. Coordinates of
  -- width `0` are sent to `0`, and are handled separately at the end.
  let Φ (x : G) (i : ι) : EuclideanSpace 𝕜 (Fin (π i).dim) →L[𝕜] EuclideanSpace 𝕜 (Fin (π i).dim) :=
    (ρ i)⁻¹ • (π i).rep x
  have hdist a b i : dist (Φ a i) (Φ b i) = (ρ i)⁻¹ * ‖(π i).rep a - (π i).rep b‖ := by
    rw [← Real.norm_of_nonneg (inv_nonneg.2 (hρ i)), ← norm_smul, smul_sub, dist_eq_norm]
  have hΦ : Φ '' unitaryBohrSet π (t • ρ) ⊆ closedBall (Φ 1) t := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_closedBall.2 ((dist_pi_le_iff ht.le).2 fun i ↦ ?_)
    have hxi : ‖(π i).rep x - 1‖ ≤ t * ρ i := mem_unitaryBohrSet.1 hx i
    rw [hdist, map_one]
    obtain h | h := (hρ i).eq_or_lt
    · simp [← h, ht.le]
    · rwa [inv_mul_le_iff₀ h, mul_comm]
  have hfin i : FiniteDimensional ℝ
      (EuclideanSpace 𝕜 (Fin (π i).dim) →L[𝕜] EuclideanSpace 𝕜 (Fin (π i).dim)) :=
    ContinuousLinearMap.finiteDimensional_of_smulCommClass
  obtain ⟨N, hNsub, hNcard, hN⟩ :=
    exists_finset_subset_forall_dist_le_of_subset_closedBall hΦ ht.le one_pos
  obtain ⟨F, hF, hFinj, rfl⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ N hNsub
  refine ⟨F, hF, ?_, fun b hb ↦ ?_⟩
  · rw [Finset.card_image_of_injOn hFinj, div_one] at hNcard
    refine hNcard.trans (pow_le_pow_right₀ (by linarith) ?_)
    rw [finrank_pi_fintype, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ finrank_real_operator_le _
  · obtain ⟨_, hw, hbw⟩ := hN _ (Set.mem_image_of_mem Φ hb)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    refine Set.mem_mul.2 ⟨a, ha, a⁻¹ * b, mem_unitaryBohrSet.2 fun i ↦ ?_,
      mul_inv_cancel_left a b⟩
    rw [(π i).isUnitary.norm_map_inv_mul_sub_one]
    obtain h | h := (hρ i).eq_or_lt
    · -- At width `0` both `a` and `b` act as the identity.
      have hai : ‖(π i).rep a - 1‖ ≤ t * ρ i := mem_unitaryBohrSet.1 (hF ha) i
      have hbi : ‖(π i).rep b - 1‖ ≤ t * ρ i := mem_unitaryBohrSet.1 hb i
      rw [← h, mul_zero, norm_le_zero_iff, sub_eq_zero] at hai hbi
      simp [hai, hbi, ← h]
    · have hi := (dist_pi_le_iff zero_le_one).1 hbw i
      rwa [hdist, inv_mul_le_iff₀ h, mul_one] at hi

/-- **Covering a doubled Bohr set by translates.** The Bohr set with widths `2 • ρ` is covered by
at most `25 ^ ∑ i, (dim π i) ^ 2` left translates of the Bohr set with widths `ρ`. -/
theorem exists_finset_unitaryBohrSet_two_smul_subset (π : ι → IrrepModel 𝕜 G) (ρ : ι → ℝ) :
    ∃ F : Finset G, (F : Set G) ⊆ unitaryBohrSet π ((2 : ℝ) • ρ) ∧
      F.card ≤ 25 ^ ∑ i, (π i).dim ^ 2 ∧
      unitaryBohrSet π ((2 : ℝ) • ρ) ⊆ F * unitaryBohrSet π ρ := by
  obtain ⟨F, hF, hcard, hcov⟩ := exists_finset_unitaryBohrSet_smul_subset π ρ two_pos
  refine ⟨F, hF, ?_, hcov⟩
  rw [pow_mul] at hcard
  norm_num at hcard
  exact_mod_cast hcard

section Measure

variable [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]

/-- **The measure of a dilated Bohr set.** For `t > 0` and every left-invariant measure, dilating
the widths by `t` multiplies the measure of a Bohr set by at most
`(1 + 2 t) ^ (2 ∑ i, (dim π i) ^ 2)`. -/
theorem measure_unitaryBohrSet_smul_le (π : ι → IrrepModel 𝕜 G) (ρ : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    μ (unitaryBohrSet π (t • ρ)) ≤
      ENNReal.ofReal ((1 + 2 * t) ^ (2 * ∑ i, (π i).dim ^ 2)) * μ (unitaryBohrSet π ρ) := by
  obtain ⟨F, -, hcard, hcov⟩ := exists_finset_unitaryBohrSet_smul_subset π ρ ht
  calc μ (unitaryBohrSet π (t • ρ))
      ≤ μ (⋃ a ∈ F, a • unitaryBohrSet π ρ) :=
        measure_mono (hcov.trans_eq (Set.iUnion_smul_set _ _).symm)
    _ ≤ ∑ a ∈ F, μ (a • unitaryBohrSet π ρ) := measure_biUnion_finset_le _ _
    _ = F.card * μ (unitaryBohrSet π ρ) := by simp [measure_smul]
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard

/-- **The doubling bound for Bohr sets.** For a left-invariant measure, doubling the widths
multiplies the measure of a Bohr set by at most `25 ^ ∑ i, (dim π i) ^ 2`. If the Bohr set has
infinite measure then so does the doubled one, and both real-valued measures are `0`. -/
theorem measureReal_unitaryBohrSet_two_smul_le (π : ι → IrrepModel 𝕜 G) (ρ : ι → ℝ) :
    μ.real (unitaryBohrSet π ((2 : ℝ) • ρ)) ≤
      25 ^ (∑ i, (π i).dim ^ 2) * μ.real (unitaryBohrSet π ρ) := by
  by_cases h : μ (unitaryBohrSet π ρ) = ∞
  · -- The Bohr set is nonempty, so its widths are nonnegative and doubling them enlarges it.
    have hρ i : 0 ≤ ρ i := not_lt.1 fun hi ↦ by simp [unitaryBohrSet_eq_empty_of_neg hi] at h
    have hle : ρ ≤ (2 : ℝ) • ρ := fun i ↦ le_mul_of_one_le_left (hρ i) one_le_two
    have h₂ := measure_mono_top (unitaryBohrSet_mono (π := π) hle) h
    simp [measureReal_def, h, h₂]
  have h₁ := ENNReal.toReal_mono (by finiteness)
    (measure_unitaryBohrSet_smul_le (μ := μ) π ρ two_pos)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), pow_mul] at h₁
  norm_num at h₁
  exact h₁

variable [OpensMeasurableSpace G] [IsProbabilityMeasure μ]

/-- **The measure of a Bohr set.** For a left-invariant probability measure, such as the Haar
probability measure of a compact group, the Bohr set of finitely many models `π i` with positive
widths `ρ i` has measure at least `(∏ i, (1 + 2 / ρ i) ^ (2 * (dim π i) ^ 2))⁻¹`. -/
theorem inv_prod_le_measureReal_unitaryBohrSet (π : ι → IrrepModel 𝕜 G) (hρ : ∀ i, 0 < ρ i) :
    (∏ i, (1 + 2 / ρ i) ^ (2 * (π i).dim ^ 2))⁻¹ ≤ μ.real (unitaryBohrSet π ρ) := by
  have hone i : 1 ≤ 1 + 2 / ρ i := le_add_of_nonneg_right (div_pos two_pos (hρ i)).le
  have hpos i (n : ℕ) : 0 < (1 + 2 / ρ i) ^ n := pow_pos (one_pos.trans_le (hone i)) n
  have hfin i : FiniteDimensional ℝ
      (EuclideanSpace 𝕜 (Fin (π i).dim) →L[𝕜] EuclideanSpace 𝕜 (Fin (π i).dim)) :=
    ContinuousLinearMap.finiteDimensional_of_smulCommClass
  have key := measure_univ_le_prod_mul_measure_of_forall_dist_le_of_inv_mul_mem μ
    (f := fun i x ↦ (π i).rep x) (c := 0) (r := fun _ ↦ 1) (B := unitaryBohrSet π ρ)
    (fun i ↦ (π i).continuous_rep.measurable)
    (fun i x ↦ mem_closedBall_zero_iff.2 ((π i).isUnitary.norm_le_one x)) hρ
    fun a b hab ↦ mem_unitaryBohrSet.2 fun i ↦ by
      rw [(π i).isUnitary.norm_map_inv_mul_sub_one, ← dist_eq_norm, dist_comm]
      exact hab i
  simp only [mul_one] at key
  rw [measure_univ, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hpos i _).le,
    ← ofReal_measureReal, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (hpos i _).le),
    ENNReal.one_le_ofReal] at key
  rw [inv_le_iff_one_le_mul₀' (Finset.prod_pos fun i _ ↦ hpos i _)]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  gcongr with i
  · exact fun i _ ↦ (hpos i _).le
  · exact hone i
  · exact finrank_real_operator_le _

/-- **The measure of a Bohr set of constant width.** For a left-invariant probability measure, the
Bohr set of finitely many models `π i` with width `r > 0` has measure at least
`(1 + 2 / r) ^ (-2 ∑ i, (dim π i) ^ 2)`. -/
theorem inv_pow_le_measureReal_unitaryBohrSet (π : ι → IrrepModel 𝕜 G) {r : ℝ} (hr : 0 < r) :
    ((1 + 2 / r) ^ (2 * ∑ i, (π i).dim ^ 2))⁻¹ ≤ μ.real (unitaryBohrSet π fun _ ↦ r) := by
  simpa only [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum] using
    inv_prod_le_measureReal_unitaryBohrSet (μ := μ) (ρ := fun _ ↦ r) π fun _ ↦ hr

end Measure

end TauCeti
