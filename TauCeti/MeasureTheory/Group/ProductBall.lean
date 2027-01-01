/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volume comparison for finitely many bounded maps on a group

Let `f i : G → E i` be finitely many measurable maps from a group with a left-invariant measure
`μ` to finite-dimensional normed spaces, with `f i` taking values in a closed ball of radius `r i`.
If a set `B ⊆ G` contains `a⁻¹ * b` whenever `f i a` and `f i b` are within `ρ i` of each other for
every `i`, then
`μ G ≤ (∏ i, (1 + 2 r i / ρ i) ^ dim (E i)) * μ B`.

The radii `r i` and the scales `ρ i` may depend on `i`, and each factor of the bound only sees its
own ratio `r i / ρ i`. The typical `B` is the set where finitely many representations of `G` are
within `ρ i` of the identity, and the inequality bounds its measure from below.

The proof compares volumes in `∏ i, E i` by Fubini's theorem. The products of balls of radii
`ρ i / 2` around the points `(f i x)ᵢ` lie in the product of the balls of radii `r i + ρ i / 2`,
while the `x` whose product of balls contains a given point lie in a single left translate of `B`.

## Main results

* `MeasureTheory.measure_univ_le_prod_mul_measure_of_forall_dist_le_of_inv_mul_mem`: the inequality
  above, and its additive form
  `MeasureTheory.measure_univ_le_prod_mul_measure_of_forall_dist_le_of_neg_add_mem`.

## References

* T. Tao and V. Vu, *Additive Combinatorics*, Cambridge University Press 2006, §4.4
  (size bounds for Bohr sets of characters).
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal Pointwise

namespace MeasureTheory

/-- **Volume comparison for bounded maps on a group.** Let `f i : G → E i` be finitely many
measurable maps to finite-dimensional real normed spaces, with values in closed balls of radii
`r i`, and let `ρ i > 0`. If `B` contains `a⁻¹ * b` whenever `dist (f i a) (f i b) ≤ ρ i` for every
`i`, then `μ G ≤ (∏ i, (1 + 2 r i / ρ i) ^ dim (E i)) * μ B` for every left-invariant `μ`. -/
@[to_additive measure_univ_le_prod_mul_measure_of_forall_dist_le_of_neg_add_mem
/-- **Volume comparison for bounded maps on an additive group.** Let `f i : G → E i`
be finitely many measurable maps to finite-dimensional real normed spaces, with values in closed
balls of radii `r i`, and let `ρ i > 0`. If `B` contains `-a + b` whenever
`dist (f i a) (f i b) ≤ ρ i` for every `i`, then
`μ G ≤ (∏ i, (1 + 2 r i / ρ i) ^ dim (E i)) * μ B` for every left-invariant `μ`. -/]
theorem measure_univ_le_prod_mul_measure_of_forall_dist_le_of_inv_mul_mem
    {G ι : Type*} {E : ι → Type*}
    [Fintype ι] [Group G] [MeasurableSpace G] [MeasurableMul G]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] {f : ∀ i, G → E i}
    (hf : ∀ i, Measurable (f i)) {c : ∀ i, E i} {r ρ : ι → ℝ}
    (hfr : ∀ i x, f i x ∈ closedBall (c i) (r i)) (hρ : ∀ i, 0 < ρ i) {B : Set G}
    (hB : ∀ a b, (∀ i, dist (f i a) (f i b) ≤ ρ i) → a⁻¹ * b ∈ B) :
    μ univ ≤ (∏ i, ENNReal.ofReal ((1 + 2 * r i / ρ i) ^ finrank ℝ (E i))) * μ B := by
  have hr i : 0 ≤ r i := dist_nonneg.trans (mem_closedBall.1 (hfr i 1))
  have hE i : ProperSpace (E i) := FiniteDimensional.proper_real (E i)
  let ν : Measure (∀ i, E i) := Measure.pi fun _ ↦ Measure.addHaar
  -- `v ∈ P x` means that `v i` is within `ρ i / 2` of `f i x` for every `i`.
  let P (x : G) : Set (∀ i, E i) := univ.pi fun i ↦ closedBall (f i x) (ρ i / 2)
  let Q : Set (∀ i, E i) := univ.pi fun i ↦ closedBall (c i) (r i + ρ i / 2)
  have hQ : MeasurableSet Q := .univ_pi fun _ ↦ measurableSet_closedBall
  have hPm : MeasurableSet {p : G × ∀ i, E i | p.2 ∈ P p.1} := by
    simp only [P, mem_univ_pi, mem_closedBall, ofPred_forall]
    exact .iInter fun i ↦ measurableSet_le (((measurable_pi_apply i).comp measurable_snd).dist
      ((hf i).comp measurable_fst)) measurable_const
  -- All the `P x` have the same volume `m`, and `Q` has volume at most the constant times `m`.
  set m : ℝ≥0∞ := ∏ i, Measure.addHaar (closedBall (0 : E i) (ρ i / 2)) with hm
  have hP x : ν (P x) = m := by
    simp only [ν, P, hm, Measure.pi_pi, Measure.addHaar_closedBall_center]
  have hQm : ν Q = (∏ i, ENNReal.ofReal ((1 + 2 * r i / ρ i) ^ finrank ℝ (E i))) * m := by
    simp only [ν, Q, hm, Measure.pi_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hρi := hρ i
    rw [← Measure.addHaar_closedBall_mul _ (c i) (by have := hr i; positivity) (by positivity)]
    congr 2
    field_simp
    ring
  have hm₀ : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
    (measure_closedBall_pos _ _ (half_pos (hρ i))).ne'
  have hm₁ : m ≠ ∞ := ENNReal.prod_ne_top fun i _ ↦ measure_closedBall_lt_top.ne
  -- The `x` with `v ∈ P x` lie in one left translate of `B`, and there are none for `v ∉ Q`.
  have hfib v : μ {x | v ∈ P x} ≤ Q.indicator (fun _ ↦ μ B) v := by
    obtain h | ⟨a, ha⟩ := {x | v ∈ P x}.eq_empty_or_nonempty
    · simp [h]
    have hvQ : v ∈ Q := fun i hi ↦ by
      have h₁ := mem_closedBall.1 (ha i hi)
      have h₂ := mem_closedBall.1 (hfr i a)
      exact mem_closedBall.2 (by linarith [dist_triangle (v i) (f i a) (c i)])
    rw [indicator_of_mem hvQ, ← measure_smul μ a B]
    refine measure_mono fun b hb ↦ mem_smul_set_iff_inv_smul_mem.2 (hB a b fun i ↦ ?_)
    have h₁ := mem_closedBall.1 (ha i trivial)
    have h₂ := mem_closedBall.1 (hb i trivial)
    linarith [dist_triangle_left (f i a) (f i b) (v i)]
  refine (ENNReal.mul_le_mul_iff_left hm₀ hm₁).1 ?_
  calc μ univ * m = ∫⁻ x, ν (P x) ∂μ := by simp only [hP, lintegral_const, mul_comm]
    _ = ∫⁻ v, μ {x | v ∈ P x} ∂ν :=
        (Measure.prod_apply hPm).symm.trans (Measure.prod_apply_symm hPm)
    _ ≤ ∫⁻ v, Q.indicator (fun _ ↦ μ B) v ∂ν := lintegral_mono hfib
    _ = _ := by rw [lintegral_indicator_const hQ, hQm]; ring

end MeasureTheory
