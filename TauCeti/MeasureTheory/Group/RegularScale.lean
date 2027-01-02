/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Calculus.Monotone.RegularScale
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regular scales of a family of sets in a group

Let `S t`, for `t : ℝ`, be an increasing family of subsets of a group with `S s * S t ⊆ S (s + t)`
for `s, t ≥ 0`. Examples are the balls about `1` for a left-invariant metric, and the dilates of a
Bohr set. Let `μ` be a measure on the group. If the sets `S t` have finite measure, and this measure
doubles in a controlled way, then Bourgain's theorem `MonotoneOn.exists_isRegularScale` gives scales
`ρ` at which `t ↦ μ.real (S t)` is regular. At such a scale `S ρ` behaves like a subgroup, up to
small errors, with respect to the much smaller set `S (κ * ρ)`. This is what makes
Fourier analysis relative to a Bohr set possible.

## Main results

* `MonotoneOn.exists_isRegularScale_measureReal`: if `μ.real (S c) ≤ 25 ^ d * μ.real (S (c / 2))`,
  then some `ρ ∈ [c / 2, c]` is regular with constant `200 * max 1 d`. The constant `25 ^ d` is the
  doubling constant of a Bohr set of rank `d`.
* `TauCeti.IsRegularScale.measureReal_symmDiff_smul_le`: if `K ≥ 1` and `K * κ ≤ 1`,
  then translating `S ρ` by an element `y` with `y, y⁻¹ ∈ S (κ * ρ)` changes it by at most the
  proportion `2 * K * κ` of its measure. The measure need not be invariant.
* `TauCeti.IsRegularScale.measure_mul_le_of_subset_left` and
  `TauCeti.IsRegularScale.measure_mul_le_of_subset_right`: a subset `X` of `S ρ` of relative density
  at least `τ` has small doubling relative to `S (κ * ρ)`, with constant `2 / τ`. The density of `X`
  in the whole group does not matter.

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), 968–984.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655, Section 5.
* OpenAI, [openai/math](https://github.com/openai/math) at commit `adc7f124` (Apache-2.0): the
  constant `200 * max 1 d` is the one of its theorem on regular Bohr sets of rank `d` in `ℤ/N`,
  which also has the resulting bound `400 * max 1 d * κ` for translations.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise symmDiff

/-- **Bourgain's theorem on regular scales**, for the measures of a family of sets `S t` that is
increasing for `t ∈ [c / 2, c]`, where `c ≥ 0`. If `S c` has finite measure, at most `25 ^ d` times
the measure of `S (c / 2)`, then some `ρ ∈ [c / 2, c]` is a regular scale for `t ↦ μ.real (S t)`,
with constant `200 * max 1 d`. -/
theorem MonotoneOn.exists_isRegularScale_measureReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : ℝ → Set α} {c : ℝ} {d : ℕ} (hS : MonotoneOn S (Icc (c / 2) c))
    (hc : 0 ≤ c) (hfin : μ (S c) ≠ ∞) (hd : μ.real (S c) ≤ 25 ^ d * μ.real (S (c / 2))) :
    ∃ ρ ∈ Icc (c / 2) c, TauCeti.IsRegularScale (fun t ↦ μ.real (S t)) (200 * max 1 (d : ℝ)) ρ := by
  have hright : c ∈ Icc (c / 2) c := right_mem_Icc.2 (half_le_self hc)
  have hmono : MonotoneOn (fun t ↦ μ.real (S t)) (Icc (c / 2) c) := fun s hs t ht hst ↦
    measureReal_mono (hS hs ht hst) (measure_ne_top_of_subset (hS ht hright ht.2) hfin)
  refine hmono.exists_isRegularScale hc (by linarith [le_max_left 1 (d : ℝ)]) (hd.trans ?_)
  have h25 : (25 : ℝ) ≤ Real.exp 4 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (25 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  gcongr
  calc (25 : ℝ) ^ d ≤ Real.exp 4 ^ d := by gcongr
    _ = Real.exp (d * 4) := (Real.exp_natCast_mul d 4).symm
    _ ≤ Real.exp (200 * max 1 (d : ℝ) / 50) :=
      Real.exp_le_exp.2 (by linarith [le_max_right 1 (d : ℝ)])

namespace TauCeti.IsRegularScale

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {S : ℝ → Set G} {K κ ρ τ : ℝ}

/-- **Almost invariance at a regular scale.** Let `S` be a family of sets, increasing for `t ≥ 0`,
with `S s * S t ⊆ S (s + t)` for `s, t ≥ 0`. Let `ρ ≥ 0` be a regular scale for its measures, with
constant `K ≥ 1`, and let `κ ≥ 0` with `K * κ ≤ 1`. Suppose that `S ((1 + κ) * ρ)` has finite
measure, and that `S ρ` and `S ((1 - κ) * ρ)` are null-measurable. If `y` and `y⁻¹` lie in
`S (κ * ρ)`, then the symmetric difference of `S ρ` and `y • S ρ` has measure at most `2 * K * κ`
times the measure of `S ρ`. -/
@[to_additive
  /-- **Almost invariance at a regular scale.** Let `S` be a family of sets, increasing for
  `t ≥ 0`, with `S s + S t ⊆ S (s + t)` for `s, t ≥ 0`. Let `ρ ≥ 0` be a regular scale for its
  measures, with constant `K ≥ 1`, and let `κ ≥ 0` with `K * κ ≤ 1`. Suppose that `S ((1 + κ) * ρ)`
  has finite measure, and that `S ρ` and `S ((1 - κ) * ρ)` are null-measurable. If `y` and `-y` lie
  in `S (κ * ρ)`, then the symmetric difference of `S ρ` and `y +ᵥ S ρ` has measure at most
  `2 * K * κ` times the measure of `S ρ`. -/]
theorem measureReal_symmDiff_smul_le [Group G]
    (h : IsRegularScale (fun t ↦ μ.real (S t)) K ρ) (hS : MonotoneOn S (Ici 0))
    (hmul : ∀ s t, 0 ≤ s → 0 ≤ t → S s * S t ⊆ S (s + t))
    (hmeas : NullMeasurableSet (S ρ) μ) (hmeas' : NullMeasurableSet (S ((1 - κ) * ρ)) μ)
    (hfin : μ (S ((1 + κ) * ρ)) ≠ ∞)
    (hK : 1 ≤ K) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hKκ : K * κ ≤ 1) {y : G}
    (hy : y ∈ S (κ * ρ)) (hy' : y⁻¹ ∈ S (κ * ρ)) :
    μ.real (S ρ ∆ (y • S ρ)) ≤ 2 * (K * κ) * μ.real (S ρ) := by
  have hκ₁ : κ ≤ 1 := by nlinarith
  have hκρ : 0 ≤ κ * ρ := mul_nonneg hκ hρ
  have hinner : 0 ≤ (1 - κ) * ρ := mul_nonneg (by linarith) hρ
  have hle : (1 - κ) * ρ ≤ ρ := by linarith
  have hge : ρ ≤ (1 + κ) * ρ := by linarith
  -- The translate `y • S ρ` lies between `S ((1 - κ) * ρ)` and `S ((1 + κ) * ρ)`.
  have hsub : S ((1 - κ) * ρ) ⊆ y • S ρ := fun z hz ↦ by
    rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
    have hz' := hmul _ _ hκρ hinner (mul_mem_mul hy' hz)
    rwa [show κ * ρ + (1 - κ) * ρ = ρ by ring] at hz'
  have hsup : y • S ρ ⊆ S ((1 + κ) * ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [smul_eq_mul]
    have hz' := hmul _ _ hκρ hρ (mul_mem_mul hy hz)
    rwa [show κ * ρ + ρ = (1 + κ) * ρ by ring] at hz'
  have hinS : S ((1 - κ) * ρ) ⊆ S ρ := hS hinner hρ hle
  have houtS : S ρ ⊆ S ((1 + κ) * ρ) := hS hρ (hρ.trans hge) hge
  have hfinρ : μ (S ρ) ≠ ∞ := measure_ne_top_of_subset houtS hfin
  have hdiff {A B : Set G} (hAB : A ⊆ B) (hA : NullMeasurableSet A μ) (hB : μ B ≠ ∞) :
      μ.real (B \ A) = μ.real B - μ.real A := by
    rw [measureReal_def, measure_sdiff hAB hA (measure_ne_top_of_subset hAB hB),
      ENNReal.toReal_sub_of_le (measure_mono hAB) hB, measureReal_def, measureReal_def]
  have hin : μ.real (S ρ \ S ((1 - κ) * ρ)) ≤ K * κ * μ.real (S ρ) := by
    rw [hdiff hinS hmeas' hfinρ]
    linarith [h.le_apply_one_sub_mul hκ hKκ]
  have hout : μ.real (S ((1 + κ) * ρ) \ S ρ) ≤ K * κ * μ.real (S ρ) := by
    rw [hdiff houtS hmeas hfin]
    linarith [h.apply_one_add_mul_le hκ hKκ]
  calc μ.real (S ρ ∆ (y • S ρ))
      ≤ μ.real ((S ρ \ S ((1 - κ) * ρ)) ∪ (S ((1 + κ) * ρ) \ S ρ)) := by
        rw [Set.symmDiff_def]
        exact measureReal_mono (union_subset_union (sdiff_subset_sdiff_right hsub)
          (sdiff_subset_sdiff_left hsup)) (measure_union_ne_top
            (measure_ne_top_of_subset sdiff_subset hfinρ)
            (measure_ne_top_of_subset sdiff_subset hfin))
    _ ≤ K * κ * μ.real (S ρ) + K * κ * μ.real (S ρ) :=
        (measureReal_union_le _ _).trans (add_le_add hin hout)
    _ = 2 * (K * κ) * μ.real (S ρ) := by ring

/-- Let `S` be a family of sets, and let `ρ` be a regular scale for its measures, with constant `K`.
If `κ ≥ 0` and `K * κ ≤ 1`, and the slightly larger set `S ((1 + κ) * ρ)` has finite measure, then
its measure is at most `2 / τ` times the measure of any set `X` whose measure is at least `τ > 0`
times the measure of `S ρ`. -/
theorem measure_one_add_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : ℝ → Set α}
    (h : IsRegularScale (fun t ↦ μ.real (S t)) K ρ) (hfin : μ (S ((1 + κ) * ρ)) ≠ ∞)
    (hκ : 0 ≤ κ) (hKκ : K * κ ≤ 1) (hτ : 0 < τ) {X : Set α}
    (hX : ENNReal.ofReal τ * μ (S ρ) ≤ μ X) :
    μ (S ((1 + κ) * ρ)) ≤ ENNReal.ofReal (2 / τ) * μ X := by
  have h2 : μ.real (S ((1 + κ) * ρ)) ≤ 2 * μ.real (S ρ) :=
    (h.apply_one_add_mul_le hκ hKκ).trans (by gcongr; linarith)
  calc μ (S ((1 + κ) * ρ)) ≤ ENNReal.ofReal 2 * μ (S ρ) := by
        rw [← ofReal_measureReal hfin]
        refine (ENNReal.ofReal_le_ofReal h2).trans ?_
        rw [ENNReal.ofReal_mul zero_le_two, measureReal_def]
        gcongr
        exact ENNReal.ofReal_toReal_le
    _ = ENNReal.ofReal (2 / τ) * (ENNReal.ofReal τ * μ (S ρ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hτ.ne']
    _ ≤ ENNReal.ofReal (2 / τ) * μ X := by gcongr

/-- **Relative doubling at a regular scale.** Let `S` be a family of sets with
`S s * S t ⊆ S (s + t)` for `s, t ≥ 0`, and let `ρ ≥ 0` be a regular scale for its measures, with
constant `K`. Let `κ ≥ 0` with `K * κ ≤ 1`, and suppose that `S ((1 + κ) * ρ)` has finite measure.
Let `X ⊆ S ρ` have relative density at least `τ > 0`, and let `Y ⊆ S (κ * ρ)`. Then the measure of
`X * Y` is at most `2 / τ` times the measure of `X`. -/
@[to_additive
  /-- **Relative doubling at a regular scale.** Let `S` be a family of sets with
  `S s + S t ⊆ S (s + t)` for `s, t ≥ 0`, and let `ρ ≥ 0` be a regular scale for its measures, with
  constant `K`. Let `κ ≥ 0` with `K * κ ≤ 1`, and suppose that `S ((1 + κ) * ρ)` has finite measure.
  Let `X ⊆ S ρ` have relative density at least `τ > 0`, and let `Y ⊆ S (κ * ρ)`. Then the measure of
  `X + Y` is at most `2 / τ` times the measure of `X`. -/]
theorem measure_mul_le_of_subset_left [Mul G]
    (h : IsRegularScale (fun t ↦ μ.real (S t)) K ρ)
    (hmul : ∀ s t, 0 ≤ s → 0 ≤ t → S s * S t ⊆ S (s + t)) (hfin : μ (S ((1 + κ) * ρ)) ≠ ∞)
    (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hKκ : K * κ ≤ 1) (hτ : 0 < τ) {X Y : Set G} (hXS : X ⊆ S ρ)
    (hX : ENNReal.ofReal τ * μ (S ρ) ≤ μ X) (hY : Y ⊆ S (κ * ρ)) :
    μ (X * Y) ≤ ENNReal.ofReal (2 / τ) * μ X := by
  refine (measure_mono ?_).trans (h.measure_one_add_mul_le hfin hκ hKκ hτ hX)
  rw [show (1 + κ) * ρ = ρ + κ * ρ by ring]
  exact (mul_subset_mul hXS hY).trans (hmul _ _ hρ (mul_nonneg hκ hρ))

/-- **Relative doubling at a regular scale.** Let `S` be a family of sets with
`S s * S t ⊆ S (s + t)` for `s, t ≥ 0`, and let `ρ ≥ 0` be a regular scale for its measures, with
constant `K`. Let `κ ≥ 0` with `K * κ ≤ 1`, and suppose that `S ((1 + κ) * ρ)` has finite measure.
Let `X ⊆ S ρ` have relative density at least `τ > 0`, and let `Y ⊆ S (κ * ρ)`. Then the measure of
`Y * X` is at most `2 / τ` times the measure of `X`. -/
@[to_additive
  /-- **Relative doubling at a regular scale.** Let `S` be a family of sets with
  `S s + S t ⊆ S (s + t)` for `s, t ≥ 0`, and let `ρ ≥ 0` be a regular scale for its measures, with
  constant `K`. Let `κ ≥ 0` with `K * κ ≤ 1`, and suppose that `S ((1 + κ) * ρ)` has finite measure.
  Let `X ⊆ S ρ` have relative density at least `τ > 0`, and let `Y ⊆ S (κ * ρ)`. Then the measure of
  `Y + X` is at most `2 / τ` times the measure of `X`. -/]
theorem measure_mul_le_of_subset_right [Mul G]
    (h : IsRegularScale (fun t ↦ μ.real (S t)) K ρ)
    (hmul : ∀ s t, 0 ≤ s → 0 ≤ t → S s * S t ⊆ S (s + t)) (hfin : μ (S ((1 + κ) * ρ)) ≠ ∞)
    (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hKκ : K * κ ≤ 1) (hτ : 0 < τ) {X Y : Set G} (hXS : X ⊆ S ρ)
    (hX : ENNReal.ofReal τ * μ (S ρ) ≤ μ X) (hY : Y ⊆ S (κ * ρ)) :
    μ (Y * X) ≤ ENNReal.ofReal (2 / τ) * μ X := by
  refine (measure_mono ?_).trans (h.measure_one_add_mul_le hfin hκ hKκ hτ hX)
  rw [show (1 + κ) * ρ = κ * ρ + ρ by ring]
  exact (mul_subset_mul hY hXS).trans (hmul _ _ (mul_nonneg hκ hρ) hρ)

end TauCeti.IsRegularScale
