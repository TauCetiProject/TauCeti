/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.MeshLabel
public import TauCeti.MeasureTheory.Measure.Lebesgue.MeshShift
public import TauCeti.Dynamics.Ergodic.ReturnTime.Depth
public import TauCeti.Dynamics.Ergodic.Action.ExpandingAction
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Dynamics.Ergodic.MeasurePreserving.OrbitGrowth

/-!
# Stable coordinates along contracting leaves

Let the coordinate variation decrease geometrically. For an integrable
mesh depth, it decreases faster than the grid margins along almost every
orbit. A small leaf neighborhood then preserves all the observed cells.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

private theorem exists_margin {a b r c : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : 0 < r) (hc : 0 < c) {d : ℕ → ℕ}
    (hd : ∀ L : ℕ, ∀ᶠ j in atTop, L * d j ≤ j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε * a ^ j ≤ c * b ^ j * r ^ d j := by
  have hb := ha.trans hab
  have hut : a / b < 1 := (div_lt_one hb).mpr hab
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hr hut
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd L)
  let u (j : ℕ) := c * b ^ j * r ^ d j / a ^ j
  obtain ⟨k, -, hk⟩ := (Finset.range (N + 1)).exists_min_image u (by simp)
  have hpos : 0 < u k := by unfold u; positivity
  refine ⟨min c (u k), lt_min hc hpos, fun j ↦ ?_⟩
  rcases le_or_gt N j with hj | hj
  · have hpow : (a / b) ^ j ≤ r ^ d j := calc
      _ ≤ (a / b) ^ (L * d j) := pow_le_pow_of_le_one (by positivity) hut.le (hN j hj)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hL.le _
    rw [div_pow, div_le_iff₀ (by positivity), mul_comm] at hpow
    rw [mul_assoc c]
    exact mul_le_mul (min_le_left _ _) hpow (by positivity) hc.le
  · rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (hk j (Finset.mem_range.mpr (by omega)))

variable {X V : Type*} [MeasurableSpace X] [Group V] [TopologicalSpace V] [MulAction V X]
  {μ : Measure X} (A : ExpandingAction μ V)

/-- Along contracted leaf translations the coordinate variation on
`s` decreases at least geometrically, uniformly in the base point. -/
def StableCoordinateOn (a : ℝ) (s : Set X) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ v : V in 𝓝 1, ∀ (j : ℕ) (x : X), x ∈ s →
    A.D.symm^[j] v • x ∈ s → |f (A.D.symm^[j] v • x) - f x| < ε * a ^ j

variable [IsProbabilityMeasure μ] {a : ℝ} {q : ℕ} {s : Set X} {f : X → ℝ}

/-- Choose a shift so that the scalar grid label stays constant along
a leaf neighborhood at every observation time inside `s`. -/
theorem exists_stable_floor_shift (hq : 1 < q) (ha : 0 < a) (ha1 : a < 1)
    (hm : Measurable f) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hreg : StableCoordinateOn A a s f)
    {d : X → ℕ} (hd : Measurable d) (hfin : (∫⁻ x, (d x : ℝ≥0∞) ∂μ) ≠ ∞) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ᵐ x ∂μ, ∀ᶠ v : V in 𝓝 1, ∀ j : ℕ,
      let y := A.T.symm^[j] x
      let z := A.T.symm^[j] (v • x)
      y ∈ s → z ∈ s →
        ⌊(f z + t) * (q : ℝ) ^ d y⌋₊ = ⌊(f y + t) * (q : ℝ) ^ d y⌋₊ := by
  obtain ⟨b, hab, hb⟩ := exists_between ha1
  have hfm (j : ℕ) : Measurable fun x ↦ f (A.T.symm^[j] x) :=
    hm.comp (A.T.symm.measurable.iterate j)
  have hqr : (q : ℝ) * ((q : ℝ)⁻¹ * 2⁻¹) < 1 := by
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    exact inv_lt_one_of_one_lt₀ one_lt_two
  obtain ⟨t, ht, h⟩ :=
    exists_mem_Ioo_ae_exists_pos_mul_pow_le_abs_add_sub_div_pow (μ := μ)
      (q ^ 2) (ha.trans hab).le hb (show 0 ≤ (q : ℝ)⁻¹ * 2⁻¹ by positivity) hqr hfm zero_lt_one
  refine ⟨t, ht, ?_⟩
  have hm : Measurable fun x ↦ (d x : ℝ≥0∞) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp hd
  have hint : Integrable (fun x ↦ (d x : ℝ)) μ := by
    simpa only [ENNReal.toReal_natCast] using
      integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have hg : ∀ᵐ x ∂μ, ∀ L : ℕ, ∀ᶠ j : ℕ in atTop, L * d (A.T.symm^[j] x) ≤ j :=
    ae_all_iff.mpr fun L ↦ by
      filter_upwards [A.preserving_symm.ae_eventually_mul_comp_iterate_le hint L]
        with x hx
      filter_upwards [hx] with j hj
      exact_mod_cast hj
  filter_upwards [h, hg] with x hx hxg
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨ε, hε, hmar⟩ := exists_margin ha hab
    (show 0 < (q : ℝ)⁻¹ * 2⁻¹ by positivity) hc hxg
  filter_upwards [hreg ε hε] with v hv
  intro j
  dsimp only
  rw [iterate_smul_of_equivariant A.equivariant_symm]
  intro hy hz
  exact natFloor_add_mul_pow_eq_of_abs_sub_lt hq (hf _).2 ht.2
    (fun i ↦ hcx j (d (A.T.symm^[j] x)) ⟨i.val, by rw [← pow_add]; exact i.isLt⟩)
    ((hv j _ hy hz).trans_le (hmar j))

/-- A bump function selects a positive return box with stable visits.
The box contains all points where the bump equals one and lies in
the set where it is positive. -/
theorem exists_stable_return_box (ha : 0 < a) (ha1 : a < 1)
    (hm : Measurable f) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hreg : StableCoordinateOn A a univ f) (hpos : μ {x | f x = 1} ≠ 0) :
    ∃ B : Set X, MeasurableSet B ∧ μ B ≠ 0 ∧ B ⊆ {x | 0 < f x} ∧
      ∀ᵐ x ∂μ, ∀ᶠ v : V in 𝓝 1, ∀ j : ℕ, A.T.symm^[j] (v • x) ∈ B ↔ A.T.symm^[j] x ∈ B := by
  obtain ⟨t, ht, h⟩ := exists_stable_floor_shift A (q := 2) (by decide) ha ha1 hm hf hreg
    (d := fun _ ↦ 0) measurable_const (by simp)
  let B := {x | 1 ≤ f x + t}
  have he (x : X) : x ∈ B ↔ 1 ≤ ⌊f x + t⌋₊ := by
    rw [Nat.le_floor_iff (add_nonneg (hf x).1 ht.1.le), Nat.cast_one]
    rfl
  refine ⟨B, measurableSet_le measurable_const (hm.add measurable_const),
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono ?_)), ?_, ?_⟩
  · intro x hx
    change 1 ≤ f x + t
    change f x = 1 at hx
    linarith [ht.1]
  · intro x hx
    change 1 ≤ f x + t at hx
    change 0 < f x
    linarith [ht.2]
  · filter_upwards [h] with x hx
    filter_upwards [hx] with v hv
    intro j
    rw [he, he]
    have hv' := hv j (mem_univ _) (mem_univ _)
    simp only [pow_zero, mul_one] at hv'
    rw [hv']

end TauCeti
