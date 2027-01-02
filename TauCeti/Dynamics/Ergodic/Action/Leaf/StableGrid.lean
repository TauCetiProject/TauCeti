/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.MeshShift
import TauCeti.Analysis.SpecificLimits.GeometricComparison
public import TauCeti.Dynamics.Ergodic.Action.ExpandingAction
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Dynamics.Ergodic.MeasurePreserving.OrbitGrowth

/-!
# Stable coordinates along contracting leaves

Let the coordinate variation decrease geometrically. For an integrable
mesh depth, it decreases faster than the grid margins along almost every
orbit. A small leaf neighborhood then preserves all the observed cells.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti

variable {X V : Type*} [MeasurableSpace X] [Group V] [TopologicalSpace V] [MulAction V X]
  {μ : Measure X} (A : ExpandingAction μ V)

/-- For every `ε > 0` and all `v` sufficiently close to `1`, translation by `A.D.symm^[j] v`
changes `f` by less than `ε * a ^ j` for all `j` and all `x` when both points lie in `s`. -/
def StableCoordinateOn (a : ℝ) (s : Set X) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ v : V in 𝓝 1, ∀ (j : ℕ) (x : X), x ∈ s →
    A.D.symm^[j] v • x ∈ s → |f (A.D.symm^[j] v • x) - f x| < ε * a ^ j

theorem stableCoordinateOn_iff (a : ℝ) (s : Set X) (f : X → ℝ) :
    StableCoordinateOn A a s f ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ v : V in 𝓝 1, ∀ (j : ℕ) (x : X), x ∈ s →
        A.D.symm^[j] v • x ∈ s → |f (A.D.symm^[j] v • x) - f x| < ε * a ^ j := Iff.rfl

variable {A} in
/-- Stable variation on a set implies stable variation on every subset. -/
theorem StableCoordinateOn.mono {a : ℝ} {s t : Set X} {g : X → ℝ}
    (h : StableCoordinateOn A a s g) (hts : t ⊆ s) : StableCoordinateOn A a t g := by
  rw [stableCoordinateOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with v hv
  exact fun j x hx hy ↦ hv j x (hts hx) (hts hy)

variable {A} in
/-- Restriction by the indicator of `B` preserves stable variation inside `B`. -/
theorem StableCoordinateOn.indicator {a : ℝ} {B : Set X} {g : X → ℝ}
    (h : StableCoordinateOn A a B g) : StableCoordinateOn A a B (B.indicator g) := by
  rw [stableCoordinateOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with v hv
  intro j x hx hy
  simpa only [indicator_of_mem hx, indicator_of_mem hy] using hv j x hx hy

variable [SFinite μ] {a : ℝ} {q : ℕ} {s : Set X} {f : X → ℝ}

/-- Suppose the measurable function `f` is bounded above by one and has stable leaf
variation on `s` with rate `a < 1`. Let the measurable mesh depth `d` have finite
integral. For `q > 1`, some shift `t ∈ (0, 1)` keeps the grid label constant on a leaf
neighborhood of almost every point, at every time when both orbits lie in `s`.
Both labels use the depth at the original orbit point. -/
theorem exists_stable_floor_shift (hq : 1 < q) (ha1 : a < 1)
    (hm : Measurable f) (hf : ∀ x, f x ≤ 1) (hreg : StableCoordinateOn A a s f)
    {d : X → ℕ} (hd : Measurable d) (hfin : (∫⁻ x, (d x : ℝ≥0∞) ∂μ) ≠ ∞) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ᵐ x ∂μ, ∀ᶠ v : V in 𝓝 1, ∀ j : ℕ,
      let y := A.T.symm^[j] x
      let z := A.T.symm^[j] (v • x)
      y ∈ s → z ∈ s →
        ⌊(f z + t) * (q : ℝ) ^ d y⌋₊ = ⌊(f y + t) * (q : ℝ) ^ d y⌋₊ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · obtain ⟨t, ht⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
    exact ⟨t, ht, by simp⟩
  have ha : 0 < a := by
    simpa using (hreg 1 zero_lt_one).self_of_nhds 1 x₀ hx₀ (by simp [hx₀])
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
  obtain ⟨ε, hε, hmar⟩ := exists_pos_mul_pow_le_mul_pow_of_sublinear ha hab
    (show 0 < (q : ℝ)⁻¹ * 2⁻¹ by positivity) hc hxg
  filter_upwards [hreg ε hε] with v hv
  intro j
  dsimp only
  rw [iterate_smul_of_equivariant A.equivariant_symm]
  intro hy hz
  exact natFloor_add_mul_pow_eq_of_abs_sub_lt hq (hf _) ht.2
    (fun i ↦ hcx j (d (A.T.symm^[j] x)) ⟨i.val, by rw [← pow_add]; exact i.isLt⟩)
    ((hv j _ hy hz).trans_le (hmar j))

/-- Suppose the measurable function `f` is bounded above by one, has stable leaf variation
with rate `a < 1` and equals one on a set of positive measure. Then there is a return box
of positive measure with stable visits inside the set where `f` is positive. -/
theorem exists_stable_return_box (ha1 : a < 1)
    (hm : Measurable f) (hf : ∀ x, f x ≤ 1)
    (hreg : StableCoordinateOn A a univ f) (hpos : μ {x | f x = 1} ≠ 0) :
    ∃ B : Set X, MeasurableSet B ∧ μ B ≠ 0 ∧ B ⊆ {x | 0 < f x} ∧
      ∀ᵐ x ∂μ, ∀ᶠ v : V in 𝓝 1, ∀ j : ℕ, A.T.symm^[j] (v • x) ∈ B ↔ A.T.symm^[j] x ∈ B := by
  obtain ⟨t, ht, h⟩ := exists_stable_floor_shift A (q := 2) (by decide) ha1 hm hf hreg
    (d := fun _ ↦ 0) measurable_const (by simp)
  let B := {x | 1 ≤ f x + t}
  have he (x : X) : x ∈ B ↔ 1 ≤ ⌊f x + t⌋₊ := (Nat.one_le_floor_iff (f x + t)).symm
  refine ⟨B, measurableSet_le measurable_const (hm.add measurable_const),
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono ?_)), ?_, ?_⟩
  · intro x hx
    simp only [B, Set.mem_ofPred_eq] at hx ⊢
    linarith [ht.1]
  · intro x hx
    simp only [B, Set.mem_ofPred_eq] at hx ⊢
    linarith [ht.2]
  · filter_upwards [h] with x hx
    filter_upwards [hx] with v hv
    intro j
    rw [he, he]
    have hv' := hv j (mem_univ _) (mem_univ _)
    simp only [pow_zero, mul_one] at hv'
    rw [hv']

end TauCeti
