/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Joint distribution functions of two real random variables

The joint distribution function of `X` and `Y` under a finite measure `P` is
`(x, y) ↦ P.real {ω | X ω ≤ x ∧ Y ω ≤ y}`. Its increments are controlled by those of the two
marginal distribution functions, so it is right continuous in both variables jointly. Values at a
corner are therefore determined by values Lebesgue-almost everywhere in the open quadrant above it.

## Main statements

* `AEMeasurable.measureReal_le_and_le_le_add`: the increment of a joint distribution function is at
  most the sum of the increments of the marginal distribution functions;
* `TauCeti.Probability.measureReal_le_and_le_le_of_tendsto`: an upper bound that holds almost
  everywhere in the open quadrant above a corner passes to the limit at the corner;
* `AEMeasurable.measureReal_le_and_le_le_of_ae_le` and
  `AEMeasurable.measureReal_le_and_le_eq_of_ae_eq`: an inequality, or an equality, between two joint
  distribution functions that holds almost everywhere on the plane holds everywhere.

## References

* E. L. Lehmann, *Some concepts of dependence*, Ann. Math. Statist. 37 (1966), 1137–1153, proof of
  Lemma 3, for the passage from almost every point to every point by right continuity.
-/

public section

open Filter MeasureTheory Set Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {X Y : Ω → ℝ} {X' Y' : Ω' → ℝ}

/-- The increment of a joint distribution function is at most the sum of the increments of the
marginal distribution functions. -/
theorem AEMeasurable.measureReal_le_and_le_le_add [IsFiniteMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    P.real {ω | X ω ≤ a' ∧ Y ω ≤ b'} ≤ P.real {ω | X ω ≤ a ∧ Y ω ≤ b} +
      (P.real {ω | X ω ≤ a'} - P.real {ω | X ω ≤ a}) +
      (P.real {ω | Y ω ≤ b'} - P.real {ω | Y ω ≤ b}) := by
  have hsub : {ω | X ω ≤ a' ∧ Y ω ≤ b'} ⊆ {ω | X ω ≤ a ∧ Y ω ≤ b} ∪
      ({ω | X ω ≤ a'} \ {ω | X ω ≤ a}) ∪ ({ω | Y ω ≤ b'} \ {ω | Y ω ≤ b}) := by
    intro ω hω
    simp only [mem_union, Set.mem_sdiff, mem_ofPred_eq] at hω ⊢
    tauto
  have hinc {Z : Ω → ℝ} (hZ : AEMeasurable Z P) {c c' : ℝ} (hc : c ≤ c') :
      P.real {ω | Z ω ≤ c} + P.real ({ω | Z ω ≤ c'} \ {ω | Z ω ≤ c}) = P.real {ω | Z ω ≤ c'} := by
    have hcc : {ω | Z ω ≤ c} ⊆ {ω | Z ω ≤ c'} := fun ω hω ↦ le_trans hω hc
    have := measureReal_inter_add_sdiff₀ (μ := P) (s := {ω | Z ω ≤ c'})
      (nullMeasurableSet_le hZ (aemeasurable_const (b := c)))
    rwa [inter_eq_right.2 hcc] at this
  have h₁ := measureReal_mono (μ := P) hsub
  have h₂ := measureReal_union_le (μ := P) ({ω | X ω ≤ a ∧ Y ω ≤ b} ∪
    ({ω | X ω ≤ a'} \ {ω | X ω ≤ a})) ({ω | Y ω ≤ b'} \ {ω | Y ω ≤ b})
  have h₃ := measureReal_union_le (μ := P) {ω | X ω ≤ a ∧ Y ω ≤ b}
    ({ω | X ω ≤ a'} \ {ω | X ω ≤ a})
  linarith [hinc hX ha, hinc hY hb]

/-- If a joint distribution function is at most `g` almost everywhere in the open quadrant above
`(x, y)`, and `g` tends to `c` at `(x, y)` within that quadrant, then the value of the joint
distribution function at `(x, y)` is at most `c`. The functions `X` and `Y` need not be
measurable. -/
theorem TauCeti.Probability.measureReal_le_and_le_le_of_tendsto [IsFiniteMeasure P]
    {x y c : ℝ} {g : ℝ × ℝ → ℝ} (hg : Tendsto g (𝓝[Ioi x ×ˢ Ioi y] (x, y)) (𝓝 c))
    (h : ∀ᵐ p : ℝ × ℝ, p ∈ Ioi x ×ˢ Ioi y → P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} ≤ g p) :
    P.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ c := by
  -- Approach the corner from its open upper quadrant, avoiding the exceptional null set.
  have hne : (𝓝[Ioi x ×ˢ Ioi y] (x, y) ⊓ ae volume).NeBot :=
    (isOpen_Ioi.prod isOpen_Ioi).neBot_nhdsWithin_inf_ae (by simp [closure_prod_eq])
  refine ge_of_tendsto (hx := hne) (hg.mono_left inf_le_left) ?_
  filter_upwards [mem_inf_of_left self_mem_nhdsWithin, mem_inf_of_right h] with p hp hle
  refine le_trans (measureReal_mono ?_) (hle hp)
  exact fun ω hω ↦ ⟨hω.1.trans hp.1.le, hω.2.trans hp.2.le⟩

/-- If one joint distribution function is at most another Lebesgue-almost everywhere on the plane,
then it is so everywhere. Only the variables of the larger one need to be almost everywhere
measurable. -/
theorem AEMeasurable.measureReal_le_and_le_le_of_ae_le [IsFiniteMeasure P] [IsFiniteMeasure P']
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : ∀ᵐ p : ℝ × ℝ, P'.real {ω | X' ω ≤ p.1 ∧ Y' ω ≤ p.2} ≤
      P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2}) (x y : ℝ) :
    P'.real {ω | X' ω ≤ x ∧ Y' ω ≤ y} ≤ P.real {ω | X ω ≤ x ∧ Y ω ≤ y} := by
  have hcdf {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (z : ℝ) :
      Tendsto (fun t ↦ P.real {ω | Z ω ≤ t}) (𝓝[>] z) (𝓝 (P.real {ω | Z ω ≤ z})) := by
    simpa only [map_measureReal_apply_of_aemeasurable hZ measurableSet_Iic] using!
      tendsto_measureReal_Iic_nhdsGT (μ := P.map Z) ⟨z + 1, lt_add_one z, measure_ne_top _ _⟩
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ x ∧ Y ω ≤ y} +
      (P.real {ω | X ω ≤ p.1} - P.real {ω | X ω ≤ x}) +
      (P.real {ω | Y ω ≤ p.2} - P.real {ω | Y ω ≤ y})) (𝓝[Ioi x ×ˢ Ioi y] (x, y))
      (𝓝 (P.real {ω | X ω ≤ x ∧ Y ω ≤ y})) := by
    rw [nhdsWithin_prod_eq]
    have hx := ((hcdf hX x).comp (tendsto_fst (g := 𝓝[>] y))).sub_const (P.real {ω | X ω ≤ x})
    have hy := ((hcdf hY y).comp (tendsto_snd (f := 𝓝[>] x))).sub_const (P.real {ω | Y ω ≤ y})
    simpa using (hx.const_add (P.real {ω | X ω ≤ x ∧ Y ω ≤ y})).add hy
  refine TauCeti.Probability.measureReal_le_and_le_le_of_tendsto hlim ?_
  filter_upwards [h] with p hle hp
  exact hle.trans (hX.measureReal_le_and_le_le_add hY hp.1.le hp.2.le)

/-- Two joint distribution functions that agree Lebesgue-almost everywhere on the plane agree
everywhere. -/
theorem AEMeasurable.measureReal_le_and_le_eq_of_ae_eq [IsFiniteMeasure P] [IsFiniteMeasure P']
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX' : AEMeasurable X' P') (hY' : AEMeasurable Y' P')
    (h : ∀ᵐ p : ℝ × ℝ, P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} =
      P'.real {ω | X' ω ≤ p.1 ∧ Y' ω ≤ p.2}) (x y : ℝ) :
    P.real {ω | X ω ≤ x ∧ Y ω ≤ y} = P'.real {ω | X' ω ≤ x ∧ Y' ω ≤ y} :=
  (hX'.measureReal_le_and_le_le_of_ae_le hY' (h.mono fun _ hp ↦ hp.le) x y).antisymm
    (hX.measureReal_le_and_le_le_of_ae_le hY (h.mono fun _ hp ↦ hp.ge) x y)
