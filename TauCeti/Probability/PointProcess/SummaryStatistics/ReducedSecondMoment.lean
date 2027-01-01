/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.PairSum
import TauCeti.MeasureTheory.Measure.Prod.Rectangle
import TauCeti.Probability.PointProcess.SummaryStatistics.PairSum

/-!
# The reduced second moment measure of a point process

Let `N` be a point process on an additive group `G` with a reference measure `μ`, and let
`ρ ≥ 0` be a weight, in applications the intensity function of `N`. Each ordered pair `(x, y)` of
distinct points of `N` is weighted by `1/(ρ(x) ρ(y))`, read as `0` where `ρ(x) ρ(y) = 0`
(`TauCeti.pairWeight`). For windows `A` and offset sets `B`,
`𝒦_A(B) = μ(A)⁻¹ 𝔼 ∑^{≠}_{x, y ∈ N} 1[x ∈ A, y - x ∈ B] / (ρ(x) ρ(y))`
(`MeasureTheory.Measure.reducedSecondMoment`). The process is
*second-order intensity-reweighted stationary*
(`MeasureTheory.Measure.IsReweightedStationary`) when `𝒦_A` is one σ-finite measure `𝒦` for every
measurable `A` with `0 < μ(A) < ∞`.

For such a measure `𝒦`, the mean reweighted pair sum of a function of the first point and the
offset is its integral against `μ ⊗ 𝒦`: for measurable `F ≥ 0`,
`𝔼 ∑^{≠} F(x, y - x) / (ρ(x) ρ(y)) = ∫ ∫ F(x, h) 𝒦(dh) μ(dx)`
(`TauCeti.lintegral_pairSum_indicator_mul_pairWeight`). The rectangles `A × B` give this by the
definition; the σ-finiteness of `𝒦` extends it to all measurable sets. The formula is stated for
first points in a measurable set `W` of positive measure on which `μ` is σ-finite, for example a
window of positive finite measure, or the whole group when `μ` is σ-finite and nonzero.

## Main definitions

* `TauCeti.pairWeight ρ x y`: the weight `1/(ρ(x) ρ(y))`, with `a/0 = 0`.
* `MeasureTheory.Measure.reducedSecondMoment P N μ ρ A B`: the functional `𝒦_A(B)`.
* `MeasureTheory.Measure.IsReweightedStationary P N μ ρ`: `𝒦_A` is one σ-finite measure for each `A`
  of positive finite measure.

## Main results

* `TauCeti.lintegral_pairSum_indicator_mul_pairWeight`: the mean reweighted pair sum of
  `F(x, y - x)` over the first points in `W` is the integral of `F` against `μ|_W ⊗ 𝒦`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Definition 4.5 and (4.4).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti

section Weight

variable {G : Type*}

/-- The **pair weight** `1/(ρ(x) ρ(y))`, read as `0` where `ρ(x) ρ(y) = 0`. -/
def pairWeight (ρ : G → ℝ≥0) (x y : G) : ℝ≥0∞ :=
  if ρ x * ρ y = 0 then 0 else ((ρ x * ρ y : ℝ≥0) : ℝ≥0∞)⁻¹

theorem pairWeight_def (ρ : G → ℝ≥0) (x y : G) :
    pairWeight ρ x y = if ρ x * ρ y = 0 then 0 else ((ρ x * ρ y : ℝ≥0) : ℝ≥0∞)⁻¹ :=
  (rfl)

/-- Where `ρ(x) ρ(y) ≠ 0`, the pair weight is `1/(ρ(x) ρ(y))`. -/
theorem pairWeight_of_ne_zero {ρ : G → ℝ≥0} {x y : G} (h : ρ x * ρ y ≠ 0) :
    pairWeight ρ x y = ((ρ x * ρ y : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  simp [pairWeight_def, h]

/-- Where `ρ(x) ρ(y) = 0`, the pair weight is `0`. -/
@[simp]
theorem pairWeight_of_eq_zero {ρ : G → ℝ≥0} {x y : G} (h : ρ x * ρ y = 0) :
    pairWeight ρ x y = 0 := by
  simp [pairWeight_def, h]

/-- Exchanging the points preserves their pair weight. -/
theorem pairWeight_comm (ρ : G → ℝ≥0) (x y : G) : pairWeight ρ x y = pairWeight ρ y x := by
  rw [pairWeight_def, pairWeight_def, mul_comm]

/-- The zero-denominator convention makes every pair weight finite. -/
@[simp]
theorem pairWeight_ne_top (ρ : G → ℝ≥0) (x y : G) : pairWeight ρ x y ≠ ∞ := by
  rw [pairWeight_def]
  split
  · exact ENNReal.zero_ne_top
  · exact ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr ‹_›)

/-- The pair weight of a measurable `ρ` is jointly measurable. -/
theorem measurable_pairWeight [MeasurableSpace G] {ρ : G → ℝ≥0} (hρ : Measurable ρ) :
    Measurable (uncurry (pairWeight ρ)) := by
  have hm : Measurable fun p : G × G ↦ ρ p.1 * ρ p.2 :=
    (hρ.comp measurable_fst).mul (hρ.comp measurable_snd)
  exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const
    (measurable_coe_nnreal_ennreal.comp hm).inv

end Weight

end TauCeti

open TauCeti MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Sub G]

namespace MeasureTheory.Measure

/-- The **reduced second moment functional**
`𝒦_A(B) = μ(A)⁻¹ 𝔼 ∑^{≠}_{x, y ∈ N} 1[x ∈ A, y - x ∈ B] / (ρ(x) ρ(y))` of a point process `N`
with respect to a reference measure `μ` and the weight `TauCeti.pairWeight ρ`. -/
def reducedSecondMoment (P : Measure Ω) (N : Ω → PointMeasure G) (μ : Measure G) (ρ : G → ℝ≥0)
    (A B : Set G) : ℝ≥0∞ :=
  (μ A)⁻¹ * ∫⁻ ω, pairSum (N ω : Measure G)
    (fun x y ↦ A.indicator 1 x * B.indicator 1 (y - x) * pairWeight ρ x y) ∂P

theorem reducedSecondMoment_def (P : Measure Ω) (N : Ω → PointMeasure G) (μ : Measure G)
    (ρ : G → ℝ≥0) (A B : Set G) :
    reducedSecondMoment P N μ ρ A B = (μ A)⁻¹ * ∫⁻ ω, pairSum (N ω : Measure G)
      (fun x y ↦ A.indicator 1 x * B.indicator 1 (y - x) * pairWeight ρ x y) ∂P :=
  (rfl)

/-- The reduced second moment vanishes on the empty offset set. -/
@[simp]
theorem reducedSecondMoment_empty (P : Measure Ω) (N : Ω → PointMeasure G) (μ : Measure G)
    (ρ : G → ℝ≥0) (A : Set G) : reducedSecondMoment P N μ ρ A ∅ = 0 := by
  simp [reducedSecondMoment_def]

/-- Enlarging the offset set increases the reduced second moment functional. -/
@[gcongr]
theorem reducedSecondMoment_mono (P : Measure Ω) (N : Ω → PointMeasure G) (μ : Measure G)
    (ρ : G → ℝ≥0) (A : Set G) {B B' : Set G} (h : B ⊆ B') :
    reducedSecondMoment P N μ ρ A B ≤ reducedSecondMoment P N μ ρ A B' := by
  unfold reducedSecondMoment
  gcongr

/-- **Second-order intensity-reweighted stationarity**: the functionals `𝒦_A` are one σ-finite
measure `𝒦` for all measurable windows `A` with `0 < μ(A) < ∞`. -/
def IsReweightedStationary (P : Measure Ω) (N : Ω → PointMeasure G) (μ : Measure G)
    (ρ : G → ℝ≥0) : Prop :=
  ∃ 𝒦 : Measure G, SigmaFinite 𝒦 ∧ ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
    ∀ B, MeasurableSet B → reducedSecondMoment P N μ ρ A B = 𝒦 B

theorem isReweightedStationary_iff {N : Ω → PointMeasure G} {μ : Measure G} {ρ : G → ℝ≥0} :
    IsReweightedStationary P N μ ρ ↔
      ∃ 𝒦 : Measure G, SigmaFinite 𝒦 ∧ ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
        ∀ B, MeasurableSet B → reducedSecondMoment P N μ ρ A B = 𝒦 B :=
  Iff.rfl

/-- Under reweighted stationarity the reduced second moment of a measurable offset set
is independent of the measurable window of positive finite measure. -/
theorem IsReweightedStationary.reducedSecondMoment_eq {N : Ω → PointMeasure G}
    {μ : Measure G} {ρ : G → ℝ≥0} (hrs : IsReweightedStationary P N μ ρ)
    {A A' B : Set G} (hA : MeasurableSet A) (hA0 : 0 < μ A) (hAf : μ A < ∞)
    (hA' : MeasurableSet A') (hA'0 : 0 < μ A') (hA'f : μ A' < ∞) (hB : MeasurableSet B) :
    reducedSecondMoment P N μ ρ A B = reducedSecondMoment P N μ ρ A' B := by
  obtain ⟨_, _, h⟩ := isReweightedStationary_iff.mp hrs
  exact (h A hA hA0 hAf B hB).trans (h A' hA' hA'0 hA'f B hB).symm

end MeasureTheory.Measure

namespace TauCeti

section Disintegration

variable [R1Space G] [SigmaCompactSpace G] [OpensMeasurableSpace G] [StandardBorelSpace G]
  [MeasurableSub₂ G] {N : Ω → PointMeasure G} {ρ : G → ℝ≥0}

/-- The measure `C ↦ 𝔼 ∑^{≠} 1_C(x, y - x) / (ρ(x) ρ(y))` on `G × G`: the image of the second
factorial moment measure, weighted by the pair weight, under `(x, y) ↦ (x, y - x)`. -/
private def pairOffsetMeasure (P : Measure Ω) (N : Ω → PointMeasure G) (ρ : G → ℝ≥0) :
    Measure (G × G) :=
  ((P.factorialMomentMeasure (fun ω ↦ (N ω : Measure G)) 2).withDensity
    fun z ↦ pairWeight ρ (z 0) (z 1)).map fun z ↦ (z 0, z 1 - z 0)

/-- Integrals against `pairOffsetMeasure` are mean reweighted pair sums. -/
private theorem lintegral_pairOffsetMeasure (hN : AEMeasurable N P) (hρ : Measurable ρ)
    {F : G × G → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂pairOffsetMeasure P N ρ = ∫⁻ ω, pairSum (N ω : Measure G)
      (fun x y ↦ F (x, y - x) * pairWeight ρ x y) ∂P := by
  have hw := measurable_pairWeight hρ
  have hoff : Measurable fun p : G × G ↦ (p.1, p.2 - p.1) := by fun_prop
  have hz : Measurable fun z : Fin 2 → G ↦ (z 0, z 1) := by fun_prop
  have hwz : Measurable fun z : Fin 2 → G ↦ pairWeight ρ (z 0) (z 1) := hw.comp hz
  have hoffz : Measurable fun z : Fin 2 → G ↦ (z 0, z 1 - z 0) := hoff.comp hz
  have hFz : Measurable fun z : Fin 2 → G ↦ F (z 0, z 1 - z 0) := hF.comp hoffz
  rw [lintegral_pairSum (f := fun x y ↦ F (x, y - x) * pairWeight ρ x y) hN
      (hFz.mul hwz).aemeasurable, pairOffsetMeasure, lintegral_map hF hoffz,
    lintegral_withDensity_eq_lintegral_mul _ hwz hFz]
  exact lintegral_congr fun z ↦ mul_comm _ _

variable {μ 𝒦 : Measure G}

/-- **The mean reweighted pair sum as an integral against `μ ⊗ 𝒦`.** Let `𝒦` be a σ-finite
measure with `𝒦_A(B) = 𝒦(B)` for all measurable `A`, `B` with `0 < μ(A) < ∞`, and let `W` be a
measurable set of positive measure on which `μ` is σ-finite. Then for every measurable `F ≥ 0` of
the first point and the offset,
`𝔼 ∑^{≠}_{x, y ∈ N} 1[x ∈ W] F(x, y - x) / (ρ(x) ρ(y)) = ∫_W ∫ F(x, h) 𝒦(dh) μ(dx)`, the pair
weight being read as `0` where `ρ(x) ρ(y) = 0`. -/
theorem lintegral_pairSum_indicator_mul_pairWeight [SigmaFinite 𝒦] (hN : AEMeasurable N P)
    (hρ : Measurable ρ)
    (h𝒦 : ∀ A, MeasurableSet A → 0 < μ A → μ A < ∞ →
      ∀ B, MeasurableSet B → reducedSecondMoment P N μ ρ A B = 𝒦 B)
    {W : Set G} (hW : MeasurableSet W) (hW0 : μ W ≠ 0) [SigmaFinite (μ.restrict W)]
    {F : G → G → ℝ≥0∞} (hF : Measurable (uncurry F)) :
    ∫⁻ ω, pairSum (N ω : Measure G)
        (fun x y ↦ W.indicator 1 x * F x (y - x) * pairWeight ρ x y) ∂P =
      ∫⁻ x in W, ∫⁻ h, F x h ∂𝒦 ∂μ := by
  -- On rectangles over windows in `W`, the pair measure is a product by the definition of `𝒦`.
  have hprod : (μ.restrict W).prod 𝒦 = (pairOffsetMeasure P N ρ).restrict (W ×ˢ univ) := by
    refine Measure.prod_eq_of_forall_pos_of_lt_top (by simpa using hW0)
      fun A hA hA0 hAf B hB _ ↦ ?_
    rw [Measure.restrict_apply hA] at hA0 hAf ⊢
    have hAB := (hA.inter hW).prod hB
    calc
      _ = ∫⁻ ω, pairSum (N ω : Measure G) (fun x y ↦
          (A ∩ W).indicator 1 x * B.indicator 1 (y - x) * pairWeight ρ x y) ∂P := by
        rw [Measure.restrict_apply (hA.prod hB), prod_inter_prod, inter_univ,
          ← lintegral_indicator_one hAB,
          lintegral_pairOffsetMeasure hN hρ (measurable_one.indicator hAB)]
        simp_rw [indicator_prod_one]
      _ = μ (A ∩ W) * 𝒦 B := by
        rw [← h𝒦 _ (hA.inter hW) hA0 hAf B hB, reducedSecondMoment_def,
          ENNReal.mul_inv_cancel_left hA0.ne' hAf.ne]
  have hWF : Measurable fun p : G × G ↦ W.indicator 1 p.1 * F p.1 p.2 :=
    ((measurable_one.indicator hW).comp measurable_fst).mul hF
  have hiter := lintegral_prod (μ := μ.restrict W) (ν := 𝒦) _ hF.aemeasurable
  simp only [uncurry_apply_pair] at hiter
  rw [← lintegral_pairOffsetMeasure hN hρ hWF, ← hiter, hprod,
    ← lintegral_indicator (hW.prod .univ)]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p.1 ∈ W <;> simp [hp, uncurry]

end Disintegration

end TauCeti
