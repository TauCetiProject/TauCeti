/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Sobolev.Fractional.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# The boundary energy and fractional Sobolev classes on a boundary

Let `Ω` be a subset of a real normed space `F` of dimension `d`. Its surface measure
`σ = TauCeti.boundaryMeasure Ω` is the `(d - 1)`-dimensional Euclidean Hausdorff measure
restricted to `frontier Ω`, the measure of the frontier traces of Sobolev functions on Lipschitz
domains. (The formulas are meant for `1 ≤ d < ∞`; for an infinite-dimensional `F`, where
`finrank ℝ F = 0`, they are junk.) The boundary energy of `g : F → X` of order `s` and
exponent `p` is

`[g]ᵖ_{s,p,∂Ω} = ∫∫ ‖g x - g y‖ᵖ / ‖x - y‖ ^ (d - 1 + s p) dσ(y) dσ(x)`,

an extended nonnegative real (`TauCeti.boundaryEnergy`): the kernel has the exponent of the
dimension `d - 1` of the boundary, not that of `F`. The class `W^{s,p}(∂Ω)` is the set of
`Lᵖ(σ)` classes of finite boundary energy (`TauCeti.boundarySobolevSet`).

Since `d - 1 + s p = d + (s - 1 / p) p`, the boundary energy is the Gagliardo–Slobodeckij energy
`TauCeti.slobodeckijEnergy σ (s - 1 / p) p g` of `F` for the measure `σ`
(`TauCeti.boundaryEnergy_eq_slobodeckijEnergy`), and Minkowski's inequality for that energy
gives Minkowski's inequality for the boundary energy.

## Main definitions

* `TauCeti.boundaryMeasure Ω`: the surface measure `μHE[d - 1]` restricted to `frontier Ω`.
* `TauCeti.boundaryEnergy Ω s p g`: the boundary energy `[g]ᵖ_{s,p,∂Ω}`, as an iterated integral.
* `TauCeti.boundarySobolevSet Ω s p`: the `Lᵖ(σ)` classes of finite boundary energy.
* `TauCeti.surfaceMeasure Ω`: the surface measure as a measure on the subtype `frontier Ω`.

## Main statements

* `TauCeti.boundaryEnergy_congr_ae`: the boundary energy depends only on the `σ`-class of `g`.
* `TauCeti.boundaryMeasure_withLp_real_prod`: on a product `ℝ × E` the surface measure is the
  `dim E`-dimensional Euclidean Hausdorff measure restricted to the frontier.
* `MeasureTheory.MemLp.toLp_mem_boundarySobolevSet_iff`: the class of a function lies in
  `W^{s,p}(∂Ω)` exactly when its boundary energy is finite.
* `TauCeti.boundaryEnergy_eq_slobodeckijEnergy`: for `0 < p < ∞`, an s-finite `σ` and an
  a.e. strongly measurable `g`, the boundary energy is a Gagliardo–Slobodeckij energy.
* `TauCeti.boundaryEnergy_add_rpow_le`: Minkowski's inequality
  `[f + g]_{s,p,∂Ω} ≤ [f]_{s,p,∂Ω} + [g]_{s,p,∂Ω}` for `1 ≤ p < ∞`, s-finite `σ` and a.e.
  strongly measurable `f` and `g` (trivially `1 ≤ 1 + 1` at `p = ∞`).

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, §2.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module
open scoped ENNReal

section Definitions

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup X]

/-- The surface measure of `Ω ⊆ F`: the `(d - 1)`-dimensional Euclidean Hausdorff measure on
`frontier Ω`, where `d = finrank ℝ F`. -/
def boundaryMeasure (Ω : Set F) : Measure F :=
  (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω)

/-- The **boundary energy** `∫∫ ‖g x - g y‖ᵖ / ‖x - y‖ ^ (d - 1 + s p) dσ(y) dσ(x)` of `g : F → X`
for the surface measure `σ` of `Ω`, where `d = finrank ℝ F`. It is meaningful for finite `p`. -/
def boundaryEnergy (Ω : Set F) (s : ℝ) (p : ℝ≥0∞) (g : F → X) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ ((finrank ℝ F : ℝ) - 1 + s * p.toReal)
    ∂boundaryMeasure Ω ∂boundaryMeasure Ω

/-- **`W^{s,p}(∂Ω)`**: the classes in `Lᵖ(σ; X)` of finite boundary energy. -/
def boundarySobolevSet {X : Type*} [NormedAddCommGroup X] (Ω : Set F) (s : ℝ) (p : ℝ≥0∞) :
    Set (Lp X p (boundaryMeasure Ω)) :=
  {g | boundaryEnergy Ω s p ⇑g ≠ ∞}

/-- The surface measure is Euclidean Hausdorff measure restricted to the frontier. -/
theorem boundaryMeasure_def (Ω : Set F) :
    boundaryMeasure Ω = (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier Ω) :=
  (rfl)

/-- On a product `WithLp q (ℝ × E)` the surface measure is `dim E`-dimensional Euclidean Hausdorff
measure restricted to the frontier. -/
theorem boundaryMeasure_withLp_real_prod {q : ℝ≥0∞} [Fact (1 ≤ q)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (Ω : Set (WithLp q (ℝ × E))) :
    boundaryMeasure Ω =
      (μHE[finrank ℝ E] : Measure (WithLp q (ℝ × E))).restrict (frontier Ω) := by
  rw [boundaryMeasure_def, WithLp.finrank_prod, finrank_self, Nat.add_sub_cancel_left]

/-- For nonzero radius the surface measure of a ball is Euclidean Hausdorff measure
restricted to its sphere. -/
theorem boundaryMeasure_ball (c : F) {r : ℝ} (hr : r ≠ 0) :
    boundaryMeasure (Metric.ball c r) =
      (μHE[finrank ℝ F - 1] : Measure F).restrict (Metric.sphere c r) := by
  rw [boundaryMeasure_def, frontier_ball c hr]

/-- A ball of nonpositive radius is empty, so its surface measure vanishes. -/
@[simp] theorem boundaryMeasure_ball_of_nonpos (c : F) {r : ℝ} (hr : r ≤ 0) :
    boundaryMeasure (Metric.ball c r) = 0 := by
  simp [boundaryMeasure_def, Metric.ball_eq_empty.2 hr]

/-- The surface measure of `Ω` is carried by the frontier. -/
@[simp]
theorem boundaryMeasure_compl_frontier (Ω : Set F) :
    boundaryMeasure Ω (frontier Ω)ᶜ = 0 := by
  rw [boundaryMeasure_def, Measure.restrict_apply' isClosed_frontier.measurableSet,
    Set.compl_inter_self, measure_empty]

/-- The defining iterated integral of the boundary energy. -/
theorem boundaryEnergy_def (Ω : Set F) (s : ℝ) (p : ℝ≥0∞) (g : F → X) :
    boundaryEnergy Ω s p g =
      ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ ((finrank ℝ F : ℝ) - 1 + s * p.toReal)
        ∂boundaryMeasure Ω ∂boundaryMeasure Ω :=
  (rfl)

/-- A class lies in `W^{s,p}(∂Ω)` exactly when its boundary energy is finite. -/
theorem mem_boundarySobolevSet_iff {Ω : Set F} {s : ℝ} {p : ℝ≥0∞}
    {g : Lp X p (boundaryMeasure Ω)} :
    g ∈ boundarySobolevSet Ω s p ↔ boundaryEnergy Ω s p ⇑g ≠ ∞ :=
  Iff.rfl

end Definitions

section SurfaceMeasure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The surface measure of `Ω ⊆ F` as a measure on the subtype `frontier Ω`, the carrier of the
continuous boundary densities: the pullback of `TauCeti.boundaryMeasure Ω` along the inclusion. -/
def surfaceMeasure (Ω : Set F) : Measure (frontier Ω) :=
  (boundaryMeasure Ω).comap Subtype.val

/-- The surface measure on the frontier is the pullback of the surface measure. -/
theorem surfaceMeasure_def (Ω : Set F) :
    surfaceMeasure Ω = (boundaryMeasure Ω).comap Subtype.val :=
  (rfl)

/-- The surface measure of a set of boundary points is the surface measure of its image in `F`. -/
theorem surfaceMeasure_apply (Ω : Set F) (s : Set (frontier Ω)) :
    surfaceMeasure Ω s = boundaryMeasure Ω (Subtype.val '' s) := by
  rw [surfaceMeasure_def,
    (MeasurableEmbedding.subtypeVal isClosed_frontier.measurableSet).comap_apply]

/-- The inclusion of the frontier pushes its surface measure forward to the boundary measure. -/
@[simp] theorem map_surfaceMeasure (Ω : Set F) :
    (surfaceMeasure Ω).map Subtype.val = boundaryMeasure Ω := by
  rw [surfaceMeasure_def, map_comap_subtypeVal isClosed_frontier.measurableSet,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (boundaryMeasure_compl_frontier Ω))]

/-- Integrating an ambient function on the frontier agrees with its boundary integral. -/
theorem integral_surfaceMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Ω : Set F) (g : F → G) :
    ∫ x : frontier Ω, g x ∂surfaceMeasure Ω = ∫ x, g x ∂boundaryMeasure Ω := by
  rw [← (MeasurableEmbedding.subtypeVal isClosed_frontier.measurableSet).integral_map,
    map_surfaceMeasure]

/-- The lower integral on the frontier agrees with the ambient boundary integral. -/
theorem lintegral_surfaceMeasure (Ω : Set F) (g : F → ℝ≥0∞) :
    ∫⁻ x : frontier Ω, g x ∂surfaceMeasure Ω = ∫⁻ x, g x ∂boundaryMeasure Ω := by
  rw [← (MeasurableEmbedding.subtypeVal isClosed_frontier.measurableSet).lintegral_map,
    map_surfaceMeasure]

end SurfaceMeasure

section Energy

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup X] {Ω : Set F} {s : ℝ} {p : ℝ≥0∞} {f g : F → X}

/-- The boundary energy depends only on the class of the function for the surface measure. -/
theorem boundaryEnergy_congr_ae (h : f =ᵐ[boundaryMeasure Ω] g) :
    boundaryEnergy Ω s p f = boundaryEnergy Ω s p g := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- The class of an `Lᵖ(σ)` function lies in `W^{s,p}(∂Ω)` exactly when the function has finite
boundary energy. -/
@[simp]
theorem _root_.MeasureTheory.MemLp.toLp_mem_boundarySobolevSet_iff
    (hf : MemLp f p (boundaryMeasure Ω)) :
    hf.toLp f ∈ boundarySobolevSet Ω s p ↔ boundaryEnergy Ω s p f ≠ ∞ := by
  rw [mem_boundarySobolevSet_iff, boundaryEnergy_congr_ae hf.coeFn_toLp]

variable [SecondCountableTopology F]

/-- For `0 < p < ∞`, the boundary energy of order `s` is the Gagliardo–Slobodeckij energy of
order `s - 1 / p` for the surface measure, whose kernel exponent `d + (s - 1 / p) p` is
`d - 1 + s p`. -/
theorem boundaryEnergy_eq_slobodeckijEnergy [SFinite (boundaryMeasure Ω)] (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hg : AEStronglyMeasurable g (boundaryMeasure Ω)) :
    boundaryEnergy Ω s p g = slobodeckijEnergy (boundaryMeasure Ω) (s - 1 / p.toReal) p g := by
  have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  have hexp : (finrank ℝ F : ℝ) + (s - 1 / p.toReal) * p.toReal =
      (finrank ℝ F : ℝ) - 1 + s * p.toReal := by
    rw [sub_mul, one_div, inv_mul_cancel₀ hpr]
    ring
  rw [slobodeckijEnergy_eq_lintegral_lintegral hg, hexp, boundaryEnergy_def]

/-- **Minkowski's inequality for the boundary energy**: for `1 ≤ p < ∞` and an s-finite surface
measure, `[f + g]_{s,p,∂Ω} ≤ [f]_{s,p,∂Ω} + [g]_{s,p,∂Ω}` for a.e. strongly measurable `f` and
`g`, where `[g]_{s,p,∂Ω} = ([g]ᵖ_{s,p,∂Ω}) ^ (1 / p)`. For `p = ∞` the exponent `1 / p.toReal`
is `0` and the inequality reads `1 ≤ 1 + 1`. -/
theorem boundaryEnergy_add_rpow_le (Ω : Set F) [SFinite (boundaryMeasure Ω)] {s : ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : F → X}
    (hf : AEStronglyMeasurable f (boundaryMeasure Ω))
    (hg : AEStronglyMeasurable g (boundaryMeasure Ω)) :
    boundaryEnergy Ω s p (f + g) ^ (1 / p.toReal) ≤
      boundaryEnergy Ω s p f ^ (1 / p.toReal) + boundaryEnergy Ω s p g ^ (1 / p.toReal) := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero]
    exact le_add_self
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [boundaryEnergy_eq_slobodeckijEnergy hp0 hp' (hf.add hg),
    boundaryEnergy_eq_slobodeckijEnergy hp0 hp' hf, boundaryEnergy_eq_slobodeckijEnergy hp0 hp' hg]
  exact slobodeckijEnergy_add_rpow_le hp hf hg

end Energy

end TauCeti
