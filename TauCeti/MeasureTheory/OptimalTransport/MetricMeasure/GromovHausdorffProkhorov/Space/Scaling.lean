/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Parametrization
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Scaling

/-!
# Scaling in the Gromov–Hausdorff–Prokhorov space

Multiplying all distances of a compact metric probability space by a factor, and keeping its
measure, gives an operation on the space `TauCeti.GHPSpace` of classes. Limit theorems for large
random metric spaces are stated with it: distances are divided by a power of the size of the space.

The factor is any real number `a`, and distances are multiplied by `|a|`. For `a = 0` the carrier
collapses to a point.

`TauCeti.GHPSpace.scale` is defined on the chosen space in a class. It is computed on any space
`(X, μ)` in the class by the rule `MeasureTheory.ProbabilityMeasure.scale_toGHPSpace`: if `g` maps
`X` onto `Y` and multiplies distances by `|a|`, then the class of `(X, μ)` scaled by `a` is the
class of `(Y, μ.map g)`.

The scaled class depends continuously on the factor and the class together. This follows from two
Lipschitz bounds, one in the class for a fixed factor and one in the factor for a fixed class.

## Main definitions

* `TauCeti.GHPSpace.scale a p`: the class `p` with distances multiplied by `|a|`.

## Main results

* `MeasureTheory.ProbabilityMeasure.scale_toGHPSpace`: the scaled class, on any presentation.
* `TauCeti.GHPSpace.exists_surjective_measurePreserving_scale`: the chosen space in a class maps
  onto the one in the scaled class, preserving the measure and multiplying distances by `|a|`.
* `TauCeti.GHPSpace.scale_zero`, `TauCeti.GHPSpace.scale_one`, `TauCeti.GHPSpace.scale_scale`:
  scaling by `0` gives the class of a point, scaling by `1` does nothing, and factors multiply.
* `TauCeti.GHPSpace.scale_abs`, `TauCeti.GHPSpace.scale_neg`: only the absolute value of the factor
  matters.
* `TauCeti.GHPSpace.scale_injective`: scaling by a nonzero factor is injective.
* `TauCeti.GHPSpace.dist_scale_le`: scaling two classes by `a` multiplies their distance by at most
  `max |a| 1`.
* `TauCeti.GHPSpace.dist_scale_scale_le`: scaling one class by `a` and by `b` gives classes at
  distance at most `|a - b|` times the diameter of the carrier.
* `TauCeti.GHPSpace.continuous_scale`: scaling is jointly continuous in the factor and the class.

## References

* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/MeasuredScaling.lean`,
  `MeasuredGHSpace.scale`, `MeasuredGHSpace.dist_scale_le` and
  `MeasuredGHSpace.continuous_scale_joint`, for the scaling by positive factors in another
  representation, its Lipschitz bound in the class and its joint continuity.
-/

public section

noncomputable section

open Function MeasureTheory TopologicalSpace
open scoped ENNReal lp

universe u v

namespace TauCeti

namespace GHPSpace

/-- The class `p` with all distances multiplied by `|a|` and the same measure. It is the class of
the image, under multiplication by `a` in `ℓ^∞(ℕ, ℝ)`, of the Kuratowski copy of the chosen space in
`p`. For `a = 0` it is the class of a point. On any other space in the class, use
`MeasureTheory.ProbabilityMeasure.scale_toGHPSpace`. -/
def scale (a : ℝ) (p : GHPSpace) : GHPSpace :=
  let K := (NonemptyCompacts.kuratowskiEmbedding p.Rep).map (a • ·) (continuous_const_smul a)
  letI : MeasurableSpace ↥K := borel ↥K
  haveI : BorelSpace ↥K := ⟨rfl⟩
  toGHPSpace ↥K <| p.measure.map fun x ↦
    ⟨a • (kuratowskiMap p.Rep x : ℓ^∞(ℕ, ℝ)), Set.mem_image_of_mem _ (Subtype.coe_prop _)⟩

/-- The chosen space in a class `p` maps onto the chosen space in the scaled class `p.scale a`,
preserving the measure and multiplying all distances by `|a|`. -/
theorem exists_surjective_measurePreserving_scale (a : ℝ) (p : GHPSpace) :
    ∃ g : p.Rep → (p.scale a).Rep, Surjective g ∧ (∀ x y, dist (g x) (g y) = |a| * dist x y) ∧
      MeasurePreserving g (p.measure : Measure p.Rep)
        ((p.scale a).measure : Measure (p.scale a).Rep) := by
  let K := (NonemptyCompacts.kuratowskiEmbedding p.Rep).map (a • ·) (continuous_const_smul a)
  borelize ↥K
  let h (x : p.Rep) : ↥K :=
    ⟨a • (kuratowskiMap p.Rep x : ℓ^∞(ℕ, ℝ)), Set.mem_image_of_mem _ (Subtype.coe_prop _)⟩
  have hsurj : Surjective h := by
    rintro ⟨-, y, hy, rfl⟩
    obtain ⟨x, hx⟩ := (kuratowskiMap p.Rep).surjective ⟨y, hy⟩
    exact ⟨x, Subtype.ext (by simp only [h, hx])⟩
  have hdist (x y : p.Rep) : dist (h x) (h y) = |a| * dist x y := by
    rw [Subtype.dist_eq, dist_smul₀, Real.norm_eq_abs, ← Subtype.dist_eq,
      (kuratowskiMap p.Rep).dist_eq]
  have hmeas : Measurable h :=
    (LipschitzWith.of_dist_le' fun x y ↦ (hdist x y).le).continuous.measurable
  -- This is the definition of `scale`, whose carrier is `K` and whose map is `h`.
  have hscale : p.scale a = toGHPSpace ↥K (p.measure.map h) := rfl
  rw [hscale]
  obtain ⟨e, he⟩ :=
    areMeasuredIsometric_iff.1 (p.measure.map h).areMeasuredIsometric_measure_toGHPSpace.symm
  exact ⟨e ∘ h, e.surjective.comp hsurj, fun x y ↦ (e.dist_eq _ _).trans (hdist x y),
    he.comp (hmeas.measurePreserving _)⟩

end GHPSpace

section Presentation

variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X] {Y : Type v} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Scaling on any presentation.** If `g` maps `X` onto `Y` and multiplies all distances by `|a|`,
then scaling the class of `(X, μ)` by `a` gives the class of `(Y, μ.map g)`. For `a = 0` the space
`Y` is a point. -/
theorem _root_.MeasureTheory.ProbabilityMeasure.scale_toGHPSpace (μ : ProbabilityMeasure X) {a : ℝ}
    {g : X → Y} (hg : Surjective g) (hgd : ∀ x x', dist (g x) (g x') = |a| * dist x x') :
    (toGHPSpace X μ).scale a = toGHPSpace Y (μ.map g) := by
  have hgm : Measurable g :=
    (LipschitzWith.of_dist_le' fun x y ↦ (hgd x y).le).continuous.measurable
  obtain ⟨e, he⟩ := areMeasuredIsometric_iff.1 μ.areMeasuredIsometric_measure_toGHPSpace.symm
  obtain ⟨h, hh, hhd, hhm⟩ := (toGHPSpace X μ).exists_surjective_measurePreserving_scale a
  -- `h ∘ e` and `g` parametrize the two spaces by `(X, μ)`, with the same induced distances.
  have hdist (x x' : X) : dist (h (e x)) (h (e x')) = dist (g x) (g x') := by
    rw [hhd, e.dist_eq, hgd]
  have hle := (hhm.comp he).measurable.aemeasurable.ghpDist_le_of_denseRange (m := (μ : Measure X))
    hgm.aemeasurable (hh.comp e.surjective).denseRange hg.denseRange (η := 0)
    fun x x' ↦ by simp [hdist]
  rw [(hhm.comp he).map_eq, mul_zero] at hle
  rw [← ((toGHPSpace X μ).scale a).toGHPSpace_rep]
  refine dist_le_zero.1 ?_
  rwa [ProbabilityMeasure.dist_toGHPSpace, ProbabilityMeasure.toMeasure_map]

end Presentation

/-- The class of a one-point space is fixed by every scaling. -/
@[simp]
theorem _root_.MeasureTheory.ProbabilityMeasure.scale_toGHPSpace_of_subsingleton {X : Type u}
    [MetricSpace X] [Subsingleton X] [Nonempty X] [MeasurableSpace X] (μ : ProbabilityMeasure X)
    (a : ℝ) : (toGHPSpace X μ).scale a = toGHPSpace X μ := by
  simpa using μ.scale_toGHPSpace surjective_id (a := a) fun x y ↦ by simp [Subsingleton.elim x y]

namespace GHPSpace

/-- Only the absolute value of the factor matters. -/
@[simp]
theorem scale_abs (a : ℝ) (p : GHPSpace) : p.scale |a| = p.scale a := by
  obtain ⟨g, hg, hgd, -⟩ := p.exists_surjective_measurePreserving_scale a
  rw [← p.toGHPSpace_rep, p.measure.scale_toGHPSpace hg hgd,
    p.measure.scale_toGHPSpace hg (by simpa only [abs_abs] using hgd)]

/-- Opposite factors give the same scaling. -/
@[simp]
theorem scale_neg (a : ℝ) (p : GHPSpace) : p.scale (-a) = p.scale a := by
  rw [← scale_abs, abs_neg, scale_abs]

/-- Scaling by `0` gives the class of a point. -/
@[simp]
theorem scale_zero (p : GHPSpace) : p.scale 0 = toGHPSpace Unit (diracProba ()) := by
  have h : p.measure.map (fun _ ↦ ()) = diracProba () := by
    ext
    simp
  rw [← h, ← p.measure.scale_toGHPSpace (a := 0) (surjective_to_subsingleton _) (by simp),
    p.toGHPSpace_rep]

/-- Scaling by `1` does nothing. -/
@[simp]
theorem scale_one (p : GHPSpace) : p.scale 1 = p := by
  simpa using p.measure.scale_toGHPSpace surjective_id (a := 1) (by simp)

/-- Scaling by `a` and then by `b` is scaling by `b * a`. -/
@[simp]
theorem scale_scale (a b : ℝ) (p : GHPSpace) : (p.scale a).scale b = p.scale (b * a) := by
  obtain ⟨g, hg, hgd, hgm⟩ := p.exists_surjective_measurePreserving_scale a
  obtain ⟨h, hh, hhd, hhm⟩ := (p.scale a).exists_surjective_measurePreserving_scale b
  have hmap : p.measure.map (h ∘ g) = ((p.scale a).scale b).measure :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, (hhm.comp hgm).map_eq]
  have hscale : (toGHPSpace p.Rep p.measure).scale (b * a) = toGHPSpace _ (p.measure.map (h ∘ g)) :=
    p.measure.scale_toGHPSpace (hh.comp hg) fun x y ↦ by
      rw [comp_apply, comp_apply, hhd, hgd, abs_mul, mul_assoc]
  rw [p.toGHPSpace_rep, hmap, toGHPSpace_rep] at hscale
  exact hscale.symm

/-- For `a ≠ 0`, scaling by `a` is injective. For `a = 0`, every class is sent to that of a
point. -/
theorem scale_injective {a : ℝ} (ha : a ≠ 0) : Injective (scale a) :=
  LeftInverse.injective (g := scale a⁻¹) fun p ↦ by rw [scale_scale, inv_mul_cancel₀ ha, scale_one]

/-- **Scaling two classes by one factor** multiplies their distance by at most `max |a| 1`. For
`0 < |a| < 1` the constant cannot be replaced by `|a|`: scaling shrinks the carriers, but not the
masses that enter the Lévy–Prokhorov term. -/
theorem dist_scale_le (a : ℝ) (p q : GHPSpace) :
    dist (p.scale a) (q.scale a) ≤ max |a| 1 * dist p q := by
  obtain ⟨g, hg, hgd, hgm⟩ := p.exists_surjective_measurePreserving_scale a
  obtain ⟨h, hh, hhd, hhm⟩ := q.exists_surjective_measurePreserving_scale a
  rw [dist_def, dist_def, ← hgm.map_eq, ← hhm.map_eq]
  exact hg.denseRange.ghpDist_map_map_le_max_mul_of_dist_eq_mul hh.denseRange hgm.aemeasurable
    hhm.aemeasurable hgd hhd (ghpEDist_ne_top (by simp))

/-- **Scaling one class by two factors** `a` and `b` gives classes at distance at most `|a - b|`
times the diameter of the whole carrier. For the class of `(X, μ)` this is the diameter of `X`, by
`TauCeti.AreMeasuredIsometric.diam_univ`. -/
theorem dist_scale_scale_le (a b : ℝ) (p : GHPSpace) :
    dist (p.scale a) (p.scale b) ≤ |a - b| * Metric.diam (Set.univ : Set p.Rep) := by
  obtain ⟨g, hg, hgd, hgm⟩ := p.exists_surjective_measurePreserving_scale a
  obtain ⟨h, hh, hhd, hhm⟩ := p.exists_surjective_measurePreserving_scale b
  rw [dist_def, ← hgm.map_eq, ← hhm.map_eq]
  refine (hg.denseRange.ghpDist_map_map_le_abs_sub_mul_diam hh.denseRange hgm.aemeasurable
    hhm.aemeasurable hgd hhd).trans ?_
  gcongr ?_ * _
  exact abs_abs_sub_abs_le a b

/-- The class `p.scale a` depends continuously on the factor `a` and the class `p` together. -/
@[continuity, fun_prop]
theorem continuous_scale : Continuous fun z : ℝ × GHPSpace ↦ z.2.scale z.1 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, p⟩ ↦ tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun z ↦ (dist_triangle _ (p.scale z.1) _).trans
      (add_le_add (dist_scale_le z.1 z.2 p) (dist_scale_scale_le z.1 a p))) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

end GHPSpace

end TauCeti
