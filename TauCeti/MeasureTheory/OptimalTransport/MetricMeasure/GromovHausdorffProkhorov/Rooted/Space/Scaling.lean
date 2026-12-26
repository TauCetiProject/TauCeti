/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space.Scaling
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Estimates

/-!
# Scaling in the rooted Gromov–Hausdorff–Prokhorov space

Multiplying all distances of a rooted compact metric probability space by a factor, and keeping its
root and its measure, gives an operation on the space `TauCeti.RootedGHPSpace` of rooted classes.
The scaling limits of large random trees, rooted and with their mass measures, are stated with it.

As for the unrooted operation `TauCeti.GHPSpace.scale`, the factor is any real number `a`, and
distances are multiplied by `|a|`. For `a = 0` the carrier collapses to its root.

`TauCeti.RootedGHPSpace.scale` is defined from the scaled unrooted class, by carrying the root
along. It is computed on any rooted space `(X, x₀, μ)` in the class by the rule
`TauCeti.RootedGHPSpace.scale_toRootedGHPSpace`: if `g` maps `X` onto `Y` and multiplies distances
by `|a|`, then the class of `(X, x₀, μ)` scaled by `a` is the class of `(Y, g x₀, μ.map g)`.

## Main definitions

* `TauCeti.RootedGHPSpace.scale a p`: the rooted class `p` with distances multiplied by `|a|`.

## Main results

* `TauCeti.RootedGHPSpace.scale_toRootedGHPSpace`: the scaled class, on any presentation.
* `TauCeti.RootedGHPSpace.exists_surjective_measurePreserving_scale`: the chosen space in a class
  maps onto the one in the scaled class, preserving the root and the measure and multiplying
  distances by `|a|`.
* `TauCeti.RootedGHPSpace.forgetRoot_scale`: scaling commutes with forgetting the root.
* `TauCeti.RootedGHPSpace.scale_zero`, `TauCeti.RootedGHPSpace.scale_one`,
  `TauCeti.RootedGHPSpace.scale_scale`: scaling by `0` gives the class of a point, scaling by `1`
  does nothing, and factors multiply.
* `TauCeti.RootedGHPSpace.scale_abs`, `TauCeti.RootedGHPSpace.scale_neg`: only the absolute value of
  the factor matters.
* `TauCeti.RootedGHPSpace.scale_injective`: scaling by a nonzero factor is injective.

## References

* See also random-trees-lean v1.0.1, `BGW/MetricMeasure/RootedScaling.lean`,
  `RootedMeasuredGHSpace.scale`, for the scaling by positive factors in another representation.
-/

public section

noncomputable section

open Function MeasureTheory

universe u v

namespace TauCeti

namespace RootedGHPSpace

/-- The chosen rooted space in a class `p` maps onto the chosen space in the scaled unrooted class
`p.forgetRoot.scale a`, preserving the measure and multiplying all distances by `|a|`. -/
private theorem exists_surjective_measurePreserving_scale_forgetRoot (a : ℝ) (p : RootedGHPSpace) :
    ∃ g : p.Rep → (p.forgetRoot.scale a).Rep, Surjective g ∧
      (∀ x y, dist (g x) (g y) = |a| * dist x y) ∧
      MeasurePreserving g (p.measure : Measure p.Rep)
        ((p.forgetRoot.scale a).measure : Measure (p.forgetRoot.scale a).Rep) := by
  obtain ⟨g, hg, hgd, hgm⟩ := p.forgetRoot.exists_surjective_measurePreserving_scale a
  obtain ⟨e, he⟩ := areMeasuredIsometric_iff.1 <| toGHPSpace_eq_toGHPSpace_iff.1 <|
    p.forgetRoot_def.symm.trans p.forgetRoot.toGHPSpace_rep.symm
  exact ⟨g ∘ e, hg.comp e.surjective, fun x y ↦ (hgd _ _).trans (by rw [e.dist_eq]), hgm.comp he⟩

/-- The rooted class `p` with all distances multiplied by `|a|`, and the same root and measure. Its
carrier is the one of the scaled unrooted class, rooted at the image of the root of `p` under a map
that preserves the measure and multiplies distances by `|a|`; the class does not depend on this map.
For `a = 0` it is the class of a point. On any rooted space in the class, use
`TauCeti.RootedGHPSpace.scale_toRootedGHPSpace`. -/
def scale (a : ℝ) (p : RootedGHPSpace) : RootedGHPSpace :=
  toRootedGHPSpace (p.forgetRoot.scale a).Rep
    ((p.exists_surjective_measurePreserving_scale_forgetRoot a).choose p.root)
    (p.forgetRoot.scale a).measure

/-- The chosen space in a rooted class `p` maps onto the chosen space in the scaled class
`p.scale a`, preserving the root and the measure and multiplying all distances by `|a|`. -/
theorem exists_surjective_measurePreserving_scale (a : ℝ) (p : RootedGHPSpace) :
    ∃ g : p.Rep → (p.scale a).Rep, Surjective g ∧ (∀ x y, dist (g x) (g y) = |a| * dist x y) ∧
      MeasurePreserving g (p.measure : Measure p.Rep)
        ((p.scale a).measure : Measure (p.scale a).Rep) ∧ g p.root = (p.scale a).root := by
  have h := p.exists_surjective_measurePreserving_scale_forgetRoot a
  obtain ⟨hg, hgd, hgm⟩ := h.choose_spec
  have hscale : p.scale a = toRootedGHPSpace (p.forgetRoot.scale a).Rep (h.choose p.root)
      (p.forgetRoot.scale a).measure := by rw [scale]
  obtain ⟨e, he, her⟩ := toRootedGHPSpace_eq_toRootedGHPSpace_iff.1 <|
    hscale.symm.trans (p.scale a).toRootedGHPSpace_rep.symm
  exact ⟨e ∘ h.choose, e.surjective.comp hg, fun x y ↦ (e.dist_eq _ _).trans (hgd x y),
    he.comp hgm, her⟩

section Presentation

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {Y : Type v} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Scaling on any presentation.** If `g` maps `X` onto `Y` and multiplies all distances by `|a|`,
then scaling the class of `(X, x₀, μ)` by `a` gives the class of `(Y, g x₀, μ.map g)`. For `a = 0`
the space `Y` is a point. -/
theorem scale_toRootedGHPSpace (x₀ : X) (μ : ProbabilityMeasure X) {a : ℝ} {g : X → Y}
    (hg : Surjective g) (hgd : ∀ x x', dist (g x) (g x') = |a| * dist x x') :
    (toRootedGHPSpace X x₀ μ).scale a = toRootedGHPSpace Y (g x₀) (μ.map g) := by
  have hgm : Measurable g :=
    (LipschitzWith.of_dist_le' fun x y ↦ (hgd x y).le).continuous.measurable
  obtain ⟨e, he, her⟩ := toRootedGHPSpace_eq_toRootedGHPSpace_iff.1
    (toRootedGHPSpace X x₀ μ).toRootedGHPSpace_rep.symm
  obtain ⟨h, hh, hhd, hhm, hhr⟩ :=
    (toRootedGHPSpace X x₀ μ).exists_surjective_measurePreserving_scale a
  -- `h ∘ e` and `g` parametrize the two spaces by `(X, x₀, μ)`, with the same induced distances.
  have hdist (x x' : X) : dist (h (e x)) (h (e x')) = dist (g x) (g x') := by
    rw [hhd, e.dist_eq, hgd]
  have hle := (hhm.comp he).measurable.aemeasurable.rootedGHPDist_le_of_denseRange
    (m := (μ : Measure X)) hgm.aemeasurable (hh.comp e.surjective).denseRange hg.denseRange (η := 0)
    (fun x x' ↦ by simp [hdist]) x₀
  rw [(hhm.comp he).map_eq, comp_apply, her, hhr, mul_zero] at hle
  rw [← ((toRootedGHPSpace X x₀ μ).scale a).toRootedGHPSpace_rep]
  refine dist_le_zero.1 ?_
  rwa [dist_toRootedGHPSpace, ProbabilityMeasure.toMeasure_map]

end Presentation

/-- The class of a one-point space is fixed by every scaling. -/
@[simp]
theorem scale_toRootedGHPSpace_of_subsingleton {X : Type u} [MetricSpace X] [Subsingleton X]
    [MeasurableSpace X] (x₀ : X) (μ : ProbabilityMeasure X) (a : ℝ) :
    (toRootedGHPSpace X x₀ μ).scale a = toRootedGHPSpace X x₀ μ := by
  simpa using scale_toRootedGHPSpace x₀ μ surjective_id (a := a)
    fun x y ↦ by simp [Subsingleton.elim x y]

/-- Scaling commutes with forgetting the root. -/
@[simp]
theorem forgetRoot_scale (a : ℝ) (p : RootedGHPSpace) :
    (p.scale a).forgetRoot = p.forgetRoot.scale a := by
  rw [scale, forgetRoot_toRootedGHPSpace, GHPSpace.toGHPSpace_rep]

/-- Only the absolute value of the factor matters. -/
@[simp]
theorem scale_abs (a : ℝ) (p : RootedGHPSpace) : p.scale |a| = p.scale a := by
  obtain ⟨g, hg, hgd, -⟩ := p.exists_surjective_measurePreserving_scale a
  rw [← p.toRootedGHPSpace_rep, scale_toRootedGHPSpace _ _ hg hgd,
    scale_toRootedGHPSpace _ _ hg (by simpa only [abs_abs] using hgd)]

/-- Opposite factors give the same scaling. -/
@[simp]
theorem scale_neg (a : ℝ) (p : RootedGHPSpace) : p.scale (-a) = p.scale a := by
  rw [← scale_abs, abs_neg, scale_abs]

/-- Scaling by `0` gives the class of a point. -/
@[simp]
theorem scale_zero (p : RootedGHPSpace) :
    p.scale 0 = toRootedGHPSpace Unit () (diracProba ()) := by
  have h : p.measure.map (fun _ ↦ ()) = diracProba () := by
    ext
    simp
  have hscale := scale_toRootedGHPSpace p.root p.measure (a := 0) (g := fun _ ↦ ())
    (surjective_to_subsingleton _) (by simp)
  rwa [p.toRootedGHPSpace_rep, h] at hscale

/-- Scaling by `1` does nothing. -/
@[simp]
theorem scale_one (p : RootedGHPSpace) : p.scale 1 = p := by
  simpa using scale_toRootedGHPSpace p.root p.measure surjective_id (a := 1) (by simp)

/-- Scaling by `a` and then by `b` is scaling by `b * a`. -/
@[simp]
theorem scale_scale (a b : ℝ) (p : RootedGHPSpace) : (p.scale a).scale b = p.scale (b * a) := by
  obtain ⟨g, hg, hgd, hgm, hgr⟩ := p.exists_surjective_measurePreserving_scale a
  obtain ⟨h, hh, hhd, hhm, hhr⟩ := (p.scale a).exists_surjective_measurePreserving_scale b
  have hmap : p.measure.map (h ∘ g) = ((p.scale a).scale b).measure :=
    ProbabilityMeasure.toMeasure_injective <| by
      rw [ProbabilityMeasure.toMeasure_map, (hhm.comp hgm).map_eq]
  have hscale := scale_toRootedGHPSpace p.root p.measure (a := b * a) (hh.comp hg) fun x y ↦ by
    rw [comp_apply, comp_apply, hhd, hgd, abs_mul, mul_assoc]
  rw [p.toRootedGHPSpace_rep, hmap, comp_apply, hgr, hhr, toRootedGHPSpace_rep] at hscale
  exact hscale.symm

/-- For `a ≠ 0`, scaling by `a` is injective. For `a = 0`, every class is sent to that of a
point. -/
theorem scale_injective {a : ℝ} (ha : a ≠ 0) : Injective (scale a) :=
  LeftInverse.injective (g := scale a⁻¹) fun p ↦ by rw [scale_scale, inv_mul_cancel₀ ha, scale_one]

end RootedGHPSpace

end TauCeti
