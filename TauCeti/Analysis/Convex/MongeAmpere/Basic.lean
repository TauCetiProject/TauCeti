/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Convex.Subgradient.Image
public import TauCeti.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.SlopeSets
import TauCeti.Analysis.InnerProductSpace.Positive.Determinant
import TauCeti.MeasureTheory.Measure.Smul
import TauCeti.Topology.Bornology.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# The Aleksandrov Monge–Ampère measure of a convex function

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
let `f : E → EReal` be convex (convex real epigraph, never `⊥`), with `D` the interior of its
effective domain `{x | f x ≠ ⊤}`. The *subgradient image* of a set `s` is
`∂f(s) = ⋃ x ∈ s, ∂f(x)` (`TauCeti.subgradientImage`), the union of the subdifferentials of `f`
for the inner product. The *Aleksandrov Monge–Ampère measure* of `f` is

  `MA_f(s) = μ(∂f(s ∩ D))`

for Borel `s`. It gives the weak (Aleksandrov) sense in which a merely convex function solves
the Monge–Ampère equation `det D²f = ν`. The same formula defines a measure for every `μ`
absolutely continuous with respect to a Haar measure, such as the weighted measure
`s ↦ ∫_{∂f(s ∩ D)} g` for `μ = volume.withDensity g`.

That `s ↦ μ(∂f(s ∩ D))` is a measure rests on two facts.

* A point `y` that is a subgradient at two distinct points `x₁ ≠ x₂` is a point where the
  conjugate `f⋆` has the two subgradients `x₁` and `x₂`, so `f⋆` is not differentiable there.
  By Rademacher's theorem for the convex function `f⋆`, such points form a `μ`-null set
  (`TauCeti.measure_setOf_exists_ne_mem_subdifferential_eq_zero`); this needs no convexity of `f`.
  Hence the subgradient images of disjoint sets are almost disjoint.
* The subgradient image of a compact subset of `D` is compact
  (`TauCeti.isCompact_subgradientImage`). Open subsets of `D` are σ-compact, so their
  subgradient images are measurable; complements are handled by the almost-disjointness, so the
  subgradient image of every Borel subset of `D` is null measurable
  (`TauCeti.nullMeasurableSet_subgradientImage`).

A finite convex function `u` on an open convex set `Ω` is covered by extending it by `⊤` off `Ω`;
then `D = Ω` and the subdifferential is the set of `y` with `u x + ⟪x' - x, y⟫ ≤ u x'` for all
`x' ∈ Ω` (`TauCeti.mongeAmpereMeasure_ite_apply`).

For a convex function that is twice differentiable on `D`, the Aleksandrov measure is the
classical one, `MA_f = det (D²f) dx` on `D`
(`MeasureTheory.Measure.mongeAmpereMeasure_eq_withDensity_det`).
On `D` the subdifferential is the gradient, so `MA_f(s) = μ(∇f(s ∩ D))`. This is computed by the
change of variables formula along the gradient
(`TauCeti.withDensity_image_gradient_eq_setLIntegral`): on a set where the subdifferential is the
single gradient `∇f x` and has a positive derivative `H x`, the gradient is injective where `H x`
is nondegenerate (`TauCeti.apply_sub_eq_zero_of_isLittleO_subdifferentialNhds`) and maps
the set where `H x` is degenerate to a null set. A derivative of the subdifferential is positive
(`TauCeti.isPositive_of_isLittleO_subdifferentialNhds`). The formula also holds when `f` fails to be
twice differentiable on a set `N` which is null both for `μ` and for `MA_f`
(`MeasureTheory.Measure.mongeAmpereMeasure_eq_withDensity_det_of_null`).

The *Aleksandrov maximum principle* bounds a convex function by its Monge–Ampère mass: if `u` is
convex on a bounded open convex `Ω`, continuous on the closure and nonnegative on the frontier,
then `max (-u x₀) 0 ^ n ≤ C diam(Ω) ^ (n - 1) dist(x₀, ∂Ω) MA_u(Ω)` for `x₀ ∈ Ω`, with
`C = 2 ^ (n + 1) / μ (ball 0 1)`
(`TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure`). Every slope `p` of an
affine function through `(x₀, u x₀)` lying below `u` on the frontier is a subgradient of `u` at
some point of `Ω` (`TauCeti.exists_forall_add_inner_le_of_forall_frontier`). When `u ≥ 0` on the
frontier and `u x₀ < 0`, these slopes include a convex set containing a ball of radius
`-u x₀ / diam Ω` and a point of norm `-u x₀ / dist(x₀, ∂Ω)`, and the volume of such a set is
bounded below by `Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le`.

## Main definitions

* `TauCeti.mongeAmpereMeasure μ f` — the Aleksandrov Monge–Ampère measure of `f`; it is `0` when
  `f` is not convex or `μ` is not absolutely continuous with respect to a Haar measure.

## Main statements

* `TauCeti.measure_setOf_exists_ne_mem_subdifferential_eq_zero` and
  `TauCeti.aedisjoint_subgradientImage` — almost no point is a subgradient at two distinct points,
  so subgradient images of disjoint sets are almost disjoint;
* `TauCeti.mongeAmpereMeasure_apply` — `MA_f(s) = μ(∂f(s ∩ D))` for measurable `s`;
* `MeasureTheory.Measure.mongeAmpereMeasure_ne_zero_of_smul_restrict_le` — a positive lower bound
  on a set of positive measure makes the Monge–Ampère measure nonzero;
* `MeasureTheory.Measure.convexOn_of_mongeAmpereMeasure_ne_zero` and
  `MeasureTheory.Measure.convexOn_of_smul_restrict_le_mongeAmpereMeasure_ite` — convexity of a real
  function on its domain follows from nonzero Monge–Ampère measure or a positive lower bound on
  the open domain;
* `MeasureTheory.Measure.subset_of_smul_restrict_le_mongeAmpereMeasure_ite` — an open set on which
  the measure has a positive lower bound lies in the domain;
* `TauCeti.mongeAmpereMeasure_add` and `TauCeti.mongeAmpereMeasure_mono` — `MA_f` is additive and
  monotone in the reference measure, among measures absolutely continuous with respect to an
  additive Haar measure;
* `TauCeti.mongeAmpereMeasure_compl_interior` — `MA_f` is concentrated on `D`;
* `TauCeti.mongeAmpereMeasure_lt_top` and `TauCeti.isLocallyFiniteMeasure_comap_mongeAmpereMeasure`
  — when `μ` is finite on compact sets, `MA_f` is finite on compact subsets of `D`, so it is a
  locally finite measure on `D`;
* `TauCeti.sigmaFinite_mongeAmpereMeasure` — when `μ` is finite on compact sets, `MA_f` is
  σ-finite for every `f`;
* `TauCeti.mongeAmpereMeasure_ite_apply` — the formula for a finite convex function on an open
  set;
* `TauCeti.mongeAmpereMeasure_ite_le_of_le_of_eqOn` — if `u ≤ v` on an open set and `v` is
  convex, the measure of `u` is at most that of `v` on sets where the two functions agree;
* `TauCeti.mongeAmpereMeasure_ite_singleton_le_add` — adding a convex function does not decrease
  the measure of a point;
* `TauCeti.mongeAmpereMeasure_ite_const` — in positive dimension, a constant extended by `⊤` off
  any set has zero Monge–Ampère measure;
* `TauCeti.mongeAmpereMeasure_ite_of_subsingleton` — in dimension zero, the Monge–Ampère measure
  of a function extended by `⊤` off `Ω` is `μ` restricted to `Ω`;
* `TauCeti.mongeAmpereMeasure_ite_eq_restrict` and
  `TauCeti.mongeAmpereMeasure_ite_toReal_eq_restrict` — the measure is local: restricting a convex
  function to an open convex subset restricts its Monge–Ampère measure;
* `MeasureTheory.Measure.mongeAmpereMeasure_ite_interior` — restricting a convex function to the
  interior of its domain does not change its Monge–Ampère measure;
* `TauCeti.withDensity_restrict_le_mongeAmpereMeasure` and
  `TauCeti.mongeAmpereMeasure_le_withDensity_restrict` — comparison of a density with the
  Monge–Ampère measure on an open convex subset;
* `TauCeti.injOn_gradient_inter_setOf_det_ne_zero` — the gradient is injective on the points
  where the subdifferential is the single gradient with an expansion of nonzero determinant;
* `TauCeti.withDensity_image_gradient_eq_setLIntegral` — the change of variables formula
  `∫_{∇F(t)} g dμ = ∫_t det (H x) g (∇F x) dμ` along the gradient of a convex function, on a set
  `t` where the subdifferential is the single gradient with positive derivative `H x`;
* `MeasureTheory.Measure.mongeAmpereMeasure_eq_withDensity_det_of_null` and
  `MeasureTheory.Measure.mongeAmpereMeasure_ite_eq_withDensity_det_of_null` — for a convex
  function twice differentiable off a set which is null for `μ` and for the Aleksandrov measure,
  that measure is `det (D²f) dx` on the interior of the effective domain;
* `MeasureTheory.Measure.mongeAmpereMeasure_eq_withDensity_det`,
  `MeasureTheory.Measure.mongeAmpereMeasure_coe_eq_withDensity_det` and
  `MeasureTheory.Measure.mongeAmpereMeasure_ite_eq_withDensity_det` — in particular this holds
  for a twice differentiable convex function; the interior of the effective domain is all of `E` for
  a real function convex on `E`;
* `TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure` — **the Aleksandrov
  maximum principle**.

## References

* A. D. Aleksandrov, *Dirichlet's problem for the equation Det ‖z_{ij}‖ = φ(z₁, …, zₙ, z, x₁, …,
  xₙ). I*, Vestnik Leningrad. Univ. Ser. Mat. Meh. Astr. 13 (1958), 5–24.
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Progress in Nonlinear Differential
  Equations and Their Applications 89, Birkhäuser, 2016, §1.1, in particular Theorem 1.1.13, and
  §1.4 for the Aleksandrov maximum principle.
* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, EMS, 2017, §2.1, in particular Theorem 2.3.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Measure Set Filter Metric Module
open scoped Topology ENNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → EReal}

section Overlap

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **Almost no point is a subgradient at two distinct points.** For any `f : E → EReal` on a
finite-dimensional real inner product space, the set of `y` lying in the subdifferentials of `f`
at two distinct points is null for every additive Haar measure. -/
theorem measure_setOf_exists_ne_mem_subdifferential_eq_zero (f : E → EReal) :
    μ {y | ∃ x₁ x₂, x₁ ≠ x₂ ∧ y ∈ subdifferential (innerₗ E) f x₁ ∧
      y ∈ subdifferential (innerₗ E) f x₂} = 0 := by
  by_cases hdom : ∃ x, f x ≠ ⊤
  · obtain ⟨x₀, hx₀⟩ := hdom
    refine measure_mono_null ?_ (ae_iff.1 (ae_eventually_ne_top_and_differentiableAt_toReal
      (μ := μ) (convex_epigraph_fenchelConjugate (innerₗ E) f)
      (fenchelConjugate_ne_bot (innerₗ E) hx₀)))
    rintro y ⟨x₁, x₂, hne, h₁, h₂⟩ hy
    have h₁' := mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) h₁
    have h₂' := mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) h₂
    rw [flip_innerₗ] at h₁' h₂'
    obtain ⟨hev, hd⟩ := hy (ne_top_of_mem_subdifferential _ h₁')
    exact hne ((hasGradientAt_toReal_of_mem_subdifferential h₁' hev hd).unique
      (hasGradientAt_toReal_of_mem_subdifferential h₂' hev hd))
  · simp only [not_exists, not_not] at hdom
    refine measure_mono_null ?_ measure_empty
    rintro y ⟨x₁, -, -, h₁, -⟩
    exact ne_top_of_mem_subdifferential _ h₁ (hdom x₁)

/-- **Subgradient images of disjoint sets are almost disjoint.** For any `f : E → EReal` on a
finite-dimensional real inner product space, the subgradient images of disjoint sets meet in a
null set for every additive Haar measure. -/
theorem aedisjoint_subgradientImage (f : E → EReal) {s t : Set E} (hst : Disjoint s t) :
    AEDisjoint μ (subgradientImage (innerₗ E) f s) (subgradientImage (innerₗ E) f t) := by
  refine measure_mono_null ?_ (measure_setOf_exists_ne_mem_subdifferential_eq_zero μ f)
  rintro y ⟨h₁, h₂⟩
  obtain ⟨x₁, hx₁, h₁⟩ := (mem_subgradientImage_iff _).1 h₁
  obtain ⟨x₂, hx₂, h₂⟩ := (mem_subgradientImage_iff _).1 h₂
  exact ⟨x₁, x₂, hst.ne_of_mem hx₁ hx₂, h₁, h₂⟩

end Overlap

section Convex

variable (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
include hf

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **Subgradient images of Borel subsets of the domain are null measurable.** For a convex
`f : E → EReal` on a finite-dimensional real inner product space, the subgradient image of the
part of a measurable set inside the interior of the effective domain is null measurable for every
additive Haar measure. If `f` takes the value `⊥`, then no point has a subgradient and the image
is empty. -/
theorem nullMeasurableSet_subgradientImage {s : Set E} (hs : MeasurableSet s) :
    NullMeasurableSet (subgradientImage (innerₗ E) f (s ∩ interior {x | f x ≠ ⊤})) μ := by
  set D := interior {x | f x ≠ ⊤}
  by_cases hbot : ∀ x, f x ≠ ⊥
  swap
  · convert MeasurableSet.empty.nullMeasurableSet
    refine eq_empty_of_forall_notMem fun y hy => hbot ?_
    obtain ⟨x, -, hx⟩ := (mem_subgradientImage_iff _).1 hy
    exact apply_ne_bot_of_mem_subdifferential _ hx
  -- On open sets: an open subset of `D` is a countable union of compact sets.
  have hopen : ∀ U, IsOpen U → NullMeasurableSet (subgradientImage (innerₗ E) f (U ∩ D)) μ := by
    intro U hU
    have : LocallyCompactSpace (U ∩ D : Set E) := (hU.inter isOpen_interior).locallyCompactSpace
    obtain ⟨K, hK, hKU⟩ := isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstance :
      SigmaCompactSpace (U ∩ D : Set E))
    rw [← hKU, subgradientImage_iUnion]
    refine NullMeasurableSet.iUnion fun n => ?_
    refine (isCompact_subgradientImage hf hbot (hK n) fun x hx => ?_).isClosed
      |>.measurableSet.nullMeasurableSet
    exact (hKU ▸ mem_iUnion_of_mem n hx : x ∈ U ∩ D).2
  refine MeasurableSet.induction_on_open
    (C := fun t _ => NullMeasurableSet (subgradientImage (innerₗ E) f (t ∩ D)) μ) hopen ?_ ?_ s hs
  · -- On complements: the subgradient images of `t` and `tᶜ` are almost disjoint and cover the
    -- subgradient image of `D`.
    intro t _ ht
    refine ((hopen univ isOpen_univ).diff ht).congr (ae_eq_set.2 ⟨?_, ?_⟩)
    · refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := μ))
      obtain ⟨⟨hyD, hyt⟩, hytc⟩ := hy
      obtain ⟨x, ⟨-, hx⟩, hyx⟩ := (mem_subgradientImage_iff _).1 hyD
      by_cases hxt : x ∈ t
      · exact hyt ((mem_subgradientImage_iff _).2 ⟨x, ⟨hxt, hx⟩, hyx⟩)
      · exact hytc ((mem_subgradientImage_iff _).2 ⟨x, ⟨hxt, hx⟩, hyx⟩)
    · refine measure_mono_null (fun y hy => ?_) (aedisjoint_subgradientImage μ f
        (disjoint_compl_left.mono inter_subset_left inter_subset_left :
          Disjoint (tᶜ ∩ D) (t ∩ D)))
      obtain ⟨hytc, hy'⟩ := hy
      obtain ⟨x, hx, hyx⟩ := (mem_subgradientImage_iff _).1 hytc
      refine ⟨hytc, ?_⟩
      by_contra hyt
      exact hy' ⟨(mem_subgradientImage_iff _).2 ⟨x, ⟨mem_univ x, hx.2⟩, hyx⟩, hyt⟩
  · -- On countable unions: the subgradient image commutes with unions.
    intro g _ _ hg
    simpa only [iUnion_inter, subgradientImage_iUnion] using NullMeasurableSet.iUnion hg

end Convex

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Classical in
/-- The **Aleksandrov Monge–Ampère measure** of `f : E → EReal` with respect to a measure `μ`
that is absolutely continuous with respect to an additive Haar measure. When `f` is convex
(convex real epigraph, never `⊥`), it is the measure with `MA_f(s) = μ(∂f(s ∩ D))` for
measurable `s`, where `D` is the interior of the effective domain and `∂f` the subgradient image
for the inner product (`mongeAmpereMeasure_apply`). For an additive Haar `μ` this is the
Aleksandrov measure; for `μ = ν.withDensity g` it is the weighted measure `∫_{∂f(s ∩ D)} g dν`.
If `f` is not convex, or `μ` is not absolutely continuous with respect to a Haar measure, it is
`0`. -/
def mongeAmpereMeasure (μ : Measure E) (f : E → EReal) : Measure E :=
  if h : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ (∀ x, f x ≠ ⊥) ∧
      ∃ ν : Measure E, ν.IsAddHaarMeasure ∧ μ ≪ ν then
    Measure.ofMeasurable
      (fun s _ => μ (subgradientImage (innerₗ E) f (s ∩ interior {x | f x ≠ ⊤})))
      (by simp) fun g hg hd => by
        obtain ⟨hf, _, ν, _, hμ⟩ := h
        simp only [iUnion_inter, subgradientImage_iUnion]
        exact measure_iUnion₀
          (fun i j hij => hμ (aedisjoint_subgradientImage ν f
            ((hd hij).mono inter_subset_left inter_subset_left)))
          fun i => (nullMeasurableSet_subgradientImage hf ν (hg i)).mono_ac hμ
  else 0

variable (μ : Measure E) {ν : Measure E} [ν.IsAddHaarMeasure]

/-- The Aleksandrov Monge–Ampère measure of a convex function evaluated on a measurable set `s` is
the measure of the subgradient image of the part of `s` in the interior of the effective domain. -/
theorem mongeAmpereMeasure_apply (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) (hμ : μ ≪ ν) {s : Set E} (hs : MeasurableSet s) :
    mongeAmpereMeasure μ f s =
      μ (subgradientImage (innerₗ E) f (s ∩ interior {x | f x ≠ ⊤})) := by
  rw [mongeAmpereMeasure, dite_eq_left ⟨hf, hbot, ν, inferInstance, hμ⟩, ofMeasurable_apply _ hs]

/-- The Aleksandrov Monge–Ampère measure of a function whose real epigraph is not convex is
`0`. -/
theorem mongeAmpereMeasure_eq_zero_of_not_convex (hf : ¬Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    mongeAmpereMeasure μ f = 0 := by
  rw [mongeAmpereMeasure, dite_eq_right fun h => hf h.1]

/-- A positive lower bound on a set of positive reference measure forces the Monge–Ampère
measure to be nonzero. -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_ne_zero_of_smul_restrict_le
    {s : Set E} {lam : ℝ≥0∞} (hlam : 0 < lam) (hs : 0 < μ s)
    (hlo : lam • μ.restrict s ≤ mongeAmpereMeasure μ f) : mongeAmpereMeasure μ f ≠ 0 := by
  intro h0
  rw [h0, Measure.nonpos_iff_eq_zero', Measure.ennreal_smul_eq_zero,
    Measure.restrict_eq_zero] at hlo
  exact hlo.elim hlam.ne' hs.ne'

/-- A real function is convex on `Ω` if its extension by `⊤` off `Ω` has nonzero Monge–Ampère
measure. -/
theorem _root_.MeasureTheory.Measure.convexOn_of_mongeAmpereMeasure_ne_zero
    {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}
    (h : mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤) ≠ 0) :
    ConvexOn ℝ Ω u := by
  refine convexOn_iff_convex_epigraph_ite.2 ?_
  by_contra hf
  exact h (mongeAmpereMeasure_eq_zero_of_not_convex μ hf)

/-- A positive lower bound `λ μ.restrict Ω ≤ MA_u` on an open set `Ω` forces `u` to be convex on
`Ω`, where `MA_u` is the measure of `u` extended by `⊤` off `Ω`. -/
theorem _root_.MeasureTheory.Measure.convexOn_of_smul_restrict_le_mongeAmpereMeasure_ite
    [μ.IsOpenPosMeasure] {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} {lam : ℝ≥0∞}
    (hΩ : IsOpen Ω) (hlam : 0 < lam)
    (hlo : lam • μ.restrict Ω ≤ mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤)) :
    ConvexOn ℝ Ω u := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨convex_empty, fun x hx ↦ hx.elim⟩
  exact μ.convexOn_of_mongeAmpereMeasure_ne_zero
    (μ.mongeAmpereMeasure_ne_zero_of_smul_restrict_le hlam (hΩ.measure_pos μ hne) hlo)

/-- The Aleksandrov Monge–Ampère measure of a function taking the value `⊥` is `0`. -/
theorem mongeAmpereMeasure_eq_zero_of_eq_bot {x : E} (hx : f x = ⊥) :
    mongeAmpereMeasure μ f = 0 := by
  rw [mongeAmpereMeasure, dite_eq_right fun h => h.2.1 x hx]

/-- The Aleksandrov Monge–Ampère measure with respect to a measure that is not absolutely
continuous with respect to an additive Haar measure is `0`. -/
theorem mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous (hμ : ¬μ ≪ ν) :
    mongeAmpereMeasure μ f = 0 := by
  rw [mongeAmpereMeasure, dite_eq_right]
  rintro ⟨-, -, ν', _, hμ'⟩
  exact hμ (hμ'.trans (absolutelyContinuous_isAddHaarMeasure ν' ν))

omit μ in
/-- The Aleksandrov Monge–Ampère measure is additive in the reference measure, among measures
absolutely continuous with respect to an additive Haar measure. -/
theorem mongeAmpereMeasure_add {μ₁ μ₂ : Measure E} (hμ₁ : μ₁ ≪ ν) (hμ₂ : μ₂ ≪ ν) :
    mongeAmpereMeasure (μ₁ + μ₂) f = mongeAmpereMeasure μ₁ f + mongeAmpereMeasure μ₂ f := by
  by_cases hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}
  · by_cases hbot : ∀ x, f x ≠ ⊥
    · ext s hs
      rw [add_apply, mongeAmpereMeasure_apply _ hf hbot (hμ₁.add_left hμ₂) hs,
        mongeAmpereMeasure_apply _ hf hbot hμ₁ hs, mongeAmpereMeasure_apply _ hf hbot hμ₂ hs,
        add_apply]
    · obtain ⟨x, hx⟩ := not_forall_not.1 hbot
      simp only [mongeAmpereMeasure_eq_zero_of_eq_bot _ hx, add_zero]
  · simp only [mongeAmpereMeasure_eq_zero_of_not_convex _ hf, add_zero]

omit μ in
/-- The Aleksandrov Monge–Ampère measure is monotone in the reference measure, provided the larger
measure is absolutely continuous with respect to an additive Haar measure. -/
theorem mongeAmpereMeasure_mono {μ₁ μ₂ : Measure E} (h : μ₁ ≤ μ₂) (hμ₂ : μ₂ ≪ ν) :
    mongeAmpereMeasure μ₁ f ≤ mongeAmpereMeasure μ₂ f := by
  by_cases hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}
  · by_cases hbot : ∀ x, f x ≠ ⊥
    · refine Measure.le_iff.2 fun s hs => ?_
      rw [mongeAmpereMeasure_apply _ hf hbot ((absolutelyContinuous_of_le h).trans hμ₂) hs,
        mongeAmpereMeasure_apply _ hf hbot hμ₂ hs]
      exact h _
    · obtain ⟨x, hx⟩ := not_forall_not.1 hbot
      simp only [mongeAmpereMeasure_eq_zero_of_eq_bot _ hx, le_rfl]
  · simp only [mongeAmpereMeasure_eq_zero_of_not_convex _ hf, le_rfl]

/-- The Aleksandrov Monge–Ampère measure is concentrated on the interior of the effective
domain. -/
@[simp]
theorem mongeAmpereMeasure_compl_interior :
    mongeAmpereMeasure μ f (interior {x | f x ≠ ⊤})ᶜ = 0 := by
  rw [mongeAmpereMeasure]
  split_ifs
  · rw [ofMeasurable_apply _ measurableSet_interior.compl, compl_inter_self]
    simp
  · simp

/-- A positive lower bound `λ μ.restrict X ≤ MA_u` on an open set `X` forces `X ⊆ Ω`, where `MA_u`
is the measure of `u` extended by `⊤` off `Ω`. -/
theorem _root_.MeasureTheory.Measure.subset_of_smul_restrict_le_mongeAmpereMeasure_ite
    [μ.IsOpenPosMeasure] {Ω X : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} {lam : ℝ≥0∞}
    (hX : IsOpen X) (hlam : 0 < lam)
    (hlo : lam • μ.restrict X ≤ mongeAmpereMeasure μ (fun y ↦ if y ∈ Ω then (u y : EReal) else ⊤)) :
    X ⊆ Ω := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact empty_subset Ω
  have hu := μ.convexOn_of_mongeAmpereMeasure_ne_zero
    (μ.mongeAmpereMeasure_ne_zero_of_smul_restrict_le hlam (hX.measure_pos μ hne) hlo)
  -- Almost every point of `X` is in the interior of the convex set `Ω`, and an open set almost
  -- contained in a convex set is contained in it.
  have h0 := mongeAmpereMeasure_compl_interior μ (f := fun y => if y ∈ Ω then (u y : EReal) else ⊤)
  rw [setOf_ite_ne_top] at h0
  have h := Measure.measure_inter_eq_zero_of_smul_restrict_le hlam hlo h0
  exact (hX.subset_interior_of_ae_le hu.1.interior (ae_subset.2 h)).trans
    (interior_subset.trans interior_subset)

/-- The Aleksandrov Monge–Ampère measure of a convex function, with respect to a measure that is
finite on compact sets, is finite on every compact subset of the interior of the effective
domain. -/
theorem mongeAmpereMeasure_lt_top [IsFiniteMeasureOnCompacts μ]
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) (hμ : μ ≪ ν) {K : Set E}
    (hK : IsCompact K) (hKD : K ⊆ interior {x | f x ≠ ⊤}) :
    mongeAmpereMeasure μ f K < ∞ := by
  rw [mongeAmpereMeasure_apply μ hf hbot hμ hK.measurableSet, inter_eq_left.2 hKD]
  exact (isCompact_subgradientImage hf hbot hK hKD).measure_lt_top

/-- The Aleksandrov Monge–Ampère measure of a convex function, with respect to a measure that is
finite on compact sets, is a locally finite measure on the interior of the effective domain. -/
theorem isLocallyFiniteMeasure_comap_mongeAmpereMeasure [IsFiniteMeasureOnCompacts μ]
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) (hμ : μ ≪ ν) :
    IsLocallyFiniteMeasure
      ((mongeAmpereMeasure μ f).comap ((↑) : interior {x | f x ≠ ⊤} → E)) := by
  have : LocallyCompactSpace (interior {x | f x ≠ ⊤}) := isOpen_interior.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts
      ((mongeAmpereMeasure μ f).comap ((↑) : interior {x | f x ≠ ⊤} → E)) := by
    refine ⟨fun K hK => ?_⟩
    rw [comap_subtypeVal_apply measurableSet_interior]
    exact mongeAmpereMeasure_lt_top μ hf hbot hμ (hK.image continuous_subtypeVal)
      (image_subset_iff.2 fun x _ => x.property)
  infer_instance

/-- The Aleksandrov Monge–Ampère measure with respect to a measure that is finite on compact sets
is σ-finite. For a convex function it is carried by the interior of the effective domain, which is
a countable union of compact sets of finite Monge–Ampère measure; otherwise it is `0`. -/
theorem sigmaFinite_mongeAmpereMeasure (f : E → EReal) [IsFiniteMeasureOnCompacts μ] :
    SigmaFinite (mongeAmpereMeasure μ f) := by
  by_cases h : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} ∧ (∀ x, f x ≠ ⊥) ∧
      ∃ ν : Measure E, ν.IsAddHaarMeasure ∧ μ ≪ ν
  swap
  · rw [mongeAmpereMeasure, dite_eq_right h]
    infer_instance
  obtain ⟨hf, hbot, ν, _, hμ⟩ := h
  have : LocallyCompactSpace (interior {x | f x ≠ ⊤}) := isOpen_interior.locallyCompactSpace
  obtain ⟨K, hK, hKD⟩ := isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstance :
    SigmaCompactSpace (interior {x | f x ≠ ⊤}))
  refine sigmaFinite_of_countable ((countable_range K).insert (interior {x | f x ≠ ⊤})ᶜ) ?_ ?_
  · rintro s (rfl | ⟨n, rfl⟩)
    · simp
    · exact mongeAmpereMeasure_lt_top μ hf hbot hμ (hK n) (hKD ▸ subset_iUnion K n)
  · rw [sUnion_insert, sUnion_range, hKD, compl_union_self]

section Ite

variable {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}

/-- **The Aleksandrov Monge–Ampère measure of a finite convex function on an open set.** Let `u`
be convex on an open set `Ω`, extended by `⊤` off `Ω`. On a measurable set `s`, its Monge–Ampère
measure is the measure of the set of `y` that are subgradients of `u` relative to `Ω` at some
point of `s ∩ Ω`, i.e. satisfy `u x + ⟪x' - x, y⟫ ≤ u x'` for every `x' ∈ Ω`. -/
theorem mongeAmpereMeasure_ite_apply (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (hμ : μ ≪ ν)
    {s : Set E} (hs : MeasurableSet s) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) s =
      μ (⋃ x ∈ s ∩ Ω, {y | ∀ x' ∈ Ω, u x + inner ℝ (x' - x) y ≤ u x'}) := by
  rw [mongeAmpereMeasure_apply μ (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot hμ hs,
    setOf_ite_ne_top, hΩ.interior_eq]
  congr 1
  ext y
  simp only [mem_subgradientImage_iff, mem_iUnion, exists_prop]
  exact exists_congr fun x => and_congr_right fun hx => mem_subdifferential_ite_iff _ hx.2

/-- Let `u ≤ v` on an open set `Ω`, with `v` convex. On sets where the two functions agree, the
Monge–Ampère measure of `u` is at most that of `v`: a plane supporting `u` at a point of contact
supports `v` there. -/
theorem mongeAmpereMeasure_ite_le_of_le_of_eqOn {v : E → ℝ} (hΩ : IsOpen Ω) (hv : ConvexOn ℝ Ω v)
    (hle : ∀ x ∈ Ω, u x ≤ v x) {s : Set E} (hs : MeasurableSet s) (heq : EqOn u v (s ∩ Ω)) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) s ≤
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (v x : EReal) else ⊤) s := by
  by_cases h0 : mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) = 0
  · simp [h0]
  have hu := μ.convexOn_of_mongeAmpereMeasure_ne_zero h0
  have hμ : μ ≪ (addHaar : Measure E) := by
    by_contra hμ
    exact h0 (mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous μ hμ)
  rw [mongeAmpereMeasure_ite_apply μ hΩ hu hμ hs, mongeAmpereMeasure_ite_apply μ hΩ hv hμ hs]
  exact measure_mono (iUnion₂_mono fun x hx y hy x' hx' =>
    heq hx ▸ (hy x' hx').trans (hle x' hx'))

/-- Adding a convex function does not decrease the Monge–Ampère measure of a point: a slope of the
added function translates the slopes of `u` into slopes of the sum. -/
theorem mongeAmpereMeasure_ite_singleton_le_add [μ.IsAddRightInvariant] {v : E → ℝ}
    (hΩ : IsOpen Ω) (hv : ConvexOn ℝ Ω v) (x : E) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) {x} ≤
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then ((u + v) x : EReal) else ⊤) {x} := by
  by_cases h0 : mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) = 0
  · simp [h0]
  have hu := μ.convexOn_of_mongeAmpereMeasure_ne_zero h0
  have hμ : μ ≪ (addHaar : Measure E) := by
    by_contra hμ
    exact h0 (mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous μ hμ)
  rw [mongeAmpereMeasure_ite_apply μ hΩ hu hμ (measurableSet_singleton x),
    mongeAmpereMeasure_ite_apply μ hΩ (hu.add hv) hμ (measurableSet_singleton x)]
  by_cases hx : x ∈ Ω
  swap
  · simp [hx]
  obtain ⟨p, hp⟩ := hv.exists_forall_add_inner_le hΩ hx
  simp only [singleton_inter_of_mem hx, mem_singleton_iff, iUnion_iUnion_eq_left]
  rw [← measure_preimage_add_right μ (-p)]
  refine measure_mono fun q hq x' hx' => ?_
  have h₁ : u x + inner ℝ (x' - x) (q + -p) ≤ u x' := hq x' hx'
  have h₂ := hp x' hx'
  rw [inner_add_right, inner_neg_right] at h₁
  rw [Pi.add_apply, Pi.add_apply]
  linarith

/-- On a positive-dimensional space, a constant extended by `⊤` off any set `Ω` has zero
Monge–Ampère measure with respect to any measure `μ`: at an interior point of `Ω` the real
representative is locally constant, so its only subgradient is the gradient `0`, and a point is
null for every additive Haar measure. -/
theorem mongeAmpereMeasure_ite_const [Nontrivial E] (c : ℝ) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (c : EReal) else ⊤) = 0 := by
  by_cases hf : Convex ℝ {p : E × ℝ | (if p.1 ∈ Ω then (c : EReal) else ⊤) ≤ p.2}
  swap
  · exact mongeAmpereMeasure_eq_zero_of_not_convex μ hf
  by_cases hμ : μ ≪ (addHaar : Measure E)
  swap
  · exact mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous μ hμ
  ext s hs
  rw [mongeAmpereMeasure_apply μ hf ite_ne_bot hμ hs, setOf_ite_ne_top, _root_.zero_apply]
  refine measure_mono_null (fun y hy => ?_) (hμ (measure_singleton 0))
  obtain ⟨x, hx, hxy⟩ := (mem_subgradientImage_iff _).1 hy
  have hxΩ : ∀ᶠ x' in 𝓝 x, x' ∈ Ω := mem_interior_iff_mem_nhds.1 hx.2
  have h0 : HasGradientAt (fun x' => (if x' ∈ Ω then (c : EReal) else ⊤).toReal) 0 x :=
    (hasGradientAt_const (c := c) (x := x)).congr_of_eventuallyEq
      (hxΩ.mono fun x' h => by simp [h])
  exact (hasGradientAt_toReal_of_mem_subdifferential hxy (hxΩ.mono fun x' h => by simp [h])
    h0.differentiableAt).unique h0

/-- In a subsingleton space, the Monge–Ampère measure of a real function extended by `⊤` off a set
`Ω` is the restriction of `μ` to `Ω`, for every measure `μ`: `Ω` is open, every function is convex
on it, every measure is absolutely continuous with respect to an additive Haar measure, and every
vector is a subgradient at the only point. -/
theorem mongeAmpereMeasure_ite_of_subsingleton [Subsingleton E] :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) = μ.restrict Ω := by
  have hu : ConvexOn ℝ Ω u := convexOn_iff_pairwise_pos.2
    ⟨Set.subsingleton_of_subsingleton.convex, Set.subsingleton_of_subsingleton.pairwise _⟩
  have hμ : μ ≪ (addHaar : Measure E) := fun s hs => by
    simp [(isOpen_discrete s).eq_empty_of_measure_zero hs]
  ext s hs
  rw [mongeAmpereMeasure_ite_apply μ (isOpen_discrete Ω) hu hμ hs, Measure.restrict_apply hs]
  congr 1
  ext y
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨x, hx, _⟩ => Subsingleton.elim x y ▸ hx,
    fun hy => ⟨y, hy, fun x' _ => by simp [Subsingleton.elim x' y]⟩⟩

/-- **The Aleksandrov Monge–Ampère measure is local.** Let `u` be convex on a set `Ω`, and
let `U ⊆ Ω` be open and convex. The Monge–Ampère measure of `u` restricted to `U` (extended by `⊤`
off `U`) is the restriction to `U` of the Monge–Ampère measure of `u` on `Ω`: a subgradient of `u`
relative to the neighbourhood `U` of a point is a subgradient relative to `Ω`. -/
theorem mongeAmpereMeasure_ite_eq_restrict {U : Set E} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) (hUc : Convex ℝ U) (hUΩ : U ⊆ Ω) (hu : ConvexOn ℝ Ω u) :
    mongeAmpereMeasure μ (fun x => if x ∈ U then (u x : EReal) else ⊤) =
      (mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤)).restrict U := by
  by_cases h : ∃ ν : Measure E, ν.IsAddHaarMeasure ∧ μ ≪ ν
  swap
  · -- without an additive Haar measure dominating `μ` both sides are `0`
    have h0 (g : E → EReal) : mongeAmpereMeasure μ g = 0 :=
      mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous (ν := volume) μ
        fun hμ => h ⟨volume, inferInstance, hμ⟩
    rw [h0, h0, Measure.restrict_zero]
  obtain ⟨ν, _, hμ⟩ := h
  ext s hs
  have hsU : s ∩ U ∩ interior Ω = s ∩ U :=
    inter_eq_left.2 (inter_subset_right.trans (hU.subset_interior_iff.2 hUΩ))
  rw [Measure.restrict_apply hs, mongeAmpereMeasure_ite_apply μ hU (hu.subset hUΩ hUc) hμ hs,
    mongeAmpereMeasure_apply μ (convexOn_iff_convex_epigraph_ite.1 hu) ite_ne_bot hμ
      (hs.inter hU.measurableSet),
    setOf_ite_ne_top, hsU]
  congr 1
  ext y
  simp only [mem_subgradientImage_iff, mem_iUnion, exists_prop]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [mem_subdifferential_ite_iff _ (hUΩ hx.2)]
  constructor
  · intro h
    exact hu.add_le_of_eventually_add_le (hUΩ hx.2) ((innerₗ E).flip y) (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx.2)] with x' hx'
      simpa only [LinearMap.flip_apply, innerₗ_apply_apply] using h x' hx')
  · exact fun h x' hx' => h x' (hUΩ hx')

/-- The Monge–Ampère measure of a function `u` convex on `Ω` (extended by `⊤` off `Ω`) is that of
its restriction to the interior of `Ω`. If `u` is convex only on the interior, the left-hand side
can be nonzero while the right-hand side is `0` by definition. -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_ite_interior
    [DecidablePred (· ∈ interior Ω)] (hu : ConvexOn ℝ Ω u) :
    mongeAmpereMeasure μ (fun x => if x ∈ interior Ω then (u x : EReal) else ⊤) =
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) := by
  rw [mongeAmpereMeasure_ite_eq_restrict μ isOpen_interior hu.1.interior interior_subset hu]
  have h := mongeAmpereMeasure_compl_interior μ (f := fun x => if x ∈ Ω then (u x : EReal) else ⊤)
  rw [setOf_ite_ne_top] at h
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h)

/-- **Density below an Aleksandrov subsolution on an open convex set.** Let `u` be convex on a set
`Ω` and `U ⊆ Ω` open and convex. If `f dμ ≤ MA_u^Ω` on `Ω`, where `MA_u^Ω` is the
Monge–Ampère measure of `u` extended by `⊤` off `Ω`, then every density `g ≤ f` on `U` satisfies
`g dμ ≤ MA_u^U` on `U`, where `MA_u^U` is the Monge–Ampère measure of `u` extended by `⊤` off
`U`. -/
theorem withDensity_restrict_le_mongeAmpereMeasure {U : Set E} [DecidablePred (· ∈ U)]
    {f g : E → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U) (hUΩ : U ⊆ Ω)
    (hu : ConvexOn ℝ Ω u) (hg : ∀ x ∈ U, g x ≤ f x)
    (hMA : (μ.restrict Ω).withDensity (fun x => ENNReal.ofReal (f x)) ≤
      mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤)) :
    (μ.restrict U).withDensity (fun x => ENNReal.ofReal (g x)) ≤
      mongeAmpereMeasure μ (fun x => if x ∈ U then (u x : EReal) else ⊤) := by
  rw [mongeAmpereMeasure_ite_eq_restrict μ hU hUc hUΩ hu]
  calc (μ.restrict U).withDensity (fun x => ENNReal.ofReal (g x))
      ≤ (μ.restrict U).withDensity fun x => ENNReal.ofReal (f x) :=
        withDensity_mono (ae_restrict_of_forall_mem hU.measurableSet fun x hx =>
          ENNReal.ofReal_le_ofReal (hg x hx))
    _ = ((μ.restrict Ω).withDensity fun x => ENNReal.ofReal (f x)).restrict U := by
        rw [restrict_withDensity hU.measurableSet, restrict_restrict_of_subset hUΩ]
    _ ≤ _ := Measure.restrict_mono subset_rfl hMA

/-- **Density above an Aleksandrov supersolution on an open convex set.** Let `u` be convex on a set
`Ω` and `U ⊆ Ω` open and convex. If `MA_u^Ω ≤ f dμ` on `Ω`, where `MA_u^Ω` is the
Monge–Ampère measure of `u` extended by `⊤` off `Ω`, then every density `g ≥ f` on `U` satisfies
`MA_u^U ≤ g dμ` on `U`, where `MA_u^U` is the Monge–Ampère measure of `u` extended by `⊤` off
`U`. -/
theorem mongeAmpereMeasure_le_withDensity_restrict {U : Set E} [DecidablePred (· ∈ U)]
    {f g : E → ℝ} (hU : IsOpen U) (hUc : Convex ℝ U) (hUΩ : U ⊆ Ω)
    (hu : ConvexOn ℝ Ω u) (hg : ∀ x ∈ U, f x ≤ g x)
    (hMA : mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (μ.restrict Ω).withDensity (fun x => ENNReal.ofReal (f x))) :
    mongeAmpereMeasure μ (fun x => if x ∈ U then (u x : EReal) else ⊤) ≤
      (μ.restrict U).withDensity (fun x => ENNReal.ofReal (g x)) := by
  rw [mongeAmpereMeasure_ite_eq_restrict μ hU hUc hUΩ hu]
  calc (mongeAmpereMeasure μ fun x => if x ∈ Ω then (u x : EReal) else ⊤).restrict U
      ≤ ((μ.restrict Ω).withDensity fun x => ENNReal.ofReal (f x)).restrict U :=
        Measure.restrict_mono subset_rfl hMA
    _ = (μ.restrict U).withDensity fun x => ENNReal.ofReal (f x) := by
        rw [restrict_withDensity hU.measurableSet, restrict_restrict_of_subset hUΩ]
    _ ≤ _ :=
        withDensity_mono (ae_restrict_of_forall_mem hU.measurableSet fun x hx =>
          ENNReal.ofReal_le_ofReal (hg x hx))

end Ite

/-- **Localising an extended-real convex function to an open convex subset.** Let `f : E → EReal`
be convex and never `⊥`, and let `U ⊆ {x | f x ≠ ⊤}` be open and convex. Truncating `f` to `U` by
extending its real representative `(f ·).toReal` by `⊤` off `U` restricts its Monge–Ampère measure
to `U`. -/
theorem mongeAmpereMeasure_ite_toReal_eq_restrict {U : Set E} [DecidablePred (· ∈ U)]
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hUf : U ⊆ {x | f x ≠ ⊤}) :
    mongeAmpereMeasure μ (fun x => if x ∈ U then ((f x).toReal : EReal) else ⊤) =
      (mongeAmpereMeasure μ f).restrict U := by
  let _ := Classical.decPred (· ∈ {x' | f x' ≠ ⊤})
  have hf_eq : (fun x => if x ∈ {x' | f x' ≠ ⊤} then ((f x).toReal : EReal) else ⊤) = f := by
    ext x
    split_ifs with hx
    · exact EReal.coe_toReal hx (hbot x)
    · exact (not_ne_iff.1 hx).symm
  simpa only [hf_eq] using
    mongeAmpereMeasure_ite_eq_restrict μ hU hUc hUf (convexOn_toReal hf hbot)

/-! ### Change of variables along the gradient -/

section Smooth

variable [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of a convex `f : E → EReal` is injective on the points of a set `t` at which the
subdifferential of `f` is the single gradient `∇F x`, with the expansion
`y' = ∇F x + H x (x' - x) + o(‖x' - x‖)`, and `det (H x) ≠ 0`. If two such points `x₁ ≠ x₂` had
the same gradient, it would be a subgradient along the segment between them, and the expansion
at `x₁` would vanish in the direction `x₂ - x₁`
(`apply_sub_eq_zero_of_isLittleO_subdifferentialNhds`). -/
theorem injOn_gradient_inter_setOf_det_ne_zero (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {H : E → E →L[ℝ] E} {t : Set E}
    (hP : ∀ x ∈ t, subdifferential (innerₗ E) f x = {(∇ fun x' => (f x').toReal) x} ∧
      (fun p : E × E => p.2 - (∇ fun x' => (f x').toReal) x - H x (p.1 - x))
        =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x) :
    InjOn (∇ fun x' => (f x').toReal) (t ∩ {x | (H x).det ≠ 0}) := by
  intro x₁ hx₁ x₂ hx₂ hg
  by_contra hne
  have hy₁ : (∇ fun x' => (f x').toReal) x₁ ∈ subdifferential (innerₗ E) f x₁ := by
    rw [(hP x₁ hx₁.1).1]; exact mem_singleton _
  have hy₂ : (∇ fun x' => (f x').toReal) x₁ ∈ subdifferential (innerₗ E) f x₂ := by
    rw [hg, (hP x₂ hx₂.1).1]; exact mem_singleton _
  refine hx₁.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.2 ((Submodule.ne_bot_iff _).2
    ⟨x₂ - x₁, LinearMap.mem_ker.2 ?_, sub_ne_zero.2 (Ne.symm hne)⟩))
  exact apply_sub_eq_zero_of_isLittleO_subdifferentialNhds hf hy₁ hy₂ (hP x₁ hx₁.1).2

/-- **Change of variables along the gradient of a convex function.** Let `f : E → EReal` be convex,
with real representative `F x = (f x).toReal`, and let `t` be a set at each point of
which the subdifferential of `f` is the single gradient `∇F x`, with the expansion
`y' = ∇F x + H x (x' - x) + o(‖x' - x‖)` for a positive `H x`, and suppose the part of `t` where
`det (H x) ≠ 0` is measurable. Then `∫_{∇F(t)} g dμ = ∫_t det (H x) g (∇F x) dμ` for
every additive Haar measure `μ`. The gradient is injective on the nondegenerate part of `t`, by
`apply_sub_eq_zero_of_isLittleO_subdifferentialNhds`, and maps the degenerate part to a
null set. -/
theorem withDensity_image_gradient_eq_setLIntegral
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {H : E → E →L[ℝ] E} {t : Set E}
    (htZ : MeasurableSet (t ∩ {x | (H x).det ≠ 0}))
    (hP : ∀ x ∈ t, subdifferential (innerₗ E) f x = {(∇ fun x' => (f x').toReal) x} ∧
      (H x).IsPositive ∧ (fun p : E × E => p.2 - (∇ fun x' => (f x').toReal) x - H x (p.1 - x))
        =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x)
    (g : E → ℝ≥0∞) :
    μ.withDensity g ((∇ fun x' => (f x').toReal) '' t) =
      ∫⁻ x in t, ENNReal.ofReal (H x).det * g ((∇ fun x' => (f x').toReal) x) ∂μ := by
  set G := ∇ fun x' => (f x').toReal
  set Z := t ∩ {x | (H x).det ≠ 0}
  have hder : ∀ s ⊆ t, ∀ x ∈ s, HasFDerivWithinAt G (H x) s x := fun s hs x hx =>
    hasFDerivWithinAt_gradient_toReal_of_isLittleO_subdifferentialNhds
      (fun x' hx' => by rw [(hP x' (hs hx')).1]; exact mem_singleton _) (hP x (hs hx)).2.2
  have hinj : InjOn G Z :=
    injOn_gradient_inter_setOf_det_ne_zero hf fun x hx => ⟨(hP x hx).1, (hP x hx).2.2⟩
  have hdeg : ∀ x ∈ t \ Z, (H x).det = 0 := fun x hx => not_not.1 fun h => hx.2 ⟨hx.1, h⟩
  have hZ0 : μ.withDensity g (G '' (t \ Z)) = 0 :=
    withDensity_absolutelyContinuous μ g
      (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (hder _ sdiff_subset) hdeg)
  have hzero : ∫⁻ x in t \ Z, ENNReal.ofReal (H x).det * g (G x) ∂μ = 0 := by
    refine le_antisymm ?_ bot_le
    simpa only [lintegral_zero] using setLIntegral_mono (μ := μ) (s := t \ Z)
      (f := fun x => ENNReal.ofReal (H x).det * g (G x)) (g := fun _ => 0) measurable_const
      fun x hx => by simp [hdeg x hx]
  calc μ.withDensity g (G '' t) = μ.withDensity g (G '' Z) := by
        refine le_antisymm ?_ (measure_mono (image_mono inter_subset_left))
        calc μ.withDensity g (G '' t) = μ.withDensity g (G '' Z ∪ G '' (t \ Z)) := by
              rw [← image_union, union_sdiff_cancel inter_subset_left]
          _ ≤ _ := measure_union_le _ _
          _ = _ := by rw [hZ0, add_zero]
    _ = ∫⁻ x in Z, ENNReal.ofReal |(H x).det| * g (G x) ∂μ := by
        rw [withDensity_apply']
        exact lintegral_image_eq_lintegral_abs_det_fderiv_mul μ htZ (hder _ inter_subset_left)
          hinj g
    _ = ∫⁻ x in t, ENNReal.ofReal (H x).det * g (G x) ∂μ := by
        rw [← lintegral_inter_add_sdiff _ t htZ, inter_eq_right.2 inter_subset_left, hzero,
          add_zero]
        refine setLIntegral_congr_fun htZ fun x hx => ?_
        rw [abs_of_nonneg (hP x hx.1).2.1.det_nonneg]

/-- **The Monge–Ampère measure of a convex function twice differentiable off a null set.** Let
`f : E → EReal` be convex and never `⊥`, with real representative `F x = (f x).toReal`, and let `D`
be the interior of its effective domain. Let `μ` be an additive Haar measure and `N` a set which is
null both for `μ` and for the Aleksandrov Monge–Ampère measure of `f`. Suppose that at every point
of `D` off `N`, `F` is differentiable nearby and its gradient `∇ F` is differentiable. Then the
Aleksandrov Monge–Ampère measure of `f` is `μ` restricted to `D` with density `det (D(∇ F))`, the
determinant of the Hessian. The points of `N` have to be null for the Monge–Ampère measure: a cone
is twice differentiable off its vertex, which carries all the mass
(`TauCeti.mongeAmpereMeasure_mul_norm_sub`). -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_eq_withDensity_det_of_null
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) {N : Set E} (hN : μ N = 0) (hfN : mongeAmpereMeasure μ f N = 0)
    (hd : ∀ x ∈ interior {x | f x ≠ ⊤} \ N,
      ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ (fun x' => (f x').toReal) x')
    (hd₂ : ∀ x ∈ interior {x | f x ≠ ⊤} \ N,
      DifferentiableAt ℝ (∇ fun x' => (f x').toReal) x) :
    mongeAmpereMeasure μ f = (μ.restrict (interior {x | f x ≠ ⊤})).withDensity
      fun x => ENNReal.ofReal (fderiv ℝ (∇ fun x' => (f x').toReal) x).det := by
  set D := interior {x | f x ≠ ⊤}
  set G := ∇ fun x' => (f x').toReal
  -- Off `N`, every subgradient at `x ∈ D` is the gradient, so the subdifferential at `x` is
  -- `{G x}`, with the expansion `y' = G x + DG x (x' - x) + o(‖x' - x‖)`, and `DG x` is positive.
  have hP : ∀ x ∈ D \ N, subdifferential (innerₗ E) f x = {G x} ∧ (fderiv ℝ G x).IsPositive ∧
      (fun p : E × E => p.2 - G x - fderiv ℝ G x (p.1 - x))
        =o[subdifferentialNhds (innerₗ E) f x] fun p => p.1 - x := fun x hx => by
    have hdom := mem_interior_iff_mem_nhds.1 hx.1
    have hne := eventually_nonempty_subdifferential hf hbot hdom
    have hexp := isLittleO_subdifferentialNhds_of_hasFDerivAt_gradient hdom (hd x hx)
      (hd₂ x hx).hasFDerivAt
    exact ⟨subdifferential_eq_singleton_gradient_of_isLittleO_subdifferentialNhds hne hexp,
      isPositive_of_isLittleO_subdifferentialNhds hne hexp, hexp⟩
  -- The nondegenerate set `{det ≠ 0}` is measurable.
  have hdet : MeasurableSet {x | (fderiv ℝ G x).det ≠ 0} :=
    (measurableSet_singleton 0).compl.preimage
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ G))
  -- Enlarge `N` to a measurable set `M`, null for both measures, and discard it.
  obtain ⟨M, hNM, hM, hM0⟩ := exists_measurable_superset_of_null
    (μ := μ + mongeAmpereMeasure μ f) (s := N) (by simp [hN, hfN])
  obtain ⟨hμM, hfM⟩ : μ M = 0 ∧ mongeAmpereMeasure μ f M = 0 := by simpa using hM0
  ext s hs
  have hS : MeasurableSet (s \ M ∩ D) := (hs.diff hM).inter measurableSet_interior
  have hSN : s \ M ∩ D ⊆ D \ N := fun x hx => ⟨hx.2, fun h => hx.1.2 (hNM h)⟩
  -- The subgradient image of `s \ M ∩ D` is its gradient image.
  have himage : subgradientImage (innerₗ E) f (s \ M ∩ D) = G '' (s \ M ∩ D) := by
    ext y
    simp only [mem_subgradientImage_iff, mem_image]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    rw [(hP x (hSN hx)).1, mem_singleton_iff, eq_comm]
  rw [← measure_sdiff_null hfM, ← measure_sdiff_null
    (withDensity_absolutelyContinuous _ _ (absolutelyContinuous_restrict hμM)),
    mongeAmpereMeasure_apply μ hf hbot AbsolutelyContinuous.rfl (hs.diff hM), himage,
    withDensity_apply _ (hs.diff hM), Measure.restrict_restrict (hs.diff hM)]
  simpa [withDensity_one] using
    withDensity_image_gradient_eq_setLIntegral μ hf (hS.inter hdet) (fun x hx => hP x (hSN hx)) 1

/-- **The Monge–Ampère measure of a twice differentiable convex function is `det (D²f) dx`.**
Let `f : E → EReal` be convex and never `⊥`, with real representative `F x = (f x).toReal`, and
suppose that on the interior `D` of the effective domain both `F` and its gradient `∇ F` are
differentiable. Then for every additive Haar measure `μ`, the Aleksandrov Monge–Ampère measure of
`f` is `μ` restricted to `D` with density `det (D(∇ F))`, the determinant of the Hessian. This is
the case `N = ∅` of `mongeAmpereMeasure_eq_withDensity_det_of_null`. -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_eq_withDensity_det
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥)
    (hd : ∀ x ∈ interior {x | f x ≠ ⊤}, DifferentiableAt ℝ (fun x' => (f x').toReal) x)
    (hd₂ : ∀ x ∈ interior {x | f x ≠ ⊤},
      DifferentiableAt ℝ (∇ fun x' => (f x').toReal) x) :
    mongeAmpereMeasure μ f = (μ.restrict (interior {x | f x ≠ ⊤})).withDensity
      fun x => ENNReal.ofReal (fderiv ℝ (∇ fun x' => (f x').toReal) x).det :=
  mongeAmpereMeasure_eq_withDensity_det_of_null μ hf hbot measure_empty measure_empty
    (fun _ hx => eventually_of_mem (isOpen_interior.mem_nhds hx.1) hd) fun x hx => hd₂ x hx.1

/-- **The Monge–Ampère measure of a twice differentiable convex function on the whole space.** If
`u : E → ℝ` is convex, and `u` and its gradient are differentiable, then the Aleksandrov
Monge–Ampère measure of `u` has density `det (D(∇ u))` with respect to `μ`, for every additive Haar
measure `μ`. -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_coe_eq_withDensity_det {u : E → ℝ}
    (hu : ConvexOn ℝ univ u) (hd : Differentiable ℝ u) (hd₂ : Differentiable ℝ (∇ u)) :
    mongeAmpereMeasure μ (fun x => (u x : EReal)) =
      μ.withDensity fun x => ENNReal.ofReal (fderiv ℝ (∇ u) x).det := by
  rw [mongeAmpereMeasure_eq_withDensity_det μ hu.convex_epigraph_coe
    (fun _ => EReal.coe_ne_bot _) (fun x _ => by simpa using hd x)
    fun x _ => by simpa using hd₂ x]
  simp

/-- **The Monge–Ampère measure of a convex function twice differentiable off a null subset of an
open set.** Let `u` be convex on an open set `Ω`, let `μ` be an additive Haar measure, and let `N`
be a set which is null both for `μ` and for the Aleksandrov Monge–Ampère measure of `u` (extended
by `⊤` off `Ω`). If at every point of `Ω` off `N`, `u` is differentiable nearby and its gradient is
differentiable, then the Aleksandrov Monge–Ampère measure of `u` is `det (D²u) dx` on `Ω`: it is
`μ` restricted to `Ω` with density `det (D(∇ u))`. -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_ite_eq_withDensity_det_of_null
    {Ω N : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (hN : μ N = 0)
    (huN : mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) N = 0)
    (hd : ∀ x ∈ Ω \ N, ∀ᶠ x' in 𝓝 x, DifferentiableAt ℝ u x')
    (hd₂ : ∀ x ∈ Ω \ N, DifferentiableAt ℝ (∇ u) x) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) =
      (μ.restrict Ω).withDensity fun x => ENNReal.ofReal (fderiv ℝ (∇ u) x).det := by
  -- Near each point of `Ω`, the real representative of the extension is `u`.
  have hF : ∀ x ∈ Ω, (fun x' => ((if x' ∈ Ω then (u x' : EReal) else ⊤)).toReal) =ᶠ[𝓝 x] u :=
    fun x hx => eventually_of_mem (hΩ.mem_nhds hx) fun x' hx' => by simp [hx']
  have hG : ∀ x ∈ Ω, (∇ fun x' => ((if x' ∈ Ω then (u x' : EReal) else ⊤)).toReal) =ᶠ[𝓝 x] ∇ u :=
    fun x hx => (hF x hx).gradient
  have hD : interior {x | (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊤} = Ω := by
    rw [setOf_ite_ne_top, hΩ.interior_eq]
  rw [mongeAmpereMeasure_eq_withDensity_det_of_null μ (convexOn_iff_convex_epigraph_ite.1 hu)
    ite_ne_bot hN huN (fun x hx => ?_) fun x hx => ?_, hD]
  · ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
    exact setLIntegral_congr_fun (hs.inter hΩ.measurableSet) fun x hx => by
      rw [(hG x hx.2).fderiv_eq]
  · rw [hD] at hx
    filter_upwards [hd x hx, hΩ.mem_nhds hx.1] with x' hx' hx'Ω
    exact hx'.congr_of_eventuallyEq (hF x' hx'Ω)
  · rw [hD] at hx
    exact (hd₂ x hx).congr_of_eventuallyEq (hG x hx.1)

/-- **The Monge–Ampère measure of a twice differentiable convex function on an open set.** If `u`
is convex on an open set `Ω`, and `u` and its gradient are differentiable on `Ω`, then the
Aleksandrov Monge–Ampère measure of `u` (extended by `⊤` off `Ω`) is `det (D²u) dx` on `Ω`: it is
`μ` restricted to `Ω` with density `det (D(∇ u))`, for every additive Haar measure `μ`. This
applies in particular to every convex `u` of class `C²` on `Ω`. It is the case `N = ∅` of
`mongeAmpereMeasure_ite_eq_withDensity_det_of_null`. -/
theorem _root_.MeasureTheory.Measure.mongeAmpereMeasure_ite_eq_withDensity_det
    {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ} (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (hd : DifferentiableOn ℝ u Ω) (hd₂ : DifferentiableOn ℝ (∇ u) Ω) :
    mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) =
      (μ.restrict Ω).withDensity fun x => ENNReal.ofReal (fderiv ℝ (∇ u) x).det :=
  mongeAmpereMeasure_ite_eq_withDensity_det_of_null μ hΩ hu measure_empty measure_empty
    (fun _ hx => hd.eventually_differentiableAt (hΩ.mem_nhds hx.1)) fun _ hx =>
      hd₂.differentiableAt (hΩ.mem_nhds hx.1)

end Smooth

/-! ### The Aleksandrov maximum principle -/

section MaximumPrinciple

variable {Ω : Set E} {u : E → ℝ}

variable [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] [DecidablePred (· ∈ Ω)]

/-- **The Aleksandrov maximum principle.** Let `Ω` be a bounded open convex subset of a real inner
product space `E` of finite dimension `n ≥ 1`, and let `u` be convex on `Ω`, continuous on its
closure, and nonnegative on its frontier. Then at every `x₀ ∈ Ω`,

  `max (-u x₀) 0 ^ n * μ (ball 0 1) ≤ 2 ^ (n + 1) * diam Ω ^ (n - 1) * dist(x₀, ∂Ω) * MA_u(Ω)`,

where `dist(x₀, ∂Ω)` is the distance from `x₀` to the complement of `Ω` and `MA_u` is the
Aleksandrov Monge–Ampère measure of `u` (extended by `⊤` off `Ω`) with respect to the additive
Haar measure `μ`. When `MA_u(Ω)` is finite, this bounds the negative part `max (-u x₀) 0` above
on `Ω` and shows that `max (-u x₀) 0 = O(dist(x₀, ∂Ω) ^ (1 / n))` as `x₀` approaches the
boundary. -/
theorem ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure (hΩo : IsOpen Ω)
    (hΩ : Bornology.IsBounded Ω) (hu : ConvexOn ℝ Ω u) (hc : ContinuousOn u (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, 0 ≤ u x) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ENNReal.ofReal (-u x₀) ^ finrank ℝ E * μ (ball 0 1) ≤
      2 ^ (finrank ℝ E + 1) * ENNReal.ofReal (diam Ω ^ (finrank ℝ E - 1) * infDist x₀ Ωᶜ) *
        mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) Ω := by
  -- The subgradient image of `Ω` contains the convex set `P` of slopes of affine functions through
  -- `(x₀, u x₀)` lying below `0` on the frontier. It contains the ball of radius `h / D` about `0`,
  -- with `h = -u x₀` and `D = diam Ω`, and a slope of norm `h / d`, with `d = dist(x₀, ∂Ω)`,
  -- normal to a hyperplane supporting `Ω` at a nearest point of the complement.
  set n := finrank ℝ E
  have hn : 1 ≤ n := finrank_pos
  rcases le_or_gt 0 (u x₀) with hux₀ | hux₀
  · simp [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hux₀), zero_pow (by omega : n ≠ 0)]
  set h := -u x₀
  have hh : 0 < h := by linarith
  set d := infDist x₀ Ωᶜ
  set D := diam Ω
  -- The complement of `Ω` is nonempty, and `x₀` is at positive distance `d` from it; the ball of
  -- radius `d` about `x₀` lies in `Ω`, so `D ≥ 2 * d > 0`.
  have hΩc : Ωᶜ.Nonempty := hΩ.nonempty_compl
  have hd : 0 < d := hΩo.infDist_compl_pos hΩc hx₀
  have hD : 0 < D := by
    have hsub : ball x₀ d ⊆ Ω := by simpa using ball_infDist_subset_compl (x := x₀) (s := Ωᶜ)
    linarith [(diam_ball_eq x₀ hd.le).symm.trans_le (diam_mono hsub hΩ)]
  -- The admissible slopes.
  set P := {p : E | ∀ x ∈ frontier Ω, u x₀ + inner ℝ (x - x₀) p ≤ 0}
  have hPconv : Convex ℝ P := convex_setOf_forall_add_inner_le _ _ _
  have hball : ball 0 (h / D) ⊆ P :=
    ball_subset_setOf_forall_add_inner_le hΩ hx₀ frontier_subset_closure
  obtain ⟨q, hq, hqn⟩ :=
    exists_mem_setOf_forall_add_inner_le_dist_eq hΩo hu.1 hx₀ frontier_subset_closure hh.le hΩc
  -- Every admissible slope is a subgradient of `u` relative to `Ω` at a point of `Ω`.
  have hPS : P ⊆ ⋃ x ∈ Ω ∩ Ω, {y | ∀ x' ∈ Ω, u x + inner ℝ (x' - x) y ≤ u x'} := fun p hp => by
    obtain ⟨x₁, hx₁, hx₁'⟩ := exists_forall_add_inner_le_of_forall_frontier
      hΩ.isCompact_closure hc hx₀ fun x hx => (hp x hx).trans (hfr x hx)
    exact mem_biUnion ⟨hx₁, hx₁⟩ hx₁'
  -- Multiply the volume bound for `P` through by `D ^ (n - 1) * d`.
  have hreal : D ^ (n - 1) * d * (h / d * (h / D) ^ (n - 1)) = h ^ n := by
    rw [div_pow, ← Nat.sub_add_cancel hn, pow_succ', Nat.add_sub_cancel]
    field_simp
  calc ENNReal.ofReal h ^ n * μ (ball 0 1)
      = ENNReal.ofReal (D ^ (n - 1) * d) *
          (ENNReal.ofReal (h / d * (h / D) ^ (n - 1)) * μ (ball 0 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hreal, ENNReal.ofReal_pow hh.le]
    _ ≤ ENNReal.ofReal (D ^ (n - 1) * d) * (2 ^ (n + 1) * μ P) := by
        rw [← hqn]
        gcongr _ * ?_
        exact hPconv.ofReal_dist_mul_pow_mul_addHaar_ball_le (μ := μ) (div_pos hh hD) hball
          (subset_closure hq)
    _ ≤ ENNReal.ofReal (D ^ (n - 1) * d) *
          (2 ^ (n + 1) * μ (⋃ x ∈ Ω ∩ Ω, {y | ∀ x' ∈ Ω, u x + inner ℝ (x' - x) y ≤ u x'})) := by
        gcongr
    _ = _ := by
        rw [mongeAmpereMeasure_ite_apply μ hΩo hu AbsolutelyContinuous.rfl hΩo.measurableSet]
        ring

end MaximumPrinciple

end TauCeti
