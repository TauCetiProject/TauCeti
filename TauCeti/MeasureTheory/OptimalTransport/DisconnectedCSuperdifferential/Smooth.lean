/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.OptimalTransport.DisconnectedCSuperdifferential
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Smooth densities with a discontinuous optimal map

Let `X` be an open subset and `Y` a compact subset, equal to the closure of its interior, of
finite-dimensional real inner product spaces (`ℝⁿ` is `EuclideanSpace ℝ (Fin n)`). Let
`c : X × Y → ℝ` be a continuous, bounded, nonnegative cost and `φ : X → EReal` a potential whose
`c`-superdifferential section `∂ᶜφ(x₀)` at some `x₀ ∈ X` is not preconnected. This file builds
smooth positive probability densities `f` on `X` and `g` on `Y` such that no Kantorovich-optimal
transport map from `f dx` to `g dy` is continuous. This is Theorem 4.5 of the De Philippis--Figalli
survey, in the form of Villani's Theorem 12.7.

The densities realise the mass conditions of
`TauCeti.exists_forall_not_continuous_of_not_isPreconnected`. The source density puts mass `3/4`
on a small ball around `x₀`; the target density puts mass close to `1/2` near each of two points
of different pieces of `∂ᶜφ(x₀)`. Both are a mixture of normalised smooth bumps and a small
multiple of a normalised Gaussian, which keeps them positive everywhere.

## Main statements

* `TauCeti.exists_contDiff_density_not_continuous_of_not_isPreconnected` — a disconnected
  `c`-superdifferential section yields smooth positive probability densities between which no
  optimal transport map is continuous.

## Implementation notes

The cost, the potential and the transport maps live on the subtypes `↥X` and `↥Y`, as in the
survey's `c : X × Y → ℝ`, so that `TauCeti.cTransform` takes its infimum over `X`. A density
`f : E → ℝ` defines the measure `(volume.comap ((↑) : X → E)).withDensity (ENNReal.ofReal ∘ f)`
on `↥X`, the restriction of `f dx` to `X`.

Compared with the survey, the cost need not satisfy the twist or non-degeneracy conditions (C1)–(C3)
or be differentiable, and the potential need not be `c`-convex. The cost is nonnegative so that
`ENNReal.ofReal ∘ c` is the same transport problem; a constant shift of a bounded cost arranges
this. The target is compact, as in Villani's statement: compactness separates the pieces of
`∂ᶜφ(x₀)` by a positive distance.

## References

* G. De Philippis and A. Figalli, *The Monge--Ampère equation and its link to optimal
  transportation*, Bull. Amer. Math. Soc. 51 (2014), 527--580, Theorem 4.5, p. 38.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Theorem 12.7,
  pp. 302--305.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-! ### Smooth densities on a subset -/

/-- A normalised smooth bump supported in `ball a r`: its integral over any set containing the
ball is `1`. -/
private theorem exists_bump (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, 0 ≤ β x) ∧
      ∀ U, ball a r ⊆ U → ∫⁻ x in U, ENNReal.ofReal (β x) = 1 := by
  let b : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.nonneg_normed, fun U hU ↦ ?_⟩
  rw [setLIntegral_eq_of_support_subset (f := fun x ↦ ENNReal.ofReal (b.normed volume x))
      ((Function.support_comp_subset ENNReal.ofReal_zero _).trans
        (b.support_normed_eq.trans_subset hU)),
    ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (ae_of_all _ b.nonneg_normed),
    b.integral_normed, ENNReal.ofReal_one]

/-- A smooth positive function whose integral over a set of positive measure is `1`: a
normalised Gaussian. -/
private theorem exists_pos_density {s : Set E} (hs : volume s ≠ 0) :
    ∃ γ : E → ℝ, ContDiff ℝ ∞ γ ∧ (∀ x, 0 < γ x) ∧ ∫⁻ x in s, ENNReal.ofReal (γ x) = 1 := by
  set I := ∫⁻ x in s, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2))
  have hmeas : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) := by fun_prop
  have hI₀ : I ≠ 0 := by
    refine ((lintegral_pos_iff_support hmeas).2 ?_).ne'
    simpa [Function.support, Real.exp_pos] using pos_iff_ne_zero.2 hs
  have hI : I ≠ ⊤ := by
    have hint : Integrable fun x : E ↦ Real.exp (-‖x‖ ^ 2) := by
      simpa [Complex.norm_exp, ← Complex.ofReal_pow] using
        (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := 1) (by simp) 0 0).norm
    exact (setLIntegral_le_lintegral s _).trans_lt hint.lintegral_lt_top |>.ne
  have hpos : 0 < I.toReal := ENNReal.toReal_pos hI₀ hI
  refine ⟨fun x ↦ Real.exp (-‖x‖ ^ 2) / I.toReal,
    ((contDiff_norm_sq ℝ).neg.exp).div_const _, fun x ↦ div_pos (Real.exp_pos _) hpos, ?_⟩
  simp_rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
  rw [lintegral_mul_const _ hmeas, ENNReal.ofReal_toReal hI, ENNReal.mul_inv_cancel hI₀ hI]

/-- **Smooth positive densities with prescribed masses.** For a set `s` containing two
balls of radius `r` and `0 < ε < 1`, there is a smooth positive function with integral `1` over
`s`, with mass at least `(1 - ε) / 2` on any set containing either ball, and at least `1 - ε` on
any set containing both. -/
private theorem exists_contDiff_density {s : Set E} {a b : E} {r : ℝ}
    (hr : 0 < r) (ha : ball a r ⊆ s) (hb : ball b r ⊆ s) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < g x) ∧ ∫⁻ x in s, ENNReal.ofReal (g x) = 1 ∧
      (∀ U, ball a r ⊆ U → ENNReal.ofReal ((1 - ε) / 2) ≤ ∫⁻ x in U, ENNReal.ofReal (g x)) ∧
      (∀ U, ball b r ⊆ U → ENNReal.ofReal ((1 - ε) / 2) ≤ ∫⁻ x in U, ENNReal.ofReal (g x)) ∧
      (∀ U, ball a r ∪ ball b r ⊆ U →
        ENNReal.ofReal (1 - ε) ≤ ∫⁻ x in U, ENNReal.ofReal (g x)) := by
  obtain ⟨βa, hβa, hβa₀, hβa₁⟩ := exists_bump a hr
  obtain ⟨βb, hβb, hβb₀, hβb₁⟩ := exists_bump b hr
  obtain ⟨γ, hγ, hγ₀, hγ₁⟩ :=
    exists_pos_density ((measure_mono_null ha).mt (measure_ball_pos volume a hr).ne')
  have hk : 0 ≤ (1 - ε) / 2 := by linarith
  have hsplit (x : E) : ENNReal.ofReal ((1 - ε) / 2 * (βa x + βb x) + ε * γ x) =
      ENNReal.ofReal ((1 - ε) / 2) * (ENNReal.ofReal (βa x) + ENNReal.ofReal (βb x)) +
        ENNReal.ofReal ε * ENNReal.ofReal (γ x) := by
    rw [ENNReal.ofReal_add (by positivity [hβa₀ x, hβb₀ x]) (by positivity [hγ₀ x]),
      ENNReal.ofReal_mul hk, ENNReal.ofReal_add (hβa₀ x) (hβb₀ x), ENNReal.ofReal_mul hε.le]
  have hm (β : E → ℝ) (hβ : ContDiff ℝ ∞ β) : Measurable fun x ↦ ENNReal.ofReal (β x) :=
    hβ.continuous.measurable.ennreal_ofReal
  have hab : Measurable fun x ↦ ENNReal.ofReal (βa x) + ENNReal.ofReal (βb x) :=
    (hm βa hβa).add (hm βb hβb)
  have hab' : Measurable fun x ↦
      ENNReal.ofReal ((1 - ε) / 2) * (ENNReal.ofReal (βa x) + ENNReal.ofReal (βb x)) :=
    hab.const_mul _
  have hlow (U : Set E) : ENNReal.ofReal ((1 - ε) / 2) *
      ((∫⁻ x in U, ENNReal.ofReal (βa x)) + ∫⁻ x in U, ENNReal.ofReal (βb x)) ≤
        ∫⁻ x in U, ENNReal.ofReal ((1 - ε) / 2 * (βa x + βb x) + ε * γ x) := by
    simp_rw [hsplit]
    rw [← lintegral_add_left (hm βa hβa), ← lintegral_const_mul _ hab]
    exact lintegral_mono fun x ↦ le_self_add
  refine ⟨fun x ↦ (1 - ε) / 2 * (βa x + βb x) + ε * γ x,
    (contDiff_const.mul (hβa.add hβb)).add (contDiff_const.mul hγ),
    fun x ↦ by positivity [hβa₀ x, hβb₀ x, hγ₀ x], ?_, fun U hU ↦ ?_, fun U hU ↦ ?_,
    fun U hU ↦ ?_⟩
  · simp_rw [hsplit]
    rw [lintegral_add_left hab', lintegral_const_mul _ hab, lintegral_add_left (hm βa hβa),
      lintegral_const_mul _ (hm γ hγ), hβa₁ s ha, hβb₁ s hb, hγ₁, mul_one, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one zero_le_one, ← ENNReal.ofReal_mul hk,
      ← ENNReal.ofReal_add (by positivity) hε.le]
    norm_num
  · refine le_trans ?_ (hlow U)
    rw [hβa₁ U hU]
    exact le_mul_of_one_le_right' le_self_add
  · refine le_trans ?_ (hlow U)
    rw [hβb₁ U hU]
    exact le_mul_of_one_le_right' le_add_self
  · refine le_trans (le_of_eq ?_) (hlow U)
    rw [hβa₁ U (subset_union_left.trans hU), hβb₁ U (subset_union_right.trans hU),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
      ← ENNReal.ofReal_mul hk]
    norm_num

/-! ### Densities on a subtype -/

/-- On a measurable set `s`, the measure with density `f` on the subtype gives a measurable
`A ⊆ s` the integral of `f` over `A`. -/
private theorem withDensity_comap_apply {s : Set E} (hs : MeasurableSet s) (f : E → ℝ)
    {A : Set s} (hA : MeasurableSet A) :
    (volume.comap ((↑) : s → E)).withDensity (fun x ↦ ENNReal.ofReal (f x)) A =
      ∫⁻ x in (↑) '' A, ENNReal.ofReal (f x) := by
  rw [withDensity_apply _ hA]
  exact setLIntegral_subtype hs A fun x ↦ ENNReal.ofReal (f x)

/-- A density of integral `1` over a measurable set `s` gives a probability measure on `s`. -/
private theorem isProbabilityMeasure_withDensity_comap {s : Set E} (hs : MeasurableSet s)
    {f : E → ℝ} (hf : ∫⁻ x in s, ENNReal.ofReal (f x) = 1) :
    IsProbabilityMeasure
      ((volume.comap ((↑) : s → E)).withDensity fun x ↦ ENNReal.ofReal (f x)) :=
  ⟨by rw [withDensity_comap_apply hs f MeasurableSet.univ, image_univ, Subtype.range_coe, hf]⟩

/-- On an open set, a continuous positive density charges every nonempty open set. -/
private theorem isOpenPosMeasure_withDensity_comap {s : Set E} (hs : IsOpen s) {f : E → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    ((volume.comap ((↑) : s → E)).withDensity fun x ↦ ENNReal.ofReal (f x)).IsOpenPosMeasure := by
  have := Measure.IsOpenPosMeasure.comap volume hs.isOpenEmbedding_subtypeVal
  refine ⟨fun U hU hne ↦ ?_⟩
  rw [Ne, withDensity_apply_eq_zero' (f := fun x : s ↦ ENNReal.ofReal (f x))
    (hf.comp continuous_subtypeVal).measurable.ennreal_ofReal.aemeasurable]
  simpa [hpos] using hU.measure_ne_zero _ hne

/-- **The source density.** For `x₀` in an open set `X` and `ρ > 0`, a smooth positive
probability density on `X` charging every nonempty open set, with mass at least `3/4` on a
preconnected subset of `ball x₀ ρ`. -/
private theorem exists_source_density {X : Set E} (hX : IsOpen X) (x₀ : X) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧
      IsProbabilityMeasure
        ((volume.comap ((↑) : X → E)).withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      ((volume.comap ((↑) : X → E)).withDensity fun x ↦ ENNReal.ofReal (f x)).IsOpenPosMeasure ∧
      ∃ P : Set X, IsPreconnected P ∧ P ⊆ ball x₀ ρ ∧ ENNReal.ofReal (3 / 4) ≤
        (volume.comap ((↑) : X → E)).withDensity (fun x ↦ ENNReal.ofReal (f x)) P := by
  obtain ⟨r, hr, hrX⟩ := Metric.isOpen_iff.1 hX x₀ x₀.property
  have hball : ball (x₀ : E) (min r ρ) ⊆ X := (ball_subset_ball (min_le_left _ _)).trans hrX
  obtain ⟨f, hf, hfpos, hf₁, -, -, hfU⟩ := exists_contDiff_density (lt_min hr hρ) hball hball
    (ε := 1 / 4) (by norm_num) (by norm_num)
  have himage : ((↑) : X → E) '' ((↑) ⁻¹' ball (x₀ : E) (min r ρ)) = ball (x₀ : E) (min r ρ) := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hball]
  refine ⟨f, hf, hfpos, isProbabilityMeasure_withDensity_comap hX.measurableSet hf₁,
    isOpenPosMeasure_withDensity_comap hX hf.continuous hfpos,
    (↑) ⁻¹' ball (x₀ : E) (min r ρ), ?_,
    fun x hx ↦ mem_ball.2 ((mem_ball.1 (mem_preimage.1 hx)).trans_le (min_le_right r ρ)), ?_⟩
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himage]
    exact (convex_ball _ _).isPreconnected
  · rw [withDensity_comap_apply hX.measurableSet f (measurable_subtypeVal measurableSet_ball),
      himage]
    have := hfU _ (union_self _).subset
    norm_num at this ⊢
    exact this

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- Every point of a set contained in the closure of its interior has balls of the set nearby:
`ball b r ⊆ Y ∩ ball y ρ` for some `b` and `r > 0`. -/
private theorem exists_ball_subset_inter_ball {Y : Set F} (hY : Y ⊆ closure (interior Y)) {y : F}
    (hy : y ∈ Y) {ρ : ℝ} (hρ : 0 < ρ) : ∃ b : F, ∃ r > 0, ball b r ⊆ Y ∩ ball y ρ := by
  obtain ⟨b, hb⟩ := mem_closure_iff.1 (hY hy) _ isOpen_ball (mem_ball_self hρ)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter isOpen_interior) b hb
  exact ⟨b, r, hr, hsub.trans fun z hz ↦ ⟨interior_subset hz.2, hz.1⟩⟩

/-- **The target density.** For two points `y₁`, `y₂` of a compact set `Y` contained in the
closure of its interior, `ρ > 0` and `0 < ε < 1`, a smooth positive probability density on `Y`
with mass at least `(1 - ε) / 2` on each `ball yᵢ ρ` and at least `1 - ε` on their union. -/
private theorem exists_target_density {Y : Set F} (hYc : IsCompact Y)
    (hY : Y ⊆ closure (interior Y)) (y₁ y₂ : Y) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hε₁ : ε < 1) :
    ∃ g : F → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < g y) ∧
      IsProbabilityMeasure
        ((volume.comap ((↑) : Y → F)).withDensity fun y ↦ ENNReal.ofReal (g y)) ∧
      ENNReal.ofReal ((1 - ε) / 2) ≤
        (volume.comap ((↑) : Y → F)).withDensity (fun y ↦ ENNReal.ofReal (g y)) (ball y₁ ρ) ∧
      ENNReal.ofReal ((1 - ε) / 2) ≤
        (volume.comap ((↑) : Y → F)).withDensity (fun y ↦ ENNReal.ofReal (g y)) (ball y₂ ρ) ∧
      ENNReal.ofReal (1 - ε) ≤ (volume.comap ((↑) : Y → F)).withDensity
        (fun y ↦ ENNReal.ofReal (g y)) (ball y₁ ρ ∪ ball y₂ ρ) := by
  have hYm := hYc.isClosed.measurableSet
  obtain ⟨b₁, r₁, hr₁, h₁⟩ := exists_ball_subset_inter_ball hY y₁.property hρ
  obtain ⟨b₂, r₂, hr₂, h₂⟩ := exists_ball_subset_inter_ball hY y₂.property hρ
  have hs₁ : ball b₁ (min r₁ r₂) ⊆ Y ∩ ball (y₁ : F) ρ :=
    (ball_subset_ball (min_le_left _ _)).trans h₁
  have hs₂ : ball b₂ (min r₁ r₂) ⊆ Y ∩ ball (y₂ : F) ρ :=
    (ball_subset_ball (min_le_right _ _)).trans h₂
  obtain ⟨g, hg, hgpos, hg₁, hgb₁, hgb₂, hgU⟩ := exists_contDiff_density (lt_min hr₁ hr₂)
    (hs₁.trans inter_subset_left) (hs₂.trans inter_subset_left) hε hε₁
  have himage (y : Y) : ((↑) : Y → F) '' ball y ρ = Y ∩ ball (y : F) ρ :=
    Subtype.image_preimage_coe Y (ball (y : F) ρ)
  refine ⟨g, hg, hgpos, isProbabilityMeasure_withDensity_comap hYm hg₁, ?_, ?_, ?_⟩
  · rw [withDensity_comap_apply hYm g measurableSet_ball, himage]
    exact hgb₁ _ hs₁
  · rw [withDensity_comap_apply hYm g measurableSet_ball, himage]
    exact hgb₂ _ hs₂
  · rw [withDensity_comap_apply hYm g (measurableSet_ball.union measurableSet_ball), image_union,
      himage, himage]
    exact hgU _ (union_subset_union hs₁ hs₂)

/-- Mass lower bounds `p` and `q` with `p + q > 1` give total mass above `1`. -/
private theorem one_lt_add_of_ofReal_le {a b : ENNReal} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 1 < p + q) (ha : ENNReal.ofReal p ≤ a) (hb : ENNReal.ofReal q ≤ b) : 1 < a + b :=
  calc (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ < ENNReal.ofReal (p + q) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hpq
    _ = ENNReal.ofReal p + ENNReal.ofReal q := ENNReal.ofReal_add hp hq
    _ ≤ a + b := add_le_add ha hb

/-! ### Discontinuous optimal maps between smooth densities -/

/-- **A disconnected `c`-superdifferential yields a discontinuous optimal map between smooth
positive densities** (De Philippis--Figalli, Theorem 4.5, p. 38; Villani, Theorem 12.7). Let
`X` be open and `Y` compact with `Y ⊆ closure (interior Y)`, in finite-dimensional real inner
product spaces, and let `c : X × Y → ℝ` be continuous, nonnegative and bounded. If the
`c`-superdifferential section `{y | (x₀, y) ∈ cSuperdifferential c φ}` of some potential `φ` at
some `x₀` is not preconnected, there are smooth positive functions `f` and `g` whose restrictions
to `X` and `Y` are probability densities, such that no Kantorovich-optimal transport map from
`f dx` to `g dy` for the cost `ENNReal.ofReal ∘ c` is continuous. -/
theorem exists_contDiff_density_not_continuous_of_not_isPreconnected {X : Set E} {Y : Set F}
    (hX : IsOpen X) (hYc : IsCompact Y) (hY : Y ⊆ closure (interior Y)) {c : X × Y → ℝ}
    (hc : Continuous c) (hc₀ : ∀ z, 0 ≤ c z) (hcb : BddAbove (range c)) {φ : X → EReal}
    {x₀ : X} (h : ¬IsPreconnected {y | (x₀, y) ∈ cSuperdifferential c φ}) :
    ∃ f : E → ℝ, ∃ g : F → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∀ x, 0 < f x) ∧
      (∀ y, 0 < g y) ∧
      IsProbabilityMeasure
        ((volume.comap ((↑) : X → E)).withDensity fun x ↦ ENNReal.ofReal (f x)) ∧
      IsProbabilityMeasure
        ((volume.comap ((↑) : Y → F)).withDensity fun y ↦ ENNReal.ofReal (g y)) ∧
      ∀ T : X → Y, IsKantorovichOptimalTransportMap (fun p ↦ ENNReal.ofReal (c p))
        ((volume.comap ((↑) : X → E)).withDensity fun x ↦ ENNReal.ofReal (f x))
        ((volume.comap ((↑) : Y → F)).withDensity fun y ↦ ENNReal.ofReal (g y)) T →
        ¬Continuous T := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc
  obtain ⟨y₁, y₂, ρ, hρ, Z, hB⟩ :=
    exists_forall_not_continuous_of_not_isPreconnected hc hc₀ hcb h
  obtain ⟨f, hf, hfpos, hμ, hμo, P, hP, hPρ, hPμ⟩ := exists_source_density hX x₀ hρ
  set μ := (volume.comap ((↑) : X → E)).withDensity fun x ↦ ENNReal.ofReal (f x)
  -- A small `ε` below the `μ`-mass of each ball `ball z ρ`, `z ∈ Z`.
  obtain ⟨ε, ⟨hε₂, hεZ⟩, hε⟩ :
      ∃ ε, (ε < 1 / 2 ∧ ∀ z ∈ Z, ENNReal.ofReal ε < μ (ball z ρ)) ∧ 0 < ε := by
    have hlim : Tendsto ENNReal.ofReal (𝓝 0) (𝓝 0) := by
      simpa using ENNReal.continuous_ofReal.tendsto 0
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 2 ∧ ∀ z ∈ Z, ENNReal.ofReal ε < μ (ball z ρ) :=
      ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and
        ((eventually_all_finset Z).2 fun z _ ↦
          hlim.eventually (eventually_lt_nhds (measure_ball_pos μ z hρ)))).filter_mono
            nhdsWithin_le_nhds
    exact (hev.and self_mem_nhdsWithin).exists
  obtain ⟨g, hg, hgpos, hν, hν₁, hν₂, hνU⟩ :=
    exists_target_density hYc hY y₁ y₂ hρ hε (by linarith)
  refine ⟨f, g, hf, hg, hfpos, hgpos, hμ, hν, hB μ _ hμ hμo P hP hPρ ?_ ?_ fun z hz ↦ ?_⟩
  · exact one_lt_add_of_ofReal_le (by norm_num) (by linarith) (by linarith) hPμ hν₁
  · exact one_lt_add_of_ofReal_le (by norm_num) (by linarith) (by linarith) hPμ hν₂
  · calc (1 : ENNReal) = ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := by
          rw [← ENNReal.ofReal_add hε.le (by linarith), add_sub_cancel, ENNReal.ofReal_one]
      _ < μ (ball z ρ) + ENNReal.ofReal (1 - ε) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (hεZ z hz)
      _ ≤ _ := add_le_add_right hνU _

end TauCeti
