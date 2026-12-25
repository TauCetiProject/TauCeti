/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Legendre.EssentiallySmooth
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Probability.LargeDeviations.GartnerEllis.Lower
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.EffectiveDomain.Infimum
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
import TauCeti.Probability.LargeDeviations.GartnerEllis.Basic

/-!
# Steepness, Rockafellar's lemma and the Gärtner–Ellis theorem

Here `Λ : E → EReal` is a function on a real inner product space with effective domain
`D = {t | Λ t < ⊤}`. It is *essentially smooth in the steep sense*
(`TauCeti.Probability.IsEssentiallySmoothSteep`) when the interior of `D` is nonempty, the real
representative `t ↦ (Λ t).toReal` is differentiable there, and the norm of its gradient tends to
`∞` at every frontier point of that interior. This is the form of essential smoothness in which
the Gärtner–Ellis theorem uses it.

For convex `Λ`, steepness forbids subgradients off the interior of `D`, by
`TauCeti.mem_interior_of_mem_subdifferential_of_tendsto_norm_gradient`: a subgradient at a frontier
point `η` would bound the gradients on a segment from `η` into the interior, against steepness.
So `Λ` is essentially smooth in the sense of `TauCeti.IsEssentiallySmooth`. In finite dimension the
two notions agree for lower semicontinuous convex functions that are never `⊥`.

A gradient point is exposed. If `Λ` is convex with `Λ 0 ≤ 0`, `η` is an interior point of `D`
with `Λ η ≠ ⊥`, and the real representative of `Λ` has gradient `y` at `η`, then `y` is an
exposed point of the Legendre transform `legendreRate Λ` with exposing hyperplane `η`. Indeed the
transform at `y` is `⟪η, y⟫ - Λ η`, and for `x ≠ y` some `t` has `⟪t, x⟫ - Λ t` above
`⟪η, x⟫ - Λ η`: otherwise `x` would be a second subgradient at `η`, where `Λ` is differentiable.

Together with the existence of subgradients on the relative interior and the Fenchel–Moreau
theorem, these give Rockafellar's lemma. In finite dimension, for `Λ` convex, lower
semicontinuous and essentially smooth with `Λ 0 ≤ 0`, every point `x` of the relative interior of
the domain of `legendreRate Λ` is exposed, with an exposing hyperplane in the interior of `D`. A
subgradient `η` of the transform at `x` has `x` as a subgradient of `Λ` at `η`, by Fenchel–Moreau.
Steepness puts `η` in the interior, where the gradient of `Λ` is `x`.

The Gärtner–Ellis theorem follows. If the normalized log-moments of probability measures on a
finite-dimensional space converge to an essentially smooth, lower semicontinuous `Λ`, finite near
`0`, then the measures satisfy the large deviation principle with the good rate `legendreRate Λ`.
The upper bound and goodness are the Gärtner–Ellis upper bound. The lower bound over exposed
points covers the relative interior of the domain of the rate, by Rockafellar's lemma. By
convexity of the rate, the infimum over an open set is already the infimum over its points in that
relative interior.

## Main definitions

* `TauCeti.Probability.IsEssentiallySmoothSteep Λ`: essential smoothness of `Λ` in the steep form.

## Main results

* `TauCeti.Probability.isEssentiallySmoothSteep_of_differentiable`: a function that is finite
  everywhere with differentiable real representative is essentially smooth.
* `TauCeti.Probability.IsEssentiallySmoothSteep.isEssentiallySmooth` and
  `TauCeti.Probability.isEssentiallySmoothSteep_iff_isEssentiallySmooth`: comparison with
  `TauCeti.IsEssentiallySmooth`.
* `TauCeti.Probability.IsEssentiallySmoothSteep.mem_interior_of_mem_subdifferential`: a steep
  convex function has subgradients only at interior points of its domain.
* `TauCeti.Probability.isExposedPoint_legendreRate_of_hasGradientAt`: gradient points are exposed.
* `TauCeti.Probability.exists_isExposedPoint_of_mem_intrinsicInterior`: Rockafellar's lemma.
* `TauCeti.Probability.gartnerEllis_of_apply_zero_nonpos`: the Gärtner–Ellis theorem for measures
  of arbitrary total mass, assuming `Λ 0 ≤ 0`.
* `TauCeti.Probability.gartnerEllis`: the Gärtner–Ellis theorem for probability measures.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Definition 2.3.5, Theorem 2.3.6 (c), p. 44, Lemma 2.3.9 (b), p. 46, and
  Lemma 2.3.12, p. 47.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, Theorem 26.1.
-/

public section

open Filter Topology MeasureTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Λ : E → EReal}

/-! ### Essential smoothness -/

/-- `Λ : E → EReal` is **essentially smooth** in the steep form of Dembo–Zeitouni: the interior
of its effective domain `{t | Λ t < ⊤}` is nonempty, its real representative is differentiable
on that interior, and the norm of the gradient tends to `∞` at every frontier point of the
interior. -/
structure IsEssentiallySmoothSteep (Λ : E → EReal) : Prop where
  /-- The interior of the effective domain is nonempty. -/
  nonempty_interior : (interior {t | Λ t < ⊤}).Nonempty
  /-- The real representative is differentiable on the interior of the effective domain. -/
  differentiableAt : ∀ t ∈ interior {t | Λ t < ⊤}, DifferentiableAt ℝ (fun s ↦ (Λ s).toReal) t
  /-- **Steepness**: the norm of the gradient tends to `∞` at every frontier point of the
  interior of the effective domain. -/
  tendsto_norm_gradient : ∀ t₀ ∈ frontier (interior {t | Λ t < ⊤}),
    Tendsto (fun s ↦ ‖gradient (fun u ↦ (Λ u).toReal) s‖) (𝓝[interior {t | Λ t < ⊤}] t₀) atTop

/-- A function that is finite everywhere and whose real representative is differentiable is
essentially smooth: its effective domain is the whole space, whose frontier is empty. -/
theorem isEssentiallySmoothSteep_of_differentiable (hfin : ∀ t, Λ t < ⊤)
    (hd : Differentiable ℝ fun t ↦ (Λ t).toReal) : IsEssentiallySmoothSteep Λ := by
  have hD : {t | Λ t < ⊤} = univ := eq_univ_of_forall hfin
  refine ⟨?_, fun t _ ↦ hd t, ?_⟩ <;> rw [hD, interior_univ]
  · exact univ_nonempty
  · simp

/-! ### Subgradients of steep functions -/

/-- A steep function with convex real epigraph is essentially smooth in the sense of
`TauCeti.IsEssentiallySmooth`: it has no subgradient outside the interior of its effective
domain. -/
theorem IsEssentiallySmoothSteep.isEssentiallySmooth (hs : IsEssentiallySmoothSteep Λ)
    (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) : IsEssentiallySmooth Λ := by
  obtain ⟨hne, hd, hsteep⟩ := hs
  simp only [lt_top_iff_ne_top] at hne hd hsteep
  exact ⟨hne, hd, fun _ hη ↦ eq_empty_of_forall_notMem fun _ hx ↦
    hη (mem_interior_of_mem_subdifferential_of_tendsto_norm_gradient hconv hne hd hsteep hx)⟩

/-- In finite dimension, a lower semicontinuous function with convex real epigraph that is never
`⊥` is essentially smooth in the steep form if and only if it is essentially smooth in the sense of
`TauCeti.IsEssentiallySmooth`. -/
theorem isEssentiallySmoothSteep_iff_isEssentiallySmooth [FiniteDimensional ℝ E]
    (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) (hbot : ∀ x, Λ x ≠ ⊥)
    (hlsc : LowerSemicontinuous Λ) : IsEssentiallySmoothSteep Λ ↔ IsEssentiallySmooth Λ := by
  refine ⟨fun hs ↦ hs.isEssentiallySmooth hconv, fun hs ↦ ?_⟩
  constructor <;> simp only [lt_top_iff_ne_top]
  · exact hs.interior_nonempty
  · exact hs.differentiableAt
  · exact fun _ ↦ hs.tendsto_norm_gradient hconv hbot hlsc

/-- **Steep convex functions have subgradients only at interior points.** If `Λ` has convex
real epigraph, is essentially smooth, and has a subgradient `x` at `η`, then `η` is an interior
point of the effective domain `{t | Λ t < ⊤}`. -/
theorem IsEssentiallySmoothSteep.mem_interior_of_mem_subdifferential
    (hs : IsEssentiallySmoothSteep Λ) (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) {η x : E}
    (hx : x ∈ subdifferential (innerₗ E) Λ η) : η ∈ interior {t | Λ t < ⊤} := by
  simpa only [lt_top_iff_ne_top] using
    (hs.isEssentiallySmooth hconv).mem_interior_of_mem_subdifferential hx

/-! ### Gradient points are exposed -/

/-- **Gradient points are exposed.** Let `Λ` have convex real epigraph and satisfy `Λ 0 ≤ 0`.
If `η` is an interior point of `{t | Λ t < ⊤}` with `Λ η ≠ ⊥` at which the real representative
of `Λ` has gradient `y`, then `y` is an exposed point of `legendreRate Λ` with exposing
hyperplane `η`. -/
theorem isExposedPoint_legendreRate_of_hasGradientAt (hΛ0 : Λ 0 ≤ 0)
    (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) {η y : E} (hη : η ∈ interior {t | Λ t < ⊤})
    (hηbot : Λ η ≠ ⊥) (hd : HasGradientAt (fun t ↦ (Λ t).toReal) y η) :
    IsExposedPoint (legendreRate Λ) y η := by
  have hbot (t : E) : Λ t ≠ ⊥ := (bot_lt_of_convex_epigraph hconv hη hηbot t).ne'
  have hηD : Λ η ≠ ⊤ := lt_top_iff_ne_top.1 (interior_subset hη)
  -- The gradient is a subgradient, so the transform at `y` is `⟪η, y⟫ - Λ η`.
  have hy : y ∈ subdifferential (innerₗ E) Λ η := by
    simpa only [hd.gradient] using
      gradient_toReal_mem_subdifferential hconv hbot hηD hd.differentiableAt
  set c := (Λ η).toReal
  have hc : Λ η = c := (EReal.coe_toReal hηD (hbot η)).symm
  have hIy : (⟪η, y⟫ : EReal) - legendreRate Λ y = c := by
    rw [coe_legendreRate hΛ0, fenchelConjugate_eq_of_mem_subdifferential _ hy]
    simp only [innerₗ_apply_apply, hc, ← EReal.coe_sub, sub_sub_cancel]
  refine isExposedPoint_iff.2 fun x hx ↦ ?_
  rw [hIy]
  -- Some `⟪t, x⟫ - Λ t` exceeds `⟪η, x⟫ - c`: otherwise `x` would be a second subgradient at
  -- `η`, where `Λ` is differentiable. It bounds the transform at `x` from below.
  obtain ⟨t, ht⟩ : ∃ t, ((⟪η, x⟫ - c : ℝ) : EReal) < ⟪t, x⟫ - Λ t := by
    by_contra! h
    exact hx <| subsingleton_subdifferential_of_differentiableAt
      (eventually_of_mem (mem_interior_iff_mem_nhds.1 hη) fun _ h ↦ h.ne) hd.differentiableAt
      ((mem_subdifferential_iff_forall_sub_le (innerₗ E) hc).2 h) hy
  have htI := (sub_le_coe_legendreRate Λ t x).trans_lt' ht
  simpa only [← EReal.coe_sub, sub_sub_cancel] using
    EReal.sub_lt_sub_of_le_of_gt (le_refl (⟪η, x⟫ : EReal)) htI (EReal.coe_ne_top _)
      (EReal.coe_ne_bot _)

/-! ### Rockafellar's lemma -/

/-- **Rockafellar's lemma.** In finite dimension, let `Λ` have convex real epigraph, be lower
semicontinuous and essentially smooth, with `Λ 0 ≤ 0`. Then every point `x` of the relative
interior of the effective domain of `legendreRate Λ` is an exposed point of `legendreRate Λ`, with
an exposing hyperplane in the interior of `{t | Λ t < ⊤}`. -/
theorem exists_isExposedPoint_of_mem_intrinsicInterior [FiniteDimensional ℝ E] (hΛ0 : Λ 0 ≤ 0)
    (hconv : Convex ℝ {p : E × ℝ | Λ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Λ)
    (hsmooth : IsEssentiallySmoothSteep Λ) {x : E}
    (hx : x ∈ intrinsicInterior ℝ {y | legendreRate Λ y < ⊤}) :
    ∃ η ∈ interior {t | Λ t < ⊤}, IsExposedPoint (legendreRate Λ) x η := by
  set f := fenchelConjugate (innerₗ E) Λ
  have hf (y : E) : (legendreRate Λ y : EReal) = f y := coe_legendreRate hΛ0 y
  have hdom : {y | legendreRate Λ y < ⊤} = {y | f y ≠ ⊤} := by
    ext y
    simp [← hf y, lt_top_iff_ne_top]
  have hxD : f x ≠ ⊤ := by
    have h := intrinsicInterior_subset hx
    rwa [hdom] at h
  -- If `Λ` took the value `⊥`, its conjugate would be `⊤` everywhere.
  have hbot (t : E) : Λ t ≠ ⊥ := fun ht ↦ hxD (fenchelConjugate_eq_top_of_eq_bot (innerₗ E) ht x)
  -- A subgradient `η` of the conjugate at `x` has `x` as a subgradient of `Λ` at `η`.
  obtain ⟨η, hη⟩ := nonempty_subdifferential_of_mem_intrinsicInterior
    (convex_epigraph_fenchelConjugate (innerₗ E) Λ)
    (by rw [← coe_legendreRate hΛ0 x]; exact EReal.coe_ennreal_ne_bot _) (hdom ▸ hx)
  have hxη : x ∈ subdifferential (innerₗ E) Λ η := by
    have h := mem_subdifferential_fenchelConjugate_of_mem_subdifferential _ hη
    rwa [flip_innerₗ, fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot] at h
  -- Steepness puts `η` in the interior, where `x` is the gradient of `Λ`.
  have hηint := hsmooth.mem_interior_of_mem_subdifferential hconv hxη
  refine ⟨η, hηint, isExposedPoint_legendreRate_of_hasGradientAt hΛ0 hconv hηint (hbot η) ?_⟩
  exact hasGradientAt_toReal_of_mem_subdifferential hxη
    (eventually_of_mem (mem_interior_iff_mem_nhds.1 hηint) fun _ h ↦ h.ne)
    (hsmooth.differentiableAt η hηint)

/-! ### The Gärtner–Ellis theorem -/

section GartnerEllis

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {ι : Type*}
  {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure E}

/-- **The Gärtner–Ellis theorem for measures.** Let `μ i` be measures on a finite-dimensional
real inner product space with measurable open sets, at an eventually positive inverse speed
`ε → 0` along a filter. Suppose the normalized log-moments `ε log ∫ exp (⟪t, x⟫ / ε) dμ` converge
in `EReal` to `Λ t` for every `t`, with `Λ 0 ≤ 0` and `0` an interior point of `{t | Λ t < ⊤}`.
If `Λ` is lower semicontinuous and essentially smooth, then `legendreRate Λ` is a good rate
function and the measures satisfy the large deviation principle with it. -/
theorem gartnerEllis_of_apply_zero_nonpos (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l (𝓝 (Λ t)))
    (hΛ0 : Λ 0 ≤ 0) (h0 : (0 : E) ∈ interior {t | Λ t < ⊤})
    (hsmooth : IsEssentiallySmoothSteep Λ) (hlsc : LowerSemicontinuous Λ) :
    IsGoodRateFunction (legendreRate Λ) ∧ HasLDP l ε μ (legendreRate Λ) := by
  refine ⟨isGoodRateFunction_legendreRate h0, lowerSemicontinuous_legendreRate Λ, ?_,
    fun F hF ↦ ?_⟩
  swap
  · rcases l.eq_or_neBot with rfl | _
    · simp
    exact limsup_coe_mul_log_measure_le_legendreRate_of_isClosed hε hpos
      (fun t ↦ (hΛ t).limsup_eq.le) hΛ0 h0 hF
  intro G hG
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hconv := convex_epigraph_of_tendsto_log_lintegral_exp hΛ
  -- The infimum over `G` is the infimum over `G` within the relative interior of the domain.
  have hinf := Convex.biInf_inter_intrinsicInterior_eq_of_convex_epigraph
    (f := fun x ↦ (legendreRate Λ x : EReal)) (convex_epigraph_legendreRate Λ) hG
  simp only [ne_eq, EReal.coe_ennreal_eq_top_iff, ← lt_top_iff_ne_top] at hinf
  simp_rw [EReal.coe_ennreal_iInf]
  rw [← hinf, EReal.neg_le]
  refine le_iInf₂ fun x hx ↦ EReal.neg_le.1 ?_
  -- There `x` is exposed, by Rockafellar's lemma, and the lower bound holds at exposed points.
  obtain ⟨η, hη, hxη⟩ := exists_isExposedPoint_of_mem_intrinsicInterior hΛ0 hconv hlsc hsmooth hx.2
  exact hxη.neg_legendreRate_le_liminf hε hpos (fun t ↦ (hΛ t).limsup_eq.le)
    (hΛ η).liminf_eq.ge hΛ0 hη hG hx.1

/-- **The Gärtner–Ellis theorem.** Let `μ i` be probability measures on a finite-dimensional real
inner product space with measurable open sets, at an eventually positive inverse speed `ε → 0`
along a filter. Suppose the normalized log-moments `ε log ∫ exp (⟪t, x⟫ / ε) dμ` converge in
`EReal` to `Λ t` for every `t`, with `0` an interior point of `{t | Λ t < ⊤}`. If `Λ` is lower
semicontinuous and essentially smooth, then `legendreRate Λ` is a good rate function and the
measures satisfy the large deviation principle with it. -/
theorem gartnerEllis [∀ i, IsProbabilityMeasure (μ i)] (hε : Tendsto ε l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < ε i)
    (hΛ : ∀ t, Tendsto (fun i ↦ ((ε i : ℝ) : EReal) *
      ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (⟪t, x⟫ / ε i)) ∂μ i)) l (𝓝 (Λ t)))
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) (hsmooth : IsEssentiallySmoothSteep Λ)
    (hlsc : LowerSemicontinuous Λ) :
    IsGoodRateFunction (legendreRate Λ) ∧ HasLDP l ε μ (legendreRate Λ) := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨isGoodRateFunction_legendreRate h0, lowerSemicontinuous_legendreRate Λ, by simp,
      by simp⟩
  have hΛ0 : Λ 0 ≤ 0 := (tendsto_nhds_unique (hΛ 0) (by simp)).le
  exact gartnerEllis_of_apply_zero_nonpos hε hpos hΛ hΛ0 h0 hsmooth hlsc

end GartnerEllis

end TauCeti.Probability
