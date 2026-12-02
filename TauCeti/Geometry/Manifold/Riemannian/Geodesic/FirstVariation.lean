/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Length.Basic
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation

/-!
# Geodesics and the first variation of energy and length

The first variation formula `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy` of
`TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic` expresses the derivative at `s = 0`
of the energy of a fixed-endpoint variation `F` of `γ = F 0` as `-∫_a^b ⟪V(t), D_t γ'(t)⟫ dt`.
This file proves the variational characterization of geodesics: on a boundaryless `C^n` manifold
with `2 ≤ n ≤ ∞`, a curve which is `C^n` near `[a, b]` is a critical point of the energy between
`a` and `b` among `C^n` variations (`TauCeti.Manifold.IsEnergyCritical`) exactly when it is a
geodesic on the open interval between `a` and `b`.  In particular, for `n = ∞`, a smooth curve
is critical among smooth variations with fixed endpoints exactly when it is a geodesic.

Along a geodesic the covariant acceleration `D_t γ'` vanishes, so the first variation vanishes.
Conversely, chart variations with bump profiles give zero integrals for each tangent-coordinate
pairing with the acceleration. The shared chart test
`TauCeti.Manifold.eq_zero_of_intervalIntegral_chartBump_mul_eq_zero` gives vanishing against
every tangent vector at each interior parameter. Testing against the acceleration gives its
vanishing there.

For the length, the first variation formula
`TauCeti.Manifold.hasDerivAt_toReal_pathELength` of
`TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Length.Basic` allows moving endpoints. When the
central curve `γ` has constant speed `C > 0` and is a geodesic on `(a, b)`, its integral term
vanishes and only the boundary terms `(⟪V(b), γ'(b)⟫ - ⟪V(a), γ'(a)⟫) / C` remain. Hence, if the
length of `F s` has a local extremum at `s = 0`, then `⟪V(a), γ'(a)⟫ = ⟪V(b), γ'(b)⟫`; if it has a
local minimum among the parameters `s ≥ 0`, then `⟪V(a), γ'(a)⟫ ≤ ⟪V(b), γ'(b)⟫`. When the
endpoint `F s b` does not depend on `s`, the field `V` vanishes at `b`
(`TauCeti.Manifold.variationField_eq_zero`), and these read `⟪V(a), γ'(a)⟫ = 0` and
`⟪V(a), γ'(a)⟫ ≤ 0`. The equality is how a shortest geodesic from a submanifold to a point is
seen to leave the submanifold orthogonally; the inequality is the corresponding statement at a
boundary point of the submanifold, where only one-sided variations are available.

## Main definitions and results

* `TauCeti.Manifold.IsGeodesicCurveOn.integral_inner_acceleration_eq_zero`: along a geodesic on a
  set containing `uIoo a b`, any field paired with the covariant acceleration integrates to zero
  over `[a, b]`.
* `TauCeti.Manifold.IsGeodesicCurveOn.isEnergyCritical`: **geodesics are critical points of the
  energy** among `C^n` variations with fixed endpoints, for every `2 ≤ n`.
* `TauCeti.Manifold.IsEnergyCritical.isGeodesicCurveOn`: **critical points of the energy are
  geodesics**, for `2 ≤ n ≤ ∞`.
* `TauCeti.Manifold.isEnergyCritical_iff_isGeodesicCurveOn`: the two combined.
* `TauCeti.Manifold.hasDerivAt_toReal_pathELength_of_isGeodesicCurveOn`: the first variation of
  the length of a constant-speed geodesic is the difference of the boundary terms.
* `TauCeti.Manifold.inner_variationField_curveVelocity_eq_of_isLocalExtr`: at a local extremum of
  the length, the two boundary terms of a constant-speed geodesic are equal.
* `TauCeti.Manifold.inner_variationField_curveVelocity_le_of_isLocalMinOn_Ici`: at a local minimum
  of the length among the parameters `s ≥ 0`, they satisfy an inequality.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 9, §2, Propositions 2.4 and 2.5.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton, 1963, §12,
  Corollary 12.3.
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2nd ed., 2018, Ch. 6, the first
  variation formula for length.
-/

public section

open Bundle CovariantDerivative Filter Metric MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {a b : ℝ}

/-! ### Geodesics are critical -/

section EnergyCritical

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Along a geodesic on a parameter set `s` containing `uIoo a b`, the integral over `[a, b]` of
the inner product of any field along the curve with its covariant acceleration vanishes. -/
theorem IsGeodesicCurveOn.integral_inner_acceleration_eq_zero {s : Set ℝ}
    (hγ : IsGeodesicCurveOn I γ s) (hab : uIoo a b ⊆ s) (V : ∀ t, TangentSpace I (γ t)) :
    ∫ t in a..b, inner ℝ (V t) (acceleration (leviCivitaConnection I M) γ t) = 0 := by
  refine (intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
    intervalIntegral.integral_zero
  have hacc : acceleration (leviCivitaConnection I M) γ t = 0 := by
    rw [← accelerationWithin_of_mem_nhds (leviCivitaConnection I M) γ
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) hab)]
    exact hγ.accelerationWithin_eq_zero t (hab ht)
  simp only [hacc, inner_zero_right]

/-- **Geodesics are critical points of the energy.** For `2 ≤ n`, a geodesic on the open interval
between `a` and `b` which is `C^n` at every point of `[a, b]` is a critical point of the energy
between `a` and `b` among `C^n` variations with fixed endpoints. -/
theorem IsGeodesicCurveOn.isEnergyCritical {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (h : IsGeodesicCurveOn I γ (uIoo a b)) (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsEnergyCritical I n γ a b := by
  refine (isEnergyCritical_iff_integral_inner_eq_zero hn hγ).mpr fun F hF0 _ ↦ ?_
  subst hF0
  exact h.integral_inner_acceleration_eq_zero subset_rfl (variationField I F)

end EnergyCritical

/-! ### Critical points are geodesics -/

section Converse

variable {n : ℕ∞} {x₀ : M} {J : Set ℝ} {φ : ℝ → ℝ} {e : E}

variable [I.Boundaryless]

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The first-variation integrand of the chart variation: `φ t` times the pairing of the tangent
vector with trivialization coordinates `e` against the covariant acceleration of `γ`. -/
private theorem inner_variationField_chartVariation
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφJ : Function.support φ ⊆ J) (t : ℝ) :
    inner ℝ (variationField I (chartVariation I γ x₀ J φ e) t)
        (acceleration (leviCivitaConnection I M) (chartVariation I γ x₀ J φ e 0) t) =
      φ t * inner ℝ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e)
        (acceleration (leviCivitaConnection I M) γ t) := by
  rw [chartVariation_zero hJ, variationField_chartVariation_of_support_subset hJ hφJ,
    real_inner_smul_left]

/-- **The chart variations of a critical point.** On a `C^n` manifold with `2 ≤ n`, let `γ` be a
critical point of the energy among `C^n` variations between `a` and `b`, and let `φ` be a `C^n`
profile supported in an open set `J ⊆ uIoo a b` on which `γ` stays in the chart at `x₀`.  Write
`g t` for the pairing of the tangent vector with trivialization coordinates `e` at `γ t` against
the covariant acceleration of `γ`.  Then `∫_a^b φ g = 0`, and `φ g` is continuous at every point
of `[a, b]`. -/
private theorem IsEnergyCritical.integral_mul_inner_eq_zero [IsManifold I n M] (hn : 2 ≤ n)
    (h : IsEnergyCritical I n γ a b) (hJo : IsOpen J) (hJab : J ⊆ uIoo a b)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source) (hφ : ContDiff ℝ n φ) (hφJ : tsupport φ ⊆ J)
    (e : E) :
    (∫ t in a..b, φ t * inner ℝ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e)
        (acceleration (leviCivitaConnection I M) γ t)) = 0 ∧
      ∀ t ∈ uIcc a b, ContinuousAt (fun t ↦ φ t * inner ℝ
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ (γ t) e)
        (acceleration (leviCivitaConnection I M) γ t)) t := by
  have hn' : (2 : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.mpr hn
  have hF : IsFixedEndpointVariation I n (chartVariation I γ x₀ J φ e) a b :=
    isFixedEndpointVariation_chartVariation hJo hJab hJ hφ hφJ h.contMDiffAt
  have hpt := inner_variationField_chartVariation (e := e) hJ
    ((subset_tsupport φ).trans hφJ)
  refine ⟨?_, fun t ht ↦ ?_⟩
  · simpa only [hpt] using (isEnergyCritical_iff_integral_inner_eq_zero hn' h.contMDiffAt).mp h
      _ (chartVariation_zero hJ) hF
  · simpa only [hpt] using
      continuousAt_inner_variationField_acceleration ((hF.of_le hn').contMDiffAt t ht)

/-- **Critical points of the energy are geodesics.** On a boundaryless `C^n` manifold with
`2 ≤ n ≤ ∞`, a critical point of the energy between `a` and `b` among `C^n` variations with fixed
endpoints is a geodesic on the open interval between `a` and `b`.  For `n = ∞` this is the
statement for smooth curves and smooth variations. -/
theorem IsEnergyCritical.isGeodesicCurveOn [IsManifold I n M] (hn : 2 ≤ n)
    (h : IsEnergyCritical I n γ a b) : IsGeodesicCurveOn I γ (uIoo a b) := by
  have hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
    fun t ht ↦ (h.contMDiffAt t ht).of_le (WithTop.coe_le_coe.mpr hn)
  refine (isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mpr
    ⟨fun t ht ↦ (hγ t (uIoo_subset_uIcc_self ht)).contMDiffWithinAt, fun t₀ ht₀ ↦ ?_⟩
  let A := acceleration (leviCivitaConnection I M) γ
  have hz : inner ℝ (A t₀) (A t₀) = 0 := by
    refine eq_zero_of_intervalIntegral_chartBump_mul_eq_zero (I := I)
      (fun t v ↦ inner ℝ v (A t)) ht₀
      (hγ t₀ (uIoo_subset_uIcc_self ht₀)).continuousAt ?_ (A t₀)
    intro δ hJab hJ c φ hφ e
    obtain ⟨hint, hcont⟩ :=
      h.integral_mul_inner_eq_zero hn isOpen_ball hJab hJ φ.contDiff hφ e
    exact ⟨hint, fun t ht ↦ (hcont t ht).continuousWithinAt⟩
  exact inner_self_eq_zero.mp hz

/-- **The variational characterization of geodesics.** On a boundaryless `C^n` manifold with
`2 ≤ n ≤ ∞`, a curve which is `C^n` near every point of `[a, b]` is a critical point of the energy
between `a` and `b` among `C^n` variations with fixed endpoints exactly when it is a geodesic on
the open interval between `a` and `b`.  For `n = ∞`: a smooth curve is critical among smooth
variations exactly when it is a geodesic. -/
theorem isEnergyCritical_iff_isGeodesicCurveOn [IsManifold I n M] (hn : 2 ≤ n)
    (hγ : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ) I n γ t) :
    IsEnergyCritical I n γ a b ↔ IsGeodesicCurveOn I γ (uIoo a b) :=
  ⟨IsEnergyCritical.isGeodesicCurveOn hn,
    fun h ↦ h.isEnergyCritical (WithTop.coe_le_coe.mpr hn) hγ⟩

end Converse

/-! ### Geodesics and local extrema of length -/

section Length

open scoped InnerProductSpace

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : ℝ → ℝ → M}

/-- **The first variation of length of a geodesic.** Let `F` be a two-parameter family which is
`C²` at every point of `{0} × [a, b]`, whose central curve `γ = F 0` has constant speed `C > 0` on
`[a, b]` and is a geodesic on the open interval `(a, b)`. Then the derivative at `s = 0` of the
length of `F s` between `a` and `b` is `(⟪V(b), γ'(b)⟫ - ⟪V(a), γ'(a)⟫) / C`, where `V` is the
variation field: it only depends on the variation field at the two endpoints. -/
theorem hasDerivAt_toReal_pathELength_of_isGeodesicCurveOn (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    {C : ℝ} (hC : 0 < C) (hγ : ∀ t ∈ Icc a b, ‖curveVelocity I (F 0) t‖ = C)
    (hgeo : IsGeodesicCurveOn I (F 0) (Ioo a b)) :
    HasDerivAt (fun s ↦ (Manifold.pathELength I (F s) a b).toReal)
      ((⟪variationField I F b, curveVelocity I (F 0) b⟫_ℝ -
        ⟪variationField I F a, curveVelocity I (F 0) a⟫_ℝ) / C) 0 := by
  have hacc := hgeo.integral_inner_acceleration_eq_zero (by rw [uIoo_of_le hab])
    (variationField I F)
  simpa only [hacc, sub_zero] using hasDerivAt_toReal_pathELength hab hF hC hγ

/-- **The first variation at a local extremum of length.** Let `F` be a two-parameter family which
is `C²` at every point of `{0} × [a, b]`, whose central curve `γ = F 0` has constant speed `C > 0`
on `[a, b]` and is a geodesic on the open interval `(a, b)`. If the length of `F s` between `a` and
`b` has a local extremum at `s = 0`, for example a local minimum, then
`⟪V(a), γ'(a)⟫ = ⟪V(b), γ'(b)⟫`, where `V` is the variation field.

When the endpoint `F s b` does not depend on `s` near `0`, the right-hand side vanishes by
`variationField_eq_zero`, so `γ'(a)` is orthogonal to `V(a)`. -/
theorem inner_variationField_curveVelocity_eq_of_isLocalExtr (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    {C : ℝ} (hC : 0 < C) (hγ : ∀ t ∈ Icc a b, ‖curveVelocity I (F 0) t‖ = C)
    (hgeo : IsGeodesicCurveOn I (F 0) (Ioo a b))
    (hextr : IsLocalExtr (fun s ↦ (Manifold.pathELength I (F s) a b).toReal) 0) :
    ⟪variationField I F a, curveVelocity I (F 0) a⟫_ℝ =
      ⟪variationField I F b, curveVelocity I (F 0) b⟫_ℝ := by
  have h := hextr.hasDerivAt_eq_zero
    (hasDerivAt_toReal_pathELength_of_isGeodesicCurveOn hab hF hC hγ hgeo)
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hC.ne')).symm

/-- **The first variation at a one-sided local minimum of length.** Let `F` be a two-parameter
family which is `C²` at every point of `{0} × [a, b]`, whose central curve `γ = F 0` has constant
speed `C > 0` on `[a, b]` and is a geodesic on the open interval `(a, b)`. If the length of `F s`
between `a` and `b` has a local minimum at `s = 0` among the parameters `s ≥ 0`, then
`⟪V(a), γ'(a)⟫ ≤ ⟪V(b), γ'(b)⟫`, where `V` is the variation field.

When the endpoint `F s b` does not depend on `s` near `0`, the right-hand side vanishes by
`variationField_eq_zero`, so `⟪V(a), γ'(a)⟫ ≤ 0`. -/
theorem inner_variationField_curveVelocity_le_of_isLocalMinOn_Ici (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    {C : ℝ} (hC : 0 < C) (hγ : ∀ t ∈ Icc a b, ‖curveVelocity I (F 0) t‖ = C)
    (hgeo : IsGeodesicCurveOn I (F 0) (Ioo a b))
    (hmin : IsLocalMinOn (fun s ↦ (Manifold.pathELength I (F s) a b).toReal) (Ici 0) 0) :
    ⟪variationField I F a, curveVelocity I (F 0) a⟫_ℝ ≤
      ⟪variationField I F b, curveVelocity I (F 0) b⟫_ℝ := by
  have h := hmin.hasDerivWithinAt_Ici_nonneg
    (hasDerivAt_toReal_pathELength_of_isGeodesicCurveOn hab hF hC hγ hgeo).hasDerivWithinAt
  exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ hC).mp h)

end Length

end TauCeti.Manifold

end
