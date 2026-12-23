/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Surface.Paraboloid.Geodesic
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Examples: the paraboloid metric and radial equation in polar coordinates

Checks of the polar metric and the radial equations of the geodesics of the paraboloid
`z = x² + y²`.

* The graph point `F(1, 0) = (1, 0, 1)` (`TauCeti.ParaboloidCheck.paraboloidGraph_one_zero`) has
  polar coordinates `(θ, r) = (0, 1)`. There the radial unit coordinate vector has metric square
  `1 + 4 = 5` and the angular one metric square `1`
  (`TauCeti.ParaboloidCheck.inner_fderiv_paraboloidGraph_polar_radial`,
  `TauCeti.ParaboloidCheck.inner_fderiv_paraboloidGraph_polar_angular`). Forgetting the graph
  height gives the flat plane `dr² + r² dθ²`, where the radial vector has metric square `1`
  (`TauCeti.ParaboloidCheck.metric_flat_radial`).
* For a unit-speed geodesic of angular momentum `a = 1`, the radial velocity vanishes exactly at
  `r = 1`, and there the radial acceleration is `r'' = 1 / (1 · 5) = 1/5 > 0`
  (`TauCeti.ParaboloidCheck.derivWithin_snd_eq_zero_iff_of_level_one`,
  `TauCeti.ParaboloidCheck.derivWithin_derivWithin_snd_eq_of_level_one`).
* The unit-speed circle `r ≡ 1`, `θ(t) = t` lies in the same level set `{E = ½, L = 1}` of the
  energy–momentum map (`TauCeti.ParaboloidCheck.geodesicEnergyMomentumMap_circle`) and satisfies
  the squared first-order radial equation `(r')² = (r² − 1) / (r² (1 + 4r²))`
  (`TauCeti.ParaboloidCheck.sq_deriv_circle_snd`), but it is not a geodesic
  (`TauCeti.ParaboloidCheck.not_isGeodesicCurve_circle`): the second-order radial equation would
  need `r'' = 1/5`, while `r'' = 0`. Equivalently, the radial geodesic equation
  `(1 + 4r²) r'' + 4r (r')² − r (θ')² = 0` reads `−1 = 0` on the circle.
-/

public noncomputable section

open Bundle Manifold TopologicalSpace
open scoped ContDiff

namespace TauCeti.ParaboloidCheck

open TauCeti.Manifold TauCeti.SurfaceOfRevolution

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, P)

/-! ### The polar metric -/

/-- The graph of the paraboloid passes through `F(1, 0) = (1, 0, 1)`. -/
theorem paraboloidGraph_one_zero : paraboloidGraph !₂[1, 0] = !₂[1, 0, 1] := by
  rw [paraboloidGraph_apply]
  norm_num

/-- At `F(1, 0)`, in polar coordinates `(θ, r) = (0, 1)`, the radial unit coordinate vector has
metric square `1 + 4 · 1² = 5`. -/
theorem inner_fderiv_paraboloidGraph_polar_radial :
    inner ℝ
        (fderiv ℝ (fun q : P ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1])
          (0, 1) (0, 1))
        (fderiv ℝ (fun q : P ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1])
          (0, 1) (0, 1)) = 5 := by
  rw [inner_fderiv_paraboloidGraph_polar]
  norm_num

/-- At `F(1, 0)`, in polar coordinates `(θ, r) = (0, 1)`, the angular unit coordinate vector has
metric square `1² = 1`. -/
theorem inner_fderiv_paraboloidGraph_polar_angular :
    inner ℝ
        (fderiv ℝ (fun q : P ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1])
          (0, 1) (1, 0))
        (fderiv ℝ (fun q : P ↦ paraboloidGraph !₂[q.2 * Real.cos q.1, q.2 * Real.sin q.1])
          (0, 1) (1, 0)) = 1 := by
  rw [inner_fderiv_paraboloidGraph_polar]
  norm_num

/-- Forgetting the graph height, the profile `v ↦ (v, 0)` gives the flat plane in polar
coordinates, where the radial unit coordinate vector at `r = 1` has metric square `1`, not `5`. -/
theorem metric_flat_radial : metric id (fun _ ↦ 0) (0, 1) (0, 1) (0, 1) = 1 := by
  simp [profileSpeedSq_def]

/-! ### The polar domain and its metric -/

/-- The polar coordinate domain `r > 0` of the paraboloid away from its vertex. -/
def polarDomain : Opens P :=
  ⟨{p | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩

/-- A point lies in the polar domain exactly when its radial coordinate is positive. -/
@[simp]
theorem mem_polarDomain {p : P} : p ∈ polarDomain ↔ 0 < p.2 :=
  Iff.rfl

/-- The analytic metric `r² dθ² + (1 + 4r²) dr²` induced by the paraboloid on the polar domain. -/
def polarMetric : ContMDiffRiemannianMetric IP ω P (fun p : polarDomain ↦ TangentSpace IP p) :=
  riemannianMetric (f := id) (g := (· ^ 2)) polarDomain (fun _ ↦ contDiffAt_id)
    (fun _ ↦ by fun_prop) (fun p ↦ (mem_polarDomain.1 p.property).ne')
    (fun p ↦ by rw [profileSpeedSq_id_sq]; positivity)

/-- The metric of the polar domain is the revolution metric of the profile `v ↦ (v, v²)`. -/
theorem polarMetric_inner (p : polarDomain) (w z : TangentSpace IP p) :
    polarMetric.inner p w z = metric id (· ^ 2) p.val
      (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p w))
      (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p z)) :=
  riemannianMetric_inner polarDomain _ _ _ _ p w z

/-! ### Turning at `r = a` for `a = 1` -/

/-- For a unit-speed geodesic of the paraboloid with angular momentum `a = 1`, the radial
velocity vanishes exactly at the radius `r = 1`. -/
theorem derivWithin_snd_eq_zero_iff_of_level_one {γ : ℝ → polarDomain} {s : Set ℝ}
    (hc : IsPreconnected s)
    (hγ : letI : RiemannianBundle (fun p : polarDomain ↦ TangentSpace IP p) :=
      ⟨polarMetric.toRiemannianMetric⟩
      IsGeodesicCurveOn IP γ s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (h₀ : geodesicEnergyMomentumMap id (· ^ 2)
      ((γ t₀).val, derivWithin (fun r ↦ (γ r).val) s t₀) = ![1 / 2, 1]) :
    (derivWithin (fun r ↦ (γ r).val) s t).2 = 0 ↔ (γ t).val.2 = 1 := by
  let : RiemannianBundle (fun p : polarDomain ↦ TangentSpace IP p) :=
    ⟨polarMetric.toRiemannianMetric⟩
  have hr : 0 < (γ t).val.2 := mem_polarDomain.1 (γ t).property
  rw [Paraboloid.derivWithin_snd_eq_zero_iff polarMetric_inner hc hγ ht₀ ht h₀]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h]
    norm_num

/-- For a unit-speed geodesic of the paraboloid with angular momentum `a = 1`, the radial
acceleration at the turning radius `r = 1` is `r'' = 1 / (1 · (1 + 4 · 1²)) = 1/5 > 0`. -/
theorem derivWithin_derivWithin_snd_eq_of_level_one {γ : ℝ → polarDomain} {s : Set ℝ}
    (hc : IsPreconnected s)
    (hγ : letI : RiemannianBundle (fun p : polarDomain ↦ TangentSpace IP p) :=
      ⟨polarMetric.toRiemannianMetric⟩
      IsGeodesicCurveOn IP γ s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (h₀ : geodesicEnergyMomentumMap id (· ^ 2)
      ((γ t₀).val, derivWithin (fun r ↦ (γ r).val) s t₀) = ![1 / 2, 1])
    (h₁ : (γ t).val.2 = 1) :
    (derivWithin (derivWithin (fun r ↦ (γ r).val) s) s t).2 = 1 / 5 ∧ (0 : ℝ) < 1 / 5 := by
  let : RiemannianBundle (fun p : polarDomain ↦ TangentSpace IP p) :=
    ⟨polarMetric.toRiemannianMetric⟩
  have hturn := (derivWithin_snd_eq_zero_iff_of_level_one hc hγ ht₀ ht h₀).2 h₁
  rw [Paraboloid.derivWithin_derivWithin_snd_eq_of_derivWithin_snd_eq_zero polarMetric_inner hc
    hγ ht₀ ht h₀ hturn, h₁]
  norm_num

/-! ### The circle `r ≡ 1` -/

/-- The circle `r ≡ 1` of the paraboloid, traversed with angle `θ(t) = t`. -/
def circle (t : ℝ) : polarDomain :=
  ⟨(t, 1), mem_polarDomain.2 one_pos⟩

/-- The circle `r ≡ 1` has the constant coordinate velocity `(θ', r') = (1, 0)`. -/
theorem deriv_circle : deriv (fun r ↦ (circle r).val) = fun _ ↦ (1, 0) := by
  funext t
  exact ((hasDerivAt_id t).prodMk (hasDerivAt_const t (1 : ℝ))).deriv

/-- The circle `r ≡ 1` has unit speed and angular momentum `1`: it lies in the level set
`{E = ½, L = 1}` of the energy–momentum map of the geodesic flow. -/
theorem geodesicEnergyMomentumMap_circle (t : ℝ) :
    geodesicEnergyMomentumMap id (· ^ 2)
      ((circle t).val, deriv (fun r ↦ (circle r).val) t) = ![1 / 2, 1] := by
  rw [deriv_circle, geodesicEnergyMomentumMap_apply]
  simp [circle]

/-- The circle `r ≡ 1` satisfies the squared first-order radial equation
`(r')² = (r² − a²) / (r² (1 + 4r²))` of a unit-speed geodesic of angular momentum `a = 1`. -/
theorem sq_deriv_circle_snd (t : ℝ) :
    (deriv (fun r ↦ (circle r).val) t).2 ^ 2 =
      ((circle t).val.2 ^ 2 - 1 ^ 2) / ((circle t).val.2 ^ 2 * (1 + 4 * (circle t).val.2 ^ 2)) := by
  rw [deriv_circle]
  simp [circle]

/-- The circle `r ≡ 1` is not a geodesic of the paraboloid, although it lies in the level set
`{E = ½, L = 1}` and satisfies the squared first-order radial equation: the second-order radial
equation would need `r'' = 1/5`, while `r'' = 0`. -/
theorem not_isGeodesicCurve_circle :
    letI : RiemannianBundle (fun p : polarDomain ↦ TangentSpace IP p) :=
      ⟨polarMetric.toRiemannianMetric⟩
    ¬ IsGeodesicCurve IP circle := by
  let : RiemannianBundle (fun p : polarDomain ↦ TangentSpace IP p) :=
    ⟨polarMetric.toRiemannianMetric⟩
  intro h
  have hγ := (isGeodesicCurveOn_univ (I := IP) (γ := circle)).mpr h
  have hL : angularMomentum id (circle 0).val.2
      (derivWithin (fun r ↦ (circle r).val) Set.univ 0).1 = 1 := by
    rw [derivWithin_univ, deriv_circle]
    simp [circle]
  have hr := Paraboloid.derivWithin_derivWithin_snd_eq polarMetric_inner hγ (Set.mem_univ 0) hL
  simp only [derivWithin_univ, deriv_circle, deriv_const'] at hr
  norm_num [circle] at hr

end TauCeti.ParaboloidCheck
