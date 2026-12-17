/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Surface.Revolution.Geodesic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable.EnergyMomentumMap

/-!
# The energy–momentum map of the geodesic flow of a surface of revolution

The geodesic flow of the surface of revolution `(u, v) ↦ (f(v) cos u, f(v) sin u, g(v))` has two
conserved quantities: the energy `E = ½ (f(v)² w₁² + (f'(v)² + g'(v)²) w₂²)` of a velocity `w` at
the point `(u, v)`, and Clairaut's angular momentum `L = f(v)² w₁`. Their momentum map
`(E, L)` is `TauCeti.SurfaceOfRevolution.geodesicEnergyMomentumMap`, the energy–momentum map
`TauCeti.energyMomentumMap` of the two, and it is constant along every geodesic
(`TauCeti.SurfaceOfRevolution.geodesicEnergyMomentumMap_eq_of_isGeodesicCurveOn`).

Its level sets reduce the geodesic equations to an equation for the meridional coordinate `v`
alone. On the level set `{E = E₀, L = a}` the meridional velocity satisfies
`f(v)² (f'(v)² + g'(v)²) w₂² = 2 E₀ f(v)² − a²`
(`TauCeti.SurfaceOfRevolution.sq_mul_profileSpeedSq_mul_sq_eq_of_geodesicEnergyMomentumMap_eq`),
and along a geodesic of momentum `a` the meridional geodesic equation becomes
`v'' = f'(v) a² / (f(v)³ (f'² + g'²)) − (f' f'' + g' g'') / (f'² + g'²) · (v')²`
(`TauCeti.SurfaceOfRevolution.derivWithin_derivWithin_snd_eq_of_isGeodesicCurveOn`).

## Main declarations

* `TauCeti.SurfaceOfRevolution.geodesicEnergyMomentumMap`: the energy–momentum map `(E, L)` of the
  geodesic flow, on points and velocities in the revolution coordinates.
* `TauCeti.SurfaceOfRevolution.geodesicEnergyMomentumMap_eq_of_isGeodesicCurveOn`: it is constant
  along every geodesic on a connected parameter set.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*,
  [electronic edition](https://academicweb.nd.edu/~lnicolae/Lectures.pdf),
  Example 5.1.16 and Theorem 5.1.17, pp. 211–212 (Clairaut's relation).
-/

public noncomputable section

open Bundle Manifold TopologicalSpace
open scoped ContDiff

namespace TauCeti.SurfaceOfRevolution

open TauCeti.Manifold

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, P)

/-- The **energy–momentum map of the geodesic flow** of a surface of revolution, at a point `x.1`
and a velocity `x.2` in the revolution coordinates `(u, v)`: the energy, half the squared length
`f(v)² w₁² + (f'(v)² + g'(v)²) w₂²` of the velocity `w` in the first fundamental form `metric f g`,
and Clairaut's angular momentum `f(v)² w₁`. -/
def geodesicEnergyMomentumMap (f g : ℝ → ℝ) : P × P → Fin 2 → ℝ :=
  energyMomentumMap (fun x ↦ metric f g x.1 x.2 x.2 / 2) (fun x ↦ angularMomentum f x.1.2 x.2.1)

/-- The energy–momentum map of the geodesic flow is `TauCeti.energyMomentumMap` of the energy and
Clairaut's angular momentum. -/
theorem geodesicEnergyMomentumMap_def (f g : ℝ → ℝ) :
    geodesicEnergyMomentumMap f g =
      energyMomentumMap (fun x ↦ metric f g x.1 x.2 x.2 / 2)
        (fun x ↦ angularMomentum f x.1.2 x.2.1) :=
  (rfl)

/-- The first component of the energy–momentum map of the geodesic flow is the energy, half the
squared length of the velocity. -/
@[simp]
theorem geodesicEnergyMomentumMap_zero (f g : ℝ → ℝ) (x : P × P) :
    geodesicEnergyMomentumMap f g x 0 = metric f g x.1 x.2 x.2 / 2 :=
  energyMomentumMap_zero _ _ x

/-- The second component of the energy–momentum map of the geodesic flow is Clairaut's angular
momentum. -/
@[simp]
theorem geodesicEnergyMomentumMap_one (f g : ℝ → ℝ) (x : P × P) :
    geodesicEnergyMomentumMap f g x 1 = angularMomentum f x.1.2 x.2.1 :=
  energyMomentumMap_one _ _ x

/-- The energy–momentum map of the geodesic flow at the point `p = (u, v)` and the velocity `w` is
`(½ (f(v)² w₁² + (f'(v)² + g'(v)²) w₂²), f(v)² w₁)`. -/
theorem geodesicEnergyMomentumMap_apply (f g : ℝ → ℝ) (p w : P) :
    geodesicEnergyMomentumMap f g (p, w) =
      ![(f p.2 ^ 2 * w.1 ^ 2 + profileSpeedSq f g p.2 * w.2 ^ 2) / 2, f p.2 ^ 2 * w.1] := by
  rw [geodesicEnergyMomentumMap_def, energyMomentumMap_eq_iff]
  simp only [metric_apply, angularMomentum_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    and_true]
  ring

/-- **The meridional first integral.** On the level set `{E = E₀, L = a}` of the energy–momentum
map of the geodesic flow, the meridional velocity `w₂` at the profile parameter `v` satisfies
`f(v)² (f'(v)² + g'(v)²) w₂² = 2 E₀ f(v)² − a²`. -/
theorem sq_mul_profileSpeedSq_mul_sq_eq_of_geodesicEnergyMomentumMap_eq {f g : ℝ → ℝ}
    {x : P × P} {E a : ℝ} (hx : geodesicEnergyMomentumMap f g x = ![E, a]) :
    f x.1.2 ^ 2 * profileSpeedSq f g x.1.2 * x.2.2 ^ 2 = 2 * E * f x.1.2 ^ 2 - a ^ 2 := by
  rw [geodesicEnergyMomentumMap_def, energyMomentumMap_eq_iff] at hx
  simp only [metric_apply, angularMomentum_def, Matrix.cons_val_zero, Matrix.cons_val_one] at hx
  obtain ⟨hE, ha⟩ := hx
  linear_combination 2 * f x.1.2 ^ 2 * hE - (f x.1.2 ^ 2 * x.2.1 + a) * ha

section NativeMetric

variable {f g : ℝ → ℝ} {U : Opens P}
  [RiemannianBundle (fun p : U ↦ TangentSpace IP p)]
  [IsContMDiffRiemannianBundle IP 1 P (fun p : U ↦ TangentSpace IP p)]
  (hmetric : ∀ (p : U) (w z : TangentSpace IP p), inner ℝ w z =
    metric f g p.val
      (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p w))
      (NormedSpace.fromTangentSpace p.val (tangentSpaceOpenEquiv (I := IP) p z)))
  (hf : ∀ p : U, ContDiffAt ℝ 2 f p.val.2)
  (hg : ∀ p : U, ContDiffAt ℝ 2 g p.val.2)
  {γ : ℝ → U} {s : Set ℝ}

include hmetric hf hg

/-- **Conservation of energy and momentum.** The energy–momentum map of the geodesic flow of a
surface of revolution is constant along every geodesic on a connected parameter set: the position
and coordinate velocity of the geodesic have the same energy and the same Clairaut angular
momentum at any two parameters. -/
theorem geodesicEnergyMomentumMap_eq_of_isGeodesicCurveOn (hc : IsPreconnected s)
    (hγ : IsGeodesicCurveOn IP γ s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    geodesicEnergyMomentumMap f g ((γ a).val, derivWithin (fun r ↦ (γ r).val) s a) =
      geodesicEnergyMomentumMap f g ((γ b).val, derivWithin (fun r ↦ (γ r).val) s b) := by
  rw [geodesicEnergyMomentumMap_def, energyMomentumMap_eq_iff, energyMomentumMap_zero,
    energyMomentumMap_one]
  refine ⟨?_, angularMomentum_eq hmetric hf hg hc hγ ha hb⟩
  rw [← inner_curveVelocityWithin_self_eq_metric hmetric (hγ.mdifferentiableOn a ha)
      (hγ.uniqueDiffOn a ha),
    ← inner_curveVelocityWithin_self_eq_metric hmetric (hγ.mdifferentiableOn b hb)
      (hγ.uniqueDiffOn b hb),
    hγ.inner_curveVelocityWithin_self_eq hc ha hb]

/-- **The meridional geodesic equation with the angular velocity eliminated.** Along a geodesic
whose Clairaut angular momentum is `a` at the parameter `t`, the meridional coordinate `v` satisfies
`v'' = f'(v) a² / (f(v)³ (f'(v)² + g'(v)²)) − (f' f'' + g' g'')(v) / (f'(v)² + g'(v)²) · (v')²`
there. -/
theorem derivWithin_derivWithin_snd_eq_of_isGeodesicCurveOn (hγ : IsGeodesicCurveOn IP γ s)
    {t a : ℝ} (ht : t ∈ s)
    (hL : angularMomentum f (γ t).val.2 (derivWithin (fun r ↦ (γ r).val) s t).1 = a) :
    (derivWithin (derivWithin (fun r ↦ (γ r).val) s) s t).2 =
      deriv f (γ t).val.2 * a ^ 2 / (f (γ t).val.2 ^ 3 * profileSpeedSq f g (γ t).val.2) -
        (deriv f (γ t).val.2 * deriv (deriv f) (γ t).val.2 +
            deriv g (γ t).val.2 * deriv (deriv g) (γ t).val.2) /
          profileSpeedSq f g (γ t).val.2 * (derivWithin (fun r ↦ (γ r).val) s t).2 ^ 2 := by
  obtain ⟨hr, hP⟩ := radius_ne_zero_and_profileSpeedSq_pos hmetric (γ t)
  have h := (((isGeodesicCurveOn_iff hmetric hf hg hγ.uniqueDiffOn).1 hγ).2 t ht).2
  rw [angularMomentum_def] at hL
  subst hL
  have hu : deriv f (γ t).val.2 *
        (f (γ t).val.2 ^ 2 * (derivWithin (fun r ↦ (γ r).val) s t).1) ^ 2 /
        (f (γ t).val.2 ^ 3 * profileSpeedSq f g (γ t).val.2) =
      f (γ t).val.2 * deriv f (γ t).val.2 / profileSpeedSq f g (γ t).val.2 *
        (derivWithin (fun r ↦ (γ r).val) s t).1 ^ 2 := by
    field_simp
  rw [hu]
  linear_combination h

end NativeMetric

end TauCeti.SurfaceOfRevolution
