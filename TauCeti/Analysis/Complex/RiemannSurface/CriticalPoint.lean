/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Polynomial
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Critical points of holomorphic maps between Riemann surfaces

A holomorphic map `f : X → Y` between Riemann surfaces is also a smooth map of real surfaces, and
pseudoholomorphic curve theory reads its critical points off the real derivative
`mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x`. This real derivative is the complex derivative with its scalars
restricted to `ℝ`, so it vanishes exactly when the complex derivative does, that is, exactly at
the ramification points, where the local multiplicity of `f` differs from `1`
(`TauCeti.RiemannSurface.mfderiv_real_eq_zero_iff_localMultiplicity_ne_one`).

For the extension of a nonconstant complex polynomial `p` to the Riemann sphere, sending `∞` to
`∞`, this locates every critical point: a finite point `z` is critical exactly when it is a root of
the derivative `p'` (`TauCeti.RiemannSurface.mfderiv_real_onePointMap_eval_coe_eq_zero_iff`), and
`∞` is critical exactly when `p` has degree at least `2`
(`TauCeti.RiemannSurface.mfderiv_real_onePointMap_eval_infty_eq_zero_iff`). So for degree at least
`2` the critical set is `∞` together with the roots of `p'`
(`TauCeti.RiemannSurface.setOf_mfderiv_real_onePointMap_eval_eq_zero`).

## Main statements

* `TauCeti.RiemannSurface.mfderiv_real_eq_zero_iff_localMultiplicity_ne_one`: the real derivative
  vanishes exactly where the local multiplicity is not `1`.
* `TauCeti.RiemannSurface.setOf_mfderiv_real_onePointMap_eval_eq_zero`: the critical points of a
  polynomial map of the Riemann sphere of degree at least `2`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the local behaviour of holomorphic maps).
-/

public section

open Filter Function OnePoint Polynomial Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {f : X → Y} {x : X}

/-- **Critical points are the ramification points.** A map between Riemann surfaces that is
holomorphic near `x` has vanishing real derivative at `x` exactly when its local multiplicity at
`x` is not `1`. This includes maps constant near `x`, of local multiplicity `0`. -/
theorem mfderiv_real_eq_zero_iff_localMultiplicity_ne_one [IsManifold 𝓘(ℂ) 1 X]
    [IsManifold 𝓘(ℂ) 1 Y] (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x = 0 ↔ localMultiplicity f x ≠ 1 := by
  -- The real derivative is the complex derivative with its scalars restricted to `ℝ`, so the two
  -- vanish together.
  have h (v : ℂ) := hf.self_of_nhds.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v
  have hreal : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x = 0 ↔ mfderiv 𝓘(ℂ) 𝓘(ℂ) f x = 0 :=
    ⟨fun h0 ↦ ContinuousLinearMap.ext fun v ↦ by rw [← h v, h0]; rfl,
      fun h0 ↦ ContinuousLinearMap.ext fun v ↦ by rw [h v, h0]; rfl⟩
  rw [hreal, Ne, localMultiplicity_eq_one_iff_isRegularPoint hf, isRegularPoint_iff,
    not_iff_not.symm, not_not]
  -- The tangent spaces of `X` and `Y` are by definition `ℂ`, so `@id` reads the complex derivative
  -- as a map `ℂ →L[ℂ] ℂ`, which is surjective exactly when it is nonzero.
  exact (ContinuousLinearMap.surjective_iff_ne_zero
    (f := @id (ℂ →L[ℂ] ℂ) (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x))).symm

/-! ### Polynomial maps of the Riemann sphere -/

variable {p : ℂ[X]}

/-- A finite point is a critical point of the extension of a nonconstant polynomial `p` to the
Riemann sphere exactly when it is a root of the derivative `p'`. -/
theorem mfderiv_real_onePointMap_eval_coe_eq_zero_iff (hp : 0 < p.natDegree) {z : ℂ} :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) (z : OnePoint ℂ) = 0 ↔
      p.derivative.IsRoot z := by
  rw [mfderiv_real_eq_zero_iff_localMultiplicity_ne_one
    (Eventually.of_forall (mdifferentiable_onePointMap_eval hp))]
  refine ⟨fun h ↦ ?_, fun hz ↦ ((one_lt_localMultiplicity_onePointMap_eval_coe_iff hp).2 hz).ne'⟩
  by_contra hz
  exact h (localMultiplicity_onePointMap_eval_coe_of_not_isRoot hz)

/-- The point `∞` is a critical point of the extension of a nonconstant polynomial `p` to the
Riemann sphere exactly when `p` has degree at least `2`: in the inverted chart at `∞` the
extension is `w ↦ w ^ d / p.reverse.eval w`, of order `d` at `0`. -/
theorem mfderiv_real_onePointMap_eval_infty_eq_zero_iff (hp : 0 < p.natDegree) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) (∞ : OnePoint ℂ) = 0 ↔
      1 < p.natDegree := by
  rw [mfderiv_real_eq_zero_iff_localMultiplicity_ne_one
    (Eventually.of_forall (mdifferentiable_onePointMap_eval hp)),
    localMultiplicity_onePointMap_eval_infty]
  omega

/-- **The critical points of a polynomial map of the Riemann sphere.** For a polynomial `p` of
degree at least `2`, the critical points of its extension to the Riemann sphere are `∞` and the
roots of the derivative `p'`. -/
theorem setOf_mfderiv_real_onePointMap_eval_eq_zero (hp : 1 < p.natDegree) :
    {x | mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) x = 0} =
      insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z | p.derivative.IsRoot z}) := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simpa using (mfderiv_real_onePointMap_eval_infty_eq_zero_iff (zero_lt_one.trans hp)).2 hp
  | coe z =>
    simpa using mfderiv_real_onePointMap_eval_coe_eq_zero_iff (zero_lt_one.trans hp) (z := z)

end TauCeti.RiemannSurface
