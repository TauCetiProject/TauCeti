/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Velocity of a curve in a product manifold

The product tangent equivalence sends the velocity (within a parameter set, or unrestricted) of a
differentiable curve in a product manifold to the pair of velocities of its two coordinate curves.

## Main results

* `TauCeti.Manifold.tangentSpaceProdEquiv_curveVelocityWithin`: at a parameter where a product
  curve is differentiable within a set, its within-set velocity splits into the within-set
  velocities of its projections.
* `TauCeti.Manifold.tangentSpaceProdEquiv_curveVelocity`: the unrestricted case.
* `TauCeti.Manifold.tangentSpaceProdEquiv_curveVelocity_of_hasDerivAt_fst`: when the first factor
  is the scalar field and has a derivative witness `c`, the first component is `c`.
-/

public section

open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners 𝕜 F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]

/-- At a parameter where a product curve is differentiable within `s`, its velocity within `s`
splits into the velocities within `s` of its two coordinate curves. -/
theorem tangentSpaceProdEquiv_curveVelocityWithin {q : 𝕜 → M × N} {s : Set 𝕜} {t : 𝕜}
    (hq : MDifferentiableWithinAt 𝓘(𝕜) (I.prod J) q s t) :
    tangentSpaceProdEquiv (q t) (curveVelocityWithin (I.prod J) q s t) =
      (curveVelocityWithin I (Prod.fst ∘ q) s t, curveVelocityWithin J (Prod.snd ∘ q) s t) := by
  by_cases hs : UniqueDiffWithinAt 𝕜 s t
  · rw [tangentSpaceProdEquiv_apply (I := I) (J := J)]
    exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
      ((hasMFDerivWithinAt_curveVelocityWithin
          (mdifferentiableAt_fst.comp_mdifferentiableWithinAt t hq)).prodMk_curve
        (I := I) (I' := J) (f := Prod.fst ∘ q) (g := Prod.snd ∘ q)
        (v := (curveVelocityWithin I (Prod.fst ∘ q) s t,
          curveVelocityWithin J (Prod.snd ∘ q) s t))
        (hasMFDerivWithinAt_curveVelocityWithin
          (mdifferentiableAt_snd.comp_mdifferentiableWithinAt t hq))) hs
  · simp only [curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt hs, map_zero]
    exact Prod.mk_zero_zero.symm

/-- At a differentiable parameter, the velocity of a product curve splits into the velocities
of its coordinate curves. -/
theorem tangentSpaceProdEquiv_curveVelocity {q : 𝕜 → M × N} {s : 𝕜}
    (hq : MDifferentiableAt 𝓘(𝕜) (I.prod J) q s) :
    tangentSpaceProdEquiv (q s) (curveVelocity (I.prod J) q s) =
      (curveVelocity I (Prod.fst ∘ q) s, curveVelocity J (Prod.snd ∘ q) s) := by
  simpa only [curveVelocityWithin_univ] using
    tangentSpaceProdEquiv_curveVelocityWithin (s := Set.univ) hq.mdifferentiableWithinAt

/-- The first component of the product velocity is the ordinary derivative of the scalar
coordinate. -/
theorem tangentSpaceProdEquiv_curveVelocity_of_hasDerivAt_fst {q : 𝕜 → 𝕜 × N} {s c : 𝕜}
    (hq : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod J) q s)
    (hc : HasDerivAt (Prod.fst ∘ q) c s) :
    tangentSpaceProdEquiv (q s) (curveVelocity (𝓘(𝕜).prod J) q s) =
      (c, curveVelocity J (Prod.snd ∘ q) s) := by
  rw [tangentSpaceProdEquiv_curveVelocity hq, curveVelocity_eq_deriv, hc.deriv]
  -- The tangent space of the scalar model is definitionally the scalar field.
  rfl

end TauCeti.Manifold
