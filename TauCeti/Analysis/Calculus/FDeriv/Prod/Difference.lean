/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The derivative of a difference map on a product

For maps `u₁ : E → G` and `u₂ : F → G`, the zeros of the difference map `(z, w) ↦ u₁ z - u₂ w` are
the pairs with `u₁ z = u₂ w`; for `u₁ = u₂` they are, off the diagonal, the double points of the
map. This file records its derivative at such a pair, and its strict derivative, which is what
the inverse function theorem needs there. For the derivative in two scalar variables see
`HasDerivAt.hasFDerivAt_comp_fst_sub_comp_snd`.

## Main results

* `HasFDerivAt.comp_fst_sub_comp_snd`: the map `p ↦ u₁ p.1 - u₂ p.2` has derivative
  `(s, t) ↦ A s - B t`.
* `HasStrictFDerivAt.comp_fst_sub_comp_snd`: the map `p ↦ u₁ p.1 - u₂ p.2` has strict derivative
  `(s, t) ↦ A s - B t`.
-/

public section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The map `p ↦ u₁ p.1 - u₂ p.2`, where `u₁` and `u₂` have derivatives `A` at `q.1` and `B` at
`q.2`, has derivative `(s, t) ↦ A s - B t` at `q`. -/
theorem HasFDerivAt.comp_fst_sub_comp_snd {u₁ : E → G} {u₂ : F → G} {q : E × F}
    {A : E →L[𝕜] G} {B : F →L[𝕜] G} (hA : HasFDerivAt u₁ A q.1) (hB : HasFDerivAt u₂ B q.2) :
    HasFDerivAt (fun p : E × F ↦ u₁ p.1 - u₂ p.2) (A.coprod (-B)) q := by
  refine ((hA.comp q hasFDerivAt_fst).sub (hB.comp q hasFDerivAt_snd)).congr_fderiv ?_
  ext v <;> simp

/-- The map `p ↦ u₁ p.1 - u₂ p.2`, where `u₁` and `u₂` have strict derivatives `A` at `q.1` and
`B` at `q.2`, has strict derivative `(s, t) ↦ A s - B t` at `q`. With `u₁ = u₂` its zeros off the
diagonal are the double points of the map. -/
theorem HasStrictFDerivAt.comp_fst_sub_comp_snd {u₁ : E → G} {u₂ : F → G} {q : E × F}
    {A : E →L[𝕜] G} {B : F →L[𝕜] G} (hA : HasStrictFDerivAt u₁ A q.1)
    (hB : HasStrictFDerivAt u₂ B q.2) :
    HasStrictFDerivAt (fun p : E × F ↦ u₁ p.1 - u₂ p.2) (A.coprod (-B)) q := by
  refine ((hA.comp q hasStrictFDerivAt_fst).sub (hB.comp q hasStrictFDerivAt_snd)).congr_fderiv ?_
  ext v <;> simp
