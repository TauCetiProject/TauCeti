/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Iterated derivatives of affine precompositions

`ContinuousAffineMap.iteratedFDeriv_comp_right` combines the iterated Fréchet derivative
rules for translations and continuous linear precomposition.
-/

public section

open Set

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- At a point where `f` is `C^k`, the `k`-th derivative of its affine precomposition
is the derivative of `f` pulled back in each argument by the linear part. -/
theorem ContinuousAffineMap.iteratedFDeriv_comp_right (g : E →ᴬ[𝕜] F) {f : F → G}
    {x : E} {k : ℕ} (hf : ContDiffAt 𝕜 k f (g x)) :
    iteratedFDeriv 𝕜 k (f ∘ g) x =
      (iteratedFDeriv 𝕜 k f (g x)).compContinuousLinearMap (fun _ ↦ g.contLinear) := by
  let t : F → F := fun z ↦ z + g 0
  have ht : ContDiff 𝕜 k t := contDiff_id.add contDiff_const
  have hg (y : E) : g y = t (g.contLinear y) := congrFun g.decomp y
  have hft : ContDiffAt 𝕜 k (f ∘ t) (g.contLinear x) :=
    (hg x ▸ hf).comp _ ht.contDiffAt
  obtain ⟨u, hu, hfu⟩ := hft.contDiffOn le_rfl (by simp)
  obtain ⟨s, hsu, hs, hx⟩ := mem_nhds_iff.mp hu
  have hopen : IsOpen (g.contLinear ⁻¹' s) := hs.preimage g.contLinear.continuous
  have hpreimage : x ∈ g.contLinear ⁻¹' s := hx
  have hcomp : f ∘ g = (f ∘ t) ∘ g.contLinear := funext fun y ↦ congrArg f (hg y)
  have hshift : iteratedFDeriv 𝕜 k (f ∘ t) (g.contLinear x) =
      iteratedFDeriv 𝕜 k f (g x) :=
    (iteratedFDeriv_comp_add_right k (g 0) (g.contLinear x)).trans
      (congrArg (iteratedFDeriv 𝕜 k f) (hg x).symm)
  rw [hcomp, ← hshift, ← iteratedFDerivWithin_of_isOpen k hopen hpreimage,
    ← iteratedFDerivWithin_of_isOpen k hs hx]
  exact g.contLinear.iteratedFDerivWithin_comp_right (hfu.mono hsu) hs.uniqueDiffOn
    hopen.uniqueDiffOn hx le_rfl
