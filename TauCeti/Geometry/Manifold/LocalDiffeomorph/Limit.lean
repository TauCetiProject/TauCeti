/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Partial diffeomorphisms from differentiable limits

Locally uniform convergence preserves inverse identities on the open domains
where the limiting maps take values. If the maps are `C^n` on their respective
domains, the resulting inverse pair gives a `C^n` partial diffeomorphism.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.11.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {l : Filter ι} [l.NeBot]
  {U : Set E} {V : Set F}

/-- Mutually inverse `C^n` limit maps on open coordinate domains form a `C^n` partial
diffeomorphism whenever the inverse identities hold eventually in the approximating families. -/
theorem _root_.IsOpen.exists_partialDiffeomorph_of_tendstoLocallyUniformlyOn
    (hU : IsOpen U) (hV : IsOpen V)
    {f : ι → E → F} {f₀ : E → F} {g : ι → F → E} {g₀ : F → E}
    {n : ℕ∞ω} (hf₀ : ContDiffOn 𝕜 n f₀ U) (hg₀ : ContDiffOn 𝕜 n g₀ V)
    (hfV : MapsTo f₀ U V) (hgU : MapsTo g₀ V U)
    (hf : TendstoLocallyUniformlyOn f f₀ l U) (hg : TendstoLocallyUniformlyOn g g₀ l V)
    (hleft : ∀ x ∈ U, ∀ᶠ i in l, g i (f i x) = x)
    (hright : ∀ y ∈ V, ∀ᶠ i in l, f i (g i y) = y) :
    ∃ e : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, F) E F n,
      e.source = U ∧ e.target = V ∧ (⇑e) = f₀ ∧ (⇑e.symm) = g₀ := by
  have hlf : LeftInvOn g₀ f₀ U :=
    hg.leftInvOn_of_eventually_leftInverse hg₀.continuousOn hfV
      (fun _ hx ↦ hf.tendsto_nhdsWithin_of_mapsTo hV hfV hx) hleft
  have hrg : LeftInvOn f₀ g₀ V :=
    hf.leftInvOn_of_eventually_leftInverse hf₀.continuousOn hgU
      (fun _ hy ↦ hg.tendsto_nhdsWithin_of_mapsTo hU hgU hy) hright
  let e : OpenPartialHomeomorph E F :=
    { toFun := f₀
      invFun := g₀
      source := U
      target := V
      map_source' := hfV
      map_target' := hgU
      left_inv' := hlf
      right_inv' := hrg
      continuousOn_toFun := hf₀.continuousOn
      continuousOn_invFun := hg₀.continuousOn
      open_source := hU
      open_target := hV }
  have he : ContDiffOn 𝕜 n e e.source := hf₀
  have hes : ContDiffOn 𝕜 n e.symm e.target := hg₀
  let d := TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph e he hes
  have hd : d.toPartialEquiv = e.toPartialEquiv :=
    TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv e he hes
  refine ⟨d, congrArg PartialEquiv.source hd, congrArg PartialEquiv.target hd, ?_, ?_⟩
  · -- The forward coercion is the forward map of the underlying partial equivalence.
    rw [hd]
  · rw [← PartialDiffeomorph.coe_toPartialEquiv_symm, hd]
    -- The symmetric partial equivalence uses the inverse function `g₀` assigned in `e`.
    rfl

end TauCeti
