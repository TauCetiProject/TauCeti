/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The carrier of smooth functions evaluated along a map from a manifold

The elements `h` of the separable Banach carrier `TauCeti.SupportedInCarrier (P × V) ℝ n C` of the
`C^n` functions supported in a compact set `C ⊆ P × V` can be evaluated along a `C^n` map
`e : M → V` from a manifold, which gives the families of functions `h(z, e x)` on `M` with
parameter `z ∈ P`. This file shows that they depend smoothly on `h`, `z` and `x` together
(`TauCeti.contMDiff_supportedInCarrierMap_comp`). For functions on a normed space this is
`TauCeti.contDiff_supportedInCarrierMap_apply`.
-/

public section

open Function TopologicalSpace
open scoped Manifold

namespace TauCeti

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : M → V}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞} {C : Compacts (P × V)}

/-- **The functions of the carrier are jointly smooth along a map from a manifold.** For a `C^n` map
`e : M → V`, the value at `(z, e x)` of an element `h` of the separable Banach carrier of the `C^n`
functions supported in the compact set `C ⊆ P × V` is a `C^n` function of `h`, `z ∈ P` and `x ∈ M`
together. -/
theorem contMDiff_supportedInCarrierMap_comp (he : ContMDiff I 𝓘(ℝ, V) n e) :
    ContMDiff (𝓘(ℝ, SupportedInCarrier (P × V) ℝ n C × P).prod I) 𝓘(ℝ) n
      (uncurry fun (q : SupportedInCarrier (P × V) ℝ n C × P) (x : M) ↦
        supportedInCarrierMap (P × V) ℝ n C q.1 (q.2, e x)) :=
  (contDiff_supportedInCarrierMap_apply (P × V) ℝ n C).contMDiff.comp
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk_space
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk_space (he.comp contMDiff_snd)))

end TauCeti
