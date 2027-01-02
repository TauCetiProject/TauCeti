/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-! # Smoothness of the extended source embedding

The old and new chart equations make the extended embedding a smooth local
diffeomorphism on the union of the retained and added pieces.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 5.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

open Set Filter Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace TauCeti.SourceEmbedding

variable {E Q M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q] [TopologicalSpace M] [ChartedSpace E M]
  {U : Opens E}

/-- A map agreeing with a local diffeomorphism on `A` and, through `q`, with a corrected
chart on `C` is a local diffeomorphism on `A ∪ q '' C`. -/
public theorem isLocalDiffeomorphOn_union_image
    {q : U → Q} {e : U → M} {F G : Q → M}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q)
    (he : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e)
    {V A : Set Q} {C : Set U} (hA : IsOpen A) (hC : IsOpen C) (hAV : A ⊆ V)
    (hF : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F V)
    (b : U ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ U) (hleft : EqOn G F A)
    (hright : ∀ y ∈ C, G (q y) = e (b y)) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G (A ∪ q '' C) := by
  rintro ⟨x, hx | ⟨y, hy, rfl⟩⟩
  · exact (hF ⟨x, hAV hx⟩).congr_of_eventuallyEq (eventuallyEq_of_mem (hA.mem_nhds hx) hleft)
  · have heq : G ∘ q =ᶠ[𝓝 y] e ∘ b := eventuallyEq_of_mem (hC.mem_nhds hy) hright
    exact (((b.isLocalDiffeomorph y).comp (hg := he (b y))).congr_of_eventuallyEq heq).of_comp_right
      (hq y)

end TauCeti.SourceEmbedding
