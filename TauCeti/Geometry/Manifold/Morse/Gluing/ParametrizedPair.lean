/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Transverse
public import TauCeti.Geometry.Manifold.Morse.Stable.ParametrizedPair.Manifold
import TauCeti.Topology.Instances.Real.IcoScale

/-!
# Gluing a parametrized intersection at the source

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them, and let `Φ : ℝ → M → M` be a family with
`(λ, y) ↦ Φ λ y` smooth, forming a Morse–Smale family
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`). For critical points `p` of `f₀`
and `b` of `f₁` with `ind p = ind b`, the parametrized intersection
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) of the pairs `(λ, y)` with
`λ ∈ [0, 1]`, `y ∈ W^u_{X₀}(p)` and `Φ λ y ∈ W^s_{X₁}(b)` is one-dimensional. For the transition
maps of a family of continuations these are the digon trajectories, and the ends of these
one-dimensional spaces give the digon identity `∂₁ ∘ K + K ∘ ∂₀ = F⁰ + F¹`.

A limit of such pairs may break at the source
(`IsParametrizedMorseSmalePair.closure_parametrizedPairSlice_subset`): a trajectory of `X₀` from
`p` to a critical point `a` with `ind p = ind a + 1`, followed by a point `z = (λ₀, y₀)` of the
rigid parametrized intersection from `a` to `b`. This file shows that such a configuration is an
endpoint of the compactified one-dimensional parametrized intersection, when `0 < λ₀ < 1`.

Near `z` the parameter is a function `Λ` of the point, and the set `Z` swept near `y₀` by the
preimages `(Φ λ)⁻¹ (W^s_{X₁}(b))` is flattened by a chart and transverse to `W^u_{X₀}(a)`
(`IsParametrizedMorseSmalePair.exists_isSliceChart_graph`). Gluing the trajectory from `p` to `a`
into `Z` (`IsMorseSmale.exists_homeomorph_Ico_of_isSliceChart`) gives a half-open arc of points of
`W^u_{X₀}(p) ∩ Z`, and `y ↦ (Λ y, y)` carries it onto the pairs of the parametrized intersection
from `p` to `b` near `z`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`:

* `exists_homeomorph_Ico_of_source`: recording a pair `(λ, y)` of the parametrized intersection by
  the point of the `X₀`-orbit of `y` on the level of a point `a₁` of the trajectory from `p` to
  `a`, the configuration broken at the source has a neighbourhood among these records homeomorphic
  to a half-open interval `[0, δ)`.
* `mem_closure_parametrizedPairSlice_of_source`: a configuration broken at the source is a limit of
  pairs of the parametrized intersection.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopic continuations: the ends of the
  one-dimensional moduli spaces of the one-parameter family give the chain homotopy).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories) and Chapter 6 (invariance of Morse homology by
  continuation).
-/

public section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Φ : ℝ → M → M} {p a b a₁ : M}
  {z : ℝ × M}

namespace IsAdaptedPseudoGradient

namespace IsParametrizedMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- **Half-open charts at the source.** Let the family be Morse–Smale with `(λ, y) ↦ Φ λ y`
smooth and `X₀` Morse–Smale, let `a₁` be a point of a trajectory of `X₀` from `p` to a critical
point `a` with `ind p = ind a + 1`, and let `z = (λ₀, y₀)` be a point of the parametrized
intersection from `a` to `b`, where `ind b = ind a + 1` and `0 < λ₀ < 1`. Record a pair `x` of the
one-dimensional parametrized intersection from `p` to `b` by `(w, x)`, where `w` is the point of
the `X₀`-orbit of `x.2` on the level of `a₁`, and the configuration broken at the source by
`(a₁, z)`. Then `(a₁, z)` has a neighbourhood among these records homeomorphic to a half-open
interval `[0, δ)`, with `(a₁, z)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_source (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) (hz₁ : z.1 ∈ Ioo 0 1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (a₁, z) ∧
      N ⊆ insert (a₁, z) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p b ∧
        f₀ w.1 = f₀ a₁ ∧ ∃ t, hX₀.flow t w.1 = w.2.2} ∧
      N ∈ 𝓝[insert (a₁, z) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p b ∧
        f₀ w.1 = f₀ a₁ ∧ ∃ t, hX₀.flow t w.1 = w.2.2}] (a₁, z) := by
  -- Near `z` the parameter is a function `Λ` on a transverse set `Z ∋ y₀`; glue into `Z`.
  obtain ⟨Λ, Z, L, φ, hφ, hZ, hyφ, hyZ, hdim, htr, hΛ, hΛ₀, hZΛ, hev⟩ :=
    h.exists_isSliceChart_graph hf₀ hΦ hab hz (Ioo_mem_nhds hz₁.1 hz₁.2)
  obtain ⟨N₀, δ, hδ, e₀, he₀, hN₀, hN₀w⟩ :=
    h₀.exists_homeomorph_Ico_of_isSliceChart hf₀ hpa ha₁ (mem_parametrizedPairSlice.1 hz).2.1 hφ hZ
      hyφ hyZ hdim htr
  -- The map `ι (w, y) = (w, (Λ y, y))` embeds `N₀`, since the projection `π` undoes it.
  set ι : M × M → M × (ℝ × M) := fun w ↦ (w.1, (Λ w.2, w.2))
  set π : M × (ℝ × M) → M × M := fun w ↦ (w.1, w.2.2)
  have hπ : Continuous π := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hN₀Z : ∀ w ∈ N₀, w.2 ∈ Z := fun w hw ↦ by
    rcases hN₀ hw with rfl | hw
    exacts [hyZ, hw.1.2]
  have hι : ContinuousOn ι N₀ :=
    continuousOn_fst.prodMk ((hΛ.comp continuousOn_snd fun w hw ↦ hN₀Z w hw).prodMk
      continuousOn_snd)
  have hemb : IsEmbedding (N₀.domRestrict ι) :=
    .of_comp hι.domRestrict hπ IsEmbedding.subtypeVal
  have hι₀ : ι (a₁, z.2) = (a₁, z) := by simp [ι, hΛ₀]
  refine ⟨range (N₀.domRestrict ι), δ, hδ, e₀.trans hemb.toHomeomorph, ?_, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, IsEmbedding.toHomeomorph_apply_coe, Set.domRestrict_apply, he₀]
    exact hι₀
  · rintro _ ⟨⟨w, hw⟩, rfl⟩
    rcases hN₀ hw with rfl | ⟨⟨hwu, hwZ⟩, hw₁, t, ht⟩
    · exact Or.inl hι₀
    · exact Or.inr ⟨mem_parametrizedPairSlice.2
        ⟨Ioo_subset_Icc_self (hZΛ _ hwZ).1, hwu, (hZΛ _ hwZ).2⟩, hw₁, t, ht⟩
  · -- Near `(a₁, z)`, a record `w` has `w.2.1 = Λ w.2.2`, so it is `ι (π w)` with `π w` near
    -- `(a₁, z.2)` in `N₀`.
    obtain ⟨V, hV, hVN₀⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN₀w
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨π ⁻¹' V ∩ Prod.snd ⁻¹' {x |
      Φ x.1 x.2 ∈ hX₁.flow.stableSet b → x.2 ∈ Z ∧ Λ x.2 = x.1}, Filter.inter_mem
      (hπ.continuousAt.preimage_mem_nhds hV) (continuous_snd.continuousAt.preimage_mem_nhds hev),
      ?_⟩
    rintro w ⟨⟨hwV, hwΛ⟩, rfl | ⟨hwP, hw₁, t, ht⟩⟩
    · exact ⟨⟨(a₁, z.2), he₀ ▸ (e₀ _).property⟩, hι₀⟩
    obtain ⟨-, hwu, hws⟩ := mem_parametrizedPairSlice.1 hwP
    obtain ⟨hwZ, hΛw⟩ := hwΛ hws
    exact ⟨⟨π w, hVN₀ ⟨hwV, Or.inr ⟨⟨hwu, hwZ⟩, hw₁, t, ht⟩⟩⟩, by
      rw [Set.domRestrict_apply]; simp [ι, π, hΛw]⟩

/-- **Configurations broken at the source are limits.** Under the hypotheses of
`IsParametrizedMorseSmalePair.exists_homeomorph_Ico_of_source`, the point `z` of the rigid
parametrized intersection from `a` to `b` lies in the closure of the parametrized intersection from
`p` to `b`. -/
theorem mem_closure_parametrizedPairSlice_of_source (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₀ : hX₀.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ a b) (hz₁ : z.1 ∈ Ioo 0 1) :
    z ∈ closure (hX₀.parametrizedPairSlice hX₁ Φ p b) := by
  obtain ⟨N, δ, hδ, e, he, hN, -⟩ := h.exists_homeomorph_Ico_of_source h₀ hf₀ hΦ hpa hab ha₁ hz hz₁
  -- Away from `0`, the arc lies in the parametrized intersection, and it starts at `z`.
  have hmem := mem_closure_of_forall_ne_zero hδ
    (continuous_snd.comp (continuous_subtypeVal.comp e.continuous))
    (P := hX₀.parametrizedPairSlice hX₁ Φ p b) fun s hs ↦ by
      rcases hN (e s).property with h0 | hR
      · exact absurd (congrArg Subtype.val (e.injective (Subtype.ext (h0.trans he.symm)))) hs
      · exact hR.1
  simpa [he] using hmem

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
