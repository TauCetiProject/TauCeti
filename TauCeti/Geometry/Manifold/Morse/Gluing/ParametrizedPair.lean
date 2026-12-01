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
# Gluing a parametrized intersection at the source and at the target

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
endpoint of the compactified one-dimensional parametrized intersection, when `0 < λ₀ < 1`. So is a
configuration broken at the target, a point `z = (λ₀, y₀)` of the rigid parametrized intersection
from `p` to a critical point `b` with `ind b = ind p + 1`, followed by a trajectory of `X₁` from `b`
to `q`, when the maps `Φ λ` have inverses `Ψ λ` with `(λ, y) ↦ Ψ λ y` smooth, as the transition
maps of a family of continuations do.

Near `z` the parameter is a function `Λ` of the point, and the set `Z` swept near `y₀` by the
preimages `(Φ λ)⁻¹ (W^s_{X₁}(b))` is flattened by a chart and transverse to `W^u_{X₀}(a)`
(`IsParametrizedMorseSmalePair.exists_isSliceChart_graph`). Gluing the trajectory from `p` to `a`
into `Z` (`IsMorseSmale.exists_homeomorph_Ico_of_isSliceChart`) gives a half-open arc of points of
`W^u_{X₀}(p) ∩ Z`, and `y ↦ (Λ y, y)` carries it onto the pairs of the parametrized intersection
from `p` to `b` near `z`.

At the target, reversing both fields and inverting the family exchanges source and target: the
family `Ψ` is Morse–Smale for the pair `(-X₁, -X₀)`
(`IsParametrizedMorseSmalePair.neg`), and `(λ, y) ↦ (λ, Φ λ y)` carries the parametrized
intersections of `(X₀, X₁, Φ)` to those of `(-X₁, -X₀, Ψ)`
(`TauCeti.IsAdaptedPseudoGradient.mk_apply_mem_parametrizedPairSlice_neg_iff`). The configuration
broken at the target becomes one broken at the source, along the trajectory of `-X₁` from `q` to
`b`, and the half-open charts at the source transfer back.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`:

* `exists_homeomorph_Ico_of_source`: recording a pair `(λ, y)` of the parametrized intersection by
  the point of the `X₀`-orbit of `y` on the level of a point `a₁` of the trajectory from `p` to
  `a`, the configuration broken at the source has a neighbourhood among these records homeomorphic
  to a half-open interval `[0, δ)`.
* `mem_closure_parametrizedPairSlice_of_source`: a configuration broken at the source is a limit of
  pairs of the parametrized intersection.
* `exists_homeomorph_Ico_of_target`: recording a pair `(λ, y)` of the parametrized intersection by
  the point of the `X₁`-orbit of `Φ λ y` on the level of a point `b₁` of the trajectory from `b` to
  `q`, the configuration broken at the target has a neighbourhood among these records homeomorphic
  to a half-open interval `[0, δ)`.
* `mem_closure_parametrizedPairSlice_of_target`: a configuration broken at the target is a limit of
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
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {Φ Ψ : ℝ → M → M}
  {p a b q a₁ b₁ : M} {z : ℝ × M}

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

/-- If a half-open arc `e : [0, δ) ≃ₜ N` of records `(w, x)` starts at `(c, z)` and every other
record of the arc has `x ∈ P`, then `z` lies in the closure of `P`. -/
private theorem mem_closure_of_homeomorph_Ico_of_subset_insert {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {P : Set Y} {R : X × Y → Prop} {c : X} {y : Y} {N : Set (X × Y)} {δ : ℝ}
    (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N) (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : X × Y) = (c, y))
    (hN : N ⊆ insert (c, y) {w | w.2 ∈ P ∧ R w}) : y ∈ closure P := by
  -- Away from `0`, the arc lies in `P`, and it starts at `y`.
  have hmem := mem_closure_of_forall_ne_zero hδ
    (continuous_snd.comp (continuous_subtypeVal.comp e.continuous)) (P := P) fun s hs ↦ by
      rcases hN (e s).property with h0 | hR
      · exact absurd (congrArg Subtype.val (e.injective (Subtype.ext (h0.trans he.symm)))) hs
      · exact hR.1
  simpa [he] using hmem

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
  exact mem_closure_of_homeomorph_Ico_of_subset_insert hδ e he hN

/-- Reading a record `(w, (λ, y))` through `y ↦ Φ λ y`: it is the record of a configuration of the
reversed family `Ψ` for `(-X₁, -X₀)` from `q` to `p`, read along `-X₁` on the level of `b₁`,
exactly when `(w, (λ, y))` is the record of a configuration of the family `Φ` for `(X₀, X₁)` from
`p` to `q`, read along `X₁`. -/
private theorem mk_mk_apply_mem_reversedRecords_iff (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΨΦ : ∀ s y, Ψ s (Φ s y) = y) {b₁ w : M} {s₀ s : ℝ} {y₀ y : M} :
    (w, (s, Φ s y)) ∈ insert (b₁, (s₀, Φ s₀ y₀))
        {w | w.2 ∈ (hX₁.neg hf₁).parametrizedPairSlice (hX₀.neg hf₀) Ψ q p ∧
          (-f₁) w.1 = (-f₁) b₁ ∧ ∃ t, (hX₁.neg hf₁).flow t w.1 = w.2.2} ↔
      (w, (s, y)) ∈ insert (b₁, (s₀, y₀)) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧
        f₁ w.1 = f₁ b₁ ∧ ∃ t, hX₁.flow t w.1 = Φ w.2.1 w.2.2} := by
  simp only [mem_insert_iff, mem_ofPred_eq, Prod.mk.injEq, Pi.neg_apply, neg_inj,
    mk_apply_mem_parametrizedPairSlice_neg_iff hX₀ hX₁ hf₀ hf₁ hΨΦ, hX₁.neg_flow hf₁,
    Flow.reverse_apply]
  refine or_congr ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, ?_⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, by rw [h₂, h₃]⟩⟩
    (and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by rwa [neg_neg]⟩⟩)
  subst h₂
  simpa [hΨΦ] using congrArg (Ψ s) h₃

/-- **Half-open charts at the target.** Let the family be Morse–Smale with `(λ, y) ↦ Φ λ y`
differentiable, let the maps `Φ λ` have inverses `Ψ λ` with `(λ, y) ↦ Ψ λ y` smooth, and let `X₁` be
Morse–Smale. Let `z = (λ₀, y₀)` be a point of the parametrized intersection from `p` to a critical
point `b` with `ind b = ind p + 1` and `0 < λ₀ < 1`, and `b₁` a point of a trajectory of `X₁` from
`b` to a critical point `q` with `ind b = ind q + 1`. Record a pair `x` of the one-dimensional
parametrized intersection from `p` to `q` by `(w, x)`, where `w` is the point of the `X₁`-orbit of
`Φ x.1 x.2` on the level of `b₁`, and the configuration broken at the target by `(b₁, z)`. Then
`(b₁, z)` has a neighbourhood among these records homeomorphic to a half-open interval `[0, δ)`,
with `(b₁, z)` corresponding to `0`. -/
theorem exists_homeomorph_Ico_of_target (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : MDifferentiable (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ))
    (hΨΦ : ∀ s y, Ψ s (Φ s y) = y) (hΦΨ : ∀ s y, Φ s (Ψ s y) = y)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbq : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (hb₁ : b₁ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p b) (hz₁ : z.1 ∈ Ioo 0 1) :
    ∃ (N : Set (M × (ℝ × M))) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × (ℝ × M)) = (b₁, z) ∧
      N ⊆ insert (b₁, z) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧
        f₁ w.1 = f₁ b₁ ∧ ∃ t, hX₁.flow t w.1 = Φ w.2.1 w.2.2} ∧
      N ∈ 𝓝[insert (b₁, z) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧
        f₁ w.1 = f₁ b₁ ∧ ∃ t, hX₁.flow t w.1 = Φ w.2.1 w.2.2}] (b₁, z) := by
  obtain ⟨s₀, y₀⟩ := z
  -- Reversing both fields and inverting the family, the configuration breaks at the source for the
  -- family `Ψ` and the pair `(-X₁, -X₀)`, along the trajectory of `-X₁` from `q` to `b`, with the
  -- Morse indices `n - ind` of `-f₁` and `-f₀`.
  have hp := hf₀.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX₀.mfderiv_eq_zero_of_mem_unstableSet (mem_parametrizedPairSlice.1 hz).2.1)
  have hb := hf₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX₁.mfderiv_eq_zero_of_mem_stableSet (mem_parametrizedPairSlice.1 hz).2.2)
  have hq := hf₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (hX₁.mfderiv_eq_zero_of_mem_stableSet hb₁.2)
  have := hp.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  have := hb.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  obtain ⟨N, δ, hδ, e, he, hN, hNw⟩ :=
    (h.neg hf₀ hf₁ hΦ (hΨ.mdifferentiable (by simp)) hΨΦ hΦΨ).exists_homeomorph_Ico_of_source
      (h₁.neg hf₁) hf₁.neg hΨ (hb.manifoldMorseIndex_neg_eq_add_one_of_eq_add_one hq hbq)
      (by omega)
      (by rw [← hX₁.stableSet_eq_unstableSet_neg hf₁, ← hX₁.unstableSet_eq_stableSet_neg hf₁]
          exact ⟨hb₁.2, hb₁.1⟩)
      ((mk_apply_mem_parametrizedPairSlice_neg_iff hX₀ hX₁ hf₀ hf₁ hΨΦ).2 hz) hz₁
  -- The shear `(w, (λ, x)) ↦ (w, (λ, Ψ λ x))` carries the records of the reversed configurations
  -- to the records of the statement.
  let T : M × (ℝ × M) ≃ₜ M × (ℝ × M) := (Homeomorph.refl M).prodCongr
    { (Equiv.refl ℝ).prodShear fun s ↦ ⟨Ψ s, Φ s, hΦΨ s, hΨΦ s⟩ with
      continuous_toFun := continuous_fst.prodMk hΨ.continuous
      continuous_invFun := continuous_fst.prodMk hΦ.continuous }
  -- By construction, `T` and its inverse act on the last coordinate by `Ψ λ` and `Φ λ`.
  have hT (w : M) (s : ℝ) (x : M) : T (w, s, x) = (w, s, Ψ s x) := rfl
  have hTs (w : M) (s : ℝ) (y : M) : T.symm (w, s, y) = (w, s, Φ s y) := rfl
  have hT₀ : T (b₁, (s₀, Φ s₀ y₀)) = (b₁, (s₀, y₀)) := by rw [hT, hΨΦ]
  have hTR : T '' insert (b₁, (s₀, Φ s₀ y₀)) {w | w.2 ∈ (hX₁.neg hf₁).parametrizedPairSlice
      (hX₀.neg hf₀) Ψ q p ∧ (-f₁) w.1 = (-f₁) b₁ ∧ ∃ t, (hX₁.neg hf₁).flow t w.1 = w.2.2} =
      insert (b₁, (s₀, y₀)) {w | w.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧
        f₁ w.1 = f₁ b₁ ∧ ∃ t, hX₁.flow t w.1 = Φ w.2.1 w.2.2} := by
    ext ⟨w, s, y⟩
    rw [T.image_eq_preimage_symm, mem_preimage, hTs]
    exact mk_mk_apply_mem_reversedRecords_iff hX₀ hX₁ hf₀ hf₁ hΨΦ
  refine ⟨T '' N, δ, hδ, e.trans (T.image N), ?_, hTR ▸ image_mono hN, ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.image_apply_coe, he, hT₀]
  · rw [← hTR, ← hT₀, ← T.isEmbedding.map_nhdsWithin_eq]
    exact Filter.image_mem_map hNw

/-- **Configurations broken at the target are limits.** Under the hypotheses of
`IsParametrizedMorseSmalePair.exists_homeomorph_Ico_of_target`, the point `z` of the rigid
parametrized intersection from `p` to `b` lies in the closure of the parametrized intersection from
`p` to `q`. -/
theorem mem_closure_parametrizedPairSlice_of_target (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : MDifferentiable (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ))
    (hΨΦ : ∀ s y, Ψ s (Φ s y) = y) (hΦΨ : ∀ s y, Φ s (Ψ s y) = y)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (hbq : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1)
    (hb₁ : b₁ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q)
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p b) (hz₁ : z.1 ∈ Ioo 0 1) :
    z ∈ closure (hX₀.parametrizedPairSlice hX₁ Φ p q) := by
  obtain ⟨N, δ, hδ, e, he, hN, -⟩ :=
    h.exists_homeomorph_Ico_of_target h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hpb hbq hb₁ hz hz₁
  exact mem_closure_of_homeomorph_Ico_of_subset_insert hδ e he hN

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
