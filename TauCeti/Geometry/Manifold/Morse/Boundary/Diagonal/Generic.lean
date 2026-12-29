/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Transverse
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.OrderedFlow
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.MFDeriv.Prod.ChartedSpaceProd
import TauCeti.Geometry.Manifold.Measure.SubmersiveFamily
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Tangent
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph
import TauCeti.Geometry.Manifold.TangentCone.Prod

/-!
# Morse–Smale triples from ordered flows near the identity

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with adapted
pseudo-gradients `X₀`, `X₁` and `X₂`. The Morse cup product counts the points of the Y-slices
`W^u_{X₀}(p) ∩ W^s_{X₁}(q) ∩ W^s_{X₂}(r)`, under the transversality condition that `(X₀, X₁, X₂)`
is a Morse–Smale triple (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleTriple`). The condition can
fail: when all three pseudo-gradients are equal to `X`, the Y-slice at `p = q = r` contains `p`, and
there the condition asks for `T_p W^s_X(p) = T_p M`, that is, for `p` to have index `0`. This file
shows that the condition can always be reached by moving the leaves by diffeomorphisms arbitrarily
close to the identity.

**Moving one leaf.** If `(X₀, X₁)` is a Morse–Smale pair, it is enough to move `X₂`. Let `V` be
finitely many complete smooth vector fields whose ordered flows `ψ_t = TauCeti.orderedFlowOf V t`
move every point in all directions for `‖t‖ < ε`; on a compact manifold they exist
(`TauCeti.exists_eventually_forall_surjective_mfderiv_orderedFlowOf`). Then `(X₀, X₁, ψ_t^* X₂)` is
a Morse–Smale triple for almost every `t` with `‖t‖ < ε`
(`IsMorseSmalePair.measure_setOf_not_isMorseSmaleTriple_mpullback_inter_ball_eq_zero`), hence for
times `t` arbitrarily close to `0`
(`IsMorseSmalePair.frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph`).

**One Morse–Smale pseudo-gradient.** In particular a single Morse–Smale pseudo-gradient `X` gives
Morse–Smale triples `(X, X, ψ_t^* X)` of Morse–Smale pseudo-gradients
(`IsMorseSmale.exists_frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph`). Their
Y-slices `W^u_X(p) ∩ W^s_X(q) ∩ ψ_t⁻¹ W^s_X(r)` are the Y-flow lines of `X` whose second leaf is
perturbed near the vertex, by the diffeomorphism `ψ_t`.

**Moving both leaves.** For arbitrary `X₀`, `X₁` and `X₂` one first moves `X₁` to make `(X₀, X₁)` a
Morse–Smale pair and then `X₂`
(`exists_frequently_frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph`). Both leaves
can also be moved at once, by two families of diffeomorphisms `Ψ i s` and `Ψ j s` that move points
independently: then `(X₀, (Ψ i s)^* X₁, (Ψ j s)^* X₂)` is a Morse–Smale triple for almost every `s`
(`isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback`).

For the proof when one leaf moves, `W^u_{X₀}(a) ∩ W^s_{X₁}(b)` is a submanifold of `M` when
`(X₀, X₁)` is a Morse–Smale pair, with tangent spaces the intersections of those of `W^u_{X₀}(a)`
and `W^s_{X₁}(b)`. So `(X₀, X₁, σ^* X₂)` is a Morse–Smale triple exactly when the diffeomorphism `σ`
carries each of these submanifolds transversally to each stable manifold `W^s_{X₂}(c)`
(`IsMorseSmalePair.isMorseSmaleTriple_mpullback_iff`), and almost every map in a family
submersive in the parameter does so (`IsMorseSmalePair.isNullSet_setOf_not_isTransverseAlongPair`),
by the parametric transversality theorem
(`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_exists_not_transverse_stableSet`). For any
submersive family of diffeomorphisms `Ψ s : M → N` and pseudo-gradient `Y` on `N`, the triple
`(X₀, X₁, (Ψ s)^* Y)` is therefore Morse–Smale for almost every `s`
(`IsMorseSmalePair.isNullSet_setOf_not_isMorseSmaleTriple_mpullback`); the ordered flows are
submersive only for small times, which `ContMDiff.measure_setOf_not_inter_ball_eq_zero`
handles. When both leaves move at once, the same transversality theorem is applied to the maps
`y ↦ (Ψ i s y, Ψ j s y)` from `W^u_{X₀}(a)` to `M × M` and the stable manifolds
`W^s_{X₁}(b) × W^s_{X₂}(c)` of the product pseudo-gradient (`TauCeti.IsAdaptedPseudoGradient.prod`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsTransverseAlongPair`: a map carries the intersections `W^u_{X₀}(a) ∩ W^s_{X₁}(b)`
  transversally to the stable manifolds of `Y`; `isTransverseAlongPair_iff` unfolds it.
* `IsMorseSmalePair.isMorseSmaleTriple_mpullback_iff`: for a Morse–Smale pair `(X₀, X₁)` and a
  diffeomorphism `σ`, the triple `(X₀, X₁, σ^* Y)` is Morse–Smale exactly when `σ` has this
  property.
* `IsMorseSmalePair.isNullSet_setOf_not_isTransverseAlongPair`: for a Morse–Smale pair `(X₀, X₁)`
  and a family of maps `Φ (·, s) : M → N` submersive in the parameter, almost every map of the
  family has this property.
* `IsMorseSmalePair.isNullSet_setOf_not_isMorseSmaleTriple_mpullback`: for a Morse–Smale pair
  `(X₀, X₁)` and a submersive family of diffeomorphisms `Ψ s`, the triple `(X₀, X₁, (Ψ s)^* Y)` is
  Morse–Smale for almost every `s`.
* `IsMorseSmalePair.measure_setOf_not_isMorseSmaleTriple_mpullback_inter_ball_eq_zero`: for a
  Morse–Smale pair `(X₀, X₁)`, almost every small time gives a Morse–Smale triple.
* `IsMorseSmalePair.frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph`: times
  arbitrarily close to zero give Morse–Smale triples.
* `IsMorseSmale.exists_frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph`: the case of
  a single Morse–Smale pseudo-gradient.
* `exists_frequently_frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph`: the case of
  arbitrary pseudo-gradients, moving both leaves.
* `isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback`: for two families of diffeomorphisms
  that move points independently, moving both leaves at once gives a Morse–Smale triple for almost
  every parameter.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (transversality of perturbed Y-flow lines).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.35 (the parametric transversality theorem).
-/

public section

open Function Module Set Filter MeasureTheory Metric
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N]
  [CompactSpace N] [T2Space N]
  {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [MeasurableSpace ES] [BorelSpace ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [IS.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] {n : ℕ∞} [IsManifold IS n S]
  {f f₀ f₁ f₂ : M → ℝ} {X X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {g : N → ℝ} {Y : (x : N) → TangentSpace 𝓘(ℝ, E') x}
  {k : ℕ} {V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- The map `φ` carries each intersection `W^u_{X₀}(a) ∩ W^s_{X₁}(b)` transversally to each stable
manifold `W^s_Y(c)`: at each point `y` of `W^u_{X₀}(a) ∩ W^s_{X₁}(b) ∩ φ⁻¹ W^s_Y(c)`, the image
under `dφ_y` of the tangent space of the intersection spans `T_{φ y} N` together with the tangent
space of `W^s_Y(c)`. For a Morse–Smale pair `(X₀, X₁)` and a diffeomorphism `σ`, this is the
condition that `(X₀, X₁, σ^* Y)` is a Morse–Smale triple
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.isMorseSmaleTriple_mpullback_iff`). -/
def IsTransverseAlongPair (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hY : IsAdaptedPseudoGradient g Y) (φ : M → N) :
    Prop :=
  ∀ ⦃a b : M⦄ ⦃c : N⦄ ⦃y : M⦄,
    y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b ∩ φ ⁻¹' hY.flow.stableSet c →
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) y)).map
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') : Submodule ℝ E') ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hY.flow.stableSet c) (φ y)) = ⊤

/-- Unfolding `TauCeti.IsAdaptedPseudoGradient.IsTransverseAlongPair`. -/
theorem isTransverseAlongPair_iff {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
    {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {hY : IsAdaptedPseudoGradient g Y} {φ : M → N} :
    IsTransverseAlongPair hX₀ hX₁ hY φ ↔ ∀ ⦃a b : M⦄ ⦃c : N⦄ ⦃y : M⦄,
      y ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b ∩ φ ⁻¹' hY.flow.stableSet c →
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
            (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) y)).map
              ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ y).toLinearMap : E →ₗ[ℝ] E') : Submodule ℝ E') ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hY.flow.stableSet c) (φ y)) = ⊤ :=
  Iff.rfl

namespace IsMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-- For a Morse–Smale pair `(X₀, X₁)`, the triple `(X₀, X₁, σ^* Y)` is Morse–Smale exactly when
`σ` carries the intersections `W^u_{X₀}(a) ∩ W^s_{X₁}(b)` transversally to the stable manifolds of
`Y`. -/
theorem isMorseSmaleTriple_mpullback_iff {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [CompactSpace N] [T2Space N] {g : N → ℝ}
    {Y : (x : N) → TangentSpace 𝓘(ℝ, E) x} (h : IsMorseSmalePair hX₀ hX₁)
    (hY : IsAdaptedPseudoGradient g Y) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N) :
    IsMorseSmaleTriple hX₀ hX₁ (hY.mpullback σ) ↔ IsTransverseAlongPair hX₀ hX₁ hY σ := by
  -- The tangent space of `W^u_{X₀}(a) ∩ W^s_{X₁}(b)` is the intersection of the tangent spaces, and
  -- the differential of `σ` is invertible.
  refine isMorseSmaleTriple_iff.trans ⟨fun H a b c y hy ↦ ?_, fun H a b c y hy ↦ ?_⟩
  · have hc := stableSet_mpullback hY σ (σ.symm c)
    rw [σ.apply_symm_apply] at hc
    have hy' : y ∈ hX₀.morseYSlice hX₁ (hY.mpullback σ) a b (σ.symm c) :=
      (hX₀.mem_morseYSlice hX₁ _).2 ⟨hy.1.1, hy.1.2, hc ▸ hy.2⟩
    have hT := (H hy').2
    rw [hc, ← h.span_mtangentConeAt_unstableSet_inter_stableSet hf₀ hy.1] at hT
    exact (σ.map_span_mtangentConeAt_sup_eq_top_iff (by simp) _ _ y).2 hT
  · obtain ⟨ha, hb, hc⟩ := (hX₀.mem_morseYSlice hX₁ _).1 hy
    rw [stableSet_mpullback hY σ] at hc ⊢
    refine ⟨isMorseSmalePair_iff.1 h ⟨ha, hb⟩, ?_⟩
    rw [← h.span_mtangentConeAt_unstableSet_inter_stableSet hf₀ ⟨ha, hb⟩]
    exact (σ.map_span_mtangentConeAt_sup_eq_top_iff (by simp) _ _ y).1 (H ⟨⟨ha, hb⟩, hc⟩)

/-- **Almost every map in a submersive family is transverse along a Morse–Smale pair.** Let `f₀`,
`f₁` and `g` be Morse functions on compact boundaryless manifolds `M` and `N`, modelled on `E` and
`E'`, with adapted pseudo-gradients `X₀` and `X₁` on `M` and `Y` on `N`, such that `(X₀, X₁)` is a
Morse–Smale pair. Let `Φ : M × S → N` be a family of maps over a boundaryless finite-dimensional
manifold `S`, of class `C^n` with `n ≥ dim M + 1`, whose derivative in the parameter is onto at
every point. Then the parameters `s` for which `Φ (·, s)` does not carry the intersections
`W^u_{X₀}(a) ∩ W^s_{X₁}(b)` transversally to the stable manifolds of `Y` form a null set of `S`. -/
theorem isNullSet_setOf_not_isTransverseAlongPair (h : IsMorseSmalePair hX₀ hX₁)
    (hY : IsAdaptedPseudoGradient g Y) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hg : IsMorse 𝓘(ℝ, E') g) {Φ : M × S → N} (hΦ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E') n Φ)
    (hn : finrank ℝ E + 1 ≤ n)
    (hsurj : ∀ x s, Surjective (mfderiv IS 𝓘(ℝ, E') (fun s ↦ Φ (x, s)) s)) :
    IsNullSet IS {s | ¬ IsTransverseAlongPair hX₀ hX₁ hY fun x ↦ Φ (x, s)} := by
  -- A failure happens at a triple of critical points, of which there are finitely many.
  refine (IsNullSet.biUnion (s := fun q : M × M × N ↦ {s | ∃ y ∈ hX₀.flow.unstableSet q.1 ∩
      hX₁.flow.stableSet q.2.1 ∩ (fun x ↦ Φ (x, s)) ⁻¹' hY.flow.stableSet q.2.2,
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
            (hX₀.flow.unstableSet q.1 ∩ hX₁.flow.stableSet q.2.1) y)).map
              ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ Φ (x, s)) y).toLinearMap : E →ₗ[ℝ] E') :
                Submodule ℝ E') ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E') (hY.flow.stableSet q.2.2) (Φ (y, s))) ≠ ⊤})
    (hf₀.finite_setOf_mfderiv_eq_zero.prod (hf₁.finite_setOf_mfderiv_eq_zero.prod
      hg.finite_setOf_mfderiv_eq_zero)).countable fun q _ ↦ ?_).mono fun s hs ↦ ?_
  · obtain ⟨a, b, c⟩ := q
    rcases (hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b).eq_empty_or_nonempty with he | hne
    · refine isNullSet_empty.mono ?_
      rintro s ⟨y, ⟨hy, -⟩, -⟩
      exact (he.subset hy).elim
    · -- The intersection is a submanifold; apply parametric transversality to its inclusion.
      obtain ⟨L, -, C, hL, hval⟩ := h.exists_unstableSet_inter_stableSet_isManifold hf₀ hne
      have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
      have hle : ((n : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
      have : IsManifold 𝓘(ℝ, L) n ↥(hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet b) :=
        IsManifold.of_le hle
      have hnull := hY.isNullSet_setOf_exists_not_transverse_stableSet (hval.of_le hle) hΦ c
        (le_trans (Nat.cast_le.2 (Nat.add_le_add_right
          ((Nat.sub_le _ _).trans (Submodule.finrank_le L)) 1)) (by exact_mod_cast hn))
        (fun u s _ ↦ hsurj u s)
      rwa [Subtype.range_coe] at hnull
  · simp only [mem_ofPred_eq, isTransverseAlongPair_iff, not_forall] at hs
    obtain ⟨a, b, c, y, hy, hne⟩ := hs
    exact mem_biUnion (x := (a, b, c)) ⟨hX₀.mfderiv_eq_zero_of_mem_unstableSet hy.1.1,
      hX₁.mfderiv_eq_zero_of_mem_stableSet hy.1.2, hY.mfderiv_eq_zero_of_mem_stableSet hy.2⟩
      ⟨y, hy, hne⟩

/-- **Almost every diffeomorphism in a submersive family gives a Morse–Smale triple.** Let `f₀`,
`f₁` and `g` be Morse functions on compact boundaryless manifolds `M` and `N` modelled on `E`, with
adapted pseudo-gradients `X₀` and `X₁` on `M` and `Y` on `N`, such that `(X₀, X₁)` is a
Morse–Smale pair. Let `Ψ s : M → N` be a family of diffeomorphisms over a boundaryless
finite-dimensional manifold `S`, of class `C^n` jointly in `(x, s)` with `n ≥ dim M + 1`, whose
derivative in the parameter is onto at every point. Then the parameters `s` for which
`(X₀, X₁, (Ψ s)^* Y)` is not a Morse–Smale triple form a null set of `S`. -/
theorem isNullSet_setOf_not_isMorseSmaleTriple_mpullback {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [CompactSpace N] [T2Space N] {g : N → ℝ}
    {Y : (x : N) → TangentSpace 𝓘(ℝ, E) x} (h : IsMorseSmalePair hX₀ hX₁)
    (hY : IsAdaptedPseudoGradient g Y) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hg : IsMorse 𝓘(ℝ, E) g) {Ψ : S → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ N}
    (hΨ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E) n fun p : M × S ↦ Ψ p.2 p.1)
    (hn : finrank ℝ E + 1 ≤ n)
    (hsurj : ∀ x s, Surjective (mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ s x) s)) :
    IsNullSet IS {s | ¬ IsMorseSmaleTriple hX₀ hX₁ (hY.mpullback (Ψ s))} := by
  refine (h.isNullSet_setOf_not_isTransverseAlongPair hY hf₀ hf₁ hg hΨ hn hsurj).mono
    fun s hs ↦ ?_
  rw [mem_ofPred_eq, h.isMorseSmaleTriple_mpullback_iff hY hf₀] at hs
  exact hs

/-- For a Morse–Smale pair `(X₀, X₁)`, the triple `(X₀, X₁, ψ_t^* X₂)` is Morse–Smale exactly when
the ordered flow `ψ_t` carries the intersections `W^u_{X₀}(a) ∩ W^s_{X₁}(b)` transversally to the
stable manifolds of `X₂`. -/
private theorem isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph_iff
    (h : IsMorseSmalePair hX₀ hX₁) (hX₂ : IsAdaptedPseudoGradient f₂ X₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hc : ∀ i, IsCompleteVectorField (V i)) (t : Fin k → ℝ) :
    IsMorseSmaleTriple hX₀ hX₁ (hX₂.mpullback (orderedFlowDiffeomorph le_top hV hc t)) ↔
      IsTransverseAlongPair hX₀ hX₁ hX₂ fun x ↦ orderedFlowOf V t x := by
  rw [h.isMorseSmaleTriple_mpullback_iff hX₂ hf₀]
  exact Iff.of_eq (congrArg _ (funext (orderedFlowDiffeomorph_apply le_top hV hc t)))

/-- **Almost every ordered flow near the identity gives a Morse–Smale triple.** Let `f₀`, `f₁` and
`f₂` be Morse functions on a compact boundaryless manifold `M`, with adapted pseudo-gradients `X₀`,
`X₁` and `X₂` such that `(X₀, X₁)` is a Morse–Smale pair, and let `V` be finitely many complete
smooth vector fields whose ordered flows `t ↦ orderedFlowOf V t x` have onto derivatives for all
times in the ball `‖t‖ < ε` and all points `x`. Then the times `t` in that ball for which
`(X₀, X₁, ψ_t^* X₂)` is not a Morse–Smale triple, `ψ_t` the ordered flow, form a Lebesgue-null
set. -/
theorem measure_setOf_not_isMorseSmaleTriple_mpullback_inter_ball_eq_zero
    (h : IsMorseSmalePair hX₀ hX₁) (hX₂ : IsAdaptedPseudoGradient f₂ X₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hc : ∀ i, IsCompleteVectorField (V i)) {ε : ℝ}
    (hε : ∀ t ∈ ball (0 : Fin k → ℝ) ε, ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (fun t ↦ orderedFlowOf V t x) t)) :
    volume ({t | ¬ IsMorseSmaleTriple hX₀ hX₁
      (hX₂.mpullback (orderedFlowDiffeomorph le_top hV hc t))} ∩ ball 0 ε) = 0 := by
  simp only [h.isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph_iff hX₂ hf₀ hV hc]
  exact ContMDiff.measure_setOf_not_inter_ball_eq_zero (U := univ)
    (Φ := fun p : M × (Fin k → ℝ) ↦ orderedFlowOf V p.2 p.1)
    ((contMDiff_orderedFlowOf_uncurry le_top hV hc).comp (contMDiff_snd.prodMk contMDiff_fst))
    (fun t ht x _ ↦ hε t ht x) fun _ hΨ hs ↦
      h.isNullSet_setOf_not_isTransverseAlongPair hX₂ hf₀ hf₁ hf₂ (n := ⊤) hΨ le_top
        fun x ↦ hs x trivial

/-- **Morse–Smale triples from ordered flows arbitrarily close to the identity.** Let `f₀`, `f₁` and
`f₂` be Morse functions on a compact boundaryless manifold `M`, with adapted pseudo-gradients `X₀`,
`X₁` and `X₂` such that `(X₀, X₁)` is a Morse–Smale pair, and let `V` be finitely many complete
smooth vector fields whose ordered flows `t ↦ orderedFlowOf V t x` have onto derivatives for all
times near `0` and all points `x`. Then `(X₀, X₁, ψ_t^* X₂)`, `ψ_t` the ordered flow, is a
Morse–Smale triple for times `t` arbitrarily close to `0`. -/
theorem frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph
    (h : IsMorseSmalePair hX₀ hX₁) (hX₂ : IsAdaptedPseudoGradient f₂ X₂)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hc : ∀ i, IsCompleteVectorField (V i))
    (hsurj : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (fun t ↦ orderedFlowOf V t x) t)) :
    ∃ᶠ t in 𝓝 0,
      IsMorseSmaleTriple hX₀ hX₁ (hX₂.mpullback (orderedFlowDiffeomorph le_top hV hc t)) := by
  simp only [h.isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph_iff hX₂ hf₀ hV hc]
  exact ContMDiff.frequently_nhds_zero_of_forall_isNullSet (U := univ)
    (Φ := fun p : M × (Fin k → ℝ) ↦ orderedFlowOf V p.2 p.1)
    ((contMDiff_orderedFlowOf_uncurry le_top hV hc).comp (contMDiff_snd.prodMk contMDiff_fst))
    (hsurj.mono fun _ ht x _ ↦ ht x) fun _ hΨ hs ↦
      h.isNullSet_setOf_not_isTransverseAlongPair hX₂ hf₀ hf₁ hf₂ (n := ⊤) hΨ le_top
        fun x ↦ hs x trivial

end IsMorseSmalePair

/-- **Morse–Smale triples of a single Morse–Smale pseudo-gradient.** Let `X` be a Morse–Smale
pseudo-gradient adapted to a Morse function `f` on a compact boundaryless manifold `M`. There are
finitely many complete smooth vector fields `V` on `M` such that, for times `t` arbitrarily close to
`0`, the triple `(X, X, ψ_t^* X)` is Morse–Smale, where `ψ_t` is the ordered flow of `V` for the
times `t` and `ψ_0` is the identity (`TauCeti.orderedFlowDiffeomorph_zero`). The pseudo-gradient
`ψ_t^* X`, adapted to `f ∘ ψ_t`, is itself Morse–Smale for every `t`. -/
theorem IsMorseSmale.exists_frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ (k : ℕ) (V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
      (hc : ∀ i, IsCompleteVectorField (V i)),
      (∀ t, (hX.mpullback (orderedFlowDiffeomorph le_top hV hc t)).IsMorseSmale) ∧
      ∃ᶠ t in 𝓝 0,
        IsMorseSmaleTriple hX hX (hX.mpullback (orderedFlowDiffeomorph le_top hV hc t)) := by
  obtain ⟨k, V, hV, hsurj⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E)) (M := M)
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  have hpair : IsMorseSmalePair hX hX := (isMorseSmalePair_self_iff hX).2 h
  exact ⟨k, V, hV, hc, fun t ↦ h.pullback (Diffeomorph.mfderiv_apply_mpullback _ (by simp) X),
    hpair.frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph hX hf hf hf hV hc hsurj⟩

/-- **Morse–Smale triples from arbitrary pseudo-gradients.** Let `f₀`, `f₁` and `f₂` be Morse
functions on a compact boundaryless manifold `M`, with adapted pseudo-gradients `X₀`, `X₁` and `X₂`.
There are finitely many complete smooth vector fields `V` on `M` such that, for times `t`
arbitrarily close to `0` and then for times `u` arbitrarily close to `0`, the triple
`(X₀, ψ_t^* X₁, ψ_u^* X₂)` is Morse–Smale, where `ψ_t` is the ordered flow of `V` for the times `t`
and `ψ_0` is the identity (`TauCeti.orderedFlowDiffeomorph_zero`). -/
theorem exists_frequently_frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂) :
    ∃ (k : ℕ) (V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
      (hc : ∀ i, IsCompleteVectorField (V i)),
      ∃ᶠ t in 𝓝 0, ∃ᶠ u in 𝓝 0,
        IsMorseSmaleTriple hX₀ (hX₁.mpullback (orderedFlowDiffeomorph le_top hV hc t))
          (hX₂.mpullback (orderedFlowDiffeomorph le_top hV hc u)) := by
  obtain ⟨k, V, hV, hsurj⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E)) (M := M)
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  exact ⟨k, V, hV, hc,
    (hX₀.frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph hX₁ hf₀ hf₁ hV hc hsurj).mono
      fun t h ↦ h.frequently_isMorseSmaleTriple_mpullback_orderedFlowDiffeomorph hX₂ hf₀
        ((isMorse_comp_diffeomorph_iff _).2 hf₁) hf₂ hV hc hsurj⟩

/-! ### Moving both leaves at once -/

section TwoLeaves

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-- If `w ↦ (e₁ w, e₂ w)` on `A` is transverse to `e₁ B × e₂ C`, for `e₁` and `e₂` injective, then
`A`, `B` and `C` are in general position. -/
private theorem sup_eq_top_and_inf_sup_eq_top {F : Type*} [AddCommGroup F] [Module ℝ F]
    {e₁ e₂ : F →ₗ[ℝ] F} {A B C : Submodule ℝ F} (h₁ : Injective e₁) (h₂ : Injective e₂)
    (h : A.map (e₁.prod e₂) ⊔ (B.map e₁).prod (C.map e₂) = ⊤) : A ⊔ B = ⊤ ∧ A ⊓ B ⊔ C = ⊤ := by
  have key (b c : F) : ∃ w ∈ A, ∃ z₁ ∈ B, ∃ z₂ ∈ C, w + z₁ = b ∧ w + z₂ = c := by
    obtain ⟨_, ⟨w, hw, rfl⟩, ⟨_, _⟩, ⟨⟨z₁, hz₁, rfl⟩, z₂, hz₂, rfl⟩, hsum⟩ :=
      Submodule.mem_sup.1 (h.ge (Submodule.mem_top (x := (e₁ b, e₂ c))))
    simp only [LinearMap.prod_apply, Function.prod, Prod.mk_add_mk, ← map_add, Prod.mk.injEq,
      h₁.eq_iff, h₂.eq_iff] at hsum
    exact ⟨w, hw, z₁, hz₁, z₂, hz₂, hsum⟩
  refine ⟨eq_top_iff.2 fun b _ ↦ ?_, eq_top_iff.2 fun c _ ↦ ?_⟩
  · obtain ⟨w, hw, z₁, hz₁, -, -, hb, -⟩ := key b 0
    exact hb ▸ Submodule.add_mem_sup hw hz₁
  · obtain ⟨w, hw, z₁, hz₁, z₂, hz₂, hb, hc⟩ := key 0 c
    obtain rfl : w = -z₁ := eq_neg_iff_add_eq_zero.2 hb
    exact hc ▸ Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨hw, neg_mem hz₁⟩) hz₂

/-- **Y-shaped flow lines with two generic leaves are transverse.** Let `f₀`, `f₁` and `f₂` be Morse
functions on a compact boundaryless manifold `M`, with adapted pseudo-gradients `X₀`, `X₁` and `X₂`.
Let `Ψ i s` be families of diffeomorphisms of `M` over a boundaryless finite-dimensional manifold
`S`, of class `C^n` jointly in the point and in `s` with `n ≥ dim M + 1`, which move points
independently: for all points `x i`, the derivatives of `s ↦ Ψ i s (x i)` are jointly onto. Then for
`i ≠ j` the parameters `s` for which `(X₀, (Ψ i s)^* X₁, (Ψ j s)^* X₂)` is not a Morse–Smale triple
form a null set. In contrast to
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair.isNullSet_setOf_not_isMorseSmaleTriple_mpullback`,
which moves one leaf, no pair is assumed to be Morse–Smale. -/
theorem isNullSet_setOf_not_isMorseSmaleTriple_mpullback_mpullback {κ : Type*}
    {Ψ : κ → S → M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {i j : κ}
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hX₂ : IsAdaptedPseudoGradient f₂ X₂) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
    (hΨ : ∀ i, ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E) n fun p : M × S ↦ Ψ i p.2 p.1)
    (hn : finrank ℝ E + 1 ≤ n)
    (hsurj : ∀ (x : κ → M) (s : S) (v : κ → E), ∃ w : TangentSpace IS s,
      ∀ i, mfderiv IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (x i)) s w = v i) (hij : i ≠ j) :
    IsNullSet IS {s | ¬ IsMorseSmaleTriple hX₀ (hX₁.mpullback (Ψ i s))
      (hX₂.mpullback (Ψ j s))} := by
  have hn : ((finrank ℝ E + 1 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast hn
  have hle : ((n : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  -- A failure happens at three critical points, of which there are finitely many.
  refine (IsNullSet.biUnion (s := fun q : M × M × M ↦ {s | ∃ y ∈ hX₀.flow.unstableSet q.1,
      Ψ i s y ∈ hX₁.flow.stableSet q.2.1 ∧ Ψ j s y ∈ hX₂.flow.stableSet q.2.2 ∧
      ¬ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet q.1) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Ψ i s ⁻¹' hX₁.flow.stableSet q.2.1) y) = ⊤ ∧
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet q.1) y) ⊓
            Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Ψ i s ⁻¹' hX₁.flow.stableSet q.2.1) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Ψ j s ⁻¹' hX₂.flow.stableSet q.2.2) y) = ⊤)})
    (hf₀.finite_setOf_mfderiv_eq_zero.prod (hf₁.finite_setOf_mfderiv_eq_zero.prod
      hf₂.finite_setOf_mfderiv_eq_zero)).countable fun q hq ↦ ?_).mono fun s hs ↦ ?_
  · obtain ⟨a, b, c⟩ := q
    obtain ⟨L, -, ι, hι, hr, -, -⟩ := hX₀.exists_isSmoothEmbedding_unstableSet hf₀ hq.1
    have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (by simp) hn).ne'
    have hΦ : ContMDiff (𝓘(ℝ, E).prod IS) 𝓘(ℝ, E × E) n
        fun p : M × S ↦ (Ψ i p.2 p.1, Ψ j p.2 p.1) := by
      rw [modelWithCornersSelf_prod (E := E) (F := E)]
      exact (hΨ i).prodMk (hΨ j)
    -- Apply parametric transversality to `y ↦ (Ψ i s y, Ψ j s y)` on `W^u_{X₀}(a)`.
    refine ((hX₁.prod hX₂).isNullSet_setOf_exists_not_transverse_stableSet
      (hι.contMDiff.of_le hle) hΦ (b, c) (le_trans (Nat.cast_le.2 (Nat.add_le_add_right
        ((Nat.sub_le _ _).trans (Submodule.finrank_le L)) 1)) hn) fun u s _ v ↦ ?_).mono ?_
    · classical
      obtain ⟨w, hw⟩ := hsurj (fun _ ↦ ι u) s (update (fun _ ↦ v.2) i v.1)
      have hs (i : κ) : MDifferentiableAt IS 𝓘(ℝ, E) (fun s ↦ Ψ i s (ι u)) s :=
        ((hΨ i).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable hn0 s
      exact ⟨w, (LinearMap.congr_fun ((hs i).mfderiv_prodMk_chartedSpaceProd (hs j)) w).trans
        (Prod.ext ((hw i).trans (update_self ..)) ((hw j).trans (update_of_ne hij.symm ..)))⟩
    · rintro s ⟨y, hy, h₁, h₂, hne⟩
      have hs := (hX₁.stableSet_prod hX₂ (b, c)).symm
      refine ⟨y, ⟨hr ▸ hy, hs ▸ ⟨h₁, h₂⟩⟩, fun h ↦ hne ?_⟩
      rw [hr, ← hs, MDifferentiableAt.mfderiv_prodMk_chartedSpaceProd
        ((Ψ i s).mdifferentiable (by simp) y) ((Ψ j s).mdifferentiable (by simp) y),
        modelWithCornersSelf_prod (E := E) (F := E),
        span_mtangentConeAt_prod (subset_closure h₁) (subset_closure h₂),
        ← (Ψ i s).map_span_mtangentConeAt_preimage (by simp),
        ← (Ψ j s).map_span_mtangentConeAt_preimage (by simp)] at h
      exact sup_eq_top_and_inf_sup_eq_top ((Ψ i s).isInvertible_mfderiv (by simp)).injective
        ((Ψ j s).isInvertible_mfderiv (by simp)).injective h
  · simp only [mem_ofPred_eq, isMorseSmaleTriple_iff, not_forall] at hs
    obtain ⟨a, b, c, y, hy, hne⟩ := hs
    obtain ⟨ha, hb, hc⟩ := (hX₀.mem_morseYSlice _ _).1 hy
    rw [stableSet_mpullback hX₁] at hb hne
    rw [stableSet_mpullback hX₂] at hc hne
    exact mem_biUnion (x := (a, Ψ i s b, Ψ j s c)) ⟨hX₀.mfderiv_eq_zero_of_mem_unstableSet ha,
      hX₁.mfderiv_eq_zero_of_mem_stableSet hb, hX₂.mfderiv_eq_zero_of_mem_stableSet hc⟩
      ⟨y, ha, hb, hc, hne⟩

end TwoLeaves

end IsAdaptedPseudoGradient

end TauCeti
