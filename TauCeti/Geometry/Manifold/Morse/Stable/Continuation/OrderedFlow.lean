/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.SpanningFamily
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Measure.SubmersiveFamily

/-!
# Morse–Smale pairs from ordered flows near the identity

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with adapted
pseudo-gradients `X₀` and `X₁`. The pair `(X₀, X₁)` need not be a Morse–Smale pair: an unstable
manifold of `X₀` can meet a stable manifold of `X₁` non-transversally. This file shows that it
becomes one after pulling `X₁` back by a diffeomorphism arbitrarily close to the identity, through
an explicit family of diffeomorphisms.

Take finitely many smooth vector fields `V 0, …, V (k - 1)` on `M` whose ordered flows
`ψ_t = TauCeti.orderedFlowOf V t`, `t ∈ ℝᵏ`, move every point in all directions for the times in a
ball `‖t‖ < ε`; on a compact manifold they exist
(`TauCeti.exists_eventually_forall_surjective_mfderiv_orderedFlowOf`). Then the times `t` with
`‖t‖ < ε` for which `(X₀, ψ_t^* X₁)` is not a Morse–Smale pair form a Lebesgue-null set
(`TauCeti.IsAdaptedPseudoGradient.measure_setOf_not_isMorseSmalePair_mpullback_inter_ball_eq_zero`).
Since `ψ_0` is the identity, there are times `t` arbitrarily close to `0` for which
`(X₀, ψ_t^* X₁)` is a Morse–Smale pair
(`IsAdaptedPseudoGradient.exists_frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph`).
The pulled-back field `ψ_t^* X₁` is a pseudo-gradient adapted to the Morse function `f₁ ∘ ψ_t`
(`TauCeti.IsAdaptedPseudoGradient.mpullback`), whose Morse complex is that of `f₁` transported by
`ψ_t`; Morse–Smale pairs are the transversality hypothesis of the pair maps between Morse complexes
and of the transverse continuations.

The pair `(X₀, ψ_t^* X₁)` is Morse–Smale exactly when `ψ_t` is a Morse–Smale map for `(X₀, X₁)`
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_diffeomorph_iff`), and almost every map of a
family that is submersive in the parameter everywhere is Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap`). The ordered flows only move
every point in all directions for small times, and the passage from families that are submersive
everywhere to such families is `ContMDiff.measure_setOf_not_inter_ball_eq_zero`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `measure_setOf_not_isMorseSmalePair_mpullback_inter_ball_eq_zero`: for ordered flows moving
  every point in all directions for `‖t‖ < ε`, almost every such time gives a Morse–Smale pair.
* `ae_forall_isMorseSmaleMap_orderedFlowOf_comp`: for ordered flows moving every point in all
  directions for `‖t‖ < ε`, a smooth map followed by the flow for almost every such time is
  Morse–Smale, for countably many pairs of pseudo-gradients at once.
  `ae_isMorseSmaleMap_and_neg_orderedFlowOf_comp` is the case of a pair and its negative.
* `frequently_isMorseSmaleMap_orderedFlowOf_comp`: for such flows, a smooth map followed by the
  flow for times arbitrarily close to zero is Morse–Smale;
  `frequently_forall_isMorseSmaleMap_orderedFlowOf_comp` is the version for countably many pairs of
  pseudo-gradients at once.
* `frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph`: for such flows, times arbitrarily
  close to zero give Morse–Smale pairs.
* `exists_frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph`: on a compact manifold,
  there are ordered flows giving Morse–Smale pairs for times arbitrarily close to zero.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.35 (the parametric transversality theorem).
-/

public section

open Function Set Filter MeasureTheory Metric
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ : M → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {k : ℕ}

namespace IsAdaptedPseudoGradient

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₁ : M' → ℝ} {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}
  {V : Fin k → (x : M') → TangentSpace 𝓘(ℝ, E') x}

/-- **Almost every ordered flow near the identity makes a smooth map Morse–Smale for countably many
pairs of pseudo-gradients at once.** Let `F₀ i` and `F₁ i` be countably many Morse functions on
compact boundaryless manifolds `M` and `M'`, with adapted pseudo-gradients `Z₀ i` and `Z₁ i`, let
`g : M → M'` be smooth, and let `V` be finitely many smooth vector fields on `M'` whose ordered
flows `t ↦ orderedFlowOf V t x` have onto derivatives for all times in the ball `‖t‖ < ε` and all
points `x`. Then, for almost every time `t` in that ball, the map `ψ_t ∘ g`, `ψ_t` the ordered flow,
is Morse–Smale for all the pairs `(Z₀ i, Z₁ i)`. Being an almost everywhere statement, this can be
applied to several maps into `M'`, from different sources, at once. -/
theorem ae_forall_isMorseSmaleMap_orderedFlowOf_comp {ι : Sort*} [Countable ι]
    {F₀ : ι → M → ℝ} {F₁ : ι → M' → ℝ} {Z₀ : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {Z₁ : ι → (x : M') → TangentSpace 𝓘(ℝ, E') x}
    (hZ₀ : ∀ i, IsAdaptedPseudoGradient (F₀ i) (Z₀ i))
    (hZ₁ : ∀ i, IsAdaptedPseudoGradient (F₁ i) (Z₁ i))
    (hF₀ : ∀ i, IsMorse 𝓘(ℝ, E) (F₀ i)) (hF₁ : ∀ i, IsMorse 𝓘(ℝ, E') (F₁ i)) {g : M → M'}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E').tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E') M')) {ε : ℝ}
    (hε : ∀ t ∈ ball (0 : Fin k → ℝ) ε, ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E') (fun t ↦ orderedFlowOf V t x) t)) :
    ∀ᵐ t : Fin k → ℝ, t ∈ ball 0 ε →
      ∀ i, IsMorseSmaleMap (hZ₀ i) (hZ₁ i) fun x ↦ orderedFlowOf V t (g x) := by
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  have hnull := ContMDiff.measure_setOf_not_inter_ball_eq_zero (U := univ)
    (P := fun φ : M → M' ↦ ∀ i, IsMorseSmaleMap (hZ₀ i) (hZ₁ i) φ)
    (Φ := fun p : M × (Fin k → ℝ) ↦ orderedFlowOf V p.2 (g p.1))
    ((contMDiff_orderedFlowOf_uncurry le_top hV hc).comp
      (contMDiff_snd.prodMk (hg.comp contMDiff_fst)))
    (fun t ht x _ ↦ hε t ht (g x)) fun _ hΨ hs ↦
      (IsNullSet.iUnion fun i ↦ isNullSet_setOf_not_isMorseSmaleMap (hZ₀ i) (hZ₁ i) (hF₀ i) (hF₁ i)
        (n := ⊤) hΨ le_top fun x ↦ hs x trivial).mono fun s hs ↦ by simpa using hs
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht htε
  exact not_not.1 fun h ↦ ht ⟨h, htε⟩

/-- **Almost every ordered flow near the identity makes a smooth map Morse–Smale for a pair of
pseudo-gradients and for their negatives.** Let `f₀` and `f₁` be Morse functions on compact
boundaryless manifolds `M` and `M'`, with adapted pseudo-gradients `X₀` and `X₁`, let `g : M → M'`
be smooth, and let `V` be as in `ae_forall_isMorseSmaleMap_orderedFlowOf_comp`. Then, for almost
every time `t` with `‖t‖ < ε`, the map `ψ_t ∘ g`, `ψ_t` the ordered flow, is Morse–Smale for
`(X₀, X₁)` and for `(-X₀, -X₁)`. -/
theorem ae_isMorseSmaleMap_and_neg_orderedFlowOf_comp (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {g : M → M'} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E').tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E') M')) {ε : ℝ}
    (hε : ∀ t ∈ ball (0 : Fin k → ℝ) ε, ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E') (fun t ↦ orderedFlowOf V t x) t)) :
    ∀ᵐ t : Fin k → ℝ, t ∈ ball 0 ε →
      IsMorseSmaleMap hX₀ hX₁ (fun x ↦ orderedFlowOf V t (g x)) ∧
        IsMorseSmaleMap (hX₀.neg hf₀) (hX₁.neg hf₁) fun x ↦ orderedFlowOf V t (g x) :=
  (ae_forall_isMorseSmaleMap_orderedFlowOf_comp (ι := Bool)
    (F₀ := fun b ↦ cond b f₀ (-f₀)) (F₁ := fun b ↦ cond b f₁ (-f₁))
    (Z₀ := fun b ↦ cond b X₀ (-X₀)) (Z₁ := fun b ↦ cond b X₁ (-X₁))
    (Bool.rec (hX₀.neg hf₀) hX₀) (Bool.rec (hX₁.neg hf₁) hX₁) (Bool.rec hf₀.neg hf₀)
    (Bool.rec hf₁.neg hf₁) hg hV hε).mono fun _ ht htε ↦ ⟨ht htε true, ht htε false⟩

/-- **A smooth map followed by ordered flows arbitrarily close to the identity is Morse–Smale for
countably many pairs of pseudo-gradients at once.** Let `F₀ i` and `F₁ i` be countably many Morse
functions on compact boundaryless manifolds `M` and `M'`, with adapted pseudo-gradients `Z₀ i` and
`Z₁ i`, let `g : M → M'` be smooth, and let `V` be finitely many smooth vector fields on `M'` whose
ordered flows `t ↦ orderedFlowOf V t x` have onto derivatives for all times near `0` and all points
`x`. Then, for times `t` arbitrarily close to `0`, the map `ψ_t ∘ g`, `ψ_t` the ordered flow, is
Morse–Smale for all the pairs `(Z₀ i, Z₁ i)`. -/
theorem frequently_forall_isMorseSmaleMap_orderedFlowOf_comp {ι : Sort*} [Countable ι]
    {F₀ : ι → M → ℝ} {F₁ : ι → M' → ℝ} {Z₀ : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {Z₁ : ι → (x : M') → TangentSpace 𝓘(ℝ, E') x}
    (hZ₀ : ∀ i, IsAdaptedPseudoGradient (F₀ i) (Z₀ i))
    (hZ₁ : ∀ i, IsAdaptedPseudoGradient (F₁ i) (Z₁ i))
    (hF₀ : ∀ i, IsMorse 𝓘(ℝ, E) (F₀ i)) (hF₁ : ∀ i, IsMorse 𝓘(ℝ, E') (F₁ i)) {g : M → M'}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E').tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E') M'))
    (hsurj : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E') (fun t ↦ orderedFlowOf V t x) t)) :
    ∃ᶠ t in 𝓝 0, ∀ i, IsMorseSmaleMap (hZ₀ i) (hZ₁ i) fun x ↦ orderedFlowOf V t (g x) :=
  let ⟨_, hε0, hε⟩ := eventually_nhds_iff_ball.1 hsurj
  ((mem_closure_iff_frequently.1 (Measure.dense_of_ae
    (ae_forall_isMorseSmaleMap_orderedFlowOf_comp hZ₀ hZ₁ hF₀ hF₁ hg hV hε) 0)).and_eventually
      (ball_mem_nhds 0 hε0)).mono fun _ ht ↦ ht.1 ht.2

/-- **A smooth map followed by ordered flows arbitrarily close to the identity is Morse–Smale.**
Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'`, with adapted
pseudo-gradients `X₀` and `X₁`, let `g : M → M'` be smooth, and let `V` be finitely many smooth
vector fields on `M'` whose ordered flows `t ↦ orderedFlowOf V t x` have onto derivatives for
all times near `0` and all points `x`. Then `ψ_t ∘ g`, `ψ_t` the ordered flow, is a Morse–Smale map
for `(X₀, X₁)` for times `t` arbitrarily close to `0`. -/
theorem frequently_isMorseSmaleMap_orderedFlowOf_comp
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {g : M → M'}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E').tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E') M'))
    (hsurj : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E') (fun t ↦ orderedFlowOf V t x) t)) :
    ∃ᶠ t in 𝓝 0, IsMorseSmaleMap hX₀ hX₁ fun x ↦ orderedFlowOf V t (g x) :=
  (frequently_forall_isMorseSmaleMap_orderedFlowOf_comp (ι := Unit) (fun _ ↦ hX₀) (fun _ ↦ hX₁)
    (fun _ ↦ hf₀) (fun _ ↦ hf₁) hg hV hsurj).mono fun _ h ↦ h ()

end Map

variable {f₁ : M → ℝ} {X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- The pair `(X₀, ψ_t^* X₁)` is Morse–Smale exactly when the ordered flow `ψ_t` is a Morse–Smale
map for `(X₀, X₁)`. -/
private theorem isMorseSmalePair_mpullback_orderedFlowDiffeomorph_iff
    {hX₀ : IsAdaptedPseudoGradient f₀ X₀} (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hc : ∀ i, IsCompleteVectorField (V i)) (t : Fin k → ℝ) :
    IsMorseSmalePair hX₀ (hX₁.mpullback (orderedFlowDiffeomorph le_top hV hc t)) ↔
      IsMorseSmaleMap hX₀ hX₁ fun x ↦ orderedFlowOf V t x := by
  rw [← isMorseSmaleMap_diffeomorph_iff hX₁]
  exact Iff.of_eq (congrArg _ (funext (orderedFlowDiffeomorph_apply le_top hV hc t)))

/-- **Almost every ordered flow near the identity gives a Morse–Smale pair.** Let `f₀` and `f₁`
be Morse functions on a compact boundaryless manifold `M`, with adapted pseudo-gradients `X₀` and
`X₁`, and let `V` be finitely many complete smooth vector fields whose ordered flows
`t ↦ orderedFlowOf V t x` have onto derivatives for all times in the ball `‖t‖ < ε` and all points
`x`. Then the times `t` in that ball for which `(X₀, ψ_t^* X₁)` is not a Morse–Smale pair, `ψ_t`
the ordered flow, form a Lebesgue-null set. -/
theorem measure_setOf_not_isMorseSmalePair_mpullback_inter_ball_eq_zero
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hc : ∀ i, IsCompleteVectorField (V i)) {ε : ℝ}
    (hε : ∀ t ∈ ball (0 : Fin k → ℝ) ε, ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (fun t ↦ orderedFlowOf V t x) t)) :
    volume ({t | ¬ IsMorseSmalePair hX₀ (hX₁.mpullback (orderedFlowDiffeomorph le_top hV hc t))} ∩
      ball 0 ε) = 0 := by
  simp only [isMorseSmalePair_mpullback_orderedFlowDiffeomorph_iff hX₁ hV hc]
  exact ContMDiff.measure_setOf_not_inter_ball_eq_zero (U := univ)
    (Φ := fun p : M × (Fin k → ℝ) ↦ orderedFlowOf V p.2 p.1)
    ((contMDiff_orderedFlowOf_uncurry le_top hV hc).comp (contMDiff_snd.prodMk contMDiff_fst))
    (fun t ht x _ ↦ hε t ht x) fun _ hΨ hs ↦
      isNullSet_setOf_not_isMorseSmaleMap hX₀ hX₁ hf₀ hf₁ (n := ⊤) hΨ le_top fun x ↦ hs x trivial

/-- **Morse–Smale pairs from ordered flows arbitrarily close to the identity, for given fields.**
Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with adapted
pseudo-gradients `X₀` and `X₁`, and let `V` be finitely many complete smooth vector fields whose
ordered flows `t ↦ orderedFlowOf V t x` have onto derivatives for all times near `0` and all points
`x`. Then `(X₀, ψ_t^* X₁)`, `ψ_t` the ordered flow, is a Morse–Smale pair for times `t` arbitrarily
close to `0`. -/
theorem frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hc : ∀ i, IsCompleteVectorField (V i))
    (hsurj : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (fun t ↦ orderedFlowOf V t x) t)) :
    ∃ᶠ t in 𝓝 0,
      IsMorseSmalePair hX₀ (hX₁.mpullback (orderedFlowDiffeomorph le_top hV hc t)) := by
  simp only [isMorseSmalePair_mpullback_orderedFlowDiffeomorph_iff hX₁ hV hc]
  exact hX₀.frequently_isMorseSmaleMap_orderedFlowOf_comp hX₁ hf₀ hf₁ contMDiff_id hV hsurj

/-- **Morse–Smale pairs from ordered flows arbitrarily close to the identity.** Let `f₀` and `f₁`
be Morse functions on a compact boundaryless manifold `M`, with adapted pseudo-gradients `X₀` and
`X₁`. There are finitely many complete smooth vector fields `V` on `M` such that, for times `t`
arbitrarily close to `0`, the pair `(X₀, ψ_t^* X₁)` is a Morse–Smale pair, where `ψ_t` is the
ordered flow of `V` for the times `t` and `ψ_0` is the identity
(`TauCeti.orderedFlowDiffeomorph_zero`). -/
theorem exists_frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) :
    ∃ (k : ℕ) (V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
      (hc : ∀ i, IsCompleteVectorField (V i)),
      ∃ᶠ t in 𝓝 0,
        IsMorseSmalePair hX₀ (hX₁.mpullback (orderedFlowDiffeomorph le_top hV hc t)) := by
  obtain ⟨k, V, hV, hev⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E)) (M := M)
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  exact ⟨k, V, hV, hc,
    hX₀.frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph hX₁ hf₀ hf₁ hV hc hev⟩

end IsAdaptedPseudoGradient

end TauCeti
