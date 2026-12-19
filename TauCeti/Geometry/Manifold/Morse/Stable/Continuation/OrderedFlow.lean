/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.SpanningFamily
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.MFDeriv.Basic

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

The proof applies the transversality theorem for submersive families of diffeomorphisms
(`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmalePair_mpullback`), which asks the
derivative in the parameter to be onto at every parameter. The ordered flows only move every point
in all directions for small times, so the times are reparametrized by the coordinatewise rescaled
arctangent `s ↦ (2 ε / π) arctan (s i)`, a smooth map of `ℝᵏ` onto the ball `‖t‖ < ε` of the sup
norm with invertible derivative (`TauCeti.exists_contDiff_range_eq_ball_surjective_fderiv`); the
reparametrized family is onto in the parameter by the chain rule
(`TauCeti.surjective_mfderiv_comp`). The null set of bad parameters `s` then maps onto the bad times
in the ball, and smooth maps between spaces of the same dimension send null sets to null sets
(`TauCeti.IsNullSet.image_of_mdifferentiableOn`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `measure_setOf_not_isMorseSmalePair_mpullback_inter_ball_eq_zero`: for ordered flows moving
  every point in all directions for `‖t‖ < ε`, almost every such time gives a Morse–Smale pair.
* `exists_frequently_isMorseSmalePair_mpullback_orderedFlowDiffeomorph`: on a compact manifold,
  there are ordered flows giving Morse–Smale pairs for times arbitrarily close to zero.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.35 (the parametric transversality theorem).
-/

public section

open Function Module Set Filter MeasureTheory Metric
open scoped ContDiff Manifold Topology Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {k : ℕ} {V : Fin k → (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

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
  rcases le_or_gt ε 0 with hε0 | hε0
  · simp [ball_eq_empty.2 hε0]
  obtain ⟨σ, hσ, hσrange, hσs⟩ :=
    exists_contDiff_range_eq_ball_surjective_fderiv (ι := Fin k) hε0
  replace hσ : ContDiff ℝ ∞ σ := hσ.of_le le_top
  -- The family `s ↦ ψ_(σ s)` is smooth and moves every point in all directions, so its bad
  -- parameters form a null set; `σ` maps them onto the bad times in the ball.
  have hΨ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, E) ∞
      fun p : M × (Fin k → ℝ) ↦ orderedFlowDiffeomorph le_top hV hc (σ p.2) p.1 := by
    simp only [orderedFlowDiffeomorph_apply]
    exact (contMDiff_orderedFlowOf_uncurry le_top hV hc).comp
      ((hσ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)
  have hnull := isNullSet_setOf_not_isMorseSmalePair_mpullback
    (Ψ := fun s ↦ orderedFlowDiffeomorph le_top hV hc (σ s)) hX₀ hX₁ hf₀ hf₁ hΨ le_top
    fun x s ↦ by
      -- `simp` cannot rewrite the function inside `mfderiv`, whose type depends on it.
      rw [show (fun s ↦ orderedFlowDiffeomorph le_top hV hc (σ s) x) =
        fun s ↦ orderedFlowOf V (σ s) x from funext fun s ↦ orderedFlowDiffeomorph_apply ..]
      -- The flow is onto at `σ s` in the ball, and `σ` has onto derivative at `s`.
      refine surjective_mfderiv_comp (g := fun t ↦ orderedFlowOf V t x) ?_
        ((hσ.differentiable (by simp)) s).mdifferentiableAt
        (hε _ (hσrange.le (mem_range_self s)) x) (by rw [mfderiv_eq_fderiv]; exact hσs s)
      exact ((contMDiff_orderedFlowOf_uncurry le_top hV hc).comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have himage := hnull.image_of_mdifferentiableOn le_rfl
    (hσ.contMDiff.mdifferentiable (by simp)).mdifferentiableOn
  rw [isNullSet_modelWithCornersSelf_iff volume] at himage
  refine measure_mono_null ?_ himage
  rintro t ⟨ht, htball⟩
  obtain ⟨s, rfl⟩ := hσrange.ge htball
  exact ⟨s, ht, rfl⟩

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
  obtain ⟨ε, hε0, hε⟩ := eventually_nhds_iff_ball.1 hev
  have hnull :=
    measure_setOf_not_isMorseSmalePair_mpullback_inter_ball_eq_zero hX₀ hX₁ hf₀ hf₁ hV hc hε
  refine ⟨k, V, hV, hc, ?_⟩
  -- Otherwise a small ball around `0` would consist of bad times, against `hnull`.
  intro hbad
  obtain ⟨δ, hδ0, hδ⟩ := eventually_nhds_iff_ball.1 hbad
  refine (measure_ball_pos volume (0 : Fin k → ℝ) (lt_min hδ0 hε0)).ne'
    (measure_mono_null ?_ hnull)
  intro t ht
  exact ⟨hδ t (ball_subset_ball (min_le_left δ ε) ht), ball_subset_ball (min_le_right δ ε) ht⟩

end IsAdaptedPseudoGradient

end TauCeti
