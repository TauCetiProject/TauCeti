/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.SpanningFamily
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Measure.Differentiable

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
norm with invertible derivative. The null set of bad parameters `s` then maps onto the bad times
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

omit [CompactSpace M] in
/-- If the ordered flows `t ↦ orderedFlowOf V t x` have onto derivatives for all times in the ball
`‖t‖ < ε`, then reparametrizing the times by a smooth map of `ℝᵏ` onto that ball, the coordinatewise
rescaled arctangent, gives a family with onto derivative at every parameter. -/
private theorem exists_contDiff_ball_subset_range_surjective_mfderiv_orderedFlowOf_comp
    (hV : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x ↦ (⟨x, V i x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hc : ∀ i, IsCompleteVectorField (V i)) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ∀ t ∈ ball (0 : Fin k → ℝ) ε, ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (fun t ↦ orderedFlowOf V t x) t)) :
    ∃ σ : (Fin k → ℝ) → Fin k → ℝ, ContDiff ℝ ∞ σ ∧ ball 0 ε ⊆ range σ ∧
      ∀ x s, Surjective
        (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (fun s ↦ orderedFlowOf V (σ s) x) s) := by
  set c : ℝ := 2 * ε / π with hc_def
  have hcpos : 0 < c := by positivity
  have hcε : c * (π / 2) = ε := by
    have := Real.pi_ne_zero
    rw [hc_def]
    field_simp
  -- `σ s = (c arctan (s i))ᵢ` and its diagonal derivative `L s`, with entries `c / (1 + s i ^ 2)`.
  let σ : (Fin k → ℝ) → Fin k → ℝ := fun s i ↦ c * Real.arctan (s i)
  let L : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] Fin k → ℝ := fun s ↦
    ContinuousLinearMap.pi fun i ↦ (c * (1 + s i ^ 2)⁻¹) • ContinuousLinearMap.proj i
  have hσL (s : Fin k → ℝ) : HasFDerivAt σ (L s) s := hasFDerivAt_pi.2 fun i ↦ by
    -- Elaborated without the expected type, which would split `c * arctan (s i)` at the product.
    have h :=
      ((Real.hasDerivAt_arctan' (s i)).const_mul c).comp_hasFDerivAt s
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin k ↦ ℝ) i s)
    exact h
  have hL (s : Fin k → ℝ) : Surjective (L s) := fun w ↦
    ⟨fun i ↦ (c * (1 + s i ^ 2)⁻¹)⁻¹ * w i, funext fun i ↦ by
      have : c * (1 + s i ^ 2)⁻¹ ≠ 0 := by positivity
      exact mul_inv_cancel_left₀ this (w i)⟩
  -- `σ` takes values in the ball, and every time in the ball is `σ` of its rescaled tangent.
  have hσball (s : Fin k → ℝ) : σ s ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hε0]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    have h₁ := Real.neg_pi_div_two_lt_arctan (s i)
    have h₂ := Real.arctan_lt_pi_div_two (s i)
    constructor <;> nlinarith
  refine ⟨σ, contDiff_pi.2 fun i ↦ contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_apply ℝ (fun _ ↦ ℝ) i)), fun t ht ↦ ?_, fun x s ↦ ?_⟩
  · refine ⟨fun i ↦ Real.tan (t i / c), funext fun i ↦ ?_⟩
    have hti := (pi_norm_lt_iff hε0).1 (mem_ball_zero_iff.1 ht) i
    rw [Real.norm_eq_abs, abs_lt] at hti
    simp only [σ]
    rw [Real.arctan_tan (by rw [lt_div_iff₀ hcpos]; nlinarith)
      (by rw [div_lt_iff₀ hcpos]; nlinarith)]
    field_simp
  · -- The chain rule: the derivative of the composite is that of the flow, which is onto at
    -- `σ s` in the ball, after the onto derivative `L s` of `σ`.
    have hg : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (fun t ↦ orderedFlowOf V t x) (σ s) :=
      ((contMDiff_orderedFlowOf_uncurry le_top hV hc).comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h : HasMFDerivAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (fun s ↦ orderedFlowOf V (σ s) x) s
        ((mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) (fun t ↦ orderedFlowOf V t x) (σ s)).comp (L s)) :=
      hg.hasMFDerivAt.comp s (hσL s).hasMFDerivAt
    rw [h.mfderiv]
    exact (hε _ (hσball s) x).comp (hL s)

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
  obtain ⟨σ, hσ, hσrange, hsurj⟩ :=
    exists_contDiff_ball_subset_range_surjective_mfderiv_orderedFlowOf_comp hV hc hε0 hε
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
      exact hsurj x s
  have himage := hnull.image_of_mdifferentiableOn le_rfl
    (hσ.contMDiff.mdifferentiable (by simp)).mdifferentiableOn
  rw [isNullSet_modelWithCornersSelf_iff volume] at himage
  refine measure_mono_null ?_ himage
  rintro t ⟨ht, htball⟩
  obtain ⟨s, rfl⟩ := hσrange htball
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
