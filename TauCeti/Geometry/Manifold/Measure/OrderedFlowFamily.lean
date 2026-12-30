/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Ordered
public import TauCeti.Geometry.Manifold.Measure
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# Generic tuples of ordered flows near the identity

Let `V` be finitely many complete `C^n` vector fields on a manifold `M` whose ordered flows
`ψ_t = TauCeti.orderedFlowDiffeomorph V t` move every point in all directions for small times
`t ∈ ℝᵏ`; on a compact manifold such fields exist
(`TauCeti.exists_eventually_forall_surjective_mfderiv_orderedFlowOf`). Choosing the times
separately for each `i` in a finite set `κ` gives a family of tuples `(ψ_{t i})_{i ∈ κ}` of
diffeomorphisms that moves the points of a tuple `(x i)_{i ∈ κ}` independently of one another. Its
members near `t = 0` are tuples close to the identity.

This file shows that a property of tuples of diffeomorphisms which holds for almost every member of
each family moving points independently holds for the tuples `(ψ_{t i})_{i ∈ κ}` for times `t`
arbitrarily close to `0` (`TauCeti.frequently_orderedFlowDiffeomorph_of_forall_isNullSet`). It is
the counterpart for tuples of diffeomorphisms of
`ContMDiff.frequently_nhds_zero_of_forall_isNullSet`, which concerns one family of maps. As there,
the times are reparametrized by a smooth map of `ℝᵏ` onto a small ball whose derivative is onto
(`TauCeti.exists_contDiff_range_eq_ball_surjective_fderiv`).

## Main results

* `TauCeti.frequently_orderedFlowDiffeomorph_of_forall_isNullSet`: a generic property of tuples of
  diffeomorphisms holds for tuples of ordered flows arbitrarily close to the identity.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞} [IsManifold I n M]

/-- **Generic tuples of diffeomorphisms among ordered flows near the identity.** Let `V` be finitely
many complete `C^n` vector fields, `n ≥ 1`, whose ordered flows `t ↦ orderedFlowOf V t x` have onto
derivatives for all times near `0` and all points `x`. Let `P` be a property of tuples
`(σ i)_{i ∈ κ}` of diffeomorphisms of `M` which holds for almost every member of each `C^n` family
`Ψ i s`, parametrized by `s ∈ (ℝᵏ)^κ`, that moves points independently: for all points `x i`, the
derivatives of `s ↦ Ψ i s (x i)` are jointly onto. Then `P` holds for the ordered flows of `V` for
the times `t i`, for `t` arbitrarily close to `0`. -/
theorem frequently_orderedFlowDiffeomorph_of_forall_isNullSet {κ : Type*} [Fintype κ] {k : ℕ}
    {V : Fin k → (x : M) → TangentSpace I x} {P : (κ → M ≃ₘ^n⟮I, I⟯ M) → Prop}
    (hn : 1 ≤ n) (hV : ∀ i, ContMDiff I I.tangent n
      fun x ↦ (⟨x, V i x⟩ : TangentBundle I M))
    (hc : ∀ i, IsCompleteVectorField (V i))
    (hsurj : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ x,
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun t ↦ orderedFlowOf V t x) t))
    (hP : ∀ Ψ : κ → (κ → Fin k → ℝ) → M ≃ₘ^n⟮I, I⟯ M,
      (∀ i, ContMDiff (I.prod 𝓘(ℝ, κ → Fin k → ℝ)) I n
        fun p : M × (κ → Fin k → ℝ) ↦ Ψ i p.2 p.1) →
      (∀ (x : κ → M) (s : κ → Fin k → ℝ) (v : κ → E),
        ∃ w : TangentSpace 𝓘(ℝ, κ → Fin k → ℝ) s,
          ∀ i, mfderiv 𝓘(ℝ, κ → Fin k → ℝ) I (fun s ↦ Ψ i s (x i)) s w = v i) →
      IsNullSet 𝓘(ℝ, κ → Fin k → ℝ) {s | ¬ P fun i ↦ Ψ i s}) :
    ∃ᶠ t in 𝓝 (0 : κ → Fin k → ℝ), P fun i ↦ orderedFlowDiffeomorph hn hV hc (t i) := by
  have hn0 : (n : ℕ∞ω) ≠ 0 := by
    have : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
    exact_mod_cast this
  refine frequently_iff.2 fun {U} hU ↦ ?_
  obtain ⟨ε₁, hε₁, hball⟩ := eventually_nhds_iff_ball.1 hsurj
  obtain ⟨ε₂, hε₂, hU⟩ := Metric.mem_nhds_iff.1 hU
  -- Reparametrize the times of each ordered flow by a smooth map of `ℝᵏ` onto a small ball.
  obtain ⟨ρ, hρ, hρr, hρs⟩ :=
    exists_contDiff_range_eq_ball_surjective_fderiv (ι := Fin k) (lt_min hε₁ hε₂)
  have hmem (r : Fin k → ℝ) : ρ r ∈ ball (0 : Fin k → ℝ) (min ε₁ ε₂) := hρr.le (mem_range_self r)
  have hψ : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod I) I n
      fun p : (Fin k → ℝ) × M ↦ orderedFlowDiffeomorph hn hV hc (ρ p.1) p.2 := by
    simp only [orderedFlowDiffeomorph_apply]
    exact (contMDiff_orderedFlowOf_uncurry hn hV hc).comp
      (((hρ.of_le le_top).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hnull := hP (fun i s ↦ orderedFlowDiffeomorph hn hV hc (ρ (s i))) (fun i ↦ ?_)
    fun x s v ↦ ?_
  · obtain ⟨s, hs⟩ := hnull.dense_compl.nonempty
    refine ⟨fun i ↦ ρ (s i), hU ?_, not_not.1 hs⟩
    rw [ball_pi _ hε₂]
    exact fun i _ ↦ ball_subset_ball (min_le_right _ _) (hmem (s i))
  · exact hψ.comp (((contDiff_apply ℝ (fun _ : κ ↦ Fin k → ℝ) i).contMDiff.comp
      contMDiff_snd).prodMk contMDiff_fst)
  · have hd (i : κ) : Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) I
        (fun r ↦ orderedFlowDiffeomorph hn hV hc (ρ r) (x i)) (s i)) := by
      have hcoe : (fun t ↦ orderedFlowDiffeomorph hn hV hc t (x i)) =
          fun t ↦ orderedFlowOf V t (x i) :=
        funext fun t ↦ orderedFlowDiffeomorph_apply hn hV hc t (x i)
      refine surjective_mfderiv_comp (g := fun t ↦ orderedFlowDiffeomorph hn hV hc t (x i)) ?_
        (by rw [mfderiv_eq_fderiv]; exact hρs (s i))
      rw [hcoe]
      exact hball _ (ball_subset_ball (min_le_left _ _) (hmem (s i))) _
    -- The times of the `i`-th flow only move the `i`-th point, so the directions are independent.
    choose w hw using fun i ↦ hd i (v i)
    refine ⟨w, fun i ↦ ?_⟩
    -- The composite of `hψ` with `r ↦ (r, x i)` is this map up to beta reduction.
    have hi : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) I
        (fun r ↦ orderedFlowDiffeomorph hn hV hc (ρ r) (x i)) (s i) :=
      (hψ.comp (contMDiff_id.prodMk (contMDiff_const (c := x i)))).mdifferentiable hn0 (s i)
    -- The chain rule through the projection `s ↦ s i`. The stated form unfolds `Function.comp`,
    -- and `ContinuousLinearMap.comp_apply` and `ContinuousLinearMap.proj_apply` on the right,
    -- which `rw` cannot match here because the tangent spaces are not syntactically the model.
    have h : mfderiv 𝓘(ℝ, κ → Fin k → ℝ) I
        (fun s ↦ orderedFlowDiffeomorph hn hV hc (ρ (s i)) (x i)) s w =
          mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun r ↦ orderedFlowDiffeomorph hn hV hc (ρ r) (x i)) (s i)
            (w i) :=
      DFunLike.congr_fun (hi.hasMFDerivAt.comp s (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : κ ↦ Fin k → ℝ) i).hasFDerivAt.hasMFDerivAt).mfderiv w
    exact h.trans (hw i)

end TauCeti
