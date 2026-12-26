/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# Generic members of families that are submersive for small parameters

The parametric transversality theorem and its consequences concern families of maps
`Ψ : M × S → N` whose derivative in the parameter is onto at every point and every parameter, and
say that a property `P` of maps `M → N` holds for `Ψ (·, s)` for all `s` outside a null set. The
families met in practice, such as the ordered flows of finitely many vector fields spanning the
tangent spaces of a compact manifold, are parametrized by `t ∈ ℝᵏ` and move every point in all
directions only for small `t`. Some of them, such as homotopies perturbed with fixed ends, do so
only at the points of a subset `U` of `M`.

This file shows that such families have the same generic members: if a property `P` holds for
almost every member of every `C^n` family over `ℝᵏ` that is submersive in the parameter at the
points of `U`, and the `C^n` family `Φ : M × ℝᵏ → N` is submersive in the parameter at the points
of `U` for `‖t‖ < ε`, then `P` holds for `Φ (·, t)` for almost every `t` with `‖t‖ < ε`
(`ContMDiff.measure_setOf_not_inter_ball_eq_zero`). So if `ε > 0` there are parameters `t`
arbitrarily close to `0` for which it holds
(`ContMDiff.frequently_nhds_zero_of_forall_isNullSet`).

The times are reparametrized by a smooth map of `ℝᵏ` onto the ball `‖t‖ < ε` of the sup norm whose
derivative is onto (`TauCeti.exists_contDiff_range_eq_ball_surjective_fderiv`). The reparametrized
family is still `C^n` and is submersive in the parameter at the points of `U` for all parameters,
and smooth maps between
spaces of the same dimension send null sets to null sets
(`TauCeti.IsNullSet.image_of_mdifferentiableOn`).

## Main results

* `ContMDiff.measure_setOf_not_inter_ball_eq_zero`: a generic property of submersive
  families holds for almost every parameter of a ball on which a family is submersive.
* `ContMDiff.frequently_nhds_zero_of_forall_isNullSet`: it holds for parameters arbitrarily close
  to `0`.
-/

public section

open Function Set Filter MeasureTheory Metric
open scoped ContDiff Manifold Topology

namespace ContMDiff

open TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {κ : Type*} [Fintype κ] {n : WithTop ℕ∞} {Φ : M × (κ → ℝ) → N} {ε : ℝ} {P : (M → N) → Prop}
  {U : Set M}

/-- **Generic members of a family submersive on a ball.** Let `U` be a subset of `M`, and `P` a
property of maps `M → N` that holds for almost every member of each `C^n` family
`Ψ : M × ℝᵏ → N` whose derivative in the parameter is onto at every point of `U` and every
parameter. If `Φ : M × ℝᵏ → N` is a `C^n` family whose derivative in the parameter is onto at
every point of `U` for the parameters in the ball `‖t‖ < ε`, then `P` holds for `Φ (·, t)` for
almost every `t` in this ball. -/
theorem measure_setOf_not_inter_ball_eq_zero
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, κ → ℝ)) J n Φ)
    (hε : ∀ t ∈ ball (0 : κ → ℝ) ε, ∀ x ∈ U,
      Surjective (mfderiv 𝓘(ℝ, κ → ℝ) J (fun t ↦ Φ (x, t)) t))
    (hP : ∀ Ψ : M × (κ → ℝ) → N, ContMDiff (I.prod 𝓘(ℝ, κ → ℝ)) J n Ψ →
      (∀ x ∈ U, ∀ s, Surjective (mfderiv 𝓘(ℝ, κ → ℝ) J (fun s ↦ Ψ (x, s)) s)) →
        IsNullSet 𝓘(ℝ, κ → ℝ) {s | ¬ P fun x ↦ Ψ (x, s)}) :
    volume ({t | ¬ P fun x ↦ Φ (x, t)} ∩ ball 0 ε) = 0 := by
  rcases le_or_gt ε 0 with hε0 | hε0
  · simp [ball_eq_empty.2 hε0]
  obtain ⟨σ, hσ, hσrange, hσs⟩ := exists_contDiff_range_eq_ball_surjective_fderiv (ι := κ) hε0
  -- The family `s ↦ Φ (·, σ s)` is `C^n` and submersive in the parameter, so its bad parameters
  -- form a null set; `σ` maps them onto the bad parameters in the ball.
  have hnull := hP (fun p ↦ Φ (p.1, σ p.2))
    (hΦ.comp (contMDiff_fst.prodMk ((hσ.contMDiff.of_le le_top).comp contMDiff_snd)))
      fun x hx s ↦ by
        have hsurj := hε _ (hσrange.le (mem_range_self s)) x hx
        by_cases hd : MDifferentiableAt 𝓘(ℝ, κ → ℝ) J (fun t ↦ Φ (x, t)) (σ s)
        · exact surjective_mfderiv_comp (g := fun t ↦ Φ (x, t)) hd
            ((hσ.differentiable (by simp)) s).mdifferentiableAt hsurj
            (by rw [mfderiv_eq_fderiv]; exact hσs s)
        · -- A derivative that is onto and zero means that the tangent spaces of `N` are trivial.
          rw [mfderiv_zero_of_not_mdifferentiableAt hd] at hsurj
          intro v
          obtain ⟨_, hw⟩ := hsurj v
          exact ⟨0, (map_zero _).trans hw⟩
  have himage := hnull.image_of_mdifferentiableOn le_rfl
    (hσ.contMDiff.mdifferentiable (by simp)).mdifferentiableOn
  rw [isNullSet_modelWithCornersSelf_iff volume] at himage
  rwa [← hσrange, ← image_preimage_eq_inter_range]

/-- **Generic members near the parameter zero.** Let `U` be a subset of `M`, and `P` a property of
maps `M → N` that holds for almost every member of each `C^n` family `Ψ : M × ℝᵏ → N` whose
derivative in the parameter is onto at every point of `U` and every parameter. If
`Φ : M × ℝᵏ → N` is a `C^n` family whose derivative in the parameter is onto at every point of `U`
for all parameters near `0`, then `P` holds for `Φ (·, t)` for parameters `t` arbitrarily close to
`0`. -/
theorem frequently_nhds_zero_of_forall_isNullSet
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, κ → ℝ)) J n Φ)
    (h : ∀ᶠ t in 𝓝 (0 : κ → ℝ), ∀ x ∈ U,
      Surjective (mfderiv 𝓘(ℝ, κ → ℝ) J (fun t ↦ Φ (x, t)) t))
    (hP : ∀ Ψ : M × (κ → ℝ) → N, ContMDiff (I.prod 𝓘(ℝ, κ → ℝ)) J n Ψ →
      (∀ x ∈ U, ∀ s, Surjective (mfderiv 𝓘(ℝ, κ → ℝ) J (fun s ↦ Ψ (x, s)) s)) →
        IsNullSet 𝓘(ℝ, κ → ℝ) {s | ¬ P fun x ↦ Ψ (x, s)}) :
    ∃ᶠ t in 𝓝 (0 : κ → ℝ), P fun x ↦ Φ (x, t) := by
  obtain ⟨ε, hε0, hε⟩ := eventually_nhds_iff_ball.1 h
  have hnull := hΦ.measure_setOf_not_inter_ball_eq_zero hε hP
  -- Almost every parameter is good or outside the ball, so such parameters are dense.
  have hae : ∀ᵐ t : κ → ℝ, t ∈ ball 0 ε → P fun x ↦ Φ (x, t) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht htball
    by_contra htP
    exact ht ⟨htP, htball⟩
  exact ((mem_closure_iff_frequently.1 (Measure.dense_of_ae hae 0)).and_eventually
    (ball_mem_nhds 0 hε0)).mono fun t ht ↦ ht.1 ht.2

end ContMDiff
