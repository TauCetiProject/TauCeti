/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.InverseEvolution

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence
import TauCeti.Analysis.Semigroups.CauchyProblem.CompactInverse.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.CompactInverse.Perturbation

/-!
# The homogeneous evolution with initial data in the pivot space

Let `j : V → H` be the inclusion of a compact form pair with nonnegative symmetric form `a` and
solution map `U` on the whole space, as for `H¹₀(Ω) ↪ L²(Ω)` and the Dirichlet form. The
homogeneous equation `⟪j u', j w⟫ + a(u, w) = 0` for every `w`, at positive times, has for every
initial value `v ∈ H` a strong solution `u` with `j u(t) → v` as `t → 0⁺`, although `v` need not
lie in `V`. For `H¹₀(Ω) ↪ L²(Ω)` this is the solution of the heat equation with data in `L²(Ω)`.

## Main results

* `TauCeti.PDE.exists_isStrongSolution_tendsto`: existence for every initial value in `H`.
* `TauCeti.PDE.IsStrongSolution.eqOn_of_tendsto`: uniqueness.
* `TauCeti.PDE.IsStrongSolution.restart`: a restart at `τ > 0` has initial value `j u(τ)`.
* `TauCeti.PDE.IsStrongSolution.norm_inclusion_le`: the pivot norm is at most `‖v‖`.
* `TauCeti.PDE.IsStrongSolution.deriv`: the time derivative is again a strong solution, and
  `TauCeti.PDE.IsStrongSolution.norm_inclusion_deriv_le` bounds it by `‖v‖ / t`.
* `TauCeti.PDE.IsStrongSolution.energy_le`: the energy is at most `‖v‖² / t`.
* `TauCeti.PDE.IsStrongSolution.inner_inclusion_eq`: the evolution is symmetric in `H`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.2, pp. 39–40.
-/

public section

open ContinuousLinearMap Filter Set
open scoped InnerProductSpace Topology

namespace TauCeti.PDE

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : CompactFormPair ℝ V H} {U : H →L[ℝ] V} {u y : ℝ → V} {v w : H}

/-- **Restart.** A strong solution of the homogeneous equation at positive times, restarted at a
time `τ > 0`, is the strong solution with initial value `j u(τ)`. -/
theorem IsStrongSolution.restart (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u) {τ : ℝ}
    (hτ : 0 < τ) : IsStrongSolution P.inclusion P.form 0 (Ioi 0) (fun s ↦ u (τ + s)) ∧
      Tendsto (P.inclusion ∘ fun s ↦ u (τ + s)) (𝓝[>] 0) (𝓝 (P.inclusion (u τ))) := by
  refine ⟨hu.comp_const_add τ (uniqueDiffOn_Ioi 0) fun s hs ↦ add_pos hτ hs, ?_⟩
  have hc : ContinuousAt (fun s ↦ u (τ + s)) 0 :=
    ContinuousAt.comp (g := u) (by simpa using
      (hu.differentiableOn.continuousOn.continuousAt (Ioi_mem_nhds hτ))) (by fun_prop)
  simpa [Function.comp_def, ContinuousAt] using
    ((P.inclusion.continuous.continuousAt.comp hc).tendsto.mono_left nhdsWithin_le_nhds)

/-- **Contractivity.** A strong solution of the homogeneous equation at positive times has pivot
norm at most that of its initial value. -/
theorem IsStrongSolution.norm_inclusion_le
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u) (hU : P.IsSolutionMap ⊤ U)
    (hpos : ∀ z, 0 ≤ P.energy z) (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v)) {t : ℝ}
    (ht : 0 < t) : ‖P.inclusion (u t)‖ ≤ ‖v‖ := by
  obtain ⟨hc, hd, he⟩ := hu.continuousOn_and_apply_deriv_add_eq hU hv
  simp only [Pi.zero_apply, map_zero] at he
  simpa [Function.update_of_ne ht.ne'] using norm_le_of_apply_deriv_add_eq_zero
    (hU.isPositive_inclusion_comp fun z _ ↦ hpos z).inner_nonneg_left hc hd he ht.le

/-- **Uniqueness.** Two strong solutions of the homogeneous equation at positive times with the
same initial value in the pivot space agree at positive times. -/
theorem IsStrongSolution.eqOn_of_tendsto
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u)
    (hy : IsStrongSolution P.inclusion P.form 0 (Ioi 0) y) (hU : P.IsSolutionMap ⊤ U)
    (hpos : ∀ z, 0 ≤ P.energy z) (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v))
    (hw : Tendsto (P.inclusion ∘ y) (𝓝[>] 0) (𝓝 v)) : EqOn u y (Ioi 0) := fun t ht ↦ by
  have hsub : IsStrongSolution P.inclusion P.form 0 (Ioi 0) (u - y) := by
    simpa only [sub_zero] using hu.sub hy
  have h := hsub.norm_inclusion_le hU hpos (v := 0)
    (by simpa only [sub_self, Function.comp_def, Pi.sub_apply, map_sub] using hv.sub hw) ht
  rw [norm_zero, norm_le_zero_iff, Pi.sub_apply, map_sub, sub_eq_zero] at h
  exact P.injective h

variable [CompleteSpace H]

/-- **Existence.** For a nonnegative form with a solution map on the whole space, every `v` in the
pivot space is the initial value of a strong solution of the homogeneous equation at positive
times. -/
theorem exists_isStrongSolution_tendsto (hU : P.IsSolutionMap ⊤ U) (hpos : ∀ z, 0 ≤ P.energy z)
    (v : H) : ∃ u : ℝ → V, IsStrongSolution P.inclusion P.form 0 (Ioi 0) u ∧
      Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v) := by
  have hTc := P.isCompactOperator.comp_clm U
  have hTp := hU.isPositive_inclusion_comp fun z _ ↦ hpos z
  have hker : LinearMap.ker (P.inclusion.comp U : H →ₗ[ℝ] H) = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun g hg ↦ by
      have hUg : U g = 0 := P.injective (by simpa using hg)
      refine P.denseRange.eq_zero_of_inner_left ℝ fun z ↦ ?_
      rw [← hU.form_apply g Submodule.mem_top, hUg, map_zero, zero_apply]
  obtain ⟨x, hx0, hc, hd, he⟩ := exists_continuousOn_apply_deriv_add_eq_zero hTc hTp (v := v)
    (by rw [hker, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top)
  have hx (t : ℝ) (ht : 0 < t) : P.inclusion (-U (deriv x t)) = x t := by
    simpa using (eq_neg_of_add_eq_zero_right (he t ht)).symm
  have hd2 (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s ↦ -U (deriv x s)) (-U (deriv (deriv x) t)) t := by
    have h := (differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
      hTc hTp hc hd he 1 ht).1
    rw [iteratedDeriv_one] at h
    exact (U.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).neg
  have hev (t : ℝ) (ht : 0 < t) : (fun s ↦ P.inclusion (-U (deriv x s))) =ᶠ[𝓝 t] x :=
    eventually_of_mem (Ioi_mem_nhds ht) hx
  refine ⟨fun t ↦ -U (deriv x t),
    ⟨fun t ht ↦ (hd2 t ht).differentiableAt.differentiableWithinAt, fun t ht z ↦ ?_⟩, ?_⟩
  · rw [derivWithin_of_isOpen isOpen_Ioi ht, (hd2 t ht).deriv,
      ← (P.inclusion.hasFDerivAt.comp_hasDerivAt t (hd2 t ht)).deriv]
    rw [Function.comp_def, (hev t ht).deriv_eq, map_neg, neg_apply,
      hU.form_apply _ Submodule.mem_top]
    simp
  · refine (hx0 ▸ (hc 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
    exact eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hx t ht).symm

/-- A strong solution is `-U x'` for the derivative `x'` of its pivot curve, which is
differentiable and at most `‖v‖ / t` at time `t`. -/
private theorem IsStrongSolution.exists_hasDerivAt_eq_neg_apply
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u) (hU : P.IsSolutionMap ⊤ U)
    (hpos : ∀ z, 0 ≤ P.energy z) (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v)) :
    ∃ x₁ x₂ x₃ : ℝ → H, ∀ t > 0, HasDerivAt (P.inclusion ∘ u) (x₁ t) t ∧
      HasDerivAt x₁ (x₂ t) t ∧ HasDerivAt x₂ (x₃ t) t ∧ ‖x₁ t‖ ≤ ‖v‖ / t ∧ u t = -U (x₁ t) := by
  obtain ⟨hc, hd, he⟩ := hu.continuousOn_and_apply_deriv_add_eq hU hv
  set x := Function.update (P.inclusion ∘ u) 0 v
  simp only [Pi.zero_apply, map_zero] at he
  have hs := fun n t ht ↦ differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
    (P.isCompactOperator.comp_clm U) (hU.isPositive_inclusion_comp fun z _ ↦ hpos z) hc hd he n
      (t := t) ht
  have hxu (t : ℝ) (ht : 0 < t) : x t = P.inclusion (u t) := Function.update_of_ne ht.ne' _ _
  refine ⟨iteratedDeriv 1 x, iteratedDeriv 2 x, iteratedDeriv 3 x,
    fun t ht ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [iteratedDeriv_one]
    exact (hd t ht).hasDerivAt.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hxu s hs).symm)
  · rw [iteratedDeriv_succ (n := 1)]
    exact (hs 1 t ht).1.hasDerivAt
  · rw [iteratedDeriv_succ (n := 2)]
    exact (hs 2 t ht).1.hasDerivAt
  · simpa [x, div_eq_inv_mul] using (hs 1 t ht).2
  · apply P.injective
    rw [← hxu t ht, eq_neg_of_add_eq_zero_right (he t ht)]
    simp [iteratedDeriv_one]

/-- **The time derivative of a strong solution of the homogeneous equation is again a strong
solution** at positive times. -/
theorem IsStrongSolution.deriv
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u) (hU : P.IsSolutionMap ⊤ U)
    (hpos : ∀ z, 0 ≤ P.energy z) (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v)) :
    IsStrongSolution P.inclusion P.form 0 (Ioi 0) (deriv u) := by
  obtain ⟨x₁, x₂, x₃, hx⟩ := hu.exists_hasDerivAt_eq_neg_apply hU hpos hv
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt u (-U (x₂ t)) t :=
    (U.hasFDerivAt.comp_hasDerivAt t (hx t ht).2.1).neg.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hx s hs).2.2.2.2)
  have hd2 (t : ℝ) (ht : 0 < t) : HasDerivAt (_root_.deriv u) (-U (x₃ t)) t :=
    (U.hasFDerivAt.comp_hasDerivAt t (hx t ht).2.2.1).neg.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (hd s hs).deriv)
  refine ⟨fun t ht ↦ (hd2 t ht).differentiableAt.differentiableWithinAt, fun t ht z ↦ ?_⟩
  -- Differentiate the tested equation of `u` in time.
  have h0 : (fun s ↦ ⟪P.inclusion (_root_.deriv u s), P.inclusion z⟫_ℝ + P.form (u s) z) =ᶠ[𝓝 t]
      fun _ ↦ 0 := eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
    simpa [derivWithin_of_isOpen isOpen_Ioi hs] using hu.equation s hs z
  have h1 := (HasDerivAt.inner ℝ (P.inclusion.hasFDerivAt.comp_hasDerivAt t (hd2 t ht))
    (hasDerivAt_const t (P.inclusion z))).add
      ((P.form.flip z).hasFDerivAt.comp_hasDerivAt t (hd t ht))
  rw [derivWithin_of_isOpen isOpen_Ioi ht, (hd2 t ht).deriv, (hd t ht).deriv]
  simpa using h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0)

/-- **Smoothing of the time derivative.** At time `t > 0` the derivative of a strong solution of
the homogeneous equation has pivot norm at most `‖v‖ / t`, for the initial value `v`. -/
theorem IsStrongSolution.norm_inclusion_deriv_le
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u) (hU : P.IsSolutionMap ⊤ U)
    (hpos : ∀ z, 0 ≤ P.energy z) (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v)) {t : ℝ}
    (ht : 0 < t) : ‖P.inclusion (_root_.deriv u t)‖ ≤ ‖v‖ / t := by
  obtain ⟨x₁, x₂, x₃, hx⟩ := hu.exists_hasDerivAt_eq_neg_apply hU hpos hv
  have hd := P.inclusion.hasFDerivAt.comp_hasDerivAt t
    ((hu.differentiableOn t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  rw [hd.unique (hx t ht).1]
  exact (hx t ht).2.2.2.1

/-- **Smoothing in the energy.** At time `t > 0` the energy of a strong solution of the
homogeneous equation is at most `‖v‖² / t`, for the initial value `v`. -/
theorem IsStrongSolution.energy_le
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u) (hU : P.IsSolutionMap ⊤ U)
    (hpos : ∀ z, 0 ≤ P.energy z) (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v)) {t : ℝ}
    (ht : 0 < t) : P.energy (u t) ≤ ‖v‖ ^ 2 / t := by
  have he := hu.equation t ht (u t)
  rw [derivWithin_of_isOpen isOpen_Ioi ht, Pi.zero_apply, inner_zero_left] at he
  calc
    P.energy (u t) = -⟪P.inclusion (_root_.deriv u t), P.inclusion (u t)⟫_ℝ := by
      rw [P.energy_def, RCLike.re_to_real]
      linarith only [he]
    _ ≤ ‖P.inclusion (_root_.deriv u t)‖ * ‖P.inclusion (u t)‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖v‖ / t * ‖v‖ := by
      gcongr
      · exact hu.norm_inclusion_deriv_le hU hpos hv ht
      · exact hu.norm_inclusion_le hU hpos hv ht
    _ = ‖v‖ ^ 2 / t := by ring

/-- **Reciprocity.** The evolution of the homogeneous equation is symmetric in the pivot space:
if `u` and `y` start from `v` and `w`, then `⟪j u(t), w⟫ = ⟪v, j y(t)⟫`. -/
theorem IsStrongSolution.inner_inclusion_eq
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u)
    (hy : IsStrongSolution P.inclusion P.form 0 (Ioi 0) y) (hU : P.IsSolutionMap ⊤ U)
    (hpos : ∀ z, 0 ≤ P.energy z) (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v))
    (hw : Tendsto (P.inclusion ∘ y) (𝓝[>] 0) (𝓝 w)) {t : ℝ} (ht : 0 < t) :
    ⟪P.inclusion (u t), w⟫_ℝ = ⟪v, P.inclusion (y t)⟫_ℝ := by
  obtain ⟨hxc, hxd, hxe⟩ := hu.continuousOn_and_apply_deriv_add_eq hU hv
  obtain ⟨hyc, hyd, hye⟩ := hy.continuousOn_and_apply_deriv_add_eq hU hw
  simp only [Pi.zero_apply, map_zero] at hxe hye
  have hTc := P.isCompactOperator.comp_clm U
  have hTp := hU.isPositive_inclusion_comp fun z _ ↦ hpos z
  have h := abs_inner_sub_inner_endpoints_le_of_apply_deriv_add_eq_zero
    hTc hTp hTc hTp hxc hxd hxe hyc hyd hye ht
  simpa [Function.update_of_ne ht.ne', sub_eq_zero] using h

end TauCeti.PDE
