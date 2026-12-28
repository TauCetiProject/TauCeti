/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Constructions
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.InverseEvolution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence
import TauCeti.Analysis.Semigroups.CauchyProblem.CompactInverse.Basic

/-!
# The homogeneous evolution with initial data in the pivot space

Let `ι : V → H` be a continuous linear map and `a` a bounded bilinear form on `V`. A strong
solution `u` of the homogeneous equation `⟪ι u', ι w⟫ + a(u, w) = 0`, for every `w`, at positive
times has the initial value `v ∈ H` when `ι u(t) → v` as `t → 0⁺`; here `v` need not lie in the
range of `ι`. For `H¹₀(Ω) ↪ L²(Ω)` and the Dirichlet form this is the solution of the heat equation
with data in `L²(Ω)`.

The bounds, uniqueness and reciprocity hold for every such `ι` and `a`, under the sign, symmetry
and injectivity conditions that each of them states. In particular `a` may have a kernel, as the
Neumann form has. Existence and the differentiability of `u'` are proved for a compact form pair on
a Hilbert space `V`: its form is coercive after a shift `a + α ⟪ι ·, ι ·⟫`, and `e^{-αt} u(t)`
solves the shifted equation (`TauCeti.PDE.IsStrongSolution.exp_smul`). No sign of `a` is needed.

## Main results

* `TauCeti.PDE.exists_isStrongSolution_tendsto`: existence for every initial value in `H`.
* `TauCeti.PDE.IsStrongSolution.eqOn_of_tendsto`: uniqueness.
* `TauCeti.PDE.IsStrongSolution.restart`: a restart at `τ > 0` has initial value `ι u(τ)`.
* `TauCeti.PDE.IsStrongSolution.norm_inclusion_le_exp_mul`: `‖ι u(t)‖ ≤ e^{-λt} ‖v‖` when
  `λ ‖ι z‖² ≤ a(z, z)`, with contractivity `TauCeti.PDE.IsStrongSolution.norm_inclusion_le` as the
  case `λ = 0`.
* `TauCeti.PDE.IsStrongSolution.apply_self_le`: the energy is at most `‖v‖² / (2t)`.
* `TauCeti.PDE.IsStrongSolution.norm_inclusion_deriv_le`: `‖ι u'(t)‖ ≤ ‖v‖ / t`.
* `TauCeti.PDE.IsStrongSolution.inner_inclusion_eq`: the evolution is symmetric in `H`.
* `TauCeti.PDE.IsStrongSolution.deriv`: the time derivative is again a strong solution.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Lemma 3.2, pp. 39–40.
-/

public section

open ContinuousLinearMap Filter Set
open scoped InnerProductSpace Topology

namespace TauCeti.PDE

/-! ### Restarts and exponential weights -/

section Seminormed

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {u : ℝ → V}

/-- **Restart.** A strong solution of the homogeneous equation at positive times, restarted at a
time `τ > 0`, is the strong solution with initial value `ι u(τ)`. -/
theorem IsStrongSolution.restart (hu : IsStrongSolution ι A 0 (Ioi 0) u) {τ : ℝ} (hτ : 0 < τ) :
    IsStrongSolution ι A 0 (Ioi 0) (fun s ↦ u (τ + s)) ∧
      Tendsto (ι ∘ fun s ↦ u (τ + s)) (𝓝[>] 0) (𝓝 (ι (u τ))) := by
  refine ⟨hu.comp_const_add τ (uniqueDiffOn_Ioi 0) fun s hs ↦ add_pos hτ hs, ?_⟩
  have hc : ContinuousAt (fun s ↦ u (τ + s)) 0 :=
    ContinuousAt.comp (g := u) (by simpa using
      (hu.differentiableOn.continuousOn.continuousAt (Ioi_mem_nhds hτ))) (by fun_prop)
  simpa [Function.comp_def, ContinuousAt] using
    ((ι.continuous.continuousAt.comp hc).tendsto.mono_left nhdsWithin_le_nhds)

/-- A solution of the homogeneous equation at positive times, restarted at `τ > 0`, solves the
semidiscrete problem with the whole space as trial space. -/
private theorem IsStrongSolution.restart_top (hu : IsStrongSolution ι A 0 (Ioi 0) u) {τ : ℝ}
    (hτ : 0 < τ) : IsSemidiscreteSolution ι A ⊤ 0 (fun s ↦ u (τ + s)) :=
  isSemidiscreteSolution_top_iff.2
    (hu.comp_const_add τ (uniqueDiffOn_Ici 0) fun _ hs ↦ add_pos_of_pos_of_nonneg hτ hs)

/-- The tested homogeneous equation at a positive time, solved for the time derivative. -/
private theorem IsStrongSolution.inner_deriv_eq (hu : IsStrongSolution ι A 0 (Ioi 0) u) {t : ℝ}
    (ht : 0 < t) (w : V) : ⟪ι (_root_.deriv u t), ι w⟫_ℝ = -A (u t) w := by
  have h := hu.equation t ht w
  rw [derivWithin_of_isOpen isOpen_Ioi ht, Pi.zero_apply, inner_zero_left] at h
  exact eq_neg_of_add_eq_zero_left h

/-- A strong solution on positive times is differentiable at every positive time. -/
private theorem IsStrongSolution.hasDerivAt (hu : IsStrongSolution ι A 0 (Ioi 0) u) {t : ℝ}
    (ht : 0 < t) : HasDerivAt u (_root_.deriv u t) t :=
  ((hu.differentiableOn t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt

end Seminormed

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} {u y : ℝ → V} {v w : H}

/-- **Exponential weights shift the form.** If `u` is a strong solution for the form `a` on a time
set with unique derivatives, then `e^{-αt} u(t)` is a strong solution for the shifted form
`a + α ⟪ι ·, ι ·⟫`, with the forcing multiplied by the same weight. -/
theorem IsStrongSolution.exp_smul {f : ℝ → H} {I : Set ℝ} (hu : IsStrongSolution ι A f I u)
    (hI : UniqueDiffOn ℝ I) (α : ℝ) :
    IsStrongSolution ι (shiftedForm ι A α) (fun t ↦ Real.exp (-(α * t)) • f t) I
      (fun t ↦ Real.exp (-(α * t)) • u t) := by
  have he (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (-(α * t))) (Real.exp (-(α * t)) * -α) t := by
    simpa using ((hasDerivAt_id t).const_mul α).neg.exp
  refine ⟨fun t ht ↦ (he t).differentiableAt.differentiableWithinAt.smul (hu.differentiableOn t ht),
    fun t ht z ↦ ?_⟩
  have hs : shiftedForm ι A α (u t) z = A (u t) z + α * ⟪ι (u t), ι z⟫_ℝ :=
    shiftedForm_apply ι A α (u t) z
  rw [derivWithin_fun_smul (he t).differentiableAt.differentiableWithinAt
    (hu.differentiableOn t ht), (he t).hasDerivWithinAt.derivWithin (hI t ht)]
  simp only [map_add, map_smul, smul_apply, smul_eq_mul, hs, inner_add_left,
    real_inner_smul_left, ← hu.equation t ht z]
  ring

/-! ### Bounds, uniqueness and reciprocity -/

/-- **Exponential bound.** If `λ ‖ι z‖² ≤ a(z, z)`, a strong solution of the homogeneous equation
at positive times with initial value `v` satisfies `‖ι u(t)‖ ≤ e^{-λt} ‖v‖`. The number `λ` may be
negative. -/
theorem IsStrongSolution.norm_inclusion_le_exp_mul (hu : IsStrongSolution ι A 0 (Ioi 0) u)
    {lam : ℝ} (hlam : ∀ z, lam * ‖ι z‖ ^ 2 ≤ A z z) (hv : Tendsto (ι ∘ u) (𝓝[>] 0) (𝓝 v))
    {t : ℝ} (ht : 0 < t) : ‖ι (u t)‖ ≤ Real.exp (-lam * t) * ‖v‖ := by
  -- Apply the stability of the restarted equation and let the restart time tend to zero.
  have hle : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ‖ι (u t)‖ ≤ Real.exp (-lam * (t - τ)) * ‖(ι ∘ u) τ‖ := by
    filter_upwards [Ioo_mem_nhdsGT ht] with τ hτ
    have h := (hu.restart_top hτ.1).enorm_le_exp_mul_add_lintegral (fun z _ ↦ hlam z)
      (sub_nonneg.2 hτ.2.le)
    simpa [← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))] using h
  refine ge_of_tendsto ?_ hle
  have hexp : Tendsto (fun τ ↦ Real.exp (-lam * (t - τ))) (𝓝[>] 0) (𝓝 (Real.exp (-lam * t))) := by
    have hc : Continuous fun τ ↦ Real.exp (-lam * (t - τ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hexp.mul hv.norm

/-- **Contractivity.** For a nonnegative form, a strong solution of the homogeneous equation at
positive times has pivot norm at most that of its initial value. -/
theorem IsStrongSolution.norm_inclusion_le (hu : IsStrongSolution ι A 0 (Ioi 0) u)
    (hpos : ∀ z, 0 ≤ A z z) (hv : Tendsto (ι ∘ u) (𝓝[>] 0) (𝓝 v)) {t : ℝ} (ht : 0 < t) :
    ‖ι (u t)‖ ≤ ‖v‖ := by
  simpa using hu.norm_inclusion_le_exp_mul (lam := 0) (by simpa using hpos) hv ht

/-- **Uniqueness.** Let the pivot map be injective and `λ ‖ι z‖² ≤ a(z, z)` for some real `λ`. Two
strong solutions of the homogeneous equation at positive times with the same initial value in the
pivot space agree at positive times. -/
theorem IsStrongSolution.eqOn_of_tendsto (hu : IsStrongSolution ι A 0 (Ioi 0) u)
    (hy : IsStrongSolution ι A 0 (Ioi 0) y) (hι : Function.Injective ι) {lam : ℝ}
    (hlam : ∀ z, lam * ‖ι z‖ ^ 2 ≤ A z z) (hv : Tendsto (ι ∘ u) (𝓝[>] 0) (𝓝 v))
    (hw : Tendsto (ι ∘ y) (𝓝[>] 0) (𝓝 v)) : EqOn u y (Ioi 0) := fun t ht ↦ by
  have hsub : IsStrongSolution ι A 0 (Ioi 0) (u - y) := by
    simpa only [sub_zero] using hu.sub hy
  have h := hsub.norm_inclusion_le_exp_mul hlam (v := 0)
    (by simpa only [sub_self, Function.comp_def, Pi.sub_apply, map_sub] using hv.sub hw) ht
  rw [norm_zero, mul_zero, norm_le_zero_iff, Pi.sub_apply, map_sub, sub_eq_zero] at h
  exact hι h

/-- **Reciprocity.** For a symmetric form the evolution of the homogeneous equation is symmetric in
the pivot space: if `u` and `y` start from `v` and `w`, then `⟪ι u(t), w⟫ = ⟪v, ι y(t)⟫`. -/
theorem IsStrongSolution.inner_inclusion_eq (hu : IsStrongSolution ι A 0 (Ioi 0) u)
    (hy : IsStrongSolution ι A 0 (Ioi 0) y) (hA : ∀ z z', A z z' = A z' z)
    (hv : Tendsto (ι ∘ u) (𝓝[>] 0) (𝓝 v)) (hw : Tendsto (ι ∘ y) (𝓝[>] 0) (𝓝 w)) {t : ℝ}
    (ht : 0 < t) : ⟪ι (u t), w⟫_ℝ = ⟪v, ι (y t)⟫_ℝ := by
  -- Reciprocity holds after a restart at `τ > 0`; let `τ` tend to zero.
  have heq : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ⟪ι (u (τ + t)), (ι ∘ y) τ⟫_ℝ = ⟪(ι ∘ u) τ, ι (y (τ + t))⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact inner_semidiscrete_eq_of_isPivotProjection (fun z _ z' _ ↦ hA z z')
      (hu.restart_top hτ) (hy.restart_top hτ) ⟨trivial, fun _ ↦ by simp⟩
      ⟨trivial, fun _ ↦ by simp⟩ ht.le
  have hshift {x : ℝ → V} (hx : IsStrongSolution ι A 0 (Ioi 0) x) :
      Tendsto (fun τ ↦ ι (x (τ + t))) (𝓝[>] 0) (𝓝 (ι (x t))) := by
    simpa only [Function.comp_def, add_comm t] using (hx.restart ht).2
  exact tendsto_nhds_unique_of_eventuallyEq ((hshift hu).inner hw) (hv.inner (hshift hy)) heq

/-! ### Smoothing -/

/-- For a nonnegative form the pivot norm of the time derivative does not increase, by
contractivity of the difference quotients. -/
private theorem IsStrongSolution.norm_inclusion_deriv_antitoneOn
    (hu : IsStrongSolution ι A 0 (Ioi 0) u) (hpos : ∀ z, 0 ≤ A z z) :
    AntitoneOn (fun t ↦ ‖ι (_root_.deriv u t)‖) (Ioi 0) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have hlim {r : ℝ} (hr : 0 < r) : Tendsto (fun δ ↦ ‖ι (δ⁻¹ • (u (r + δ) - u r))‖) (𝓝[>] 0)
      (𝓝 ‖ι (_root_.deriv u r)‖) :=
    ((ι.continuous.tendsto _).comp ((hu.hasDerivAt hr).tendsto_slope_zero_right)).norm
  refine le_of_tendsto_of_tendsto (hlim ht) (hlim hs) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  -- The difference of the solutions restarted at `s + δ` and at `s` is again a solution.
  obtain ⟨hy, hyv⟩ := hu.restart (add_pos hs hδ)
  obtain ⟨hz, hzv⟩ := hu.restart hs
  have hsub : IsStrongSolution ι A 0 (Ioi 0) ((fun r ↦ u (s + δ + r)) - fun r ↦ u (s + r)) := by
    simpa only [sub_zero] using hy.sub hz
  have h := hsub.norm_inclusion_le hpos (v := ι (u (s + δ)) - ι (u s))
    (by simpa only [Function.comp_def, Pi.sub_apply, map_sub] using hyv.sub hzv) (sub_pos.2 hst)
  have ht' : s + δ + (t - s) = t + δ := by ring
  simp only [Pi.sub_apply, ht', add_sub_cancel, ← map_sub] at h
  simp only [map_smul, norm_smul]
  gcongr

/-- If `F ≥ 0` has derivative `-2 G` on `[a, t]` and `G` is minimal at `t`, then
`2 (t - a) G(t) ≤ F(a)`. -/
private theorem two_mul_sub_mul_le {F G : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hF : ∀ r ∈ Icc a t, HasDerivAt F (-(2 * G r)) r) (hG : ∀ r ∈ Icc a t, G t ≤ G r)
    (h0 : 0 ≤ F t) : 2 * (t - a) * G t ≤ F a := by
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope F (fun r ↦ -(2 * G r)) hat
    (fun r hr ↦ (hF r hr).continuousAt.continuousWithinAt) fun r hr ↦ hF r (Ioo_subset_Icc_self hr)
  rw [eq_div_iff (sub_pos.2 hat).ne'] at hcs
  nlinarith only [hcs, h0, mul_le_mul_of_nonneg_left (hG c (Ioo_subset_Icc_self hc))
    (sub_pos.2 hat).le]

/-- The energy of a solution for a symmetric form has derivative `-2 ‖ι u'‖²`. -/
private theorem IsStrongSolution.hasDerivAt_apply_self (hu : IsStrongSolution ι A 0 (Ioi 0) u)
    (hA : ∀ z z', A z z' = A z' z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ A (u t) (u t)) (-(2 * ‖ι (_root_.deriv u t)‖ ^ 2)) t := by
  have hd := hu.hasDerivAt ht
  refine ((A.hasFDerivAt.comp_hasDerivAt t hd).clm_apply hd).congr_deriv ?_
  rw [Function.comp_apply, hA (_root_.deriv u t), ← real_inner_self_eq_norm_sq,
    hu.inner_deriv_eq ht]
  ring

/-- **Smoothing in the energy.** For a symmetric nonnegative form `a`, a strong solution of the
homogeneous equation with initial value `v` satisfies `a(u(t), u(t)) ≤ ‖v‖² / (2t)` for `t > 0`. -/
theorem IsStrongSolution.apply_self_le (hu : IsStrongSolution ι A 0 (Ioi 0) u)
    (hA : ∀ z z', A z z' = A z' z) (hpos : ∀ z, 0 ≤ A z z)
    (hv : Tendsto (ι ∘ u) (𝓝[>] 0) (𝓝 v)) {t : ℝ} (ht : 0 < t) :
    A (u t) (u t) ≤ ‖v‖ ^ 2 / (2 * t) := by
  have hanti : AntitoneOn (fun t ↦ A (u t) (u t)) (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun t ht ↦ (hu.hasDerivAt_apply_self hA ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hu.hasDerivAt_apply_self hA (interior_subset ht)).hasDerivWithinAt)
      fun t _ ↦ neg_nonpos.2 (by positivity)
  -- The squared pivot norm has derivative `-2 a(u, u)`.
  have hd (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun r ↦ ‖ι (u r)‖ ^ 2) (-(2 * A (u r) (u r))) r := by
    refine (ι.hasFDerivAt.comp_hasDerivAt r (hu.hasDerivAt hr)).norm_sq.congr_deriv ?_
    rw [Function.comp_apply, real_inner_comm, hu.inner_deriv_eq hr]
    ring
  have hle : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 2 * (t - τ) * A (u t) (u t) ≤ ‖v‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT ht] with τ hτ
    refine (two_mul_sub_mul_le hτ.2 (fun r hr ↦ hd r (hτ.1.trans_le hr.1))
      (fun r hr ↦ hanti (hτ.1.trans_le hr.1) ht hr.2) (sq_nonneg _)).trans ?_
    gcongr
    exact hu.norm_inclusion_le hpos hv hτ.1
  have hc : Continuous fun τ ↦ 2 * (t - τ) * A (u t) (u t) := by fun_prop
  have h := le_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) hle
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

/-- **Smoothing of the time derivative.** For a symmetric nonnegative form, the derivative of a
strong solution of the homogeneous equation with initial value `v` has pivot norm at most `‖v‖ / t`
at time `t > 0`. -/
theorem IsStrongSolution.norm_inclusion_deriv_le (hu : IsStrongSolution ι A 0 (Ioi 0) u)
    (hA : ∀ z z', A z z' = A z' z) (hpos : ∀ z, 0 ≤ A z z)
    (hv : Tendsto (ι ∘ u) (𝓝[>] 0) (𝓝 v)) {t : ℝ} (ht : 0 < t) :
    ‖ι (_root_.deriv u t)‖ ≤ ‖v‖ / t := by
  have ht2 : 0 < t / 2 := half_pos ht
  have h := two_mul_sub_mul_le (half_lt_self ht)
    (fun r hr ↦ hu.hasDerivAt_apply_self hA (ht2.trans_le hr.1))
    (fun r hr ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hu.norm_inclusion_deriv_antitoneOn hpos (ht2.trans_le hr.1) ht hr.2) 2) (hpos _)
  have h' := h.trans (hu.apply_self_le hA hpos hv ht2)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [div_pow, le_div_iff₀ (by positivity)]
  rw [mul_div_cancel₀ _ two_ne_zero, le_div_iff₀ ht] at h'
  linarith only [h']

/-- A strong solution of the homogeneous equation whose derivative is differentiable may be
differentiated in time. -/
private theorem IsStrongSolution.deriv_of_differentiableOn
    (hu : IsStrongSolution ι A 0 (Ioi 0) u) (hd : DifferentiableOn ℝ (_root_.deriv u) (Ioi 0)) :
    IsStrongSolution ι A 0 (Ioi 0) (_root_.deriv u) := by
  refine ⟨hd, fun t ht z ↦ ?_⟩
  have hd2 := ((hd t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  -- Differentiate the tested equation of `u` in time.
  have h0 : (fun s ↦ ⟪ι (_root_.deriv u s), ι z⟫_ℝ) =ᶠ[𝓝 t] fun s ↦ -A (u s) z :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hu.inner_deriv_eq hs z
  have h1 := HasDerivAt.inner ℝ (ι.hasFDerivAt.comp_hasDerivAt t hd2) (hasDerivAt_const t (ι z))
  have h2 := ((A.flip z).hasFDerivAt.comp_hasDerivAt t (hu.hasDerivAt ht)).neg
  have h := h1.unique (h2.congr_of_eventuallyEq h0)
  rw [derivWithin_of_isOpen isOpen_Ioi ht]
  simp only [Function.comp_apply, inner_zero_right, zero_add, flip_apply] at h
  rw [h, neg_add_cancel, Pi.zero_apply, inner_zero_left]

/-! ### Compact form pairs -/

section CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : CompactFormPair ℝ V H}
  {U : H →L[ℝ] V} {u : ℝ → V} {v : H}

/-- Over `ℝ` a strong solution weighted by `e^{-αt}` solves the homogeneous equation of the shifted
pair. -/
private theorem IsStrongSolution.exp_smul_shift {I : Set ℝ}
    (hu : IsStrongSolution P.inclusion P.form 0 I u) (hI : UniqueDiffOn ℝ I) (α : ℝ) :
    IsStrongSolution (P.shift α).inclusion (P.shift α).form 0 I
      (fun t ↦ Real.exp (-(α * t)) • u t) := by
  simpa only [CompactFormPair.shift_inclusion, CompactFormPair.shift_form, Pi.zero_apply,
    smul_zero, ← Pi.zero_def] using hu.exp_smul hI α

variable [CompleteSpace H]

/-- Existence for a nonnegative form with a solution map on the whole space. -/
private theorem exists_isStrongSolution_tendsto_of_isSolutionMap (hU : P.IsSolutionMap ⊤ U)
    (hpos : ∀ z, 0 ≤ P.energy z) (v : H) :
    ∃ u : ℝ → V, IsStrongSolution P.inclusion P.form 0 (Ioi 0) u ∧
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

/-- Differentiability of the time derivative for a nonnegative form with a solution map on the
whole space: the solution is `-U x'` for its pivot curve `x`, which is smooth. -/
private theorem IsStrongSolution.differentiableAt_deriv_of_isSolutionMap
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u) (hU : P.IsSolutionMap ⊤ U)
    (hpos : ∀ z, 0 ≤ P.energy z) (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v)) {t : ℝ}
    (ht : 0 < t) : DifferentiableAt ℝ (deriv u) t := by
  obtain ⟨hc, hd, he⟩ := hu.continuousOn_and_apply_deriv_add_eq hU hv
  set x := Function.update (P.inclusion ∘ u) 0 v
  simp only [Pi.zero_apply, map_zero] at he
  have hs (n : ℕ) {s : ℝ} (hs : 0 < s) : HasDerivAt (iteratedDeriv n x)
      (iteratedDeriv (n + 1) x s) s := by
    rw [iteratedDeriv_succ]
    exact (differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
      (P.isCompactOperator.comp_clm U) (hU.isPositive_inclusion_comp fun z _ ↦ hpos z) hc hd he n
        hs).1.hasDerivAt
  have hux (s : ℝ) (h0 : 0 < s) : u s = -U (iteratedDeriv 1 x s) := P.injective (by
    have h : x s = P.inclusion (u s) := Function.update_of_ne h0.ne' _ _
    simpa [iteratedDeriv_one, h] using eq_neg_of_add_eq_zero_right (he s h0))
  have hu' (s : ℝ) (h0 : 0 < s) : deriv u s = -U (iteratedDeriv 2 x s) :=
    ((U.hasFDerivAt.comp_hasDerivAt s (hs 1 h0)).neg.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h0) hux)).deriv
  exact ((U.hasFDerivAt.comp_hasDerivAt t (hs 2 ht)).neg.congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds ht) hu')).differentiableAt

variable [CompleteSpace V]

omit [CompleteSpace H] in
/-- On a Hilbert space every compact form pair has a nonnegative shift with a solution map on the
whole space. -/
private theorem exists_shift_isSolutionMap (P : CompactFormPair ℝ V H) :
    ∃ (α : ℝ) (U : H →L[ℝ] V), (P.shift α).IsSolutionMap ⊤ U ∧ ∀ z, 0 ≤ (P.shift α).energy z := by
  obtain ⟨α, hα⟩ := P.exists_shift_coercive
  obtain ⟨c, hc, hcoer⟩ := hα α le_rfl
  obtain ⟨U, hU, -⟩ := (P.shift α).existsUnique_isSolutionMap hc (L := ⊤)
    (fun z _ ↦ hcoer z) isClosed_univ
  exact ⟨α, U, hU, fun z ↦ le_trans (by positivity) (hcoer z)⟩

/-- **Existence.** For a compact form pair on a Hilbert space, every `v` in the pivot space is the
initial value of a strong solution of the homogeneous equation at positive times. The form need not
be nonnegative. -/
theorem exists_isStrongSolution_tendsto (P : CompactFormPair ℝ V H) (v : H) :
    ∃ u : ℝ → V, IsStrongSolution P.inclusion P.form 0 (Ioi 0) u ∧
      Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨α, U, hU, hpos⟩ := exists_shift_isSolutionMap P
  obtain ⟨y, hy, hyv⟩ := exists_isStrongSolution_tendsto_of_isSolutionMap hU hpos v
  -- Undo the shift with the weight `e^{αt}`.
  refine ⟨fun t ↦ Real.exp (-(-α * t)) • y t,
    by simpa using hy.exp_smul_shift (uniqueDiffOn_Ioi 0) (-α), ?_⟩
  have hexp : Tendsto (fun t ↦ Real.exp (-(-α * t))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun t ↦ Real.exp (-(-α * t)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def] using hexp.smul hyv

/-- **The time derivative of a strong solution of the homogeneous equation is again a strong
solution** at positive times, for a compact form pair on a Hilbert space. No initial value is
needed, so this can be iterated. -/
theorem IsStrongSolution.deriv (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u) :
    IsStrongSolution P.inclusion P.form 0 (Ioi 0) (deriv u) := by
  refine hu.deriv_of_differentiableOn fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨α, U, hU, hpos⟩ := exists_shift_isSolutionMap P
  -- The weight `e^{-αs}` makes the form coercive; a restart at `t / 2` supplies an initial value.
  set y : ℝ → V := fun s ↦ Real.exp (-(α * s)) • u s
  have hy := hu.exp_smul_shift (uniqueDiffOn_Ioi 0) α
  have ht2 : 0 < t / 2 := half_pos ht
  obtain ⟨hz, hzv⟩ := hy.restart ht2
  have hdy : DifferentiableAt ℝ (_root_.deriv y) t := by
    have h : DifferentiableAt ℝ (_root_.deriv fun s ↦ y (t / 2 + s)) (t / 2) :=
      hz.differentiableAt_deriv_of_isSolutionMap hU hpos hzv ht2
    rwa [funext (deriv_comp_const_add y (t / 2)), differentiableAt_comp_add_left, add_halves] at h
  have he (s : ℝ) : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * s) * α) s := by
    simpa using ((hasDerivAt_id s).const_mul α).exp
  have huy : u = fun s ↦ Real.exp (α * s) • y s := by
    ext s
    simp [y, smul_smul, ← Real.exp_add]
  -- Undo the weight in the derivative.
  have hdu : _root_.deriv u =ᶠ[𝓝 t]
      fun s ↦ Real.exp (α * s) • _root_.deriv y s + (Real.exp (α * s) * α) • y s :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      rw [huy]
      exact ((he s).smul (hy.hasDerivAt hs)).deriv
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hdu
  exact ((he t).differentiableAt.smul hdy).add
    (((he t).differentiableAt.mul_const α).smul (hy.hasDerivAt ht).differentiableAt)

end CompactFormPair

end TauCeti.PDE
