/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Resolvent

/-!
# The critical manifold of a singularly perturbed system

For the singularly perturbed system `x' = f (x, y, ε)`, `ε y' = g (x, y, ε)` the reduced problem
at `ε = 0` lives on the *critical manifold*, the graph of a root `y = h x` of the fast equation,
`g (x, h x, 0) = 0`. Its linearization in the fast direction is the *fast Jacobian*
`B x = ∂_y g (x, h x, 0)` (`TauCeti.fastJacobian`): the layer problem `Y' = g (x, Y, 0)` linearized
at its equilibrium `h x`. The theory of the system (Tikhonov's theorem, slow manifolds) assumes
that every `B x` is stable, `exp (s B x) → 0` as `s → ∞`.

This file proves the regularity of the critical manifold. A root `h` that is merely continuous is
automatically as smooth as `g` wherever `B x` is invertible: near each point it coincides with the
branch given by the implicit function theorem, so it is `C^n` when `g` is, with derivative
`Dh x = -(B x)⁻¹ ∘ ∂_x g (x, h x, 0)`. A stable `B x` is invertible, so this applies under the
stability hypothesis; a decay bound `‖exp (s B x)‖ ≤ C e^{-γ s}` moreover gives `‖(B x)⁻¹‖ ≤ C / γ`
and hence `‖Dh x‖ ≤ (C / γ) ‖∂_x g (x, h x, 0)‖`. The fast Jacobian of `C¹` data along a continuous
root is continuous, which is what uniform decay estimates on compact sets of slow states need.

## Main definitions

* `TauCeti.fastJacobian g h x`: the derivative of `y ↦ g (x, y, 0)` at `h x`.

## Main results

* `TauCeti.continuousOn_fastJacobian`: the fast Jacobian of `C¹` data along a continuous root is
  continuous.
* `TauCeti.hasStrictFDerivAt_of_isInvertible_fastJacobian`: a root continuous at `x₀`, with
  invertible fast Jacobian there, has the derivative `-(B x₀)⁻¹ ∘ ∂_x g (x₀, h x₀, 0)` at `x₀` when
  `g` is strictly differentiable.
* `TauCeti.contDiffWithinAt_of_isInvertible_fastJacobian`,
  `TauCeti.contDiffAt_of_isInvertible_fastJacobian`: such a root is `C^n` at `x₀` when `g` is.
* `TauCeti.contDiffOn_of_isInvertible_fastJacobian`,
  `TauCeti.contDiffOn_of_tendsto_exp_smul_fastJacobian`: the same on a set, with invertible or
  stable fast Jacobians.
* `TauCeti.norm_fderiv_le_of_norm_exp_smul_fastJacobian_le`: the derivative bound
  `‖Dh x₀‖ ≤ (C / γ) ‖∂_x g (x₀, h x₀, 0)‖`.

## References

* F. Verhulst, *Methods and Applications of Singular Perturbations*, Texts in Applied Mathematics
  50, Springer, 2005, §8.2.
* E. Shchepakina, V. Sobolev and M. P. Mortell, *Singular Perturbations: Introduction to System
  Order Reduction Methods with Applications*, Lecture Notes in Mathematics 2114, Springer, 2014,
  §2.1, condition (I).
-/

public section

noncomputable section

open Filter NormedSpace Set Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The fast Jacobian `B x = ∂_y g (x, h x, 0)` of the system `x' = f (x, y, ε)`,
`ε y' = g (x, y, ε)` along `y = h x`: the derivative of `y ↦ g (x, y, 0)` at `h x`. When `h` is a
critical manifold, `g (x, h x, 0) = 0`, it is the linearization of the layer problem
`Y' = g (x, Y, 0)` at its equilibrium `h x`. -/
def fastJacobian (g : E × F × ℝ → F) (h : E → F) (x : E) : F →L[ℝ] F :=
  fderiv ℝ (fun y ↦ g (x, y, 0)) (h x)

theorem fastJacobian_def (g : E × F × ℝ → F) (h : E → F) (x : E) :
    fastJacobian g h x = fderiv ℝ (fun y ↦ g (x, y, 0)) (h x) :=
  (rfl)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g` is differentiable at `(x, h x, 0)`, its fast Jacobian is the restriction of its
derivative there to the fast direction. -/
theorem fastJacobian_eq_fderiv_comp {g : E × F × ℝ → F} {h : E → F} {x : E}
    (hg : DifferentiableAt ℝ g (x, h x, 0)) :
    fastJacobian g h x =
      fderiv ℝ g (x, h x, 0) ∘L ContinuousLinearMap.inr ℝ E (F × ℝ) ∘L
        ContinuousLinearMap.inl ℝ F ℝ := by
  have hin : HasFDerivAt (fun y : F ↦ (x, y, (0 : ℝ)))
      (ContinuousLinearMap.inr ℝ E (F × ℝ) ∘L ContinuousLinearMap.inl ℝ F ℝ) (h x) :=
    ((hasFDerivAt_const x (h x)).prodMk ((hasFDerivAt_id (h x)).prodMk
      (hasFDerivAt_const (0 : ℝ) (h x)))).congr_fderiv (by ext <;> simp)
  exact (hg.hasFDerivAt.comp (h x) hin).fderiv

/-- The fast Jacobian of `C¹` data along a continuous `h` is continuous. -/
theorem continuousOn_fastJacobian {g : E × F × ℝ → F} {h : E → F} {s : Set E}
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g (x, h x, 0)) (hh : ContinuousOn h s) :
    ContinuousOn (fastJacobian g h) s := by
  intro x hx
  have hp : ContinuousWithinAt (fun x' ↦ (x', h x', (0 : ℝ))) s x :=
    continuousWithinAt_id.prodMk ((hh x hx).prodMk continuousWithinAt_const)
  have hfd : ContinuousWithinAt (fun x' ↦ fderiv ℝ g (x', h x', 0)) s x :=
    ContinuousAt.comp_continuousWithinAt (g := fderiv ℝ g)
      ((hg x hx).fderiv_right (m := 0) le_rfl).continuousAt hp
  refine (hfd.clm_comp (continuousWithinAt_const (b := ContinuousLinearMap.inr ℝ E (F × ℝ) ∘L
    ContinuousLinearMap.inl ℝ F ℝ))).congr (fun x' hx' ↦ ?_) ?_
  · exact fastJacobian_eq_fderiv_comp ((hg x' hx').differentiableAt one_ne_zero)
  · exact fastJacobian_eq_fderiv_comp ((hg x hx).differentiableAt one_ne_zero)

section Regularity

variable {g : E × F × ℝ → F} {h : E → F} {x₀ : E}

/-- The partial derivatives at `(x₀, h x₀)` of `(x, y) ↦ g (x, y, 0)` are the fast Jacobian and
`∂_x g (x₀, h x₀, 0)`. -/
private theorem comp_inr_eq_fastJacobian {G' : E × F →L[ℝ] F}
    (hG : HasFDerivAt (fun p : E × F ↦ g (p.1, p.2, 0)) G' (x₀, h x₀)) :
    G' ∘L .inr ℝ E F = fastJacobian g h x₀ ∧
      G' ∘L .inl ℝ E F = fderiv ℝ (fun x ↦ g (x, h x₀, 0)) x₀ :=
  ⟨((hG.comp (h x₀) (hasFDerivAt_prodMk_right x₀ (h x₀))).fderiv).symm,
    ((hG.comp x₀ (hasFDerivAt_prodMk_left x₀ (h x₀))).fderiv).symm⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Along a filter `l ≤ 𝓝 x₀` on which `h` tends to `h x₀` and solves `g (x, h x, 0) = 0`, the root
`h` agrees with any `ψ` whose graph contains all zeros of `g (·, ·, 0)` near `(x₀, h x₀)`. -/
private theorem eventuallyEq_of_eventually_iff {ψ : E → F} {l : Filter E} (hl : l ≤ 𝓝 x₀)
    (hh : Tendsto h l (𝓝 (h x₀))) (hroot : ∀ᶠ x in l, g (x, h x, 0) = 0)
    (hroot₀ : g (x₀, h x₀, 0) = 0)
    (hiff : ∀ᶠ v in 𝓝 (x₀, h x₀), g (v.1, v.2, 0) = g (x₀, h x₀, 0) ↔ ψ v.1 = v.2) :
    h =ᶠ[l] ψ := by
  filter_upwards [hroot, ((tendsto_id.mono_left hl).prodMk_nhds hh).eventually hiff]
    with x hx hx'
  exact (hx'.1 (hx.trans hroot₀.symm)).symm

variable [CompleteSpace E] [CompleteSpace F]

/-- **The derivative of the critical manifold.** Let `h` be continuous at `x₀` with
`g (x, h x, 0) = 0` for `x` near `x₀`, and let the fast Jacobian `B x₀` be invertible. If `g` is
strictly differentiable at `(x₀, h x₀, 0)`, then so is `h` at `x₀`, with derivative
`-(B x₀)⁻¹ ∘ ∂_x g (x₀, h x₀, 0)`. -/
theorem hasStrictFDerivAt_of_isInvertible_fastJacobian {g' : E × F × ℝ →L[ℝ] F}
    (hg : HasStrictFDerivAt g g' (x₀, h x₀, 0)) (hh : ContinuousAt h x₀)
    (hroot : ∀ᶠ x in 𝓝 x₀, g (x, h x, 0) = 0) (hB : (fastJacobian g h x₀).IsInvertible) :
    HasStrictFDerivAt h
      (-(fastJacobian g h x₀).inverse ∘L fderiv ℝ (fun x ↦ g (x, h x₀, 0)) x₀) x₀ := by
  have hG : HasStrictFDerivAt (fun p : E × F ↦ g (p.1, p.2, 0)) _ (x₀, h x₀) :=
    hg.comp (x₀, h x₀)
      (hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_snd.prodMk (hasStrictFDerivAt_const _ _)))
  obtain ⟨hinr, hinl⟩ := comp_inr_eq_fastJacobian hG.hasFDerivAt
  have hinv := hinr ▸ hB
  have hψ := hG.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  rw [hinr, hinl] at hψ
  exact hψ.congr_of_eventuallyEq (eventuallyEq_of_eventually_iff le_rfl hh hroot
    hroot.self_of_nhds (hG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv)).symm

/-- **The critical manifold is as smooth as the fast equation.** Let `x₀ ∈ s`, let `h` be
continuous at `x₀` within `s` with `g (x, h x, 0) = 0` for `x ∈ s` near `x₀`, and let the fast
Jacobian at `x₀` be invertible. If `g` is `C^n` at `(x₀, h x₀, 0)` with `n ≠ 0`, then `h` is `C^n`
at `x₀` within `s`. -/
theorem contDiffWithinAt_of_isInvertible_fastJacobian {n : ℕ∞ω} {s : Set E}
    (hg : ContDiffAt ℝ n g (x₀, h x₀, 0)) (hn : n ≠ 0) (hx₀ : x₀ ∈ s)
    (hh : ContinuousWithinAt h s x₀) (hroot : ∀ᶠ x in 𝓝[s] x₀, g (x, h x, 0) = 0)
    (hB : (fastJacobian g h x₀).IsInvertible) : ContDiffWithinAt ℝ n h s x₀ := by
  have cdf : ContDiffAt ℝ n (fun p : E × F ↦ g (p.1, p.2, 0)) (x₀, h x₀) :=
    hg.comp (x₀, h x₀) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have hinv := (comp_inr_eq_fastJacobian (cdf.differentiableAt hn).hasFDerivAt).1 ▸ hB
  have hψ := eventuallyEq_of_eventually_iff nhdsWithin_le_nhds hh hroot
    (hroot.self_of_nhdsWithin hx₀) (cdf.eventually_apply_eq_iff_implicitFunction hn hinv)
  exact (cdf.contDiffAt_implicitFunction hn hinv).contDiffWithinAt.congr_of_eventuallyEq hψ
    (hψ.self_of_nhdsWithin hx₀)

/-- **The critical manifold is as smooth as the fast equation**, at a point. Let `h` be continuous
at `x₀` with `g (x, h x, 0) = 0` for `x` near `x₀`, and let the fast Jacobian at `x₀` be
invertible. If `g` is `C^n` at `(x₀, h x₀, 0)` with `n ≠ 0`, then `h` is `C^n` at `x₀`. -/
theorem contDiffAt_of_isInvertible_fastJacobian {n : ℕ∞ω} (hg : ContDiffAt ℝ n g (x₀, h x₀, 0))
    (hn : n ≠ 0) (hh : ContinuousAt h x₀) (hroot : ∀ᶠ x in 𝓝 x₀, g (x, h x, 0) = 0)
    (hB : (fastJacobian g h x₀).IsInvertible) : ContDiffAt ℝ n h x₀ := by
  rw [← contDiffWithinAt_univ]
  exact contDiffWithinAt_of_isInvertible_fastJacobian hg hn (mem_univ x₀)
    hh.continuousWithinAt (by rwa [nhdsWithin_univ]) hB

/-- **A bound on the derivative of the critical manifold.** If moreover the fast Jacobian decays,
`‖exp (s B x₀)‖ ≤ C e^{-γ s}` for `s ≥ 0` with `γ > 0`, then
`‖Dh x₀‖ ≤ (C / γ) ‖∂_x g (x₀, h x₀, 0)‖`. -/
theorem norm_fderiv_le_of_norm_exp_smul_fastJacobian_le {g' : E × F × ℝ →L[ℝ] F}
    (hg : HasStrictFDerivAt g g' (x₀, h x₀, 0)) (hh : ContinuousAt h x₀)
    (hroot : ∀ᶠ x in 𝓝 x₀, g (x, h x, 0) = 0) {C γ : ℝ} (hγ : 0 < γ)
    (hexp : ∀ s : ℝ, 0 ≤ s → ‖exp (s • fastJacobian g h x₀)‖ ≤ C * Real.exp (-γ * s)) :
    ‖fderiv ℝ h x₀‖ ≤ C / γ * ‖fderiv ℝ (fun x ↦ g (x, h x₀, 0)) x₀‖ := by
  have hB := ContinuousLinearMap.isInvertible_of_norm_exp_smul_le hγ hexp
  rw [(hasStrictFDerivAt_of_isInvertible_fastJacobian hg hh hroot hB).hasFDerivAt.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le (-(fastJacobian g h x₀).inverse) _).trans ?_
  rw [norm_neg]
  gcongr
  exact ContinuousLinearMap.norm_inverse_le_of_norm_exp_smul_le hγ hexp

/-- **The critical manifold on a set.** A continuous root `h` of `g (·, ·, 0)` on a set `U`,
with invertible fast Jacobians there, is `C^n` on `U` when `g` is `C^n` at the points
`(x, h x, 0)` with `x ∈ U`. -/
theorem contDiffOn_of_isInvertible_fastJacobian {n : ℕ∞ω} {U : Set E}
    (hg : ∀ x ∈ U, ContDiffAt ℝ n g (x, h x, 0)) (hh : ContinuousOn h U)
    (hroot : ∀ x ∈ U, g (x, h x, 0) = 0) (hB : ∀ x ∈ U, (fastJacobian g h x).IsInvertible) :
    ContDiffOn ℝ n h U := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact contDiffOn_zero.2 hh
  exact fun x hx ↦ contDiffWithinAt_of_isInvertible_fastJacobian (hg x hx) hn hx (hh x hx)
    (eventually_mem_nhdsWithin.mono hroot) (hB x hx)

/-- **The critical manifold of a stable fast subsystem.** A continuous root `h` of `g (·, ·, 0)`
on a set `U`, along which every fast Jacobian is stable, `exp (s B x) → 0` as `s → ∞`, is
`C^n` on `U` when `g` is `C^n` at the points `(x, h x, 0)` with `x ∈ U`. -/
theorem contDiffOn_of_tendsto_exp_smul_fastJacobian {n : ℕ∞ω} {U : Set E}
    (hg : ∀ x ∈ U, ContDiffAt ℝ n g (x, h x, 0)) (hh : ContinuousOn h U)
    (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun s : ℝ ↦ exp (s • fastJacobian g h x)) atTop (𝓝 0)) :
    ContDiffOn ℝ n h U :=
  contDiffOn_of_isInvertible_fastJacobian hg hh hroot fun x hx ↦
    ContinuousLinearMap.isInvertible_of_tendsto_exp_smul (hstab x hx)

end Regularity

end TauCeti
