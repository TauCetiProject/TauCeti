/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Compact
import TauCeti.Analysis.Calculus.JointImplicitFunction
import TauCeti.Analysis.Semigroups.BoundedGenerator.Resolvent
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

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

* `HasFDerivAt.fastJacobian_eq`, `HasFDerivAt.fastJacobian_eq_comp`: the fast Jacobian computed
  from a known derivative of `y ↦ g (x, y, 0)` or of `g`.
* `DifferentiableAt.hasFDerivAt_fastJacobian`: for differentiable `g` the fast Jacobian is the
  derivative of `y ↦ g (x, y, 0)` at `h x`.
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

/-- If `y ↦ g (x, y, 0)` has derivative `B` at `h x`, then `B` is the fast Jacobian at `x`. -/
theorem _root_.HasFDerivAt.fastJacobian_eq {g : E × F × ℝ → F} {h : E → F} {x : E}
    {B : F →L[ℝ] F} (hB : HasFDerivAt (fun y ↦ g (x, y, 0)) B (h x)) :
    fastJacobian g h x = B :=
  hB.fderiv

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g` has derivative `g'` at `(x, h x, 0)`, its fast Jacobian at `x` is the restriction of
`g'` to the fast direction. -/
theorem _root_.HasFDerivAt.fastJacobian_eq_comp {g : E × F × ℝ → F} {h : E → F} {x : E}
    {g' : E × F × ℝ →L[ℝ] F} (hg : HasFDerivAt g g' (x, h x, 0)) :
    fastJacobian g h x =
      g' ∘L ContinuousLinearMap.inr ℝ E (F × ℝ) ∘L ContinuousLinearMap.inl ℝ F ℝ :=
  (hg.comp (h x) ((hasFDerivAt_prodMk_right x (h x, (0 : ℝ))).comp (h x)
    (hasFDerivAt_prodMk_left (h x) (0 : ℝ)))).fastJacobian_eq

/-- If `g` is differentiable at `(x, h x, 0)`, its fast Jacobian is the restriction of its
derivative there to the fast direction. -/
theorem fastJacobian_eq_fderiv_comp {g : E × F × ℝ → F} {h : E → F} {x : E}
    (hg : DifferentiableAt ℝ g (x, h x, 0)) :
    fastJacobian g h x =
      fderiv ℝ g (x, h x, 0) ∘L ContinuousLinearMap.inr ℝ E (F × ℝ) ∘L
        ContinuousLinearMap.inl ℝ F ℝ :=
  hg.hasFDerivAt.fastJacobian_eq_comp

/-- If `g` is differentiable at `(x, h x, 0)`, then `y ↦ g (x, y, 0)` has the fast Jacobian as its
derivative at `h x`. -/
theorem _root_.DifferentiableAt.hasFDerivAt_fastJacobian {g : E × F × ℝ → F} {h : E → F} {x : E}
    (hg : DifferentiableAt ℝ g (x, h x, 0)) :
    HasFDerivAt (fun y ↦ g (x, y, 0)) (fastJacobian g h x) (h x) := by
  rw [fastJacobian_def]
  have h1 : DifferentiableAt ℝ (fun y : F ↦ (x, y, (0 : ℝ))) (h x) := by fun_prop
  exact (hg.comp (h x) h1).hasFDerivAt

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

open Metric in
/-- For a C² fast field, the fast Jacobian is Lipschitz along a Lipschitz curve in the graph. -/
theorem exists_norm_fastJacobian_sub_le {g : E × F × ℝ → F} {h : E → F} {x₀ : ℝ → E} {a b : ℝ}
    (hg : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 g (x₀ t, h (x₀ t), 0)) {N : ℝ}
    (hP : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖((x₀ t, h (x₀ t), 0) : E × F × ℝ) - (x₀ s, h (x₀ s), 0)‖ ≤ N * |t - s|) :
    ∃ q : ℝ, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b,
      ‖fastJacobian g h (x₀ t) - fastJacobian g h (x₀ t')‖ ≤ q * |t - t'| := by
  have hPc := (LipschitzOnWith.of_dist_le' (s := Icc a b) (K := N)
      (f := fun t ↦ (x₀ t, h (x₀ t), (0 : ℝ)))
      fun t ht a ha ↦ by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hP a ha t ht).continuousOn
  obtain ⟨K, δ, -, hK⟩ :=
    (isCompact_Icc.image_of_continuousOn hPc).exists_lipschitzOnWith_cthickening
    (f := fderiv ℝ g)
    (forall_mem_image.2 fun t ht ↦
      ((hg t ht).fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith)
  let J := ContinuousLinearMap.inr ℝ E (F × ℝ) ∘L ContinuousLinearMap.inl ℝ F ℝ
  have hmem (t : ℝ) (ht : t ∈ Icc a b) := self_subset_cthickening (δ := δ) _
    (mem_image_of_mem (fun t ↦ ((x₀ t, h (x₀ t), 0) : E × F × ℝ)) ht)
  refine ⟨K * N * ‖J‖, fun t ht t' ht' ↦ ?_⟩
  rw [fastJacobian_eq_fderiv_comp ((hg t ht).differentiableAt two_ne_zero),
    fastJacobian_eq_fderiv_comp ((hg t' ht').differentiableAt two_ne_zero),
    ← ContinuousLinearMap.sub_comp]
  calc _ ≤ K * (N * |t - t'|) * ‖J‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        gcongr
        exact (hK.norm_sub_le (hmem t ht) (hmem t' ht')).trans (by gcongr; exact hP t' ht' t ht))
    _ = _ := by ring

open Metric in
/-- Uniform two-point linearization near a compact part of the critical graph. The error
coefficient for the fast displacement can be made arbitrarily small while the coefficient
for the slow and parameter displacements stays fixed. -/
theorem exists_norm_sub_fastJacobian_le {ι : Type*} {s : Set ι} {x₀ : ι → E}
    {g : E × F × ℝ → F} {h : E → F}
    (hg : ∀ t ∈ s, ContDiffAt ℝ 1 g (x₀ t, h (x₀ t), 0))
    (hQ : IsCompact ((fun t ↦ (x₀ t, h (x₀ t), (0 : ℝ))) '' s)) :
    ∃ G ≥ (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t ∈ s,
      ContinuousOn g (ball (x₀ t, h (x₀ t), 0) δ) ∧
      ∀ p ∈ ball (x₀ t, h (x₀ t), 0) δ, ∀ q ∈ ball (x₀ t, h (x₀ t), 0) δ,
        ‖g p - g q - fastJacobian g h (x₀ t) (p.2.1 - q.2.1)‖ ≤
          η * ‖p.2.1 - q.2.1‖ + G * (‖p.1 - q.1‖ + ‖p.2.2 - q.2.2‖) := by
  have hQg : ∀ x ∈ (fun t ↦ ((x₀ t, h (x₀ t), 0) : E × F × ℝ)) '' s, ContDiffAt ℝ 1 g x :=
    forall_mem_image.2 hg
  obtain ⟨G₁, hG₁⟩ := hQ.exists_bound_of_continuousOn (f := fderiv ℝ g) fun x hx ↦
    ((hQg x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  refine ⟨1 + |G₁|, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, happ⟩ := hQ.exists_approximatesLinearOn_ball
    (fun x hx ↦ (hQg x hx).hasStrictFDerivAt_fderiv one_ne_zero)
    (c := min 1 η.toNNReal) (lt_min one_pos (Real.toNNReal_pos.2 hη))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hmem := mem_image_of_mem (fun t ↦ ((x₀ t, h (x₀ t), 0) : E × F × ℝ)) ht
  refine ⟨(happ _ hmem).continuousOn, fun p hp q hq ↦ ?_⟩
  let u := p.1 - q.1
  let v := p.2.1 - q.2.1
  let ε := p.2.2 - q.2.2
  have huε : ‖((u, 0, ε) : E × F × ℝ)‖ ≤ ‖u‖ + ‖ε‖ := by
    simp [Prod.norm_def, max_le_iff]
  have hJ : fastJacobian g h (x₀ t) v = fderiv ℝ g (x₀ t, h (x₀ t), 0) (0, v, 0) := by
    simp [fastJacobian_eq_fderiv_comp ((hg t ht).differentiableAt one_ne_zero)]
  have hdiff : p - q = (u, 0, ε) + (0, v, 0) := by ext <;> simp [u, v, ε]
  have h1 := happ _ hmem p hp q hq
  rw [hdiff, map_add, ← hJ] at h1
  have h2 : ‖fderiv ℝ g (x₀ t, h (x₀ t), 0) (u, 0, ε)‖ ≤ |G₁| * (‖u‖ + ‖ε‖) :=
    ContinuousLinearMap.le_of_opNorm_le_of_le _ ((hG₁ _ hmem).trans (le_abs_self _)) huε
  have h3 : ‖((u, 0, ε) : E × F × ℝ) + (0, v, 0)‖ ≤ ‖u‖ + ‖ε‖ + ‖v‖ :=
    (norm_add_le _ _).trans (add_le_add huε (by simp [Prod.norm_def]))
  have hc1 : ((min 1 η.toNNReal : NNReal) : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
  have hcη : ((min 1 η.toNNReal : NNReal) : ℝ) ≤ η :=
    (NNReal.coe_le_coe.2 (min_le_right _ _)).trans_eq (Real.coe_toNNReal η hη.le)
  have hu0 : 0 ≤ ‖u‖ + ‖ε‖ := by positivity
  rw [← sub_sub, sub_right_comm] at h1
  calc _ ≤ (min 1 η.toNNReal : NNReal) * (‖u‖ + ‖ε‖ + ‖v‖) + |G₁| * (‖u‖ + ‖ε‖) :=
        (norm_le_norm_sub_add _ _).trans (add_le_add (h1.trans (by gcongr)) h2)
    _ ≤ (1 * (‖u‖ + ‖ε‖) + η * ‖v‖) + |G₁| * (‖u‖ + ‖ε‖) := by rw [mul_add]; gcongr
    _ = _ := by dsimp [u, v, ε]; ring

section Regularity

variable {g : E × F × ℝ → F} {h : E → F} {x₀ : E}

/-- The partial derivatives at `(x₀, h x₀)` of `(x, y) ↦ g (x, y, 0)` are the fast Jacobian and
`∂_x g (x₀, h x₀, 0)`. -/
private theorem comp_inr_eq_fastJacobian {G' : E × F →L[ℝ] F}
    (hG : HasFDerivAt (fun p : E × F ↦ g (p.1, p.2, 0)) G' (x₀, h x₀)) :
    G' ∘L .inr ℝ E F = fastJacobian g h x₀ ∧
      G' ∘L .inl ℝ E F = fderiv ℝ (fun x ↦ g (x, h x₀, 0)) x₀ :=
  ⟨(hG.comp (h x₀) (hasFDerivAt_prodMk_right x₀ (h x₀))).fastJacobian_eq.symm,
    ((hG.comp x₀ (hasFDerivAt_prodMk_left x₀ (h x₀))).fderiv).symm⟩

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
  have hψ := hG.hasStrictFDerivAt_of_continuousAt_of_apply_eq (hinr ▸ hB) hh
    (hroot.mono fun _ hx ↦ hx.trans hroot.self_of_nhds.symm)
  rwa [hinr, hinl] at hψ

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
  have dfu := cdf.hasStrictFDerivAt_fderiv hn
  exact dfu.contDiffWithinAt_of_continuousWithinAt_of_apply_eq
    ((comp_inr_eq_fastJacobian dfu.hasFDerivAt).1 ▸ hB) cdf hh
    (hroot.mono fun _ hx ↦ hx.trans (hroot.self_of_nhdsWithin hx₀).symm)

/-- **The critical manifold is as smooth as the fast equation**, at a point. Let `h` be continuous
at `x₀` with `g (x, h x, 0) = 0` for `x` near `x₀`, and let the fast Jacobian at `x₀` be
invertible. If `g` is `C^n` at `(x₀, h x₀, 0)` with `n ≠ 0`, then `h` is `C^n` at `x₀`. -/
theorem contDiffAt_of_isInvertible_fastJacobian {n : ℕ∞ω} (hg : ContDiffAt ℝ n g (x₀, h x₀, 0))
    (hn : n ≠ 0) (hh : ContinuousAt h x₀) (hroot : ∀ᶠ x in 𝓝 x₀, g (x, h x, 0) = 0)
    (hB : (fastJacobian g h x₀).IsInvertible) : ContDiffAt ℝ n h x₀ := by
  rw [← contDiffWithinAt_univ]
  exact contDiffWithinAt_of_isInvertible_fastJacobian hg hn (mem_univ x₀)
    hh.continuousWithinAt (by rwa [nhdsWithin_univ]) hB

/-- **A bound on the derivative of the critical manifold.** Let `g` be strictly differentiable at
`(x₀, h x₀, 0)`, let `h` be continuous at `x₀` with `g (x, h x, 0) = 0` for `x` near `x₀`, and let
the fast Jacobian decay, `‖exp (s B x₀)‖ ≤ C e^{-γ s}` for `s ≥ 0` with `γ > 0`. Then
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
