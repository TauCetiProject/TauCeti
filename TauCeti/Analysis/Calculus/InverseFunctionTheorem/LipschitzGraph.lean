/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic

/-!
# Lipschitz graphs in nonlinear coordinates

Let `f : A × B → E` be a map between Banach spaces which is strictly differentiable at the origin,
with derivative a linear isomorphism `P`. Near the origin `f` is a chart of `E`, and `P` gives the
affine chart `p ↦ f 0 + P p` which is tangent to it. This file shows that a set which is, near
`f 0`, the graph of a Lipschitz function `A → B` in the first chart is also the graph of a
Lipschitz function in the second. So the property of being a Lipschitz graph near a point, over a
given tangent direction and with some constant, does not depend on the choice of nonlinear
coordinates.

In the coordinates given by `P`, the graph of `g` is parametrized by
`γ(a) = P⁻¹ (f (a, g a) - f 0)`. Since `g` is Lipschitz, the first component of `γ` is a small
Lipschitz perturbation of the identity, hence invertible near `0` with Lipschitz inverse, and the
graph is that of the second component of `γ` composed with this inverse.

## Main results

* `HasStrictFDerivAt.exists_lipschitzOnWith_eventually_mem_iff`: a Lipschitz graph in a nonlinear
  chart is a Lipschitz graph in the affine chart tangent to it.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

variable {𝕜 A B E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem tendsto_graph {g : A → B} {s : Set A} {K : ℝ≥0} (hs : s ∈ 𝓝 0)
    (hg : LipschitzOnWith K g s) (hg0 : g 0 = 0) :
    Tendsto (fun a ↦ (a, g a)) (𝓝 0) (𝓝 (0 : A × B)) := by
  have h := (hg.continuousOn.continuousAt hs).tendsto
  rw [hg0] at h
  exact tendsto_id.prodMk_nhds h

/-- If `ψ` is strictly differentiable at `0` with derivative the identity, then along the graph of a
Lipschitz function it is, near `0`, close to the identity. -/
private theorem exists_pos_forall_norm_graph_sub_le {ψ : A × B → A × B}
    (hψ : HasStrictFDerivAt ψ (ContinuousLinearMap.id 𝕜 (A × B)) 0) {g : A → B} {s : Set A}
    {K : ℝ≥0} (hs : s ∈ 𝓝 0) (hg : LipschitzOnWith K g s) (hg0 : g 0 = 0) :
    ∃ r > 0, ball 0 r ⊆ s ∧ ∀ a ∈ ball (0 : A) r, ∀ a' ∈ ball (0 : A) r,
      ‖ψ (a, g a) - ψ (a', g a') - (a - a', g a - g a')‖ ≤ 2⁻¹ * ‖a - a'‖ := by
  have hc : (0 : ℝ) < (2 * (K + 1))⁻¹ := by positivity
  have h := tendsto_graph hs hg hg0
  have ht : Tendsto (fun p : A × A ↦ ((p.1, g p.1), (p.2, g p.2))) (𝓝 (0, 0))
      (𝓝 ((0 : A × B), (0 : A × B))) :=
    (h.comp (continuous_fst.tendsto (0, 0))).prodMk_nhds
      (h.comp (continuous_snd.tendsto (0, 0)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (ht.eventually (hψ.isLittleO.def hc)) (prod_mem_nhds hs hs))
  rw [← ball_prod_same] at hball
  refine ⟨r, hr, fun a ha ↦ (hball (show (a, a) ∈ _ from ⟨ha, ha⟩)).2.1, fun a ha a' ha' ↦ ?_⟩
  obtain ⟨h, has, has'⟩ := hball (show (a, a') ∈ _ from ⟨ha, ha'⟩)
  refine (show _ ≤ _ from h).trans ?_
  have hle : ‖((a, g a) : A × B) - (a', g a')‖ ≤ (K + 1) * ‖a - a'‖ := by
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    refine max_le ?_ ((hg.norm_sub_le has has').trans ?_) <;>
      nlinarith [norm_nonneg (a - a'), K.coe_nonneg]
  calc (2 * (K + 1) : ℝ)⁻¹ * ‖((a, g a) : A × B) - (a', g a')‖
      ≤ (2 * (K + 1) : ℝ)⁻¹ * ((K + 1) * ‖a - a'‖) := by gcongr
    _ = 2⁻¹ * ‖a - a'‖ := by field_simp

variable (𝕜) in
include 𝕜 in
/-- A map `h` on a ball about `0` which is a perturbation of the identity by a `1/2`-Lipschitz map
is invertible there, with `2`-Lipschitz inverse. -/
private theorem exists_openPartialHomeomorph_of_forall_norm_sub_le [CompleteSpace A] {h : A → A}
    {r : ℝ} (hr : 0 < r) (h0 : h 0 = 0) (hest : ∀ a ∈ ball (0 : A) r, ∀ a' ∈ ball (0 : A) r,
      ‖h a - h a' - (a - a')‖ ≤ 2⁻¹ * ‖a - a'‖) :
    ∃ H : OpenPartialHomeomorph A A, ⇑H = h ∧ H.source = ball 0 r ∧ H.target ∈ 𝓝 0 ∧
      H.symm 0 = 0 ∧ ∀ x ∈ H.target, ∀ y ∈ H.target, ‖H.symm x - H.symm y‖ ≤ 2 * ‖x - y‖ := by
  have happ : ApproximatesLinearOn h (ContinuousLinearEquiv.refl 𝕜 A : A →L[𝕜] A)
      (ball 0 r) 2⁻¹ := fun a ha a' ha' ↦ by simpa using hest a ha a' ha'
  let H := happ.toOpenPartialHomeomorph _ _
    (TauCeti.subsingleton_or_lt_inv_nnNorm_refl_symm (by rw [← NNReal.coe_lt_coe]; norm_num))
    isOpen_ball
  have hH (a : A) : H a = h a := rfl
  have h0s : (0 : A) ∈ H.source := mem_ball_self hr
  have hH0 : H 0 = 0 := h0
  refine ⟨H, rfl, rfl, H.open_target.mem_nhds (hH0 ▸ H.map_source h0s),
    (congrArg H.symm hH0.symm).trans (H.left_inv h0s), fun x hx y hy ↦ ?_⟩
  have h₁ := hest _ (H.map_target hx) _ (H.map_target hy)
  rw [← hH, ← hH, H.right_inv hx, H.right_inv hy] at h₁
  linarith [norm_le_norm_add_norm_sub (x - y) (H.symm x - H.symm y)]

variable [CompleteSpace A] [CompleteSpace B]

/-- `HasStrictFDerivAt.exists_lipschitzOnWith_eventually_mem_iff` for a map of `A × B` with
derivative the identity. -/
private theorem exists_lipschitzOnWith_eventually_eq_iff {ψ : A × B → A × B} (hψ0 : ψ 0 = 0)
    (hψ : HasStrictFDerivAt ψ (ContinuousLinearMap.id 𝕜 (A × B)) 0) {g : A → B} {s : Set A}
    {K : ℝ≥0} (hs : s ∈ 𝓝 0) (hg : LipschitzOnWith K g s) (hg0 : g 0 = 0) :
    ∃ (F : A → B) (t : Set A) (L : ℝ≥0), t ∈ 𝓝 0 ∧ LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : A × B), (ψ p).2 = F (ψ p).1 ↔ p.2 = g p.1 := by
  obtain ⟨r, hr, hrs, hest⟩ := exists_pos_forall_norm_graph_sub_le hψ hs hg hg0
  set γ : A → A × B := fun a ↦ ψ (a, g a)
  have hγ0 : γ 0 = 0 := by rw [← hψ0, ← Prod.mk_zero_zero, ← hg0]
  -- The first component of `γ` is a perturbation of the identity.
  obtain ⟨H, hH, hHs, hHt, hH0, hlip⟩ := exists_openPartialHomeomorph_of_forall_norm_sub_le 𝕜
    (h := fun a ↦ (γ a).1) hr (by rw [hγ0, Prod.fst_zero])
    fun a ha a' ha' ↦ (norm_fst_le _).trans (hest a ha a' ha')
  have hsm (x) (hx : x ∈ H.target) : H.symm x ∈ ball (0 : A) r := hHs ▸ H.map_target hx
  have hψc : Tendsto ψ (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, hψ0] using hψ.hasFDerivAt.continuousAt
  have hfst : Tendsto Prod.fst (𝓝 (0 : A × B)) (𝓝 0) := continuous_fst.tendsto' _ _ Prod.fst_zero
  have hHc : Tendsto H.symm (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, hH0] using H.symm.continuousAt (mem_of_mem_nhds hHt)
  refine ⟨fun x ↦ (γ (H.symm x)).2, H.target, 2 * (K + 1), hHt,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_, by
      beta_reduce
      rw [hH0, hγ0, Prod.snd_zero], ?_⟩
  · have h₁ := hlip x hx y hy
    have h₂ := (norm_snd_le _).trans (hest _ (hsm x hx) _ (hsm y hy))
    have h₃ := hg.norm_sub_le (hrs (hsm x hx)) (hrs (hsm y hy))
    have h₄ := norm_le_norm_add_norm_sub' ((γ (H.symm x)).2 - (γ (H.symm y)).2)
      (g (H.symm x) - g (H.symm y))
    simp only [Prod.snd_sub] at h₂
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    nlinarith [K.coe_nonneg, norm_nonneg (x - y)]
  -- Near `0` the map `ψ` is injective, so it detects the graph.
  · let e := HasStrictFDerivAt.toOpenPartialHomeomorph (f' := .refl 𝕜 (A × B)) ψ hψ
    have he : e.source ∈ 𝓝 0 :=
      e.open_source.mem_nhds (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _)
    filter_upwards [he, ((tendsto_graph hs hg hg0).comp (hHc.comp (hfst.comp hψc))) he,
      (hfst.comp hψc) hHt, hfst (ball_mem_nhds 0 hr)] with p hp hp' hpt hpr
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h₁ : ψ (H.symm (ψ p).1, g (H.symm (ψ p).1)) = ψ p :=
        Prod.ext ((congrFun hH _).symm.trans (H.right_inv hpt)) h.symm
      have h₂ : (H.symm (ψ p).1, g (H.symm (ψ p).1)) = p := e.injOn hp' hp h₁
      rw [← h₂]
    · have hγ : ψ p = γ p.1 := by simp only [γ, ← h]
      have hsymm : H.symm (γ p.1).1 = p.1 :=
        (congrArg H.symm (congrFun hH p.1).symm).trans (H.left_inv (hHs ▸ hpr))
      rw [hγ, hsymm]

/-- **Lipschitz graphs in nonlinear coordinates.** Let `f : A × B → E` be strictly differentiable at
`0`, with derivative a linear isomorphism `P`, and let `S` be a set which is near `f 0` the graph of
a Lipschitz function `g : A → B` in the coordinates given by `f`: `f p ∈ S` if and only if
`p.2 = g p.1`, for `p` near `0`. Suppose that `g 0 = 0`. Then `S` is near `f 0` also the graph of a
Lipschitz function `F`, with `F 0 = 0`, in the affine coordinates `p ↦ f 0 + P p`. -/
theorem HasStrictFDerivAt.exists_lipschitzOnWith_eventually_mem_iff {f : A × B → E}
    {P : (A × B) ≃L[𝕜] E} (hf : HasStrictFDerivAt f (P : A × B →L[𝕜] E) 0) {g : A → B} {s : Set A}
    {K : ℝ≥0} (hs : s ∈ 𝓝 0) (hg : LipschitzOnWith K g s) (hg0 : g 0 = 0) {S : Set E}
    (hS : ∀ᶠ p in 𝓝 (0 : A × B), f p ∈ S ↔ p.2 = g p.1) :
    ∃ (F : A → B) (t : Set A) (L : ℝ≥0), t ∈ 𝓝 0 ∧ LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : A × B), f 0 + P p ∈ S ↔ p.2 = F p.1 := by
  set ψ : A × B → A × B := fun p ↦ P.symm (f p - f 0)
  have hψ : HasStrictFDerivAt ψ (ContinuousLinearMap.id 𝕜 (A × B)) 0 :=
    (HasStrictFDerivAt.comp (0 : A × B) (g := P.symm) P.symm.hasStrictFDerivAt
      (hf.sub_const (f 0))).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  obtain ⟨F, t, L, ht, hF, hF0, h⟩ := exists_lipschitzOnWith_eventually_eq_iff hψ0 hψ hs hg hg0
  refine ⟨F, t, L, ht, hF, hF0, ?_⟩
  -- The map `ψ` carries neighbourhoods of `0` to neighbourhoods of `0`.
  have hmap := HasStrictFDerivAt.map_nhds_eq_of_equiv (f' := .refl 𝕜 (A × B)) hψ
  rw [hψ0] at hmap
  rw [← hmap, eventually_map]
  filter_upwards [h, hS] with p hp hpS
  rw [hp, ← hpS]
  simp [ψ]
