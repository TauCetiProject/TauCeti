/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Alternatization
public import TauCeti.Data.Nat.Factorial.Basic
public import TauCeti.Analysis.Calculus.ContDiff.ContinuousMultilinearMap
public import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry
public import TauCeti.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-!
# Smooth pullback of continuous alternating maps

Mathlib's multilinear pullback is polynomial in the continuous linear map used on the
domain. For finite orders and `∞`, smoothness follows from Mathlib's continuous multilinear
pullback and reflection through the closed isometric inclusion. At the analytic order `ω`,
normalized alternatization recovers the alternating output when the arity factorial is nonzero.
The result is operator-valued, so it controls smooth coordinate changes of alternating-map bundles.

The regularity parameter includes the analytic order `ω`, as well as finite orders and
`∞`. The polynomial construction proves the analytic case under the factorial hypothesis.

The underlying polynomial is Mathlib's
`ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear`.

For a family `y ↦ (f y).compContinuousLinearMap (g y)` pulled back along a varying map, the norm
of its derivative is bounded by those of `f`, `g` and their derivatives
(`ContinuousAlternatingMap.norm_fderiv_compContinuousLinearMap_le`).
-/

public section

noncomputable section

open Set
open scoped ContDiff

variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]

private theorem contDiff_compContinuousLinearMapCLM_coe (n : ℕ∞) :
    ContDiff 𝕜 n
      (ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) := by
  classical
  -- Cache the nested operator structures before comparing the two inclusion APIs.
  let : NormedAddCommGroup ((F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) := inferInstance
  let : NormedSpace 𝕜 ((F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) := inferInstance
  let : NormedAddCommGroup
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) := inferInstance
  let : NormedSpace 𝕜
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) := inferInstance
  let J := ContinuousAlternatingMap.toContinuousMultilinearMapLI
    (𝕜 := 𝕜) (E := E) (F := G) (ι := ι)
  let I : ((F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) →ₗᵢ[𝕜]
      ((F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G) :=
    LinearIsometry.postcomp J
  have hI : IsClosed (range I) :=
    J.isClosed_range_postcomp
      (ContinuousAlternatingMap.isClosed_range_toContinuousMultilinearMap
        (𝕜 := 𝕜) (E := E) (F := G) (ι := ι))
  apply (LinearIsometry.comp_contDiff_iff I hI (n := n)
    (f := ContinuousAlternatingMap.compContinuousLinearMapCLM)).mp
  let K := ContinuousAlternatingMap.toContinuousMultilinearMapCLM
    (𝕜 := 𝕜) (E := F) (F := G) (ι := ι) 𝕜
  let P := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    𝕜 (fun _ : ι ↦ E) (fun _ : ι ↦ F) G
  have hP : ContDiff 𝕜 n (fun f : E →L[𝕜] F ↦ P (fun _ ↦ f)) :=
    ContinuousMultilinearMap.contDiff_compContinuousLinearMapContinuousMultilinear_diagonal n
  convert hP.clm_comp (contDiff_const (c := K)) using 1
  ext f a v
  simp only [Function.comp_apply, I, LinearIsometry.postcomp_apply, J, P, K,
    ContinuousAlternatingMap.toContinuousMultilinearMapLI_apply,
    ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM_apply,
    ContinuousAlternatingMap.toContinuousMultilinearMap_compContinuousLinearMap,
    ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear_apply_apply,
    ContinuousLinearMap.comp_apply]

/-- Pullback on continuous alternating maps is smooth, as an operator-valued function of
the continuous linear map on the domain. Only the analytic order `ω` carries a factorial
hypothesis; finite orders and `∞` have no characteristic restriction. No completeness or finite
dimensionality is needed. -/
theorem ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (n : WithTop ℕ∞)
    (hn : n = ω → ((Fintype.card ι).factorial : 𝕜) ≠ 0 := by
      intro h
      first | exact NeZero.ne _ | cases h) :
    ContDiff 𝕜 n
      (ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (E →L[𝕜] F) → (F [⋀^ι]→L[𝕜] G) →L[𝕜] E [⋀^ι]→L[𝕜] G) := by
  classical
  match n with
  | ω =>
    let : NeZero ((Fintype.card ι).factorial : 𝕜) := ⟨hn rfl⟩
    let A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) G →L[𝕜] E [⋀^ι]→L[𝕜] G :=
      ((Fintype.card ι).factorial : 𝕜)⁻¹ • ContinuousMultilinearMap.alternatizationCLM
    let J : (F [⋀^ι]→L[𝕜] G) →L[𝕜] ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ F) G :=
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜
    let P := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      𝕜 (fun _ : ι ↦ E) (fun _ : ι ↦ F) G
    have hP : ContDiff 𝕜 ω (fun f : E →L[𝕜] F ↦ P (fun _ ↦ f)) :=
      ContinuousMultilinearMap.contDiff_compContinuousLinearMapContinuousMultilinear_diagonal ω
    have h : ContDiff 𝕜 ω (fun f : E →L[𝕜] F ↦ (A.comp (P (fun _ ↦ f))).comp J) :=
      (contDiff_const.clm_comp hP).clm_comp contDiff_const
    convert h using 1
    funext f
    ext φ : 1
    simp only [A, J, P, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM_apply,
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear_apply_apply,
      ← ContinuousAlternatingMap.toContinuousMultilinearMap_compContinuousLinearMap,
      ContinuousAlternatingMap.inv_factorial_smul_alternatizationCLM]
  | (n : ℕ∞) => exact contDiff_compContinuousLinearMapCLM_coe n

/-- **The derivative of a pulled-back family of alternating maps.** If `f` and `g` are
differentiable at `x`, the derivative at `x` of `y ↦ (f y).compContinuousLinearMap (g y)`, the
pullback of `f y` along `g y`, has norm at most
`‖g x‖ ^ k ‖Df x‖ + k ‖g x‖ ^ (k - 1) ‖f x‖ ‖Dg x‖`, where `k` is the number of arguments. -/
theorem ContinuousAlternatingMap.norm_fderiv_compContinuousLinearMap_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {f : X → F [⋀^ι]→L[𝕜] G}
    {g : X → E →L[𝕜] F} {x : X} (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ‖fderiv 𝕜 (fun y ↦ (f y).compContinuousLinearMap (g y)) x‖ ≤
      ‖g x‖ ^ Fintype.card ι * ‖fderiv 𝕜 f x‖ +
        Fintype.card ι * ‖g x‖ ^ (Fintype.card ι - 1) * ‖f x‖ * ‖fderiv 𝕜 g x‖ := by
  classical
  rw [fderiv_continuousAlternatingMapCompContinuousLinearMap hf hg]
  refine (norm_add_le (E := X →L[𝕜] E [⋀^ι]→L[𝕜] G) _ _).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ by
      simpa [mul_comm] using norm_compContinuousLinearMap_le φ (g x)
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    -- The bound of Mathlib's `ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM`.
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dg ↦ ?_
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [fderivCompContinuousLinearMap_apply]
    refine (norm_sum_le _ _).trans (le_of_le_of_eq (Finset.sum_le_card_nsmul Finset.univ _
      (‖g x‖ ^ (Fintype.card ι - 1) * (‖f x‖ * (‖dg‖ * ∏ j, ‖v j‖))) fun i _ ↦ ?_) ?_)
    swap
    · rw [Finset.card_univ, nsmul_eq_mul]
      ring
    refine ((f x).le_opNorm _).trans ?_
    rw [Fintype.prod_eq_mul_prod_compl i, Function.update_self]
    calc ‖f x‖ * (‖dg (v i)‖ * ∏ j ∈ {i}ᶜ, ‖Function.update (fun _ ↦ g x) i dg j (v j)‖)
        ≤ ‖f x‖ * ((‖dg‖ * ‖v i‖) * ∏ j ∈ {i}ᶜ, (‖g x‖ * ‖v j‖)) := by
          gcongr with j hj
          · exact dg.le_opNorm _
          · simpa [Function.update_of_ne (by simpa using hj)] using (g x).le_opNorm _
      _ = ‖g x‖ ^ (Fintype.card ι - 1) * (‖f x‖ * (‖dg‖ * ∏ j, ‖v j‖)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
            Fintype.prod_eq_mul_prod_compl i (f := fun j ↦ ‖v j‖)]
          ring
