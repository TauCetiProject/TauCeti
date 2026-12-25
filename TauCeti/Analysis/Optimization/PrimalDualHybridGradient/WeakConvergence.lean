/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.PrimalDualHybridGradient.Basic
import TauCeti.Analysis.InnerProductSpace.WeakSpace
import TauCeti.Analysis.LocallyConvex.WeakSpace.Liminf
import TauCeti.Analysis.Normed.Module.WeakSpace.FejerMonotone
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.LinearAlgebra.BilinearForm.ContinuousProd
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Weak convergence of the primal–dual hybrid gradient method

Let `X` and `Y` be real Hilbert spaces, `K : X →L[ℝ] Y` a bounded linear map, `g : X → EReal`
closed proper convex, and `f : Y → EReal` with closed proper convex conjugate `f⋆`. If the saddle
function `L(x, y) = ⟪y, K x⟫ + g x - f⋆ y` has a saddle point and `τ, σ > 0` satisfy
`τ σ ‖K‖² < 1`, the iterates of the primal–dual hybrid gradient method converge weakly in `X × Y`
to a saddle point of `L` (`TauCeti.pdhg_weakTendsto`).

The proof is that of the proximal-point algorithm, in the metric of the quadratic form
`‖a‖² / τ + ‖b‖² / σ - 2 ⟪b, K a⟫` (`TauCeti.pdhgNormSq`). It has three parts.

* At every step the squared distance to a saddle point drops by at least the squared length of the
  step (`TauCeti.pdhgNormSq_pdhgStep_add_le_of_isSaddlePointOn`).
* If `uₙ` converges weakly to `z` and the steps from `uₙ` tend to zero in norm, then `z` is a saddle
  point (`TauCeti.isSaddlePointOn_of_tendsto_pdhgStep_sub`). In the one-step inequality `g` and
  `f⋆` are weakly lower semicontinuous and the other terms converge: the pairing `⟪y, K x⟫` of the
  two unknowns does not occur in the gap.
* When `τ σ ‖K‖² < 1` the quadratic form is that of a coercive bilinear form on `X × Y`
  (`TauCeti.mul_le_pdhgNormSq`), so the convergence principle for Fejér monotone sequences applies
  (`IsCoercive.exists_weakTendsto_of_fejer`).

Weak convergence is convergence in Mathlib's `WeakSpace ℝ (X × Y)`. By
`ContinuousLinearMap.tendsto_toWeakSpace_comp`, applied to the two projections, the primal and the
dual iterates then converge weakly in `X` and in `Y`.

## Main results

* `TauCeti.pdhgNormSq_pdhgStep_add_le_of_isSaddlePointOn`: the distance to a saddle point drops.
* `TauCeti.isSaddlePointOn_of_tendsto_pdhgStep_sub`: weak limits along vanishing steps are saddle
  points.
* `TauCeti.pdhg_weakTendsto`: weak convergence of the iterates to a saddle point.

## References

* A. Chambolle and T. Pock, An introduction to continuous optimization for imaging, *Acta
  Numerica* 25 (2016), 161–319: Theorem 5.1, last sentence, p. 214, with (5.5), p. 212, and the
  metric (5.7), p. 213. The source reads the method as a proximal-point algorithm for a monotone
  operator; here the one-step inequality for `L` takes the place of the operator. The source takes
  `f` closed proper convex, and then `f⋆` is closed proper convex too
  (`TauCeti.ClosedProperConvex.fenchelConjugate_innerₗ`); only `f⋆` enters here.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

section InnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal} {τ σ : ℝ}

/-! ### Saddle points -/

/-- `TauCeti.isSaddlePointOn_saddleLagrangian_iff` for closed proper convex `g` and `f⋆`, with the
saddle inequality between real numbers. -/
private theorem isSaddlePointOn_iff_toReal (hg : ClosedProperConvex g)
    (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) {w : X × Y} :
    IsSaddlePointOn univ univ (saddleLagrangian K f g) w.1 w.2 ↔
      g w.1 ≠ ⊤ ∧ fenchelConjugate (innerₗ Y) f w.2 ≠ ⊤ ∧
        ∀ x, g x ≠ ⊤ → ∀ y, fenchelConjugate (innerₗ Y) f y ≠ ⊤ →
          ⟪y, K w.1⟫ + (g w.1).toReal - (fenchelConjugate (innerₗ Y) f y).toReal ≤
            ⟪w.2, K x⟫ + (g x).toReal - (fenchelConjugate (innerₗ Y) f w.2).toReal := by
  have hv : ∃ v, f v ≠ ⊤ :=
    not_forall.1 ((fenchelConjugate_eq_bot_iff (innerₗ Y)).not.1 (hf.ne_bot 0))
  rw [isSaddlePointOn_saddleLagrangian_iff K hg.exists_ne_top hv hf.exists_ne_top (hg.ne_bot _)]
  refine and_congr_right fun h₁ ↦ and_congr_right fun h₂ ↦
    forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
  rw [saddleLagrangian_eq_coe K h₁ (hg.ne_bot _) hy (hf.ne_bot _),
    saddleLagrangian_eq_coe K hx (hg.ne_bot _) h₂ (hf.ne_bot _), EReal.coe_le_coe_iff]

/-- If `g` is never `⊥` and `f⋆` is not closed proper convex, then `f⋆` is constantly `⊥` or
constantly `⊤`, so `L` is constant and every point is a saddle point. -/
private theorem isSaddlePointOn_of_not_closedProperConvex (K : X →L[ℝ] Y) (hg : ∀ x, g x ≠ ⊥)
    (hf : ¬ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (a : X) (b : Y) :
    IsSaddlePointOn univ univ (saddleLagrangian K f g) a b := by
  intro x _ y _
  by_cases hv : ∀ v, f v = ⊤
  · rw [saddleLagrangian_eq_top_of_forall_eq_top K hv (hg x)]
    exact le_top
  · obtain ⟨v, hv⟩ := not_forall.1 hv
    have hy : fenchelConjugate (innerₗ Y) f y = ⊤ :=
      by_contra fun hy ↦ hf (closedProperConvex_fenchelConjugate_innerₗ hv hy)
    rw [saddleLagrangian_eq_bot K g a hy]
    exact bot_le

/-! ### The primal–dual quadratic form -/

/-- If `τ, σ > 0` and `τ σ ‖K‖² < 1`, the primal–dual quadratic form is the quadratic form of a
coercive bilinear form on `X × Y`. -/
private theorem exists_isCoercive_apply_self_eq_pdhgNormSq (hτ : 0 < τ) (hσ : 0 < σ)
    (hK : τ * σ * ‖K‖ ^ 2 < 1) :
    ∃ B : X × Y →L[ℝ] X × Y →L[ℝ] ℝ, IsCoercive B ∧ ∀ z, B z z = pdhgNormSq K τ σ z := by
  let IX : X →L[ℝ] X →L[ℝ] ℝ := innerSL ℝ
  let IY : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  let p := ContinuousLinearMap.fst ℝ X Y
  let q := ContinuousLinearMap.snd ℝ X Y
  let B : X × Y →L[ℝ] X × Y →L[ℝ] ℝ :=
    (τ⁻¹ • IX).prodForm (σ⁻¹ • IY) - (2 : ℝ) • IY.bilinearComp q (K ∘L p)
  have hIX (a b : X) : IX a b = ⟪a, b⟫ := innerSL_apply_apply ℝ a b
  have hIY (a b : Y) : IY a b = ⟪a, b⟫ := innerSL_apply_apply ℝ a b
  have hB (z : X × Y) : B z z = pdhgNormSq K τ σ z := by
    simp [B, p, q, hIX, hIY, pdhgNormSq_def, div_eq_inv_mul]
  have hc : 0 < (1 - τ * σ * ‖K‖ ^ 2) / 2 := by linarith
  refine ⟨B, ⟨(1 - τ * σ * ‖K‖ ^ 2) / 2 / max τ σ, div_pos hc (lt_max_of_lt_left hτ),
    fun z ↦ ?_⟩, hB⟩
  rw [hB, mul_assoc, ← sq, div_mul_eq_mul_div, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans (mul_le_pdhgNormSq hτ hσ z)
  -- The norm of `X × Y` is the larger of the two norms.
  have h₁ : 0 ≤ ‖z.1‖ ^ 2 / τ := by positivity
  have h₂ : 0 ≤ ‖z.2‖ ^ 2 / σ := by positivity
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [Prod.norm_def, max_eq_right h]
    linarith [div_le_div_of_nonneg_left (sq_nonneg ‖z.2‖) hσ (le_max_right τ σ)]
  · rw [Prod.norm_def, max_eq_left h]
    linarith [div_le_div_of_nonneg_left (sq_nonneg ‖z.1‖) hτ (le_max_left τ σ)]

/-! ### Weak limits -/

/-- If `p n` converges weakly in `X × Y` and `d n` tends to zero in norm, then
`‖p n - d n‖²_M - ‖p n‖²_M - ‖d n‖²_M → 0` for the primal–dual quadratic form `‖·‖²_M`: up to the
factor `-2` this is the symmetric bilinear form of the metric at `(p n, d n)`. -/
private theorem tendsto_pdhgNormSq_sub_sub (K : X →L[ℝ] Y) (τ σ : ℝ) {p d : ℕ → X × Y} {z : X × Y}
    (hp : Tendsto (fun n ↦ toWeakSpace ℝ (X × Y) (p n)) atTop (𝓝 (toWeakSpace ℝ (X × Y) z)))
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n ↦ pdhgNormSq K τ σ (p n - d n) - pdhgNormSq K τ σ (p n) -
      pdhgNormSq K τ σ (d n)) atTop (𝓝 0) := by
  have hp₁ := (ContinuousLinearMap.fst ℝ X Y).tendsto_toWeakSpace_comp hp
  have hp₂ := (ContinuousLinearMap.snd ℝ X Y).tendsto_toWeakSpace_comp hp
  have hd₁ := ((ContinuousLinearMap.fst ℝ X Y).continuous.tendsto' 0 0 (map_zero _)).comp hd
  have hd₂ := ((ContinuousLinearMap.snd ℝ X Y).continuous.tendsto' 0 0 (map_zero _)).comp hd
  -- Each of the four pairings is between a weakly convergent sequence and a null sequence.
  have h := (((((hp₁.inner_of_toWeakSpace hd₁).div_const τ).add
    ((hp₂.inner_of_toWeakSpace hd₂).div_const σ)).sub
    (hp₂.inner_of_toWeakSpace ((K.continuous.tendsto' 0 0 (map_zero K)).comp hd₁))).sub
    ((K.tendsto_toWeakSpace_comp hp₁).inner_of_toWeakSpace hd₂)).const_mul (-2)
  simp only [inner_zero_right, zero_div, add_zero, sub_zero, mul_zero] at h
  refine h.congr fun n ↦ ?_
  rw [pdhgNormSq_sub, real_inner_comm (K (p n).1)]
  simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

end InnerProductSpace

/-! ### The iteration -/

section Hilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {K : X →L[ℝ] Y} {f : Y → EReal} {g : X → EReal} {τ σ : ℝ}

/-- **The distance to a saddle point drops at every step.** Let `g` and `f⋆` be closed proper
convex, `τ, σ > 0` and `w` a saddle point of `L`. In the primal–dual quadratic form `‖·‖²_M`, that
is `TauCeti.pdhgNormSq K τ σ`, a step from `z` to `z⁺` satisfies
`‖z⁺ - w‖²_M + ‖z⁺ - z‖²_M ≤ ‖z - w‖²_M`. No bound on `τ σ ‖K‖²` is needed. -/
theorem pdhgNormSq_pdhgStep_add_le_of_isSaddlePointOn (hg : ClosedProperConvex g)
    (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (hτ : 0 < τ) (hσ : 0 < σ)
    {w : X × Y} (hw : IsSaddlePointOn univ univ (saddleLagrangian K f g) w.1 w.2) (z : X × Y) :
    pdhgNormSq K τ σ (pdhgStep K f g τ σ z - w) +
        pdhgNormSq K τ σ (pdhgStep K f g τ σ z - z) ≤ pdhgNormSq K τ σ (z - w) := by
  obtain ⟨hx, hy, hw⟩ := (isSaddlePointOn_iff_toReal hg hf).1 hw
  have h := toReal_apply_pdhgStep_add_le (K := K) hg hf hτ hσ z hx hy
  have hgap := hw (pdhgStep K f g τ σ z).1 (apply_pdhgStep_fst_ne_top hg hτ z)
    (pdhgStep K f g τ σ z).2 (fenchelConjugate_pdhgStep_snd_ne_top hf hσ z)
  rw [Prod.mk.eta] at h
  linarith

/-- **Weak limits along vanishing steps are saddle points.** Let `g` be closed proper convex, `f`
arbitrary and `τ, σ > 0`. If `u n` converges weakly to `z` in `X × Y`, and the steps of the
primal–dual hybrid gradient method from `u n` tend to zero in norm, then `z` is a saddle point of
`L`. In particular the fixed points of a step are saddle points. No bound on `τ σ ‖K‖²` is
needed. -/
theorem isSaddlePointOn_of_tendsto_pdhgStep_sub (hg : ClosedProperConvex g) (hτ : 0 < τ)
    (hσ : 0 < σ) {u : ℕ → X × Y} {z : X × Y}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (X × Y) (u n)) atTop (𝓝 (toWeakSpace ℝ (X × Y) z)))
    (hstep : Tendsto (fun n ↦ pdhgStep K f g τ σ (u n) - u n) atTop (𝓝 0)) :
    IsSaddlePointOn univ univ (saddleLagrangian K f g) z.1 z.2 := by
  by_cases hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)
  swap
  · exact isSaddlePointOn_of_not_closedProperConvex K hg.ne_bot hf _ _
  -- The points reached by the steps converge weakly to `z` as well.
  have hv : Tendsto (fun n ↦ toWeakSpace ℝ (X × Y) (pdhgStep K f g τ σ (u n))) atTop
      (𝓝 (toWeakSpace ℝ (X × Y) z)) := by
    simpa using hu.add (((toWeakSpaceCLM ℝ (X × Y)).continuous.tendsto 0).comp hstep)
  have hv₁ := (ContinuousLinearMap.fst ℝ X Y).tendsto_toWeakSpace_comp hv
  have hv₂ := (ContinuousLinearMap.snd ℝ X Y).tendsto_toWeakSpace_comp hv
  simp only [ContinuousLinearMap.coe_fst'] at hv₁
  simp only [ContinuousLinearMap.coe_snd'] at hv₂
  have hcoe {x : X} {y : Y} (hx : g x ≠ ⊤) (hy : fenchelConjugate (innerₗ Y) f y ≠ ⊤) :
      g x + fenchelConjugate (innerₗ Y) f y =
        (((g x).toReal + (fenchelConjugate (innerₗ Y) f y).toReal : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal hx (hg.ne_bot _), EReal.coe_toReal hy (hf.ne_bot _)]
  -- For finite `g w.1` and `f⋆ w.2`, the one-step inequality passes to the weak limit.
  have key (w : X × Y) (hx : g w.1 ≠ ⊤) (hy : fenchelConjugate (innerₗ Y) f w.2 ≠ ⊤) :
      g z.1 + fenchelConjugate (innerₗ Y) f z.2 ≤ (((g w.1).toReal +
        (fenchelConjugate (innerₗ Y) f w.2).toReal + ⟪z.2, K w.1⟫ - ⟪K z.1, w.2⟫ : ℝ) : EReal) := by
    have hvw : Tendsto (fun n ↦ toWeakSpace ℝ (X × Y) (pdhgStep K f g τ σ (u n) - w)) atTop
        (𝓝 (toWeakSpace ℝ (X × Y) (z - w))) := by
      simpa using hv.sub_const (toWeakSpace ℝ (X × Y) w)
    have hc := (((hv₂.inner_of_toWeakSpace (tendsto_const_nhds (x := K w.1))).const_add
      ((g w.1).toReal + (fenchelConjugate (innerₗ Y) f w.2).toReal)).sub
        ((K.tendsto_toWeakSpace_comp hv₁).inner_of_toWeakSpace (tendsto_const_nhds (x := w.2)))).add
      ((tendsto_pdhgNormSq_sub_sub K τ σ hvw hstep).div_const 2)
    simp only [sub_sub_sub_cancel_left, zero_div, add_zero] at hc
    refine (add_le_add (hg.le_liminf_of_tendsto_weak hv₁)
      (hf.le_liminf_of_tendsto_weak hv₂)).trans (EReal.le_liminf_add.trans
        ((liminf_le_liminf (.of_forall fun n ↦ ?_)).trans_eq
          ((continuous_coe_real_ereal.tendsto _).comp hc).liminf_eq))
    have hn := toReal_apply_pdhgStep_add_le (K := K) hg hf hτ hσ (u n) hx hy
    rw [Prod.mk.eta] at hn
    simp only [Pi.add_apply, Function.comp_apply]
    rw [hcoe (apply_pdhgStep_fst_ne_top hg hτ _) (fenchelConjugate_pdhgStep_snd_ne_top hf hσ _),
      EReal.coe_le_coe_iff, real_inner_comm w.2]
    linarith
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  obtain ⟨y₀, hy₀⟩ := hf.exists_ne_top
  obtain ⟨h₁, h₂⟩ := (EReal.add_ne_top_iff_ne_top₂ (hg.ne_bot _) (hf.ne_bot _)).1
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) (key (x₀, y₀) hx₀ hy₀))
  refine (isSaddlePointOn_iff_toReal hg hf).2 ⟨h₁, h₂, fun x hx y hy ↦ ?_⟩
  have hxy := key (x, y) hx hy
  rw [hcoe h₁ h₂, EReal.coe_le_coe_iff, real_inner_comm y] at hxy
  linarith

/-- **Weak convergence of the primal–dual hybrid gradient method** (Chambolle–Pock, Theorem 5.1,
last sentence). Let `X` and `Y` be real Hilbert spaces, `g` closed proper convex, and `f` such that
its conjugate `f⋆` is closed proper convex, for instance `f` closed proper convex. If `τ, σ > 0`,
`τ σ ‖K‖² < 1` and the saddle function `L(x, y) = ⟪y, K x⟫ + g x - f⋆ y` has a saddle point, then
the iterates from any starting point `z₀` converge weakly in `X × Y` to a saddle point of `L`. -/
theorem pdhg_weakTendsto (hg : ClosedProperConvex g)
    (hf : ClosedProperConvex (fenchelConjugate (innerₗ Y) f)) (hτ : 0 < τ) (hσ : 0 < σ)
    (hK : τ * σ * ‖K‖ ^ 2 < 1)
    (hsaddle : ∃ w : X × Y, IsSaddlePointOn univ univ (saddleLagrangian K f g) w.1 w.2)
    (z₀ : X × Y) :
    ∃ z : X × Y, IsSaddlePointOn univ univ (saddleLagrangian K f g) z.1 z.2 ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (X × Y) (pdhgSeq K f g τ σ z₀ k)) atTop
        (𝓝 (toWeakSpace ℝ (X × Y) z)) := by
  obtain ⟨B, hB, hBM⟩ := exists_isCoercive_apply_self_eq_pdhgNormSq hτ hσ hK
  set z := pdhgSeq K f g τ σ z₀
  have hdrop {w : X × Y} (hw : IsSaddlePointOn univ univ (saddleLagrangian K f g) w.1 w.2)
      (n : ℕ) : B (z (n + 1) - w) (z (n + 1) - w) + B (z (n + 1) - z n) (z (n + 1) - z n) ≤
        B (z n - w) (z n - w) := by
    simpa only [hBM, z, pdhgSeq_succ] using
      pdhgNormSq_pdhgStep_add_le_of_isSaddlePointOn hg hf hτ hσ hw _
  obtain ⟨w₀, hw₀⟩ := hsaddle
  have hstep := hB.tendsto_sub_nhds_zero_of_add_le (hdrop hw₀)
  simp only [z, pdhgSeq_succ] at hstep
  exact hB.exists_weakTendsto_of_fejer
    (C := {w | IsSaddlePointOn univ univ (saddleLagrangian K f g) w.1 w.2}) ⟨w₀, hw₀⟩
    (fun w hw n ↦ (le_add_of_nonneg_right (hB.apply_self_nonneg _)).trans (hdrop hw n))
    fun φ w hφ hw ↦ isSaddlePointOn_of_tendsto_pdhgStep_sub hg hτ hσ hw
      (hstep.comp hφ.tendsto_atTop)

end Hilbert

end TauCeti
