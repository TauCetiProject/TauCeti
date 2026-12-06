/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Plum's existence and enclosure theorem

Let `F : X → Y` be a map from a Banach space to a normed space, `ω ∈ X` an
approximate zero and `L = F'(ω)`. Suppose that `‖F ω‖ ≤ δ`, that `‖v‖ ≤ K ‖L v‖` for all `v`, and
that `‖F'(ω + v) - F'(ω)‖ ≤ g ‖v‖` for all `v`, with `g` nondecreasing on `[0, ∞)`; write
`G(t) = ∫₀^t g`. Plum's theorem turns a verified inequality `δ ≤ α / K - G(α)` into the existence
of a zero of `F` in the closed ball of radius `α` about `ω`.

## Main results

* `TauCeti.exists_zero_of_plum_denseRange`: **Plum's theorem, dense-range case.** If `L` has dense
  range, `0 ≤ α`, `δ ≤ α / K - G(α)` and `K g(α) < 1`, then `F` has a zero `u` with
  `‖u - ω‖ ≤ α`, and `F'(u)` is bijective. Differentiability of `F` on the ball is not assumed:
  it follows from `K g(α) < 1`.
* `TauCeti.plum_zero_subsingleton`: **local uniqueness.** If `F` is differentiable on the closed
  ball of radius `α'` about `ω` and `δ < α' / K - G(α')`, then `F` has at most one zero with
  `‖u - ω‖ ≤ α'`; neither surjectivity of `L` nor completeness of `X` is needed.

The existence proof uses that `L` is bijective
(`ContinuousLinearMap.bijective_of_denseRange_of_norm_le`) and that the simplified Newton map
`x ↦ x - L⁻¹ F x` is a contraction of the closed ball of radius `α` with constant `K g(α)`; the
linearization remainder `‖F(ω + v) - F ω - L v‖ ≤ G(‖v‖)` is
`TauCeti.norm_add_sub_sub_fderiv_le_integral`. The compact case of Plum's theorem and its form
with a remainder majorant are not treated here.

The existence proof is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file `NASC/VerifiedComputation/Enclosures.lean`,
with AI assistance (Claude); the local uniqueness proof is new.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer, 2019, §6.1, Theorem 6.2 and Remark 6.3.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 16.1.
-/

public section

open Metric Set MeasureTheory

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {ω : X} {g : ℝ → ℝ}

/-- On the closed ball of radius `r` about `ω`, the derivative stays within `g(r)` of `F'(ω)`. -/
private theorem norm_fderiv_sub_le_of_mem_closedBall (hg : MonotoneOn g (Ici 0))
    (hgF : ∀ v, ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) {r : ℝ} {x : X}
    (hx : x ∈ closedBall ω r) : ‖fderiv ℝ F x - fderiv ℝ F ω‖ ≤ g r := by
  have hxω : ‖x - ω‖ ≤ r := mem_closedBall_iff_norm.1 hx
  simpa using (hgF (x - ω)).trans (hg (norm_nonneg _) ((norm_nonneg _).trans hxω) hxω)

/-- If `K g(r) < 1`, then `F` is differentiable on the closed ball of radius `r` about `ω`: at a
point where it is not, `F'` takes the value `0`, so `‖F'(ω)‖ ≤ g(r)`, which contradicts
`‖v‖ ≤ K ‖F'(ω) v‖` unless `X` is trivial. -/
private theorem differentiableAt_of_mem_closedBall (hg : MonotoneOn g (Ici 0)) {K r : ℝ}
    (hKL : ∀ v, ‖v‖ ≤ K * ‖fderiv ℝ F ω v‖)
    (hgF : ∀ v, ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) (hKg : K * g r < 1) {z : X}
    (hz : z ∈ closedBall ω r) : DifferentiableAt ℝ F z := by
  by_contra hz'
  have h := norm_fderiv_sub_le_of_mem_closedBall hg hgF hz
  rw [fderiv_zero_of_not_differentiableAt hz', zero_sub, norm_neg] at h
  have hX (v : X) : v = 0 := by
    have hLv := ((fderiv ℝ F ω).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
    refine norm_le_zero_iff.1 ?_
    rcases le_or_gt K 0 with hK | hK
    · nlinarith [hKL v, norm_nonneg (fderiv ℝ F ω v)]
    · nlinarith [hKL v, mul_le_mul_of_nonneg_left hLv hK.le, norm_nonneg v]
  exact hz' ((differentiableAt_const (F z)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by rw [hX y, hX z]))

/-- On the closed ball of radius `r` about `ω`, `‖F x - F y - F'(ω) (x - y)‖ ≤ g(r) ‖x - y‖`. -/
private theorem norm_sub_sub_fderiv_le_of_mem_closedBall (hg : MonotoneOn g (Ici 0)) {r : ℝ}
    (hF : ∀ z ∈ closedBall ω r, DifferentiableAt ℝ F z)
    (hgF : ∀ v, ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) {x y : X}
    (hx : x ∈ closedBall ω r) (hy : y ∈ closedBall ω r) :
    ‖F x - F y - fderiv ℝ F ω (x - y)‖ ≤ g r * ‖x - y‖ :=
  (convex_closedBall ω r).norm_image_sub_le_of_norm_fderiv_le' hF
    (fun _ hz ↦ norm_fderiv_sub_le_of_mem_closedBall hg hgF hz) hy hx

/-- On the closed ball of radius `r` about `ω`, `‖F x - F ω - F'(ω) (x - ω)‖ ≤ G(r)`. -/
private theorem norm_sub_sub_fderiv_le_integral_of_mem_closedBall (hg : MonotoneOn g (Ici 0))
    {r : ℝ} (hF : ∀ z ∈ closedBall ω r, DifferentiableAt ℝ F z)
    (hgF : ∀ v, ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) {x : X} (hx : x ∈ closedBall ω r) :
    ‖F x - F ω - fderiv ℝ F ω (x - ω)‖ ≤ ∫ t in (0 : ℝ)..r, g t := by
  have hxr := mem_closedBall_iff_norm.1 hx
  have hrem := norm_add_sub_sub_fderiv_le_integral ω (x - ω)
    (fun w hw ↦ hF _ (mem_closedBall_iff_norm.2 (by rw [add_sub_cancel_left]; exact hw.trans hxr)))
    (hg.mono Icc_subset_Ici_self) (fun w _ ↦ hgF w)
  rw [add_sub_cancel] at hrem
  -- `g ≥ 0` on `[0, ∞)`, so the integral grows from `‖x - ω‖` to `r`.
  refine hrem.trans (intervalIntegral.integral_mono_interval le_rfl (norm_nonneg _) hxr
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      (norm_nonneg _).trans ((hgF 0).trans (by simpa using hg le_rfl ht.1.le ht.1.le))) ?_)
  exact (hg.mono fun t (ht : t ∈ uIcc 0 r) ↦
    (le_min le_rfl ((norm_nonneg _).trans hxr)).trans ht.1).intervalIntegrable

/-- A zero `u` of `F` satisfies `‖u - ω‖ ≤ K (G(‖u - ω‖) + δ)`. -/
private theorem norm_sub_le_of_eq_zero (hg : MonotoneOn g (Ici 0)) {u : X}
    (hF : ∀ z ∈ closedBall ω ‖u - ω‖, DifferentiableAt ℝ F z) {K δ : ℝ} (hK : 0 ≤ K)
    (hδ : ‖F ω‖ ≤ δ) (hKL : ∀ v, ‖v‖ ≤ K * ‖fderiv ℝ F ω v‖)
    (hgF : ∀ v, ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) (hFu : F u = 0) :
    ‖u - ω‖ ≤ K * ((∫ t in (0 : ℝ)..‖u - ω‖, g t) + δ) := by
  have hrem := norm_sub_sub_fderiv_le_integral_of_mem_closedBall hg hF hgF
    (mem_closedBall_iff_norm.2 le_rfl : u ∈ closedBall ω ‖u - ω‖)
  rw [hFu, zero_sub] at hrem
  refine (hKL _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  -- `L (u - ω) = -(-F ω - L (u - ω)) - F ω`.
  calc ‖fderiv ℝ F ω (u - ω)‖ = ‖-(-F ω - fderiv ℝ F ω (u - ω)) - F ω‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hrem hδ)

/-- **Plum's theorem, dense-range case.** With residual `δ`, inverse bound `K`, a nondecreasing
majorant `g` of the modulus of continuity of `F'` at `ω`, `G(α) = ∫₀^α g`, `0 ≤ α`,
`δ ≤ α/K - G(α)` and `K g(α) < 1`, the equation `F u = 0` has a solution with `‖u - ω‖ ≤ α` at
which `F'` is bijective. -/
theorem exists_zero_of_plum_denseRange [CompleteSpace X] (F : X → Y) (ω : X) (g : ℝ → ℝ)
    {K δ α : ℝ} (hα : 0 ≤ α) (hg : MonotoneOn g (Set.Ici 0)) (hδ : ‖F ω‖ ≤ δ)
    (hKL : ∀ v, ‖v‖ ≤ K * ‖fderiv ℝ F ω v‖) (hgF : ∀ v, ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖)
    (hdense : DenseRange (fderiv ℝ F ω)) (hαδ : δ ≤ α / K - ∫ t in (0 : ℝ)..α, g t)
    (hKg : K * g α < 1) :
    ∃ u ∈ Metric.closedBall ω α, F u = 0 ∧ Function.Bijective (fderiv ℝ F u) := by
  set L := fderiv ℝ F ω
  rcases le_or_gt K 0 with hK | hK
  · -- For `K ≤ 0` the bounds force `F ω = 0`, and `ω` is the zero.
    have hG : 0 ≤ ∫ t in (0 : ℝ)..α, g t := intervalIntegral.integral_nonneg hα fun t ht ↦
      (norm_nonneg _).trans ((hgF 0).trans (by simpa using hg le_rfl ht.1 ht.1))
    have hFω : F ω = 0 := norm_le_zero_iff.1 <| hδ.trans <| hαδ.trans <| by
      linarith [div_nonpos_of_nonneg_of_nonpos hα hK]
    exact ⟨ω, mem_closedBall_self hα, hFω, L.bijective_of_denseRange_of_norm_le hKL hdense⟩
  have hF (z : X) (hz : z ∈ closedBall ω α) : DifferentiableAt ℝ F z :=
    differentiableAt_of_mem_closedBall hg hKL hgF hKg hz
  have hrem {x : X} (hx : x ∈ closedBall ω α) :=
    norm_sub_sub_fderiv_le_integral_of_mem_closedBall hg hF hgF hx
  have hsurj : Function.Surjective L := (L.bijective_of_denseRange_of_norm_le hKL hdense).2
  have hLi : L.IsInvertible :=
    ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le hsurj hKL
  have hinv (y : Y) : ‖L.inverse y‖ ≤ K * ‖y‖ :=
    ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le hsurj hKL y
  -- The simplified Newton map `T x = x - L⁻¹ F x`.
  set T : X → X := fun x ↦ x - L.inverse (F x)
  have hmaps : MapsTo T (closedBall ω α) (closedBall ω α) := by
    intro x hx
    have hT : T x - ω = -L.inverse (F x - F ω - L (x - ω) + F ω) := by
      simp only [T, map_add, map_sub, hLi.inverse_apply_self]
      abel
    rw [mem_closedBall_iff_norm, hT, norm_neg]
    calc _ ≤ K * ‖F x - F ω - L (x - ω) + F ω‖ := hinv _
      _ ≤ K * ((∫ t in (0 : ℝ)..α, g t) + δ) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hrem hx) hδ)) hK.le
      _ ≤ α := by
        rw [le_sub_iff_add_le, le_div_iff₀ hK] at hαδ
        linarith
  set q : NNReal := ⟨K * g α, mul_nonneg hK.le <| (norm_nonneg _).trans
    (norm_fderiv_sub_le_of_mem_closedBall hg hgF (mem_closedBall_self hα))⟩
  have hq : (q : ℝ) = K * g α := rfl
  have hlip : LipschitzOnWith q T (closedBall ω α) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      have hT : T x - T y = -L.inverse (F x - F y - L (x - y)) := by
        simp only [T, map_sub, hLi.inverse_apply_self]
        abel
      rw [dist_eq_norm, dist_eq_norm, hT, norm_neg, hq, mul_assoc]
      exact (hinv _).trans (mul_le_mul_of_nonneg_left
        (norm_sub_sub_fderiv_le_of_mem_closedBall hg hF hgF hx hy) hK.le)
  obtain ⟨u, hu, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps
    ⟨by rwa [← NNReal.coe_lt_coe, hq, NNReal.coe_one], hlip.mapsToRestrict hmaps⟩
    (mem_closedBall_self hα) (edist_ne_top _ _)
  have hFu : F u = 0 := by rw [← hLi.self_apply_inverse (F u), sub_eq_self.mp hfix.eq, map_zero]
  exact ⟨u, hu, hFu, (ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt hsurj hKL
    ((mul_le_mul_of_nonneg_left (norm_fderiv_sub_le_of_mem_closedBall hg hgF hu) hK.le).trans_lt
      hKg)).bijective⟩

/-- **Local uniqueness in Plum's theorem.** If `F` is differentiable on the closed ball of radius
`α'` about `ω` and `δ < α'/K - G(α')`, then `F` has at most one zero with `‖u - ω‖ ≤ α'`. -/
theorem plum_zero_subsingleton (F : X → Y) (ω : X) (g : ℝ → ℝ) {K δ α' : ℝ}
    (hg : MonotoneOn g (Set.Ici 0)) (hF : ∀ z ∈ closedBall ω α', DifferentiableAt ℝ F z)
    (hδ : ‖F ω‖ ≤ δ) (hKL : ∀ v, ‖v‖ ≤ K * ‖fderiv ℝ F ω v‖)
    (hgF : ∀ v, ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖)
    (hα'δ : δ < α' / K - ∫ t in (0 : ℝ)..α', g t) :
    {u ∈ Metric.closedBall ω α' | F u = 0}.Subsingleton := by
  intro u hu w hw
  rcases le_or_gt K 0 with hK | hK
  · -- For `K ≤ 0` the space `X` is trivial.
    exact sub_eq_zero.1 <| norm_le_zero_iff.1 <|
      (hKL _).trans (mul_nonpos_of_nonpos_of_nonneg hK (norm_nonneg _))
  -- Without loss of generality `u` is the zero farther from `ω`; set `s = ‖u - ω‖`.
  wlog hwu : ‖w - ω‖ ≤ ‖u - ω‖ generalizing u w
  · exact (this hw hu (not_le.1 hwu).le).symm
  set s := ‖u - ω‖ with hs_def
  have hs0 : 0 ≤ s := norm_nonneg _
  have hsα' : s ≤ α' := mem_closedBall_iff_norm.1 hu.1
  have hint {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable g volume a b :=
    (hg.mono fun t (ht : t ∈ uIcc a b) ↦ (le_min ha hb).trans ht.1).intervalIntegrable
  -- `G(α') - G(s) = ∫ t in s..α', g t ≥ (α' - s) g(s)`, while the bounds give `< (α' - s) / K`.
  have hsplit := intervalIntegral.integral_interval_sub_left (hint le_rfl (hs0.trans hsα'))
    (hint le_rfl hs0)
  have hgs : (α' - s) * g s ≤ ∫ t in s..α', g t := by
    simpa using intervalIntegral.integral_mono_on hsα' intervalIntegrable_const
      (hint hs0 (hs0.trans hsα')) fun t ht ↦ hg hs0 (hs0.trans ht.1) ht.1
  have hFs (z : X) (hz : z ∈ closedBall ω s) : DifferentiableAt ℝ F z :=
    hF z (closedBall_subset_closedBall hsα' hz)
  have hLs := norm_sub_le_of_eq_zero hg hFs hK.le hδ hKL hgF hu.2
  rw [← hs_def] at hLs
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hK] at hα'δ
  have hKg : K * g s < 1 := by
    by_contra! h1
    nlinarith [mul_le_mul_of_nonneg_left hgs hK.le,
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hsα')]
  -- Both zeros lie in the ball of radius `s`, where `F - L` is `g(s)`-Lipschitz.
  have h := norm_sub_sub_fderiv_le_of_mem_closedBall hg hFs hgF
    (mem_closedBall_iff_norm.2 le_rfl : u ∈ closedBall ω s) (mem_closedBall_iff_norm.2 hwu)
  rw [hu.2, hw.2, sub_zero, zero_sub, norm_neg] at h
  have h1 : ‖u - w‖ ≤ K * g s * ‖u - w‖ :=
    (hKL _).trans ((mul_le_mul_of_nonneg_left h hK.le).trans_eq (mul_assoc _ _ _).symm)
  by_contra hne
  nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne)]

end TauCeti
