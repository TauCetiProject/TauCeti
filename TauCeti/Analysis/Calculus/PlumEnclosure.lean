/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.Normed.Operator.Compact.Nonlinear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Remainder
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.NonlinearEquations.RadiiPolynomial
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Plum's existence and enclosure theorem

Let `F : X → Y` be a map from a Banach space to a normed space, `ω ∈ X` an
approximate zero and `L = F'(ω)`. Suppose that `‖F ω‖ ≤ δ`, that `‖v‖ ≤ K ‖L v‖` for all `v`, and
that `‖F'(ω + v) - F'(ω)‖ ≤ g ‖v‖` for `‖v‖ ≤ α`, with `g` nondecreasing on `[0, α]`; write
`G(t) = ∫₀^t g`. Plum's theorem turns a verified inequality `δ ≤ α / K - G(α)` into the existence
of a zero of `F` in the closed ball of radius `α` about `ω`.

## Main results

* `TauCeti.exists_zero_of_plum_denseRange`: **Plum's theorem, dense-range case.** If `L` has dense
  range, `0 ≤ α`, `δ ≤ α / K - G(α)` and `K g(α) < 1`, then `F` has a zero `u` with
  `‖u - ω‖ ≤ α`, and `F'(u)` is bijective. Differentiability of `F` on the ball is not assumed:
  it follows from `K g(α) < 1`.
* `TauCeti.exists_zero_of_plum_compact`: **Plum's theorem, compact case.** If `F = L₀ + N` with
  `L₀` bounded and bijective between Banach spaces and `N` a compact map differentiable on the
  ball, `0 ≤ α` and `δ ≤ α / K - G(α)`, then `F` has a zero `u` with `‖u - ω‖ ≤ α`, and `F'(u)`
  is bijective when `K g(α) < 1`.
* `TauCeti.exists_zero_of_plum_remainder`: **the remainder form.** In the compact case, a bound
  `ρ` for the linearization remainder `N(ω + v) - N(ω) - N'(ω) v` on the sphere `‖v‖ = α` with
  `δ ≤ α / K - ρ` gives a zero with `‖u - ω‖ ≤ α`. For a nondecreasing majorant `G` of the
  remainder, `ρ = G(α)`.
* `TauCeti.plum_zero_subsingleton`: **local uniqueness.** If `F` is differentiable on the closed
  ball of radius `α'` about `ω` and `δ < α' / K - G(α')`, then `F` has at most one zero with
  `‖u - ω‖ ≤ α'`; neither surjectivity of `L` nor completeness of `X` is needed.

The existence proof in the dense-range case uses that `L` is bijective
(`ContinuousLinearMap.bijective_of_denseRange_of_norm_le`). It is then the case `A = L⁻¹` of the
Newton–Kantorovich theorem with a derivative bound
(`ContinuousLinearMap.existsUnique_eq_zero_of_norm_id_sub_comp_fderiv_le`), with the bound
`‖I - L⁻¹ F'(x)‖ ≤ K g(‖x - ω‖)`: the simplified Newton map `x ↦ x - L⁻¹ F x` is a contraction
of the closed ball of radius `α` with constant `K g(α)`. The uniqueness proof uses the
linearization remainder `‖F(ω + v) - F ω - L v‖ ≤ G(‖v‖)`
(`TauCeti.norm_add_sub_sub_fderiv_le_integral`).

In the compact case `L = L₀ + N'(ω)` is a compact perturbation of `L₀`
(`TauCeti.IsCompactMap.isCompactOperator_fderiv`) and injective by the inverse bound, so it is
invertible by Fredholm theory
(`ContinuousLinearMap.IsInvertible.isInvertible_add_of_isCompactOperator_of_injective`). The
simplified Newton map `v ↦ -L⁻¹ (L₀ ω + N(ω + v) - N'(ω) v)` sends the ball of radius `α` to a
set with compact closure and maps the sphere of radius `α` into the closed ball, so it has a
fixed point by the Leray–Schauder theorem (`TauCeti.leraySchauderFixedPoint_closedBall`).

The contraction argument behind the dense-range existence proof, now
`TauCeti.existsUnique_fixedPoint_of_norm_fderiv_le`, is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file `NASC/VerifiedComputation/Enclosures.lean`,
with AI assistance (Claude); the local uniqueness proof is new.

## References

* M. T. Nakao, M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer, 2019, §6.1, Theorem 6.2, Remark 6.3 and
  Theorem 6.4.
* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, Theorem 16.1 and the compact case (16.10).
-/

public section

open Metric Set MeasureTheory

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {ω : X} {g : ℝ → ℝ}

/-- On the closed ball of radius `r` about `ω`, the derivative stays within `g(r)` of `F'(ω)`. -/
private theorem norm_fderiv_sub_le_of_mem_closedBall {r : ℝ} (hg : MonotoneOn g (Icc 0 r))
    (hgF : ∀ v, ‖v‖ ≤ r → ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) {x : X}
    (hx : x ∈ closedBall ω r) : ‖fderiv ℝ F x - fderiv ℝ F ω‖ ≤ g r := by
  have hxω : ‖x - ω‖ ≤ r := mem_closedBall_iff_norm.1 hx
  have hr : 0 ≤ r := (norm_nonneg _).trans hxω
  simpa using (hgF (x - ω) hxω).trans (hg ⟨norm_nonneg _, hxω⟩ ⟨hr, le_rfl⟩ hxω)

/-- The majorant `g` is nonnegative on `[0, r]`: `0 ≤ ‖F'(ω) - F'(ω)‖ ≤ g(0) ≤ g(t)`. -/
private theorem nonneg_of_mem_Icc {r : ℝ} (hg : MonotoneOn g (Icc 0 r))
    (hgF : ∀ v, ‖v‖ ≤ r → ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) {t : ℝ}
    (ht : t ∈ Icc 0 r) : 0 ≤ g t :=
  (norm_nonneg _).trans ((hgF 0 (by simpa using ht.1.trans ht.2)).trans
    (by simpa using hg ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1))

/-- On the closed ball of radius `r` about `ω`, `‖F x - F y - F'(ω) (x - y)‖ ≤ g(r) ‖x - y‖`. -/
private theorem norm_sub_sub_fderiv_le_of_mem_closedBall {r : ℝ} (hg : MonotoneOn g (Icc 0 r))
    (hF : ∀ z ∈ closedBall ω r, DifferentiableAt ℝ F z)
    (hgF : ∀ v, ‖v‖ ≤ r → ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) {x y : X}
    (hx : x ∈ closedBall ω r) (hy : y ∈ closedBall ω r) :
    ‖F x - F y - fderiv ℝ F ω (x - y)‖ ≤ g r * ‖x - y‖ :=
  (convex_closedBall ω r).norm_image_sub_le_of_norm_fderiv_le' hF
    (fun _ hz ↦ norm_fderiv_sub_le_of_mem_closedBall hg hgF hz) hy hx

/-- On the closed ball of radius `r` about `ω`, `‖F x - F ω - F'(ω) (x - ω)‖ ≤ G(r)`. -/
private theorem norm_sub_sub_fderiv_le_integral_of_mem_closedBall {r : ℝ}
    (hg : MonotoneOn g (Icc 0 r)) (hF : ∀ z ∈ closedBall ω r, DifferentiableAt ℝ F z)
    (hgF : ∀ v, ‖v‖ ≤ r → ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) {x : X}
    (hx : x ∈ closedBall ω r) :
    ‖F x - F ω - fderiv ℝ F ω (x - ω)‖ ≤ ∫ t in (0 : ℝ)..r, g t := by
  have hxr := mem_closedBall_iff_norm.1 hx
  have hr : 0 ≤ r := (norm_nonneg _).trans hxr
  have hrem := norm_add_sub_sub_fderiv_le_integral ω (x - ω)
    (fun w hw ↦ hF _ (mem_closedBall_iff_norm.2 (by rw [add_sub_cancel_left]; exact hw.trans hxr)))
    (hg.mono (Icc_subset_Icc_right hxr)) (fun w hw ↦ hgF w (hw.trans hxr))
  rw [add_sub_cancel] at hrem
  -- `g ≥ 0` on `[0, r]`, so the integral grows from `‖x - ω‖` to `r`.
  refine hrem.trans (intervalIntegral.integral_mono_interval le_rfl (norm_nonneg _) hxr
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      nonneg_of_mem_Icc hg hgF ⟨ht.1.le, ht.2⟩) ?_)
  exact (hg.mono (uIcc_of_le hr).le).intervalIntegrable

/-- A zero `u` of `F` satisfies `‖u - ω‖ ≤ K (G(‖u - ω‖) + δ)`. -/
private theorem norm_sub_le_of_eq_zero {u : X} (hg : MonotoneOn g (Icc 0 ‖u - ω‖))
    (hF : ∀ z ∈ closedBall ω ‖u - ω‖, DifferentiableAt ℝ F z) {K δ : ℝ} (hK : 0 ≤ K)
    (hδ : ‖F ω‖ ≤ δ) (hKL : ∀ v, ‖v‖ ≤ K * ‖fderiv ℝ F ω v‖)
    (hgF : ∀ v, ‖v‖ ≤ ‖u - ω‖ → ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖) (hFu : F u = 0) :
    ‖u - ω‖ ≤ K * ((∫ t in (0 : ℝ)..‖u - ω‖, g t) + δ) := by
  have hrem := norm_sub_sub_fderiv_le_integral_of_mem_closedBall hg hF hgF
    (mem_closedBall_iff_norm.2 le_rfl : u ∈ closedBall ω ‖u - ω‖)
  rw [hFu, zero_sub] at hrem
  refine (hKL _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  -- `L (u - ω) = -(-F ω - L (u - ω)) - F ω`.
  calc ‖fderiv ℝ F ω (u - ω)‖ = ‖-(-F ω - fderiv ℝ F ω (u - ω)) - F ω‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hrem hδ)

/-- **Plum's theorem, dense-range case.** With residual `δ`, inverse bound `K`, a majorant `g`,
nondecreasing on `[0, α]`, of the modulus of continuity of `F'` at `ω` on the closed ball of
radius `α`, `G(α) = ∫₀^α g`, `0 ≤ α`,
`δ ≤ α/K - G(α)` and `K g(α) < 1`, the equation `F u = 0` has a solution with `‖u - ω‖ ≤ α` at
which `F'` is bijective. -/
theorem exists_zero_of_plum_denseRange [CompleteSpace X] (F : X → Y) (ω : X) (g : ℝ → ℝ)
    {K δ α : ℝ} (hα : 0 ≤ α) (hg : MonotoneOn g (Icc 0 α)) (hδ : ‖F ω‖ ≤ δ)
    (hKL : ∀ v, ‖v‖ ≤ K * ‖fderiv ℝ F ω v‖)
    (hgF : ∀ v, ‖v‖ ≤ α → ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖)
    (hdense : DenseRange (fderiv ℝ F ω)) (hαδ : δ ≤ α / K - ∫ t in (0 : ℝ)..α, g t)
    (hKg : K * g α < 1) :
    ∃ u ∈ Metric.closedBall ω α, F u = 0 ∧ Function.Bijective (fderiv ℝ F u) := by
  set L := fderiv ℝ F ω
  rcases le_or_gt K 0 with hK | hK
  · -- For `K ≤ 0` the bounds force `F ω = 0`, and `ω` is the zero.
    have hG : 0 ≤ ∫ t in (0 : ℝ)..α, g t :=
      intervalIntegral.integral_nonneg hα fun t ht ↦ nonneg_of_mem_Icc hg hgF ht
    have hFω : F ω = 0 := norm_le_zero_iff.1 <| hδ.trans <| hαδ.trans <| by
      linarith [div_nonpos_of_nonneg_of_nonpos hα hK]
    exact ⟨ω, mem_closedBall_self hα, hFω, L.bijective_of_denseRange_of_norm_le hKL hdense⟩
  have hsurj : Function.Surjective L := (L.bijective_of_denseRange_of_norm_le hKL hdense).2
  have hLi : L.IsInvertible :=
    ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le hsurj hKL
  have hinv (y : Y) : ‖L.inverse y‖ ≤ K * ‖y‖ :=
    ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le hsurj hKL y
  -- Apply Newton–Kantorovich with a derivative bound, `A = L⁻¹` and the bound `K g`:
  -- `I - L⁻¹ F'(x) = L⁻¹ (L - F'(x))`, so `‖I - L⁻¹ F'(x)‖ ≤ K g(‖x - ω‖)`.
  have hZ (x : X) (hx : x ∈ closedBall ω α) :
      ‖ContinuousLinearMap.id ℝ X - L.inverse ∘L fderiv ℝ F x‖ ≤ K * g ‖x - ω‖ := by
    have hgx : ‖L - fderiv ℝ F x‖ ≤ g ‖x - ω‖ := by
      simpa [norm_sub_rev] using hgF (x - ω) (mem_closedBall_iff_norm.1 hx)
    rw [← hLi.inverse_comp_self, ← ContinuousLinearMap.comp_sub]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hK.le ((norm_nonneg _).trans hgx)) fun v ↦ ?_
    refine (hinv _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (((L - fderiv ℝ F x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hgx (norm_nonneg v))) hK.le
  have hrad : K * δ + ∫ t in (0 : ℝ)..α, K * g t ≤ α := by
    rw [intervalIntegral.integral_const_mul]
    rw [le_sub_iff_add_le, le_div_iff₀ hK] at hαδ
    linarith
  obtain ⟨u, ⟨hu, hFu⟩, -⟩ := L.inverse.existsUnique_eq_zero_of_norm_id_sub_comp_fderiv_le
    (fun y y' h ↦ by simpa only [hLi.self_apply_inverse] using congrArg L h) hα
    (fun s hs t ht hst ↦ mul_le_mul_of_nonneg_left (hg hs ht hst) hK.le)
    ((hinv _).trans (mul_le_mul_of_nonneg_left hδ hK.le)) hZ hrad hKg
  exact ⟨u, hu, hFu, (ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt hsurj hKL
    ((mul_le_mul_of_nonneg_left (norm_fderiv_sub_le_of_mem_closedBall hg hgF hu) hK.le).trans_lt
      hKg)).bijective⟩

/-- **Local uniqueness in Plum's theorem.** If `F` is differentiable on the closed ball of radius
`α'` about `ω`, `g`, nondecreasing on `[0, α']`, majorizes the modulus of continuity of `F'` at `ω`
on that ball, and `δ < α'/K - G(α')`, then `F` has at most one zero with `‖u - ω‖ ≤ α'`. -/
theorem plum_zero_subsingleton (F : X → Y) (ω : X) (g : ℝ → ℝ) {K δ α' : ℝ}
    (hg : MonotoneOn g (Icc 0 α')) (hF : ∀ z ∈ closedBall ω α', DifferentiableAt ℝ F z)
    (hδ : ‖F ω‖ ≤ δ) (hKL : ∀ v, ‖v‖ ≤ K * ‖fderiv ℝ F ω v‖)
    (hgF : ∀ v, ‖v‖ ≤ α' → ‖fderiv ℝ F (ω + v) - fderiv ℝ F ω‖ ≤ g ‖v‖)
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
  have hα' : 0 ≤ α' := hs0.trans hsα'
  have hint {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ α') (hab : a ≤ b) :
      IntervalIntegrable g volume a b :=
    (hg.mono ((uIcc_of_le hab).trans_subset (Icc_subset_Icc ha hb))).intervalIntegrable
  -- `G(α') - G(s) = ∫ t in s..α', g t ≥ (α' - s) g(s)`, while the bounds give `< (α' - s) / K`.
  have hsplit := intervalIntegral.integral_interval_sub_left (hint le_rfl le_rfl hα')
    (hint le_rfl hsα' hs0)
  have hgs : (α' - s) * g s ≤ ∫ t in s..α', g t := by
    simpa using intervalIntegral.integral_mono_on hsα' intervalIntegrable_const
      (hint hs0 le_rfl hsα') fun t ht ↦ hg ⟨hs0, hsα'⟩ ⟨hs0.trans ht.1, ht.2⟩ ht.1
  -- On the ball of radius `s` the hypotheses hold with `s` in place of `α'`.
  have hFs (z : X) (hz : z ∈ closedBall ω s) : DifferentiableAt ℝ F z :=
    hF z (closedBall_subset_closedBall hsα' hz)
  have hgs' : MonotoneOn g (Icc 0 s) := hg.mono (Icc_subset_Icc_right hsα')
  have hgFs (v : X) (hv : ‖v‖ ≤ s) := hgF v (hv.trans hsα')
  have hLs := norm_sub_le_of_eq_zero hgs' hFs hK.le hδ hKL hgFs hu.2
  rw [← hs_def] at hLs
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hK] at hα'δ
  have hKg : K * g s < 1 := by
    by_contra! h1
    nlinarith [mul_le_mul_of_nonneg_left hgs hK.le,
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hsα')]
  -- Both zeros lie in the ball of radius `s`, where `F - L` is `g(s)`-Lipschitz.
  have h := norm_sub_sub_fderiv_le_of_mem_closedBall hgs' hFs hgFs
    (mem_closedBall_iff_norm.2 le_rfl : u ∈ closedBall ω s) (mem_closedBall_iff_norm.2 hwu)
  rw [hu.2, hw.2, sub_zero, zero_sub, norm_neg] at h
  have h1 : ‖u - w‖ ≤ K * g s * ‖u - w‖ :=
    (hKL _).trans ((mul_le_mul_of_nonneg_left h hK.le).trans_eq (mul_assoc _ _ _).symm)
  by_contra hne
  nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne)]

/-- The simplified Newton map `v ↦ -A (c + N (ω + v) - B v)` of a compact map `N` and a compact
operator `B` is a compact map. -/
private theorem isCompactMap_neg_apply_add_sub {N : X → Y} (hN : IsCompactMap N)
    {B : X →L[ℝ] Y} (hB : IsCompactOperator B) (A : Y →L[ℝ] X) (c : Y) (ω : X) :
    IsCompactMap fun v ↦ -A (c + N (ω + v) - B v) := by
  refine ⟨by have := hN.continuous; fun_prop, fun s hs ↦ ?_⟩
  obtain ⟨r, hr⟩ := hs.subset_closedBall 0
  -- The image lies in the image of a product of two compact sets.
  set Φ : Y × Y → X := fun p ↦ -A (c + p.1 - p.2)
  have hC : IsCompact (Φ '' (closure (N '' closedBall ω r) ×ˢ closure (B '' closedBall 0 r))) :=
    ((hN.isCompact_closure_image isBounded_closedBall).prod
      (hB.isCompact_closure_image_of_bounded isBounded_closedBall)).image (by fun_prop)
  refine hC.of_isClosed_subset isClosed_closure (closure_minimal ?_ hC.isClosed)
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨(N (ω + v), B v), ⟨subset_closure ⟨ω + v, ?_, rfl⟩,
    subset_closure ⟨v, hr hv, rfl⟩⟩, rfl⟩
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
  exact hr hv

section Compact

variable [CompleteSpace X] [CompleteSpace Y]

/-- The linearization `L₀ + N'(ω)` of a compact perturbation `L₀ + N` of a bijective operator
between Banach spaces is invertible once it satisfies an inverse bound. -/
private theorem isInvertible_add_fderiv {L₀ : X →L[ℝ] Y} {N : X → Y}
    (hL₀ : Function.Bijective L₀) (hN : IsCompactMap N) {K : ℝ}
    (hKL : ∀ v, ‖v‖ ≤ K * ‖L₀ v + fderiv ℝ N ω v‖) : (L₀ + fderiv ℝ N ω).IsInvertible :=
  (ContinuousLinearMap.isInvertible_iff_bijective.2
    hL₀).isInvertible_add_of_isCompactOperator_of_injective (hN.isCompactOperator_fderiv ω)
    (ContinuousLinearMap.injective_of_forall_norm_le (f := L₀ + fderiv ℝ N ω) (by simpa using hKL))

/-- **Plum's theorem, remainder form.** Let `L₀` be a bounded bijective operator between Banach
spaces and `N` a compact map, with residual `‖L₀ ω + N ω‖ ≤ δ` and inverse bound `K` for
`L = L₀ + N'(ω)`. If the linearization remainder `N(ω + v) - N(ω) - N'(ω) v` is at most `ρ` on
the sphere `‖v‖ = α`, `0 ≤ α` and `δ ≤ α / K - ρ`, then `L₀ u + N u = 0` has a solution with
`‖u - ω‖ ≤ α`. For a nondecreasing majorant `G` of the remainder this applies with `ρ = G(α)`.
Differentiability of `N` at `ω` is not assumed: where `N` is not differentiable, `N'(ω) = 0`. -/
theorem exists_zero_of_plum_remainder (L₀ : X →L[ℝ] Y) (N : X → Y) (ω : X) {K δ α ρ : ℝ}
    (hL₀ : Function.Bijective L₀) (hN : IsCompactMap N) (hα : 0 ≤ α)
    (hδ : ‖L₀ ω + N ω‖ ≤ δ) (hKL : ∀ v, ‖v‖ ≤ K * ‖L₀ v + fderiv ℝ N ω v‖)
    (hρ : ∀ v, ‖v‖ = α → ‖N (ω + v) - N ω - fderiv ℝ N ω v‖ ≤ ρ) (hαδ : δ ≤ α / K - ρ) :
    ∃ u ∈ closedBall ω α, L₀ u + N u = 0 := by
  have hLi := isInvertible_add_fderiv hL₀ hN hKL
  set N' := fderiv ℝ N ω
  rcases le_or_gt K 0 with hK | hK
  · -- For `K ≤ 0` the space `X` is trivial, and so is `Y`, the image of `L₀ + N'`.
    refine ⟨ω, mem_closedBall_self hα, ?_⟩
    obtain ⟨w, hw⟩ := hLi.surjective (L₀ ω + N ω)
    rw [← hw, norm_le_zero_iff.1 ((hKL w).trans
      (mul_nonpos_of_nonpos_of_nonneg hK (norm_nonneg _))), map_zero]
  rcases hα.eq_or_lt with rfl | hα0
  · -- For `α = 0` the bounds force `L₀ ω + N ω = 0`.
    have hρ0 := hρ 0 norm_zero
    rw [add_zero, sub_self, map_zero, sub_zero, norm_zero] at hρ0
    rw [zero_div] at hαδ
    exact ⟨ω, mem_closedBall_self le_rfl, norm_le_zero_iff.1 (by linarith)⟩
  have hinv (y : Y) : ‖(L₀ + N').inverse y‖ ≤ K * ‖y‖ :=
    ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le hLi.surjective
      (by simpa using hKL) y
  -- The simplified Newton map `v ↦ v - L⁻¹ (L₀ (ω + v) + N (ω + v))`.
  set T : X → X := fun v ↦ -(L₀ + N').inverse (L₀ ω + N (ω + v) - N' v)
  have hTc : IsCompactMap T :=
    isCompactMap_neg_apply_add_sub hN (hN.isCompactOperator_fderiv ω) _ _ ω
  -- On the sphere, `‖T v‖ ≤ K (δ + ρ) ≤ α`.
  have hT (v : X) (hv : ‖v‖ = α) : ‖T v‖ ≤ α := by
    have hsplit : L₀ ω + N (ω + v) - N' v = (L₀ ω + N ω) + (N (ω + v) - N ω - N' v) := by abel
    rw [le_sub_iff_add_le, le_div_iff₀ hK] at hαδ
    calc ‖T v‖ ≤ K * ‖L₀ ω + N (ω + v) - N' v‖ := (norm_neg _).trans_le (hinv _)
      _ ≤ K * (δ + ρ) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hδ (hρ v hv))) hK.le
      _ ≤ α := by linarith
  obtain ⟨v, hv, hTv⟩ := leraySchauderFixedPoint_closedBall hα0 hTc.continuous.continuousOn
    (hTc.isCompact_closure_image isBounded_closedBall) fun u hu θ hθ huθ ↦ by
    have hu' : ‖u‖ ≤ θ * α := by
      rw [huθ, norm_smul, Real.norm_of_nonneg hθ.1.le]
      exact mul_le_mul_of_nonneg_left (hT u hu) hθ.1.le
    linarith [mul_lt_of_lt_one_left hα0 hθ.2]
  refine ⟨ω + v, ?_, ?_⟩
  · rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
  -- A fixed point satisfies `L v = -(L₀ ω + N (ω + v) - N' v)`.
  have hLv := congrArg (L₀ + N') hTv
  simp only [T, map_neg, hLi.self_apply_inverse] at hLv
  rw [map_add, ← neg_add_cancel (L₀ ω + N (ω + v) - N' v), hLv, add_apply]
  abel

/-- **Plum's theorem, compact case.** Let `L₀` be a bounded bijective operator between Banach
spaces and `N` a compact map, differentiable on the closed ball of radius `α` about `ω`. With
residual `‖L₀ ω + N ω‖ ≤ δ`, inverse bound `K` for `L = L₀ + N'(ω)`, a majorant `g`,
nondecreasing on `[0, α]`, of the modulus of continuity of `N'` at `ω` on that ball,
`G(α) = ∫₀^α g`, `0 ≤ α` and `δ ≤ α / K - G(α)`, the equation `L₀ u + N u = 0` has a solution
with `‖u - ω‖ ≤ α`, at which the derivative `L₀ + N'(u)` is bijective when `K g(α) < 1`. -/
theorem exists_zero_of_plum_compact (L₀ : X →L[ℝ] Y) (N : X → Y) (ω : X) (g : ℝ → ℝ)
    {K δ α : ℝ} (hL₀ : Function.Bijective L₀) (hN : IsCompactMap N) (hα : 0 ≤ α)
    (hg : MonotoneOn g (Icc 0 α)) (hNd : ∀ z ∈ closedBall ω α, DifferentiableAt ℝ N z)
    (hδ : ‖L₀ ω + N ω‖ ≤ δ) (hKL : ∀ v, ‖v‖ ≤ K * ‖L₀ v + fderiv ℝ N ω v‖)
    (hgN : ∀ v, ‖v‖ ≤ α → ‖fderiv ℝ N (ω + v) - fderiv ℝ N ω‖ ≤ g ‖v‖)
    (hαδ : δ ≤ α / K - ∫ t in (0 : ℝ)..α, g t) :
    ∃ u ∈ closedBall ω α, L₀ u + N u = 0 ∧
      (K * g α < 1 → Function.Bijective (L₀ + fderiv ℝ N u)) := by
  -- On the sphere `‖v‖ = α` the remainder is at most `G(α)`.
  have hrem (v : X) (hv : ‖v‖ = α) :
      ‖N (ω + v) - N ω - fderiv ℝ N ω v‖ ≤ ∫ t in (0 : ℝ)..α, g t := by
    rw [← hv]
    refine norm_add_sub_sub_fderiv_le_integral ω v (fun w hw ↦ hNd _ ?_) (hv ▸ hg)
      fun w hw ↦ hgN w (hw.trans_eq hv)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hw.trans_eq hv
  obtain ⟨u, hu, hFu⟩ := exists_zero_of_plum_remainder L₀ N ω hL₀ hN hα hδ hKL hrem hαδ
  refine ⟨u, hu, hFu, fun hKg ↦ ?_⟩
  -- `‖L₀ + N'(u) - L‖ = ‖N'(u) - N'(ω)‖ ≤ g(α)`, and `K g(α) < 1`.
  have hlt : K * ‖(L₀ + fderiv ℝ N u) - (L₀ + fderiv ℝ N ω)‖ < 1 := by
    rw [add_sub_add_left_eq_sub]
    rcases le_or_gt K 0 with hK | hK
    · exact (mul_nonpos_of_nonpos_of_nonneg hK (norm_nonneg _)).trans_lt one_pos
    exact (mul_le_mul_of_nonneg_left (norm_fderiv_sub_le_of_mem_closedBall hg hgN hu)
      hK.le).trans_lt hKg
  exact (ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt
    (isInvertible_add_fderiv hL₀ hN hKL).surjective (by simpa using hKL) hlt).bijective

end Compact

end TauCeti
