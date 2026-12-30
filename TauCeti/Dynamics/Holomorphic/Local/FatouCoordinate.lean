/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TauCeti.Dynamics.AbelEquation
public import TauCeti.Dynamics.Holomorphic.Local.Flower
public import TauCeti.Dynamics.Holomorphic.Local.TangentToIdentity
import TauCeti.Analysis.ODE.Gronwall.Discrete

/-!
# Fatou coordinates

Let `g z = z + a z ^ (n + 1) + ⋯`, with `n ≥ 1` and `a ≠ 0`, be a holomorphic germ at `0` in `ℂ`,
and let `P` be one of its attracting petals (see `TauCeti.Dynamics.Holomorphic.Local.Flower`). A
*Fatou coordinate* on `P` is an injective holomorphic function `α` on `P` with
`α (g z) = α z + 1`: in the coordinate `α` the germ is the translation by `1`. This is the normal
form of a holomorphic germ on a petal at a parabolic fixed point, from which the dynamics of
parabolic basins is studied.

In the coordinate `w = -1 / (n a z ^ n)` the germ becomes a map `G w = w + 1 + O(|w| ^ (-1 / n))`
near `∞`, defined on a right half-plane. The first part of this file solves Abel's equation
`α (G w) = α w + 1` for such near-translations of a half-plane. The second part transports the
solution to the petals `TauCeti.flowerPetal n c R` around the attracting directions of `g`, and
spreads it from the part of the petal lying over the half-plane to the whole petal along the orbits,
by `TauCeti.exists_eqOn_differentiableOn_apply_eq_add_one`.

## Main definitions

* `TauCeti.petalCoord n a`: the coordinate `w = -1 / (n a z ^ n)` in which the germ is close to the
  translation by `1`.
* `TauCeti.petalInv n c`: its inverse on the petals around `c`.

## Main results

* `TauCeti.eventually_exists_fatou_coordinate_halfPlane`: a holomorphic map `G` of a right
  half-plane with `‖G w - (w + 1)‖ ≤ M (Re w) ^ (-δ)`, `δ > 0`, has on every right half-plane far
  enough to the right a holomorphic solution of Abel's equation that is a translation up to a
  relative error `1 / 2`.
* `TauCeti.eventually_exists_fatou_coordinate_flowerPetal`: Fatou coordinates on the petals
  `TauCeti.flowerPetal n c R` around an attracting vector `c`, for all large `R`. Over a right
  half-plane of the coordinate `w = -1 / (n a z ^ n)` they are translations up to a relative error
  `1 / 2`.

## Proof

For the near-translation `G`, Cauchy's estimate bounds the derivative of `G w - (w + 1)` by a
multiple of `(Re w) ^ (-1 - δ)`. Orbits move to the right with speed at least `1 / 2`, so along two
orbits starting at `u` and `v` the differences `G^[k] u - G^[k] v` change by summable relative
amounts, and they stay within `‖u - v‖ / 2` of `u - v` far enough to the right. Hence the limit
`α w = lim (G^[k] w - G^[k] w₀)` exists, locally uniformly; it is holomorphic, it satisfies
`α (G w) = α w + 1` because `G^[k + 1] w₀ - G^[k] w₀ → 1`, and it is a translation up to a relative
error `1 / 2`, hence injective.

## References

* J. Milnor, *Dynamics in One Complex Variable: Introductory Lectures*, Stony Brook IMS preprint
  1990/5, arXiv:math/9201272, §7, Theorem 7.7, for Fatou coordinates on a petal.
* L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext, Springer, 1993, Chapter II, on
  parabolic fixed points and their Fatou coordinates.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function Metric Set Topology

namespace TauCeti

/-! ### Near-translations of a right half-plane -/

section HalfPlane

variable {G : ℂ → ℂ} {R M δ t : ℝ}

/-- The constant in the decay hypothesis is nonnegative. -/
private lemma nonneg_of_norm_sub_le (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) :
    0 ≤ M := by
  set x : ℝ := max R 0 + 1
  have hx : 0 < x := by positivity
  have h := (norm_nonneg _).trans (hGM x (by simp [x]; linarith [le_max_left R 0]))
  rw [ofReal_re] at h
  exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos hx _)

/-- Cauchy's estimate turns the decay of `G w - (w + 1)` into a Lipschitz bound for this
difference on the half-plane `t ≤ Re w`. -/
private lemma norm_sub_sub_le (hδ : 0 < δ) (hG : DifferentiableOn ℂ G {w | R < w.re})
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) {t : ℝ} (ht : 0 < t)
    (htR : 2 * R < t) {u v : ℂ} (hu : t ≤ u.re) (hv : t ≤ v.re) :
    ‖(G u - (u + 1)) - (G v - (v + 1))‖ ≤ M * (t / 2) ^ (-(1 + δ)) * ‖u - v‖ := by
  have hM := nonneg_of_norm_sub_le hGM
  set ε : ℂ → ℂ := fun w => G w - (w + 1)
  have hεd : DifferentiableOn ℂ ε {w | R < w.re} :=
    hG.sub ((differentiable_id.add_const 1).differentiableOn)
  refine (convex_halfSpace_re_ge t).norm_image_sub_le_of_norm_deriv_le (f := ε)
    (fun w hw => hεd.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show R < w.re by linarith [show t ≤ w.re from hw]))) (fun w hw => ?_) hv hu
  have hw : t ≤ w.re := hw
  have hr : 0 < w.re / 2 := by linarith
  have hball : closedBall w (w.re / 2) ⊆ {z | w.re / 2 ≤ z.re} := fun z hz => by
    have h1 := abs_re_le_norm (z - w)
    rw [mem_closedBall, dist_eq_norm] at hz
    simp only [sub_re] at h1
    simp only [mem_ofPred_eq]
    linarith [(abs_le.1 (h1.trans hz)).1]
  have hd : DiffContOnCl ℂ ε (ball w (w.re / 2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball w hr.ne']
    exact hεd.mono fun z hz => show R < z.re by linarith [show w.re / 2 ≤ z.re from hball hz]
  have hle := norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (C := M * (w.re / 2) ^ (-δ)) fun z hz => by
      have hz' : w.re / 2 ≤ z.re := hball (sphere_subset_closedBall hz)
      exact (hGM z (by linarith)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hz' (by linarith)) hM)
  calc ‖deriv ε w‖ ≤ M * (w.re / 2) ^ (-δ) / (w.re / 2) := hle
    _ = M * (w.re / 2) ^ (-(1 + δ)) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one hr.ne']
        ring_nf
    _ ≤ M * (t / 2) ^ (-(1 + δ)) := by
        gcongr ?_ * ?_
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

/-- The Lipschitz constants of `G w - (w + 1)` along the orbits starting in `t ≤ Re w`. -/
private def lipBound (M δ t : ℝ) (k : ℕ) : ℝ :=
  M * ((t + k / 2) / 2) ^ (-(1 + δ))

private lemma lipBound_nonneg (hM : 0 ≤ M) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ lipBound M δ t k :=
  mul_nonneg hM (Real.rpow_nonneg (by positivity) _)

private lemma summable_lipBound (hδ : 0 < δ) {t : ℝ} (ht : 0 < t) :
    Summable (lipBound M δ t) := by
  have h := (Real.summable_one_div_nat_add_rpow (2 * t) (1 + δ)).2 (by linarith)
  refine (h.mul_left (M * 4 ^ (1 + δ))).congr fun k => ?_
  have hk : 0 < (k : ℝ) + 2 * t := by positivity
  rw [lipBound, abs_of_pos hk, show (t + k / 2) / 2 = ((k : ℝ) + 2 * t) / 4 by ring,
    Real.div_rpow hk.le (by norm_num), Real.rpow_neg hk.le, Real.rpow_neg (by norm_num)]
  field_simp

private lemma tendsto_tsum_lipBound (hδ : 0 < δ) :
    Tendsto (fun t => ∑' k, lipBound M δ t k) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∑' _ : ℕ, (0 : ℝ) := tsum_zero.symm
  rw [h0]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => ‖lipBound M δ 1 k‖)
    (summable_lipBound hδ one_pos).norm (fun k => ?_) ?_
  · have h : Tendsto (fun t : ℝ => (t + k / 2) / 2) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const two_pos
    simp only [lipBound]
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 + δ)).comp h).const_mul M
  · filter_upwards [eventually_ge_atTop 1] with t ht k
    rw [lipBound, lipBound, norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg
      (by positivity) _), Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    gcongr ?_ * ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)


/-- The levels `t` beyond which the estimates for a near-translation hold. -/
private structure IsGoodLevel (R M δ t : ℝ) : Prop where
  pos : 0 < t
  two_mul_lt : 2 * R < t
  pow_le : M * t ^ (-δ) ≤ 1 / 2
  tsum_le : ∑' k, lipBound M δ t k ≤ 1 / 4

private lemma eventually_isGoodLevel (hδ : 0 < δ) : ∀ᶠ t in atTop, IsGoodLevel R M δ t := by
  have hpow : Tendsto (fun t : ℝ => M * t ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul M
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2 * R),
    hpow.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    (tendsto_tsum_lipBound (M := M) hδ).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht htR hMt hL
  exact ⟨ht, htR, hMt, hL⟩

private lemma IsGoodLevel.lt (ht : IsGoodLevel R M δ t) : R < t := by
  rcases le_or_gt 0 R with _ | _ <;> linarith [ht.pos, ht.two_mul_lt]

/-- A near-translation moves the half-plane `t ≤ Re w` to the right by at least `1 / 2`. -/
private lemma IsGoodLevel.re_add_half_le (ht : IsGoodLevel R M δ t) (hδ : 0 < δ)
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) {w : ℂ} (hw : t ≤ w.re) :
    w.re + 1 / 2 ≤ (G w).re := by
  have h1 := (abs_le.1 ((abs_re_le_norm _).trans (hGM w (by linarith [ht.lt])))).1
  have h2 : M * w.re ^ (-δ) ≤ M * t ^ (-δ) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ht.pos hw (by linarith)) (nonneg_of_norm_sub_le hGM)
  simp only [sub_re, add_re, one_re] at h1
  linarith [ht.pow_le]

private lemma IsGoodLevel.le_re_iterate (ht : IsGoodLevel R M δ t) (hδ : 0 < δ)
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) {w : ℂ} (hw : t ≤ w.re)
    (k : ℕ) : w.re + k / 2 ≤ (G^[k] w).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    have := ht.re_add_half_le hδ hGM (w := G^[k] w)
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    push_cast
    linarith

private lemma IsGoodLevel.mapsTo (ht : IsGoodLevel R M δ t) (hδ : 0 < δ)
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) :
    MapsTo G {w | t < w.re} {w | t < w.re} := fun w (hw : t < w.re) =>
  mem_ofPred.2 (by linarith [ht.re_add_half_le hδ hGM hw.le])

/-- Two orbits starting in `t ≤ Re w` move by amounts that differ by at most `1 / 2` of their
initial distance. -/
private lemma IsGoodLevel.norm_iterate_sub_sub_le (ht : IsGoodLevel R M δ t) (hδ : 0 < δ)
    (hG : DifferentiableOn ℂ G {w | R < w.re})
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) {u v : ℂ} (hu : t ≤ u.re)
    (hv : t ≤ v.re) (k : ℕ) :
    ‖(G^[k + 1] u - G^[k + 1] v) - (G^[k] u - G^[k] v)‖ ≤
        lipBound M δ t k * ‖G^[k] u - G^[k] v‖ ∧
      ‖(G^[k] u - G^[k] v) - (u - v)‖ ≤ ‖u - v‖ / 2 := by
  have hLnn := lipBound_nonneg (δ := δ) (nonneg_of_norm_sub_le hGM) ht.pos.le
  have hpart (k : ℕ) : ∑ j ∈ Finset.range k, lipBound M δ t j ≤ 1 / 4 :=
    ((summable_lipBound hδ ht.pos).sum_le_tsum _ fun j _ => hLnn j).trans ht.tsum_le
  have hd (k : ℕ) : ‖(G^[k + 1] u - G^[k + 1] v) - (G^[k] u - G^[k] v)‖ ≤
      lipBound M δ t k * ‖G^[k] u - G^[k] v‖ := by
    have hk : (0 : ℝ) ≤ k / 2 := by positivity
    rw [iterate_succ_apply', iterate_succ_apply']
    calc _ = ‖(G (G^[k] u) - (G^[k] u + 1)) - (G (G^[k] v) - (G^[k] v + 1))‖ := by
          congr 1
          ring
      _ ≤ _ := norm_sub_sub_le hδ hG hGM (by linarith [ht.pos]) (by linarith [ht.two_mul_lt])
          (by linarith [ht.le_re_iterate hδ hGM hu k])
          (by linarith [ht.le_re_iterate hδ hGM hv k])
  refine ⟨hd k, ?_⟩
  have h := norm_sub_le_exp_sub_one_mul_of_norm_succ_sub_le (d := fun k => G^[k] u - G^[k] v)
    (fun j _ => hLnn j) (n := k) fun j _ => hd j
  simp only [iterate_zero_apply] at h
  have hexp : Real.exp (∑ j ∈ Finset.range k, lipBound M δ t j) ≤ 3 / 2 := by
    refine (Real.exp_le_exp.2 (hpart k)).trans ?_
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  calc _ ≤ (Real.exp (∑ j ∈ Finset.range k, lipBound M δ t j) - 1) * ‖u - v‖ := h
    _ ≤ (3 / 2 - 1) * ‖u - v‖ := by gcongr
    _ = ‖u - v‖ / 2 := by ring

/-- The terms `(G^[k + 1] w - G^[k + 1] w₀) - (G^[k] w - G^[k] w₀)` of the telescoping series
whose sum, plus `w - w₀`, is the Fatou coordinate of a near-translation. -/
private def coordTerm (G : ℂ → ℂ) (w₀ w : ℂ) (k : ℕ) : ℂ :=
  (G^[k + 1] w - G^[k + 1] w₀) - (G^[k] w - G^[k] w₀)

/-- The Fatou coordinate of a near-translation `G`, normalized to vanish at `w₀`. -/
private def halfPlaneCoord (G : ℂ → ℂ) (w₀ w : ℂ) : ℂ :=
  (w - w₀) + ∑' k, coordTerm G w₀ w k

private lemma IsGoodLevel.norm_coordTerm_le (ht : IsGoodLevel R M δ t) (hδ : 0 < δ)
    (hG : DifferentiableOn ℂ G {w | R < w.re})
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) {w₀ w : ℂ}
    (hw₀ : t ≤ w₀.re) (hw : t ≤ w.re) (k : ℕ) :
    ‖coordTerm G w₀ w k‖ ≤ 2 * ‖w - w₀‖ * lipBound M δ t k := by
  obtain ⟨h1, h2⟩ := ht.norm_iterate_sub_sub_le hδ hG hGM hw hw₀ k
  have h3 : ‖G^[k] w - G^[k] w₀‖ ≤ 2 * ‖w - w₀‖ := by
    linarith [norm_le_norm_add_norm_sub' (G^[k] w - G^[k] w₀) (w - w₀), norm_nonneg (w - w₀)]
  calc ‖coordTerm G w₀ w k‖ ≤ lipBound M δ t k * ‖G^[k] w - G^[k] w₀‖ := h1
    _ ≤ lipBound M δ t k * (2 * ‖w - w₀‖) := by
        gcongr
        exact lipBound_nonneg (nonneg_of_norm_sub_le hGM) ht.pos.le k
    _ = _ := by ring

private lemma IsGoodLevel.tendsto_halfPlaneCoord (ht : IsGoodLevel R M δ t) (hδ : 0 < δ)
    (hG : DifferentiableOn ℂ G {w | R < w.re})
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) {w₀ w : ℂ}
    (hw₀ : t ≤ w₀.re) (hw : t ≤ w.re) :
    Tendsto (fun N => G^[N] w - G^[N] w₀) atTop (𝓝 (halfPlaneCoord G w₀ w)) := by
  have hs : Summable (coordTerm G w₀ w) := ((summable_lipBound hδ ht.pos).mul_left
    (2 * ‖w - w₀‖)).of_norm_bounded (ht.norm_coordTerm_le hδ hG hGM hw₀ hw)
  refine (hs.hasSum.tendsto_sum_nat.const_add (w - w₀)).congr fun N => ?_
  simp only [coordTerm]
  rw [Finset.sum_range_sub (fun k => G^[k] w - G^[k] w₀)]
  simp

/-- The Fatou coordinate of a near-translation is holomorphic: its series converges uniformly on
the bounded parts of the half-plane. -/
private lemma IsGoodLevel.differentiableOn_halfPlaneCoord (ht : IsGoodLevel R M δ t)
    (hδ : 0 < δ) (hG : DifferentiableOn ℂ G {w | R < w.re})
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) {w₀ : ℂ}
    (hw₀ : t ≤ w₀.re) : DifferentiableOn ℂ (halfPlaneCoord G w₀) {w | t < w.re} := by
  intro w₁ hw₁
  have hsub : {w : ℂ | t < w.re} ⊆ {w | R < w.re} := fun w (hw : t < w.re) => ht.lt.trans hw
  have hGk (k : ℕ) : DifferentiableOn ℂ G^[k] {w | t < w.re} :=
    (hG.mono hsub).iterate (ht.mapsTo hδ hGM) k
  set U := {w : ℂ | t < w.re} ∩ ball w₀ (‖w₁ - w₀‖ + 1)
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have hw₁U : w₁ ∈ U := ⟨hw₁, by rw [mem_ball, dist_eq_norm]; linarith⟩
  have hsum : DifferentiableOn ℂ (fun w => ∑' k, coordTerm G w₀ w k) U :=
    differentiableOn_tsum_of_summable_norm ((summable_lipBound hδ ht.pos).mul_left
      (2 * (‖w₁ - w₀‖ + 1))) (fun k => ((((hGk (k + 1)).sub_const _).sub
        ((hGk k).sub_const _))).mono inter_subset_left) hU fun k w hw => by
      refine (ht.norm_coordTerm_le hδ hG hGM hw₀ (le_of_lt hw.1) k).trans ?_
      have : ‖w - w₀‖ ≤ ‖w₁ - w₀‖ + 1 := by
        rw [← dist_eq_norm]
        exact (mem_ball.1 hw.2).le
      gcongr
      exact lipBound_nonneg (nonneg_of_norm_sub_le hGM) ht.pos.le k
  exact (((differentiableOn_id.sub_const w₀).add hsum).differentiableAt
    (hU.mem_nhds hw₁U)).differentiableWithinAt

/-- The Fatou coordinate of a near-translation solves Abel's equation. -/
private lemma IsGoodLevel.halfPlaneCoord_apply (ht : IsGoodLevel R M δ t) (hδ : 0 < δ)
    (hG : DifferentiableOn ℂ G {w | R < w.re})
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) {w₀ w : ℂ}
    (hw₀ : t ≤ w₀.re) (hw : t < w.re) :
    halfPlaneCoord G w₀ (G w) = halfPlaneCoord G w₀ w + 1 := by
  -- The orbit of `w₀` moves by steps tending to `1`.
  have hstep₀ : Tendsto (fun N => G^[N + 1] w₀ - G^[N] w₀) atTop (𝓝 1) := by
    have hre : Tendsto (fun N : ℕ => w₀.re + N / 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
    have h0 : Tendsto (fun N : ℕ => M * (w₀.re + N / 2) ^ (-δ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hδ).comp hre).const_mul M
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun N => ?_) h0
    have hN := ht.le_re_iterate hδ hGM hw₀ N
    rw [iterate_succ_apply', show G (G^[N] w₀) - G^[N] w₀ - 1 =
      G (G^[N] w₀) - (G^[N] w₀ + 1) by ring]
    refine (hGM _ (by linarith [ht.lt, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])).trans
      (mul_le_mul_of_nonneg_left ?_ (nonneg_of_norm_sub_le hGM))
    exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.pos, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
      hN (by linarith)
  have h2 : Tendsto (fun N => G^[N] (G w) - G^[N] w₀) atTop
      (𝓝 (halfPlaneCoord G w₀ w + 1)) := by
    refine (((ht.tendsto_halfPlaneCoord hδ hG hGM hw₀ hw.le).comp
      (tendsto_add_atTop_nat 1)).add hstep₀).congr fun N => ?_
    simp only [comp_apply, iterate_succ_apply]
    ring
  exact tendsto_nhds_unique (ht.tendsto_halfPlaneCoord hδ hG hGM hw₀
    (le_of_lt (ht.mapsTo hδ hGM hw))) h2

/-- **Fatou coordinates of a near-translation.** Let `G` be holomorphic on a right half-plane, with
`‖G w - (w + 1)‖ ≤ M (Re w) ^ (-δ)` for some `δ > 0`. Then on every right half-plane
`R' < Re w` with `R'` large enough, `G` maps the half-plane into itself and Abel's equation
`α (G w) = α w + 1` has a holomorphic solution `α` that is a translation up to a relative error
`1 / 2`: `‖α u - α v - (u - v)‖ ≤ ‖u - v‖ / 2`. In particular `α` is injective there. -/
theorem eventually_exists_fatou_coordinate_halfPlane (hδ : 0 < δ)
    (hG : DifferentiableOn ℂ G {w | R < w.re})
    (hGM : ∀ w : ℂ, R < w.re → ‖G w - (w + 1)‖ ≤ M * w.re ^ (-δ)) :
    ∀ᶠ R' in atTop, MapsTo G {w | R' < w.re} {w | R' < w.re} ∧ ∃ α : ℂ → ℂ,
      DifferentiableOn ℂ α {w | R' < w.re} ∧
      (∀ u v : ℂ, R' < u.re → R' < v.re → ‖α u - α v - (u - v)‖ ≤ ‖u - v‖ / 2) ∧
      ∀ w : ℂ, R' < w.re → α (G w) = α w + 1 := by
  filter_upwards [eventually_isGoodLevel hδ] with t ht
  set w₀ : ℂ := ((t + 1 : ℝ) : ℂ)
  have hw₀ : t ≤ w₀.re := by simp [w₀]
  refine ⟨ht.mapsTo hδ hGM, halfPlaneCoord G w₀, ht.differentiableOn_halfPlaneCoord hδ hG hGM hw₀,
    fun u v hu hv => ?_, fun w hw => ht.halfPlaneCoord_apply hδ hG hGM hw₀ hw⟩
  have h := ((ht.tendsto_halfPlaneCoord hδ hG hGM hw₀ hu.le).sub
    (ht.tendsto_halfPlaneCoord hδ hG hGM hw₀ hv.le)).sub_const (u - v)
  refine le_of_tendsto' h.norm fun N => ?_
  rw [sub_sub_sub_cancel_right]
  exact (ht.norm_iterate_sub_sub_le hδ hG hGM hu.le hv.le N).2

end HalfPlane

/-! ### Fatou coordinates on the petals of a germ -/

section Germ

variable {n : ℕ} {a c : ℂ} {g : ℂ → ℂ}

/-- The coordinate `w = -1 / (n a z ^ n)` near `0`, in which a germ `z + a z ^ (n + 1) + ⋯` is close
to the translation by `1`. -/
def petalCoord (n : ℕ) (a z : ℂ) : ℂ := (-(n * a * z ^ n))⁻¹

/-- The defining formula of `TauCeti.petalCoord`. -/
theorem petalCoord_def (n : ℕ) (a z : ℂ) : petalCoord n a z = (-(n * a * z ^ n))⁻¹ := by
  rw [petalCoord]

/-- The inverse `w ↦ c w ^ (-1 / n)` of `TauCeti.petalCoord` on the petals around `c`, for
`n a c ^ n = -1`. -/
def petalInv (n : ℕ) (c w : ℂ) : ℂ := c * w⁻¹ ^ (n⁻¹ : ℂ)

/-- The defining formula of `TauCeti.petalInv`. -/
theorem petalInv_def (n : ℕ) (c w : ℂ) : petalInv n c w = c * w⁻¹ ^ (n⁻¹ : ℂ) := by
  rw [petalInv]

/-- `TauCeti.petalInv` is a right inverse of the coordinate `TauCeti.petalCoord`. -/
theorem petalCoord_petalInv (hn : n ≠ 0) (hc : n * a * c ^ n = -1) (w : ℂ) :
    petalCoord n a (petalInv n c w) = w := by
  rw [petalCoord, petalInv, mul_pow, cpow_nat_inv_pow _ hn,
    show -(n * a * (c ^ n * w⁻¹)) = w⁻¹ by linear_combination (-w⁻¹) * hc, inv_inv]

/-- On the petals around `c`, `TauCeti.petalInv` is a left inverse of the coordinate
`TauCeti.petalCoord`. -/
theorem petalInv_petalCoord_of_mem (hn : n ≠ 0) (hc : n * a * c ^ n = -1) {R : ℝ} {z : ℂ}
    (hz : z ∈ flowerPetal n c R) : petalInv n c (petalCoord n a z) = z := by
  obtain ⟨t, -, rfl⟩ := mem_flowerPetal.1 hz
  have ht : c * t ^ (n⁻¹ : ℂ) = petalInv n c t⁻¹ := by rw [petalInv, inv_inv]
  rw [ht, petalCoord_petalInv hn hc]

/-- `TauCeti.petalInv` maps the region `R < Re w + |Im w|`, and in particular the half-plane
`R < Re w` if `R ≥ 0`, into the petal `TauCeti.flowerPetal n c R`. -/
theorem petalInv_mem_flowerPetal (n : ℕ) (c : ℂ) {R : ℝ} {w : ℂ} (hw : w ≠ 0)
    (h : R < w.re + |w.im|) : petalInv n c w ∈ flowerPetal n c R :=
  mem_flowerPetal.2 ⟨w⁻¹, (lt_inv_re_add_abs_im_iff (inv_ne_zero hw)).1 (by rwa [inv_inv]), rfl⟩

private lemma norm_petalInv (c w : ℂ) : ‖petalInv n c w‖ = ‖c‖ * ‖w‖ ^ (-(n : ℝ)⁻¹) := by
  rw [petalInv, norm_mul, show (n⁻¹ : ℂ) = ((n : ℝ)⁻¹ : ℝ) by push_cast; rfl, norm_cpow_real,
    norm_inv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

private lemma differentiableAt_petalCoord (hna : (n : ℂ) * a ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (petalCoord n a) z :=
  (by fun_prop : DifferentiableAt ℂ (fun z => -(n * a * z ^ n)) z).inv (by simp [hna, hz])

/-- Near `0`, an analytic germ `g z = z + a z ^ (n + 1) + ⋯` is holomorphic, vanishes only at `0`,
and moves the coordinate `TauCeti.petalCoord` by `1` up to an error `O(z)`. -/
private lemma exists_pos_forall_petalCoord (hn : n ≠ 0) (ha : a ≠ 0) (hg : AnalyticAt ℂ g 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    ∃ ρ > 0, ∃ C > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → DifferentiableAt ℂ g z ∧ g z ≠ 0 ∧
      ‖petalCoord n a (g z) - petalCoord n a z - 1‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC0, hCE⟩ := (isBigO_inv_sub_inv_sub_one_of_isBigO_sub_add_mul_pow
    (Nat.cast_ne_zero.2 hn) ha (hg.isBigO_sub_add_mul_pow_of_isLittleO hga)).exists_pos
  have hloc : ∀ᶠ z in 𝓝[≠] 0, DifferentiableAt ℂ g z ∧ g z ≠ 0 ∧
      ‖petalCoord n a (g z) - petalCoord n a z - 1‖ ≤ C * ‖z‖ := by
    filter_upwards [nhdsWithin_le_nhds hg.eventually_analyticAt,
      (tendsto_div_self_of_isLittleO_sub_add_mul_pow hn hga).eventually_ne one_ne_zero,
      hCE.bound] with z hza hqz hzE
    exact ⟨hza.differentiableAt, fun h => hqz (by simp [h]), hzE⟩
  obtain ⟨ρ, hρ, hρloc⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hloc)
  exact ⟨ρ, hρ, C, hC0, fun z hz hzρ => hρloc (by rwa [dist_zero_right]) hz⟩

/-- In the coordinate `TauCeti.petalCoord`, an analytic germ `g z = z + a z ^ (n + 1) + ⋯` is a
near-translation of a right half-plane, with decay exponent `1 / n`. -/
private lemma exists_nearTranslation (hc : n * a * c ^ n = -1) (hg : AnalyticAt ℂ g 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    ∃ R₁ M : ℝ, DifferentiableOn ℂ (fun w => petalCoord n a (g (petalInv n c w))) {w | R₁ < w.re} ∧
      ∀ w : ℂ, R₁ < w.re →
        ‖petalCoord n a (g (petalInv n c w)) - (w + 1)‖ ≤ M * w.re ^ (-(n : ℝ)⁻¹) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  have ha : a ≠ 0 := by rintro rfl; simp at hc
  have hc0 : c ≠ 0 := by rintro rfl; simp [hn] at hc
  have hna : (n : ℂ) * a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hn) ha
  obtain ⟨ρ, hρ, C, hC0, hloc⟩ := exists_pos_forall_petalCoord hn ha hg hga
  have hδ : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hZt : Tendsto (fun r : ℝ => ‖c‖ * r ^ (-(n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul ‖c‖
  obtain ⟨R₁, hR₁, hR₁ρ⟩ := ((eventually_gt_atTop 0).and (hZt.eventually (gt_mem_nhds hρ))).exists
  -- Over the half-plane `R₁ < Re w`, the point `petalInv n c w` is close to `0`.
  have hZw {w : ℂ} (hw : R₁ < w.re) : w ≠ 0 ∧ petalInv n c w ≠ 0 ∧ ‖petalInv n c w‖ < ρ ∧
      ‖petalInv n c w‖ ≤ ‖c‖ * w.re ^ (-(n : ℝ)⁻¹) := by
    have hre : 0 < w.re := hR₁.trans hw
    have hw0 : w ≠ 0 := fun h => by simp [h] at hre
    have hle : ‖petalInv n c w‖ ≤ ‖c‖ * w.re ^ (-(n : ℝ)⁻¹) := by
      rw [norm_petalInv]
      gcongr ‖c‖ * ?_
      exact Real.rpow_le_rpow_of_nonpos hre (re_le_norm w) (by linarith)
    refine ⟨hw0, mul_ne_zero hc0 (by simp [cpow_eq_zero_iff, hw0]), hle.trans_lt
      (lt_of_le_of_lt ?_ hR₁ρ), hle⟩
    gcongr ‖c‖ * ?_
    exact Real.rpow_le_rpow_of_nonpos hR₁ hw.le (by linarith)
  refine ⟨R₁, C * ‖c‖, fun w (hw : R₁ < w.re) => ?_, fun w hw => ?_⟩
  · obtain ⟨hw0, hZ0, hZρ, -⟩ := hZw hw
    have hslit : w⁻¹ ∈ slitPlane := by
      rw [mem_slitPlane_iff, inv_re]
      exact .inl (div_pos (hR₁.trans hw) (normSq_pos.2 hw0))
    have hZd : DifferentiableAt ℂ (petalInv n c) w :=
      ((differentiableAt_inv hw0).cpow_const hslit).const_mul c
    obtain ⟨hgd, hg0, -⟩ := hloc _ hZ0 hZρ
    exact ((differentiableAt_petalCoord hna hg0).comp w (hgd.comp w hZd)).differentiableWithinAt
  · obtain ⟨-, hZ0, hZρ, hZle⟩ := hZw hw
    have h := (hloc _ hZ0 hZρ).2.2
    rw [petalCoord_petalInv hn hc] at h
    calc _ = ‖petalCoord n a (g (petalInv n c w)) - w - 1‖ := by ring_nf
      _ ≤ C * ‖petalInv n c w‖ := h
      _ ≤ C * (‖c‖ * w.re ^ (-(n : ℝ)⁻¹)) := by gcongr
      _ = _ := by ring

/-- The germ in the coordinate `TauCeti.petalCoord` has a Fatou coordinate on a right half-plane
that is a translation up to a relative error `1 / 2`. -/
private lemma exists_halfPlane_coord (hc : n * a * c ^ n = -1) (hg : AnalyticAt ℂ g 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    ∃ (R' : ℝ) (A : ℂ → ℂ), DifferentiableOn ℂ A {w | R' < w.re} ∧
      (∀ u v : ℂ, R' < u.re → R' < v.re → ‖A u - A v - (u - v)‖ ≤ ‖u - v‖ / 2) ∧
      ∀ w : ℂ, R' < w.re → A (petalCoord n a (g (petalInv n c w))) = A w + 1 := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨R₁, M, hGd, hGM⟩ := exists_nearTranslation hc hg hga
  obtain ⟨R', -, A, hA⟩ :=
    (eventually_exists_fatou_coordinate_halfPlane (by positivity) hGd hGM).exists
  exact ⟨R', A, hA⟩

/-- A neighbourhood of `0` on which the germ is injective and holomorphic away from `0`, whose image
is a neighbourhood of `0`, and on which the coordinate `TauCeti.petalCoord` is moved by `1` up to an
error at most `1 / 4`. -/
private lemma exists_nhds_injOn (hn : n ≠ 0) (ha : a ≠ 0) (hg : AnalyticAt ℂ g 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    ∃ N ∈ 𝓝 (0 : ℂ), InjOn g N ∧ g '' N ∈ 𝓝 0 ∧ ∀ z ∈ N, z ≠ 0 →
      DifferentiableAt ℂ g z ∧ ‖petalCoord n a (g z) - petalCoord n a z - 1‖ ≤ 1 / 4 := by
  obtain ⟨ρ, hρ, C, hC0, hloc⟩ := exists_pos_forall_petalCoord hn ha hg hga
  have hstrict : HasStrictDerivAt g 1 0 := by
    have h := hg.hasStrictDerivAt
    rwa [(hasDerivAt_one_of_isLittleO_sub_add_mul_pow hn hga).deriv] at h
  obtain ⟨N₀, hN₀, hinj₀⟩ : ∃ N₀ ∈ 𝓝 (0 : ℂ), InjOn g N₀ :=
    ⟨_, hstrict.eventually_left_inverse one_ne_zero, LeftInvOn.injOn fun _ hx => hx⟩
  have hN : N₀ ∩ ball 0 (min ρ (1 / (4 * C))) ∈ 𝓝 (0 : ℂ) :=
    inter_mem hN₀ (ball_mem_nhds 0 (by positivity))
  refine ⟨_, hN, hinj₀.mono inter_subset_left, ?_, fun z hz hz0 => ?_⟩
  · rw [← map_nhds_zero_of_isLittleO_sub_add_mul_pow hn hg.hasStrictDerivAt hga]
    exact image_mem_map hN
  · have hzρ : ‖z‖ < min ρ (1 / (4 * C)) := by simpa using hz.2
    obtain ⟨hgd, -, hE⟩ := hloc z hz0 (hzρ.trans_le (min_le_left _ _))
    refine ⟨hgd, hE.trans ?_⟩
    calc C * ‖z‖ ≤ C * (1 / (4 * C)) := by gcongr; exact hzρ.le.trans (min_le_right _ _)
      _ = 1 / 4 := by field_simp

/-- Every orbit in a set `P` along which `Re` of a coordinate grows by `3 / 4` at each step
eventually reaches the half-plane `R' < Re`. -/
private lemma exists_lt_re_iterate {P : Set ℂ} {W : ℂ → ℂ} (hgP : MapsTo g P P)
    (hre : ∀ z ∈ P, (W z).re + 3 / 4 ≤ (W (g z)).re) (R' : ℝ) {z : ℂ} (hz : z ∈ P) :
    ∃ k, R' < (W (g^[k] z)).re := by
  have hk (k : ℕ) : (W z).re + 3 / 4 * k ≤ (W (g^[k] z)).re := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply']
      have := hre _ (hgP.iterate k hz)
      push_cast
      linarith
  obtain ⟨k, hk'⟩ := exists_nat_gt ((R' - (W z).re) * (4 / 3))
  exact ⟨k, by linarith [hk k]⟩

/-- On an attracting petal `flowerPetal n c R` inside a neighbourhood as in
`TauCeti.exists_nhds_injOn`, the Fatou coordinate of the germ on a half-plane in the coordinate
`TauCeti.petalCoord` gives a Fatou coordinate, which agrees with it over a half-plane. -/
private lemma exists_fatou_coordinate_of_isAttractingPetal (hc : n * a * c ^ n = -1) {N : Set ℂ}
    {R R' : ℝ} {A : ℂ → ℂ} (hP : IsAttractingPetal g 0 N (flowerPetal n c R)) (hinj : InjOn g N)
    (hN : ∀ z ∈ N, z ≠ 0 →
      DifferentiableAt ℂ g z ∧ ‖petalCoord n a (g z) - petalCoord n a z - 1‖ ≤ 1 / 4)
    (hAd : DifferentiableOn ℂ A {w | R' < w.re}) (hAinj : InjOn A {w | R' < w.re})
    (hAabel : ∀ w : ℂ, R' < w.re → A (petalCoord n a (g (petalInv n c w))) = A w + 1) :
    ∃ α : ℂ → ℂ, DifferentiableOn ℂ α (flowerPetal n c R) ∧ InjOn α (flowerPetal n c R) ∧
      (∀ z ∈ flowerPetal n c R, α (g z) = α z + 1) ∧
      ∃ R'' ≥ R', ∀ w : ℂ, R'' < w.re → α (petalInv n c w) = A w := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  have ha : a ≠ 0 := by rintro rfl; simp at hc
  have hc0 : c ≠ 0 := by rintro rfl; simp [hn] at hc
  set P := flowerPetal n c R
  set W := petalCoord n a
  have hPN : P ⊆ N := subset_closure.trans (hP.closure_subset.trans inter_subset_left)
  have hz0 {z : ℂ} (hz : z ∈ P) : z ≠ 0 := fun h => zero_notMem_flowerPetal hc0 R (h ▸ hz)
  have hgP : MapsTo g P P := hP.mapsTo (zero_notMem_flowerPetal hc0 R) hinj
  have hWd {z : ℂ} (hz : z ∈ P) : DifferentiableAt ℂ W z :=
    differentiableAt_petalCoord (mul_ne_zero (Nat.cast_ne_zero.2 hn) ha) (hz0 hz)
  have hWg {z : ℂ} (hz : z ∈ P) : W (g z) = W (g (petalInv n c (W z))) := by
    rw [petalInv_petalCoord_of_mem hn hc hz]
  have hre (z : ℂ) (hz : z ∈ P) : (W z).re + 3 / 4 ≤ (W (g z)).re := by
    have h := (abs_le.1 ((abs_re_le_norm _).trans (hN z (hPN hz) (hz0 hz)).2)).1
    simp only [sub_re, one_re] at h
    linarith
  -- The part `P₀` of the petal over the half-plane `R' < Re w` is open and invariant, every orbit
  -- in the petal reaches it, and `A ∘ W` is a Fatou coordinate there.
  set P₀ := P ∩ (fun z => (W z).re) ⁻¹' Ioi R'
  have hP₀ : IsOpen P₀ := ContinuousOn.isOpen_inter_preimage (fun z hz =>
    (continuous_re.continuousAt.comp (hWd hz).continuousAt).continuousWithinAt)
      hP.isOpen isOpen_Ioi
  have hgP₀ : MapsTo g P₀ P₀ := fun z hz =>
    ⟨hgP hz.1, mem_preimage.2 (mem_Ioi.2 (by linarith [hre z hz.1, mem_Ioi.1 hz.2]))⟩
  have hent (z : ℂ) (hz : z ∈ P) : ∃ k, g^[k] z ∈ P₀ := by
    obtain ⟨k, hk⟩ := exists_lt_re_iterate hgP hre R' hz
    exact ⟨k, hgP.iterate k hz, hk⟩
  have hαd : DifferentiableOn ℂ (fun z => A (W z)) P₀ := fun z hz =>
    (((hAd _ hz.2).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
      hz.2)).comp z (hWd hz.1)).differentiableWithinAt
  have hαabel (z : ℂ) (hz : z ∈ P₀) : A (W (g z)) = A (W z) + 1 := by
    rw [hWg hz.1]
    exact hAabel _ hz.2
  have hαinj : InjOn (fun z => A (W z)) P₀ := fun z hz z' hz' h => by
    rw [← petalInv_petalCoord_of_mem hn hc hz.1, ← petalInv_petalCoord_of_mem hn hc hz'.1]
    exact congrArg (petalInv n c) (hAinj hz.2 hz'.2 h)
  obtain ⟨β, hβeq, hβd, hβabel⟩ := exists_eqOn_differentiableOn_apply_eq_add_one hP.isOpen hP₀
    hgP hgP₀ (fun z hz => (hN z (hPN hz) (hz0 hz)).1.differentiableWithinAt) hαd hαabel hent
  refine ⟨β, hβd, injOn_of_apply_eq_add_one hgP hgP₀ (hinj.mono hPN) hβabel
    (hαinj.congr hβeq.symm) hent, hβabel, max R' (max R 0), le_max_left _ _, fun w hw => ?_⟩
  obtain ⟨hwR', hwR, hw0⟩ := by simpa only [max_lt_iff] using hw
  have hWw : W (petalInv n c w) = w := petalCoord_petalInv hn hc w
  have hmem : petalInv n c w ∈ P := petalInv_mem_flowerPetal n c (fun h => by simp [h] at hw0)
    (by linarith [abs_nonneg w.im])
  simpa only [hWw] using hβeq ⟨hmem, by simpa only [mem_preimage, mem_Ioi, hWw] using hwR'⟩

/-- **Fatou coordinates.** Let `g z = z + a z ^ (n + 1) + ⋯` be holomorphic at `0`, and let `c` be
an attracting vector, normalized by `n * a * c ^ n = -1`. For all large `R`, the petal
`flowerPetal n c R` around `c` carries an injective holomorphic `α` with `α (g z) = α z + 1`.
Moreover, on a right half-plane of the coordinate `w = -1 / (n a z ^ n)` (`TauCeti.petalCoord`, with
inverse `TauCeti.petalInv`), `α` is a translation up to a relative error `1 / 2`.

These petals are attracting petals of `g` (`TauCeti.eventually_isAttractingPetal_flowerPetal`)
and contain, near `0`, the sector of opening `π / n` around `c`
(`TauCeti.mem_flowerPetal_of_abs_arg_lt`). -/
theorem eventually_exists_fatou_coordinate_flowerPetal (hc : n * a * c ^ n = -1)
    (hg : AnalyticAt ℂ g 0)
    (hga : (fun z => g z - (z + a * z ^ (n + 1))) =o[𝓝 0] fun z => z ^ (n + 1)) :
    ∀ᶠ R in atTop, ∃ α : ℂ → ℂ, DifferentiableOn ℂ α (flowerPetal n c R) ∧
      InjOn α (flowerPetal n c R) ∧ (∀ z ∈ flowerPetal n c R, α (g z) = α z + 1) ∧
      ∃ R' : ℝ, ∀ u v : ℂ, R' < u.re → R' < v.re →
        ‖α (petalInv n c u) - α (petalInv n c v) - (u - v)‖ ≤ ‖u - v‖ / 2 := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  have ha : a ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨R', A, hAd, hAest, hAabel⟩ := exists_halfPlane_coord hc hg hga
  have hAinj : InjOn A {w | R' < w.re} := fun u hu v hv h => by
    have := hAest u v hu hv
    rw [h, sub_self, zero_sub, norm_neg] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (u - v)]))
  obtain ⟨N, hN, hinj, hgN, hNloc⟩ := exists_nhds_injOn hn ha hg hga
  filter_upwards [eventually_isAttractingPetal_flowerPetal hc hga hN hgN] with R hP
  obtain ⟨α, hαd, hαinj, hαabel, R'', hR'', hαA⟩ :=
    exists_fatou_coordinate_of_isAttractingPetal hc hP hinj hNloc hAd hAinj hAabel
  refine ⟨α, hαd, hαinj, hαabel, R'', fun u v hu hv => ?_⟩
  rw [hαA u hu, hαA v hv]
  exact hAest u v (hR''.trans_lt hu) (hR''.trans_lt hv)

end Germ

end TauCeti
