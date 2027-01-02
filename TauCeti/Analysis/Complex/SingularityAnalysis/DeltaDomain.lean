/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Normed.Group.NearbyNorm
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Δ-domains

A Δ-domain is an open disc of radius `R` from which a closed sector with vertex `1`, opening away
from the origin, has been removed:
`Δ(φ, R) = {z | ‖z‖ < R, z ≠ 1, φ < |arg (z - 1)|}`. For `0 < φ < π / 2` and `R > 1` this is the
domain on which the transfer theorems of singularity analysis assume a generating function to be
holomorphic: it contains the open unit disc and reaches beyond the unit circle everywhere except
near the singularity `1`. The Δ-domain at a point `ζ` is the image of `Δ(φ, R)` under `z ↦ ζ z`,
written as the preimage `{z | z / ζ ∈ Δ(φ, R)}`.

This file proves the geometry that contour arguments on Δ-domains use. A Δ-domain is open for
all parameters, is star-shaped about `0` for `0 ≤ φ` (so that Cauchy's integral formula on
star-shaped domains applies to it), contains the open unit disc for `φ ≤ π / 2` and `1 ≤ R`, and
has the singularity `1` in its closure for `φ < π` and `1 ≤ R`. For `0 ≤ φ ≤ π` the domain is
also described without the discontinuous argument, by the continuous strict inequality
`(z - 1).re < ‖z - 1‖ * cos φ` (`TauCeti.mem_deltaDomain_iff_re_lt`).

## Main definitions

* `TauCeti.deltaDomain φ R`: the Δ-domain `Δ(φ, R)` at `1`.
* `TauCeti.deltaDomainAt ζ φ R`: the Δ-domain at `ζ`.

## Main results

* `TauCeti.isOpen_deltaDomain`, `TauCeti.starConvex_deltaDomain`,
  `TauCeti.ball_subset_deltaDomain`, `TauCeti.one_mem_closure_deltaDomain`, and their
  conjunction `TauCeti.deltaDomain_basic`. For `1 < R` even the closed unit disc without `1` is
  contained in `Δ(φ, R)` (`TauCeti.closedBall_sdiff_singleton_subset_deltaDomain`).
* `TauCeti.circleMap_mem_deltaDomain`: the circle about `1` through a point `z` of `Δ(φ, R)`
  stays in `Δ(φ, R)` on the side of `z` away from the excluded sector, as far as the real point
  `1 - ‖z - 1‖`; `TauCeti.ofReal_mem_deltaDomain_of_abs_le`: so do the real points `x` with
  `|x| ≤ 1 - ‖1 - z‖`.
* `TauCeti.deltaDomainAt_eq_image`: for `ζ ≠ 0`, the Δ-domain at `ζ` is the image of `Δ(φ, R)`
  under multiplication by `ζ`; `TauCeti.isOpen_deltaDomainAt`,
  `TauCeti.starConvex_deltaDomainAt`, `TauCeti.ball_subset_deltaDomainAt` and
  `TauCeti.mem_closure_deltaDomainAt` transport the geometry.
* `TauCeti.exists_pos_closedBall_subset_deltaDomain`: near `1`, a narrower Δ-domain `Δ(φ', R)`,
  `φ < φ'`, keeps the closed discs of radius `κ ‖1 - z‖` about its points inside `Δ(φ, R)`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Definition VI.1, p. 389.
* R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
  §3.4, p. 71.
-/

public section

open Complex Metric Set
open scoped Real Topology

namespace TauCeti

/-- The Δ-domain `Δ(φ, R) = {z | ‖z‖ < R, z ≠ 1, φ < |arg (z - 1)|}`: the open disc of radius `R`
with the closed sector `{1 + w | |arg w| ≤ φ}` removed (Flajolet–Sedgewick, Definition VI.1). It is
a Δ-domain at `1` in the sense of singularity analysis when `0 < φ < π / 2` and `1 < R`. -/
def deltaDomain (φ R : ℝ) : Set ℂ :=
  {z | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |arg (z - 1)|}

/-- The Δ-domain at `ζ`, `{z | z / ζ ∈ Δ(φ, R)}`. For `ζ ≠ 0` it is the image of `Δ(φ, R)` under
`z ↦ ζ z` (`TauCeti.deltaDomainAt_eq_image`). For `ζ = 0` it is `univ` or `∅`, since `z / 0 = 0`. -/
def deltaDomainAt (ζ : ℂ) (φ R : ℝ) : Set ℂ :=
  {z | z / ζ ∈ deltaDomain φ R}

variable {φ φ' R R' x : ℝ} {z w ζ : ℂ}

/-- Membership in `Δ(φ, R)`, unfolded. -/
@[simp]
theorem mem_deltaDomain : z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ z ≠ 1 ∧ φ < |arg (z - 1)| :=
  Iff.rfl

/-- Membership in the Δ-domain at `ζ`, unfolded. -/
@[simp]
theorem mem_deltaDomainAt : z ∈ deltaDomainAt ζ φ R ↔ z / ζ ∈ deltaDomain φ R :=
  Iff.rfl

/-! ### The Δ-domain at `1` -/

/-- For `0 ≤ φ` the condition `z ≠ 1` in `Δ(φ, R)` is implied by the angle condition, because
`arg 0 = 0`. -/
theorem mem_deltaDomain_iff_of_nonneg (hφ : 0 ≤ φ) :
    z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ φ < |arg (z - 1)| := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
  rintro rfl
  simp only [sub_self, arg_zero, abs_zero] at h
  linarith [h.2]

/-- For `0 ≤ φ ≤ π`, membership in `Δ(φ, R)` is a strict inequality between continuous functions:
`z - 1` lies outside the closed cone `{w | ‖w‖ * cos φ ≤ w.re}`. -/
theorem mem_deltaDomain_iff_re_lt (hφ : 0 ≤ φ) (hφπ : φ ≤ π) :
    z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ (z - 1).re < ‖z - 1‖ * Real.cos φ := by
  rw [mem_deltaDomain_iff_of_nonneg hφ]
  refine and_congr_right' ?_
  rw [← not_le, ← not_le, abs_le, ← mem_Icc, arg_mem_Icc_iff_norm_mul_cos_le_re ⟨hφ, hφπ⟩]

/-- For `0 ≤ φ`, `Δ(φ, R)` avoids the ray `[1, ∞)`: `1 - z` lies in the slit plane, so that the
principal powers and logarithm of `1 - z` are holomorphic on `Δ(φ, R)`. -/
theorem one_sub_mem_slitPlane_of_mem_deltaDomain (hφ : 0 ≤ φ) (hz : z ∈ deltaDomain φ R) :
    1 - z ∈ slitPlane := by
  have harg : arg (z - 1) ≠ 0 := fun h ↦ by
    have := hz.2.2
    simp only [h, abs_zero] at this
    linarith
  rw [Ne, arg_eq_zero_iff, not_and_or, not_le] at harg
  rw [mem_slitPlane_iff]
  rcases harg with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

/-- `Δ(φ, R)` is empty for `π ≤ φ`, since `|arg| ≤ π`. -/
theorem deltaDomain_eq_empty (hφ : π ≤ φ) : deltaDomain φ R = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦ (hz.2.2.trans_le (abs_arg_le_pi _)).not_ge hφ

/-- For `φ < 0` the angle condition is void and `Δ(φ, R)` is the disc of radius `R` punctured
at `1`; this degenerate case is not star-shaped about `0` when `1 < R`. -/
theorem deltaDomain_of_neg (hφ : φ < 0) : deltaDomain φ R = ball 0 R \ {1} := by
  ext z
  simp only [mem_deltaDomain, mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hφ.trans_le (abs_nonneg _)⟩⟩

/-- `Δ(φ, R)` is antitone in the angle `φ` and monotone in the radius `R`. -/
theorem deltaDomain_subset_deltaDomain (hφ : φ' ≤ φ) (hR : R ≤ R') :
    deltaDomain φ R ⊆ deltaDomain φ' R' :=
  fun _ hz ↦ ⟨hz.1.trans_le hR, hz.2.1, hφ.trans_lt hz.2.2⟩

/-- A real point `x < 1` with `|x| < R` lies in `Δ(φ, R)` for every `φ < π`, since
`arg (x - 1) = π`. In particular `0` and `-1` lie in `Δ(φ, R)` once `1 < R`. -/
theorem ofReal_mem_deltaDomain (hφ : φ < π) (hx : x < 1) (hxR : |x| < R) :
    (x : ℂ) ∈ deltaDomain φ R := by
  have harg : arg ((x : ℂ) - 1) = π := by
    rw [← ofReal_one, ← ofReal_sub, arg_ofReal_of_neg (by linarith)]
  refine ⟨by rwa [norm_real, Real.norm_eq_abs], ?_, ?_⟩
  · exact_mod_cast hx.ne
  · rwa [harg, abs_of_pos Real.pi_pos]

/-- `0 ∈ Δ(φ, R)` for `φ < π` and `0 < R`. -/
theorem zero_mem_deltaDomain (hφ : φ < π) (hR : 0 < R) : (0 : ℂ) ∈ deltaDomain φ R := by
  simpa using ofReal_mem_deltaDomain (x := 0) hφ zero_lt_one (by simpa using hR)

/-- `Δ(φ, R)` is open, for all `φ` and `R`. -/
theorem isOpen_deltaDomain (φ R : ℝ) : IsOpen (deltaDomain φ R) := by
  rcases lt_or_ge φ 0 with hφ | hφ
  · rw [deltaDomain_of_neg hφ]
    exact isOpen_ball.sdiff isClosed_singleton
  rcases le_or_gt φ π with hφπ | hφπ
  · have : deltaDomain φ R = {z | ‖z‖ < R} ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos φ} := by
      ext z
      exact mem_deltaDomain_iff_re_lt hφ hφπ
    rw [this]
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_re.comp (continuous_sub_right 1))
        ((continuous_norm.comp (continuous_sub_right 1)).mul continuous_const))
  · rw [deltaDomain_eq_empty hφπ.le]
    exact isOpen_empty

/-- For `0 ≤ φ`, `Δ(φ, R)` is star-shaped about `0`. For `π / 2 ≤ φ` it is even convex, being the
intersection of a disc with a convex open sector; for `φ < 0` it is the punctured disc of
`TauCeti.deltaDomain_of_neg`, which is not star-shaped about `0` when `1 < R`. -/
theorem starConvex_deltaDomain (hφ : 0 ≤ φ) : StarConvex ℝ 0 (deltaDomain φ R) := by
  rcases le_or_gt π φ with hπ | hφπ
  · rw [deltaDomain_eq_empty hπ]
    exact starConvex_empty 0
  have hc₁ : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hc₀ : -1 < Real.cos φ := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hφ le_rfl hφπ
  intro z hz a b ha hb hab
  have hnorm (w : ℂ) : ‖(b : ℂ) * w‖ = b * ‖w‖ := by rw [norm_mul, Complex.norm_of_nonneg hb]
  rw [mem_deltaDomain_iff_re_lt hφ hφπ.le] at hz
  rw [smul_zero, zero_add, mem_deltaDomain_iff_re_lt hφ hφπ.le, real_smul, hnorm]
  obtain ⟨hzR, hzφ⟩ := hz
  have hb₁ : b ≤ 1 := by linarith
  refine ⟨(mul_le_of_le_one_left (norm_nonneg z) hb₁).trans_lt hzR, ?_⟩
  rcases hb.eq_or_lt with rfl | hb₀
  · simpa using hc₀
  -- Write `b z - 1 = b (z - 1) - (1 - b)` and bound its norm from both sides.
  have hsplit : (b : ℂ) * z - 1 = (b : ℂ) * (z - 1) - ((1 - b : ℝ) : ℂ) := by
    push_cast
    ring
  have hn1 : ‖((1 - b : ℝ) : ℂ)‖ = 1 - b := Complex.norm_of_nonneg (by linarith)
  have hup := norm_sub_le ((b : ℂ) * (z - 1)) ((1 - b : ℝ) : ℂ)
  have hlow := norm_sub_norm_le ((b : ℂ) * (z - 1)) ((1 - b : ℝ) : ℂ)
  rw [← hsplit, hnorm, hn1] at hup hlow
  have hre : ((b : ℂ) * z - 1).re = b * (z - 1).re - (1 - b) := by
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re]
    ring
  have h1 : b * (z - 1).re < b * (‖z - 1‖ * Real.cos φ) := mul_lt_mul_of_pos_left hzφ hb₀
  rw [hre]
  rcases le_or_gt 0 (Real.cos φ) with hc | hc
  · nlinarith [mul_le_mul_of_nonneg_right hlow hc]
  · nlinarith [mul_le_mul_of_nonpos_right hup hc.le]

/-- For `φ ≤ π / 2` and `1 ≤ R`, `Δ(φ, R)` contains the open unit disc: there
`(z - 1).re < 0`, so `|arg (z - 1)| > π / 2`. -/
theorem ball_subset_deltaDomain (hφ : φ ≤ π / 2) (hR : 1 ≤ R) :
    ball (0 : ℂ) 1 ⊆ deltaDomain φ R := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hre : (z - 1).re < 0 := by
    rw [sub_re, one_re]
    linarith [re_le_norm z]
  refine ⟨hz.trans_le hR, fun h ↦ by simp [h] at hz, ?_⟩
  exact hφ.trans_lt (not_le.mp fun h ↦ (abs_arg_le_pi_div_two_iff.mp h).not_gt hre)

/-- For `φ ≤ π / 2` and `1 < R`, `Δ(φ, R)` contains the closed unit disc without the point `1`. -/
theorem closedBall_sdiff_singleton_subset_deltaDomain (hφ : φ ≤ π / 2) (hR : 1 < R) :
    closedBall (0 : ℂ) 1 \ {1} ⊆ deltaDomain φ R := by
  rintro z ⟨hz, hz1⟩
  rw [mem_closedBall_zero_iff] at hz
  have hre : (z - 1).re < 0 := by
    have := re_one_sub_pos hz hz1
    rw [sub_re] at this ⊢
    linarith
  exact ⟨hz.trans_lt hR, hz1,
    hφ.trans_lt (not_le.mp fun h ↦ (abs_arg_le_pi_div_two_iff.mp h).not_gt hre)⟩

/-- For `φ < π` and `1 ≤ R`, the vertex `1` lies in the closure of `Δ(φ, R)`: it is the limit of
the real points `1 - t`, `t → 0⁺`. -/
theorem one_mem_closure_deltaDomain (hφ : φ < π) (hR : 1 ≤ R) :
    (1 : ℂ) ∈ closure (deltaDomain φ R) := by
  have hseg : MapsTo ((↑) : ℝ → ℂ) (Ioo 0 1) (deltaDomain φ R) := fun x hx ↦
    ofReal_mem_deltaDomain hφ hx.2 (by rw [abs_of_pos hx.1]; linarith [hx.2])
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  simpa using map_mem_closure continuous_ofReal h1 hseg

/-- The vertex belongs to the closure exactly when the angle is less than `π` and the
disc reaches the vertex. -/
@[simp]
theorem one_mem_closure_deltaDomain_iff :
    (1 : ℂ) ∈ closure (deltaDomain φ R) ↔ φ < π ∧ 1 ≤ R := by
  refine ⟨fun hcl ↦ ⟨?_, ?_⟩, fun h ↦ one_mem_closure_deltaDomain h.1 h.2⟩
  · by_contra! h
    simp [deltaDomain_eq_empty h] at hcl
  · have hsub : deltaDomain φ R ⊆ closedBall (0 : ℂ) R := fun z hz ↦
      mem_closedBall_zero_iff.2 (mem_deltaDomain.1 hz).1.le
    simpa only [mem_closedBall_zero_iff, norm_one] using
      closure_minimal hsub isClosed_closedBall hcl

/-- The distance to the vertex tends to `0` in a Δ-domain: `‖1 - z‖⁻¹ → ∞` as `z → 1` in
`Δ(φ, R)`. -/
theorem tendsto_inv_norm_one_sub_nhdsWithin_deltaDomain_atTop (φ R : ℝ) :
    Filter.Tendsto (fun z : ℂ ↦ ‖1 - z‖⁻¹) (𝓝[deltaDomain φ R] 1) Filter.atTop := by
  have h : Filter.Tendsto (fun z : ℂ ↦ ‖z - 1‖) (𝓝[≠] 1) (𝓝[>] 0) :=
    tendsto_norm_sub_self_nhdsNE 1
  simp only [norm_sub_rev (1 : ℂ)]
  exact (tendsto_inv_nhdsGT_zero.comp h).mono_left
    (nhdsWithin_mono _ fun z hz ↦ (mem_deltaDomain.1 hz).2.1)

/-- **Basic geometry of Δ-domains.** For `0 ≤ φ ≤ π / 2` and `1 ≤ R`, `Δ(φ, R)` is open,
star-shaped about `0`, contains the open unit disc and has `1` in its closure
(Flajolet–Sedgewick, Definition VI.1). -/
theorem deltaDomain_basic (hφ : 0 ≤ φ) (hφ' : φ ≤ π / 2) (hR : 1 ≤ R) :
    IsOpen (deltaDomain φ R) ∧ StarConvex ℝ 0 (deltaDomain φ R) ∧
      ball (0 : ℂ) 1 ⊆ deltaDomain φ R ∧ (1 : ℂ) ∈ closure (deltaDomain φ R) :=
  ⟨isOpen_deltaDomain φ R, starConvex_deltaDomain hφ, ball_subset_deltaDomain hφ' hR,
    one_mem_closure_deltaDomain (hφ'.trans_lt (by linarith [Real.pi_pos])) hR⟩

/-- **Arcs about the vertex.** The circle about `1` through a point `z` of `Δ(φ, R)` stays in
`Δ(φ, R)` at every angle `θ` with `|arg (z - 1)| ≤ |θ| ≤ π`: these points make a wider angle with
the excluded sector than `z` does, and are no farther from `0`. The arc of these angles joins `z`
(at `θ = arg (z - 1)`) to the real point `1 - ‖z - 1‖` (at `θ = ±π`). -/
theorem circleMap_mem_deltaDomain (hz : z ∈ deltaDomain φ R) {θ : ℝ}
    (hθ : |arg (z - 1)| ≤ |θ|) (hθπ : |θ| ≤ π) : circleMap 1 ‖z - 1‖ θ ∈ deltaDomain φ R := by
  have hr : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.1)
  have hw : circleMap 1 ‖z - 1‖ θ - 1 = ‖z - 1‖ * exp (θ * I) := by
    rw [circleMap_sub_center, circleMap, zero_add]
  rw [mem_deltaDomain] at hz ⊢
  refine ⟨?_, fun h ↦ ?_, ?_⟩
  · -- `‖1 + r e^{iψ}‖² = 1 + r² + 2 r cos ψ` decreases in `|ψ| ≤ π`, and equals `‖z‖²` at
    -- `ψ = arg (z - 1)`.
    have hsq (ψ : ℝ) : ‖circleMap 1 ‖z - 1‖ ψ‖ ^ 2 =
        1 ^ 2 + ‖z - 1‖ ^ 2 + 2 * 1 * ‖z - 1‖ * Real.cos ψ := by
      rw [circleMap, ← ofReal_one, sq_norm_ofReal_add_mul_exp]
    have hcos : Real.cos θ ≤ Real.cos (arg (z - 1)) := by
      rw [← Real.cos_abs θ, ← Real.cos_abs (arg (z - 1))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθπ hθ
    have hle : ‖circleMap 1 ‖z - 1‖ θ‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      have h := hsq (arg (z - 1))
      rw [circleMap_norm_sub_arg_sub] at h
      rw [hsq, h]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle |>.trans_lt hz.1
  · rw [h, sub_self, eq_comm, mul_eq_zero, ofReal_eq_zero] at hw
    exact hw.elim hr.ne' (exp_ne_zero _)
  · rw [hw, abs_arg_ofReal_mul_exp_mul_I hr hθπ]
    exact hz.2.2.trans_le hθ

/-- **Real points below an arc.** The real points `x` with `|x| ≤ 1 - ‖1 - z‖` lie in `Δ(φ, R)`
with `z`: they are real and less than `1`, and no farther from `0` than `z`. In particular the
real segment `[0, 1 - ‖1 - z‖]`, which ends where the arc of `TauCeti.circleMap_mem_deltaDomain`
does, lies in `Δ(φ, R)`. -/
theorem ofReal_mem_deltaDomain_of_abs_le (hz : z ∈ deltaDomain φ R)
    (hx : |x| ≤ 1 - ‖1 - z‖) : (x : ℂ) ∈ deltaDomain φ R := by
  obtain ⟨hzR, hz1, hzφ⟩ := mem_deltaDomain.1 hz
  have hr : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1.symm)
  have := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at this
  exact ofReal_mem_deltaDomain (hzφ.trans_le (abs_arg_le_pi _))
    (by linarith [le_abs_self x]) (by linarith)

/-! ### The Δ-domain at a point -/

/-- The Δ-domain at `ζ` is the preimage of `Δ(φ, R)` under `z ↦ z / ζ`. -/
theorem deltaDomainAt_eq_preimage : deltaDomainAt ζ φ R = (· / ζ) ⁻¹' deltaDomain φ R :=
  ext fun _ ↦ mem_deltaDomainAt

/-- The Δ-domain at `1` is `Δ(φ, R)`. -/
@[simp]
theorem deltaDomainAt_one : deltaDomainAt 1 φ R = deltaDomain φ R := by
  ext z
  simp only [mem_deltaDomainAt, div_one]

/-- Since `z / 0 = 0`, the Δ-domain at `0` is everything as soon as `0 ∈ Δ(φ, R)`, which holds for
`φ < π` and `0 < R`. -/
theorem deltaDomainAt_zero (hφ : φ < π) (hR : 0 < R) : deltaDomainAt 0 φ R = univ :=
  eq_univ_of_forall fun z ↦ by
    rw [mem_deltaDomainAt, div_zero]
    exact zero_mem_deltaDomain hφ hR

/-- The Δ-domain at `ζ` is empty for `π ≤ φ`, for every `ζ`. -/
theorem deltaDomainAt_eq_empty (hφ : π ≤ φ) : deltaDomainAt ζ φ R = ∅ := by
  rw [deltaDomainAt_eq_preimage, deltaDomain_eq_empty hφ, preimage_empty]

/-- For `ζ ≠ 0`, `ζ w` lies in the Δ-domain at `ζ` exactly when `w ∈ Δ(φ, R)`; this is how a
function on the Δ-domain at `ζ` is rescaled to one on `Δ(φ, R)`. -/
theorem mul_mem_deltaDomainAt_iff (hζ : ζ ≠ 0) :
    ζ * w ∈ deltaDomainAt ζ φ R ↔ w ∈ deltaDomain φ R := by
  rw [mem_deltaDomainAt, mul_div_cancel_left₀ w hζ]

/-- For `ζ ≠ 0`, the Δ-domain at `ζ` is the image of `Δ(φ, R)` under `z ↦ ζ z`. -/
theorem deltaDomainAt_eq_image (hζ : ζ ≠ 0) :
    deltaDomainAt ζ φ R = (ζ * ·) '' deltaDomain φ R := by
  ext z
  refine ⟨fun hz ↦ ⟨z / ζ, hz, mul_div_cancel₀ z hζ⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact (mul_mem_deltaDomainAt_iff hζ).mpr hw

/-- The Δ-domain at `ζ` is antitone in the angle `φ` and monotone in the radius `R`. -/
theorem deltaDomainAt_subset_deltaDomainAt (hφ : φ' ≤ φ) (hR : R ≤ R') :
    deltaDomainAt ζ φ R ⊆ deltaDomainAt ζ φ' R' :=
  fun _ hz ↦ deltaDomain_subset_deltaDomain hφ hR hz

/-- The Δ-domain at `ζ` is open, for all `ζ`, `φ` and `R`. -/
theorem isOpen_deltaDomainAt (ζ : ℂ) (φ R : ℝ) : IsOpen (deltaDomainAt ζ φ R) := by
  rw [deltaDomainAt_eq_preimage]
  exact (isOpen_deltaDomain φ R).preimage (continuous_id.div_const ζ)

/-- For `0 ≤ φ`, the Δ-domain at `ζ` is star-shaped about `0`. -/
theorem starConvex_deltaDomainAt (hφ : 0 ≤ φ) :
    StarConvex ℝ 0 (deltaDomainAt ζ φ R) := by
  have hlin : IsLinearMap ℝ fun z : ℂ ↦ z / ζ :=
    ⟨fun x y ↦ add_div x y ζ, fun c x ↦ by simp [real_smul, mul_div_assoc]⟩
  rw [deltaDomainAt_eq_preimage]
  exact StarConvex.is_linear_preimage (by simpa using starConvex_deltaDomain hφ) hlin

/-- For `φ ≤ π / 2` and `1 ≤ R`, the Δ-domain at `ζ` contains the open disc of radius `‖ζ‖`. -/
theorem ball_subset_deltaDomainAt (hφ : φ ≤ π / 2) (hR : 1 ≤ R) :
    ball (0 : ℂ) ‖ζ‖ ⊆ deltaDomainAt ζ φ R := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hζ : 0 < ‖ζ‖ := (norm_nonneg z).trans_lt hz
  refine ball_subset_deltaDomain hφ hR ?_
  rw [mem_ball_zero_iff, norm_div, div_lt_one hζ]
  exact hz

/-- For `φ < π` and `1 ≤ R`, the point `ζ` lies in the closure of the Δ-domain at `ζ`. -/
theorem mem_closure_deltaDomainAt (hφ : φ < π) (hR : 1 ≤ R) :
    ζ ∈ closure (deltaDomainAt ζ φ R) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · rw [deltaDomainAt_zero hφ (zero_lt_one.trans_le hR), closure_univ]
    exact mem_univ _
  simpa using map_mem_closure (continuous_const_mul ζ) (one_mem_closure_deltaDomain hφ hR)
    fun w hw ↦ (mul_mem_deltaDomainAt_iff hζ).mpr hw

/-! ### Discs inside a Δ-domain -/

/-- **Discs in a Δ-domain.** For `φ < φ'` and `1 < R` there are `0 < κ ≤ 1 / 2` and `δ > 0` such
that the closed disc of radius `κ ‖1 - z‖` about every point `z` of `Δ(φ', R)` with
`‖1 - z‖ < δ` lies in `Δ(φ, R)`. -/
theorem exists_pos_closedBall_subset_deltaDomain (hφ : φ < φ') (hR : 1 < R) :
    ∃ κ > 0, κ ≤ 1 / 2 ∧ ∃ δ > 0, ∀ z ∈ deltaDomain φ' R, ‖1 - z‖ < δ →
      closedBall z (κ * ‖1 - z‖) ⊆ deltaDomain φ R := by
  -- First the angle condition: the discs stay in `Δ(φ, R)` as long as they stay in `ball 0 R`.
  obtain ⟨κ, hκ, hκ2, hang⟩ : ∃ κ > 0, κ ≤ 1 / 2 ∧ ∀ z ∈ deltaDomain φ' R,
      ∀ w ∈ closedBall z (κ * ‖1 - z‖), ‖w‖ < R → w ∈ deltaDomain φ R := by
    rcases le_or_gt φ' 0 with h0 | h0
    · refine ⟨1 / 2, by norm_num, le_rfl, fun z hz w hw hwR => ?_⟩
      rw [deltaDomain_of_neg (hφ.trans_le h0)]
      refine ⟨mem_ball_zero_iff.2 hwR, fun hw1 => ?_⟩
      rw [mem_singleton_iff] at hw1
      rw [hw1, mem_closedBall, dist_comm, dist_eq_norm] at hw
      have : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.1.symm)
      linarith [norm_sub_rev z 1]
    rcases le_or_gt π φ' with hπ | hπ
    · exact ⟨1 / 2, by norm_num, le_rfl, fun z hz => by simp [deltaDomain_eq_empty hπ] at hz⟩
    set ψ := max φ 0
    have hψ : Real.cos φ' < Real.cos ψ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_max_right _ _) hπ.le (max_lt hφ h0)
    refine ⟨min (1 / 2) ((Real.cos ψ - Real.cos φ') / 2), lt_min (by norm_num) (by linarith),
      min_le_left _ _, fun z hz w hw hwR => ?_⟩
    have hκ' := min_le_right (1 / 2 : ℝ) ((Real.cos ψ - Real.cos φ') / 2)
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_deltaDomain_iff_re_lt h0.le hπ.le] at hz
    have hzw : ‖1 - z‖ = ‖z - 1‖ := norm_sub_rev _ _
    -- The cone `(u).re < ‖u‖ cos ψ` contains the disc of radius `κ ‖z - 1‖` about `z - 1`.
    have hre : (w - 1).re ≤ (z - 1).re + ‖w - z‖ := by
      have := re_le_norm (w - z)
      simp only [sub_re] at this ⊢
      linarith
    have hcos : -‖w - z‖ ≤ (‖w - 1‖ - ‖z - 1‖) * Real.cos ψ := by
      have h1 : |‖w - 1‖ - ‖z - 1‖| ≤ ‖w - z‖ := by
        simpa using abs_norm_sub_norm_le (w - 1) (z - 1)
      have h2 := abs_mul (‖w - 1‖ - ‖z - 1‖) (Real.cos ψ)
      have h3 := mul_le_of_le_one_right (abs_nonneg (‖w - 1‖ - ‖z - 1‖)) (Real.abs_cos_le_one ψ)
      linarith [neg_abs_le ((‖w - 1‖ - ‖z - 1‖) * Real.cos ψ)]
    have hκz := mul_le_mul_of_nonneg_right hκ' (norm_nonneg (z - 1))
    refine deltaDomain_subset_deltaDomain (le_max_left φ 0) le_rfl ?_
    rw [mem_deltaDomain_iff_re_lt (le_max_right _ _) ((max_le hφ.le h0.le).trans hπ.le)]
    refine ⟨hwR, ?_⟩
    nlinarith [hz.2, norm_nonneg (z - 1)]
  -- Then the radius: `‖w‖ ≤ 1 + ‖1 - w‖ ≤ 1 + 2 ‖1 - z‖ < R`.
  refine ⟨κ, hκ, hκ2, (R - 1) / 2, by linarith, fun z hz hzδ w hw => hang z hz w hw ?_⟩
  have h1 := (norm_sub_mem_Icc_of_mem_closedBall hκ2 hw).2
  have h2 := norm_le_norm_add_norm_sub' w 1
  rw [norm_one, norm_sub_rev] at h2
  linarith

open Filter

/-- Near a point `ζ` on the circle, the intersection of the Δ-domains agrees with the one at
`ζ`. -/
theorem nhdsWithin_biInter_deltaDomainAt {Z : Finset ℂ} (hφ : φ ≤ π / 2)
    {ρ : ℝ} (hZ : ∀ ζ ∈ Z, ‖ζ‖ = ρ) {ζ : ℂ} (hζ : ζ ∈ Z) :
    𝓝[⋂ ζ' ∈ Z, deltaDomainAt ζ' φ R] ζ = 𝓝[deltaDomainAt ζ φ R] ζ := by
  refine le_antisymm (nhdsWithin_mono _ (biInter_subset_of_mem hζ)) ?_
  rw [nhdsWithin_le_iff, biInter_finset_mem]
  intro ζ' hζ'
  rcases eq_or_ne ζ' ζ with rfl | hne
  · exact self_mem_nhdsWithin
  -- The auxiliary domain supplies the angular conditions, even when R ≤ 1.
  have hmem : ζ ∈ deltaDomainAt ζ' φ 2 := by
    refine mem_deltaDomainAt.2 (closedBall_sdiff_singleton_subset_deltaDomain hφ
      (by norm_num) ⟨?_, ?_⟩)
    · rw [mem_closedBall_zero_iff, norm_div, hZ ζ hζ, hZ ζ' hζ']
      exact div_self_le_one ρ
    · by_cases h0 : ζ' = 0
      · simp [h0]
      rw [mem_singleton_iff, div_eq_one_iff_eq h0]
      exact hne.symm
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((isOpen_deltaDomainAt ζ' φ 2).mem_nhds hmem)] with z hz hz'
  refine ⟨?_, hz'.2⟩
  simpa only [norm_div, hZ ζ hζ, hZ ζ' hζ'] using hz.1

/-- Dividing by the vertex maps its within-domain filter to the unit vertex. -/
theorem tendsto_div_nhdsWithin_deltaDomainAt (φ R : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Tendsto (· / ζ) (𝓝[deltaDomainAt ζ φ R] ζ) (𝓝[deltaDomain φ R] 1) := by
  have h := ((continuous_id.div_const ζ).continuousWithinAt (x := ζ)).tendsto_nhdsWithin
    fun z (hz : z ∈ deltaDomainAt ζ φ R) ↦ mem_deltaDomainAt.1 hz
  rwa [id, div_self hζ] at h

/-- Multiplication by the vertex maps the within-domain filter at `1` to the one at `ζ`. -/
theorem tendsto_mul_nhdsWithin_deltaDomainAt (φ R : ℝ) (ζ : ℂ) :
    Tendsto (ζ * ·) (𝓝[deltaDomain φ R] 1) (𝓝[deltaDomainAt ζ φ R] ζ) := by
  have h := ((continuous_const_mul ζ).continuousWithinAt (x := 1)).tendsto_nhdsWithin
    (t := deltaDomainAt ζ φ R) fun z (hz : z ∈ deltaDomain φ R) ↦ by
      rcases eq_or_ne ζ 0 with rfl | hζ
      · rw [deltaDomainAt_zero (hz.2.2.trans_le (abs_arg_le_pi _))
          ((norm_nonneg z).trans_lt hz.1)]
        exact mem_univ _
      exact (mul_mem_deltaDomainAt_iff hζ).2 hz
  rwa [mul_one] at h

end TauCeti
