/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Δ-domains

The Δ-domain `Δ(φ, R)` of singularity analysis is the open disc of radius `R` with the closed
sector of half-angle `φ` at the point `1`, symmetric about the ray `[1, ∞)`, removed:

`Δ(φ, R) = {z | ‖z‖ < R, z ≠ 1, φ < |arg (z - 1)|}`.

A function that is holomorphic in a Δ-domain with `0 < φ < π / 2` and `R > 1` extends beyond the
unit disc everywhere except at the singularity `1`; this is the hypothesis of the transfer
theorems of Flajolet and Odlyzko, which read the asymptotics of the Taylor coefficients off the
behaviour of the function at `1`. The Δ-domain at another point `ζ ≠ 0` is the image of
`Δ(φ, R)` under `z ↦ ζ z`.

This file defines `TauCeti.deltaDomain` and `TauCeti.deltaDomainAt` and proves their basic
geometry. No condition is imposed on `φ` and `R` in the definitions: for `φ ≥ π` or `R ≤ 0` the
set is empty, and for `φ < 0` it is the punctured disc.

## Main definitions

* `TauCeti.deltaDomain φ R`: the Δ-domain `Δ(φ, R)` at `1`.
* `TauCeti.deltaDomainAt ζ φ R`: the Δ-domain at `ζ`, `{z | z / ζ ∈ Δ(φ, R)}`.

## Main results

* `Complex.lt_abs_arg_iff_re_lt_norm_mul_cos`: for `0 ≤ φ ≤ π`, `φ < |arg w|` if and only if
  `Re w < ‖w‖ cos φ`.
* `TauCeti.mem_deltaDomain_iff_re_lt`: for `0 ≤ φ ≤ π`, `z ∈ Δ(φ, R)` if and only if `‖z‖ < R`
  and `Re (z - 1) < ‖z - 1‖ cos φ`.
* `TauCeti.isOpen_deltaDomain`: `Δ(φ, R)` is open, for all `φ` and `R`.
* `TauCeti.starConvex_deltaDomain`: `Δ(φ, R)` is star-shaped about `0` for `φ ≥ 0`.
* `TauCeti.ball_subset_deltaDomain`: the open unit disc lies in `Δ(φ, R)` for `φ ≤ π / 2` and
  `R ≥ 1`.
* `TauCeti.one_mem_closure_deltaDomain`: `1` is in the closure of `Δ(φ, R)` for `φ < π` and
  `R ≥ 1`.
* `TauCeti.deltaDomain_basic`: the four statements together, for `0 ≤ φ ≤ π / 2` and `R ≥ 1`.
* `TauCeti.one_sub_mem_slitPlane_of_mem_deltaDomain`: `1 - z` is off the branch cut of the
  principal powers and logarithm for `z ∈ Δ(φ, R)`, `φ ≥ 0`.
* `TauCeti.deltaDomainAt_eq_image`, `TauCeti.isOpen_deltaDomainAt`,
  `TauCeti.starConvex_deltaDomainAt`, `TauCeti.ball_subset_deltaDomainAt`,
  `TauCeti.self_mem_closure_deltaDomainAt`: the same for the Δ-domain at `ζ`.

The definition of `deltaDomain` and the statements `mem_deltaDomain` and
`ball_subset_deltaDomain` follow `COMB/Asymptotics/SingularityAnalysis.lean` of B. Braams,
`lean-COMB` (<https://github.com/bjbraams/lean-COMB>); the proofs are written for the Tau Ceti
API, with AI assistance (Claude).

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Definition VI.1, p. 389.
* R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
  2nd edition, Cambridge University Press, 2024, §3.4, p. 71.
-/

public section

open Complex Metric Set
open scoped Real

namespace Complex

/-- For `0 ≤ φ ≤ π`, the unoriented angle `|arg w|` exceeds `φ` if and only if
`Re w < ‖w‖ cos φ`. Both sides are false at `w = 0`. -/
theorem lt_abs_arg_iff_re_lt_norm_mul_cos {φ : ℝ} (hφ : 0 ≤ φ) (hφ' : φ ≤ π) (w : ℂ) :
    φ < |arg w| ↔ w.re < ‖w‖ * Real.cos φ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hφ.not_gt]
  · rw [← Real.strictAntiOn_cos.lt_iff_gt ⟨abs_nonneg _, abs_arg_le_pi w⟩ ⟨hφ, hφ'⟩,
      Real.cos_abs, cos_arg hw, div_lt_iff₀ (norm_pos_iff.2 hw), mul_comm]

end Complex

namespace TauCeti

variable {φ φ' R R' : ℝ} {z ζ : ℂ}

/-! ### The Δ-domain at `1` -/

/-- The Δ-domain `Δ(φ, R) = {z | ‖z‖ < R, z ≠ 1, φ < |arg (z - 1)|}` at `1`: the disc of radius
`R` without the closed sector of half-angle `φ` at `1` about the ray `[1, ∞)`. -/
def deltaDomain (φ R : ℝ) : Set ℂ :=
  {z | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |arg (z - 1)|}

/-- The defining set of `deltaDomain`. -/
theorem deltaDomain_def (φ R : ℝ) :
    deltaDomain φ R = {z | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |arg (z - 1)|} :=
  (rfl)

/-- Membership in the Δ-domain `Δ(φ, R)`. -/
theorem mem_deltaDomain : z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ z ≠ 1 ∧ φ < |arg (z - 1)| :=
  Iff.rfl

/-- For `0 ≤ φ ≤ π`, the Δ-domain is cut out of the disc by the inequality
`Re (z - 1) < ‖z - 1‖ cos φ`, which excludes `z = 1`. -/
theorem mem_deltaDomain_iff_re_lt (hφ : 0 ≤ φ) (hφ' : φ ≤ π) :
    z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ (z - 1).re < ‖z - 1‖ * Real.cos φ := by
  rw [mem_deltaDomain, lt_abs_arg_iff_re_lt_norm_mul_cos hφ hφ']
  refine and_congr_right fun _ => and_iff_right_of_imp fun h h1 => ?_
  rw [h1, sub_self, zero_re, norm_zero, zero_mul] at h
  exact lt_irrefl _ h

/-- The Δ-domain `Δ(φ, R)` lies in the open disc of radius `R`. -/
theorem deltaDomain_subset_ball : deltaDomain φ R ⊆ ball 0 R :=
  fun _ hz => mem_ball_zero_iff.2 hz.1

/-- The point `1` is not in a Δ-domain at `1`. -/
theorem one_notMem_deltaDomain : (1 : ℂ) ∉ deltaDomain φ R :=
  fun h => h.2.1 rfl

/-- The Δ-domain grows when the angle decreases and the radius increases. -/
theorem deltaDomain_mono (hφ : φ' ≤ φ) (hR : R ≤ R') : deltaDomain φ R ⊆ deltaDomain φ' R' :=
  fun _ hz => ⟨hz.1.trans_le hR, hz.2.1, hφ.trans_lt hz.2.2⟩

/-- The origin is in `Δ(φ, R)` exactly when `R > 0` and `φ < π`. -/
@[simp]
theorem zero_mem_deltaDomain_iff : (0 : ℂ) ∈ deltaDomain φ R ↔ 0 < R ∧ φ < π := by
  rw [mem_deltaDomain, norm_zero, zero_sub, arg_neg_one, abs_of_pos Real.pi_pos]
  exact and_congr_right fun _ => and_iff_right zero_ne_one

/-- The Δ-domain `Δ(φ, R)` is nonempty exactly when `R > 0` and `φ < π`. -/
theorem deltaDomain_nonempty_iff : (deltaDomain φ R).Nonempty ↔ 0 < R ∧ φ < π :=
  ⟨fun ⟨z, hz⟩ => ⟨(norm_nonneg z).trans_lt hz.1, hz.2.2.trans_le (abs_arg_le_pi _)⟩,
    fun h => ⟨0, zero_mem_deltaDomain_iff.2 h⟩⟩

/-- The Δ-domain is empty for `φ ≥ π`. -/
theorem deltaDomain_eq_empty_of_pi_le (hφ : π ≤ φ) (R : ℝ) : deltaDomain φ R = ∅ :=
  not_nonempty_iff_eq_empty.1 fun h => (deltaDomain_nonempty_iff.1 h).2.not_ge hφ

/-- The Δ-domain is empty for `R ≤ 0`. -/
theorem deltaDomain_eq_empty_of_nonpos (φ : ℝ) (hR : R ≤ 0) : deltaDomain φ R = ∅ :=
  not_nonempty_iff_eq_empty.1 fun h => (deltaDomain_nonempty_iff.1 h).1.not_ge hR

/-- The Δ-domain `Δ(φ, R)` is open, for all `φ` and `R`: the unoriented angle `|arg (z - 1)|`
is continuous away from `z = 1`, across the ray `(-∞, 1)` too. -/
theorem isOpen_deltaDomain (φ R : ℝ) : IsOpen (deltaDomain φ R) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hc : ContinuousAt (fun w : ℂ => |arg (w - 1)|) z :=
    ContinuousAt.comp (f := fun w : ℂ => w - 1) (g := fun w : ℂ => |arg w|)
      (continuousAt_abs_arg (sub_ne_zero.2 hz.2.1)) (by fun_prop)
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz.1,
    isOpen_ne.mem_nhds hz.2.1, hc.eventually (lt_mem_nhds hz.2.2)] with w h1 h2 h3
    using ⟨h1, h2, h3⟩

/-- The cone condition `Re (z - 1) < c ‖z - 1‖`, `c ≤ 1`, persists along the segment from `z`
to `0`. The condition forces `-1 < c`. -/
private theorem re_smul_sub_one_lt {c t : ℝ} (hc' : c ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : (z - 1).re < ‖z - 1‖ * c) : (t • z - 1).re < ‖t • z - 1‖ * c := by
  have hc : -1 < c := by
    by_contra hc
    nlinarith [neg_abs_le (z - 1).re, abs_re_le_norm (z - 1), norm_nonneg (z - 1)]
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul, zero_sub, neg_re, one_re, norm_neg, norm_one, one_mul]
    exact hc
  have e : (t : ℂ) * (z - 1) = t • z - 1 + ((1 - t : ℝ) : ℂ) := by
    rw [real_smul]
    push_cast
    ring
  have h1 : t * ‖z - 1‖ ≤ ‖t • z - 1‖ + (1 - t) := by
    have h := norm_add_le (t • z - 1) ((1 - t : ℝ) : ℂ)
    rwa [← e, norm_mul, norm_real, norm_real, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (sub_nonneg.2 ht')] at h
  have h2 : ‖t • z - 1‖ ≤ t * ‖z - 1‖ + (1 - t) := by
    have h := norm_sub_le ((t : ℂ) * (z - 1)) ((1 - t : ℝ) : ℂ)
    rw [e, add_sub_cancel_right] at h
    rwa [← e, norm_mul, norm_real, norm_real, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (sub_nonneg.2 ht')] at h
  have hre : (t • z - 1).re = t * (z - 1).re - (1 - t) := by
    simp only [sub_re, smul_re, one_re, smul_eq_mul]
    ring
  have h3 := mul_lt_mul_of_pos_left h ht
  rcases le_total 0 c with hc0 | hc0
  · nlinarith [mul_le_mul_of_nonneg_left h1 hc0,
      mul_nonneg (sub_nonneg.2 hc') (sub_nonneg.2 ht')]
  · nlinarith [mul_le_mul_of_nonpos_left h2 hc0,
      mul_nonneg (neg_le_iff_add_nonneg'.1 hc.le) (sub_nonneg.2 ht')]

/-- The Δ-domain `Δ(φ, R)` is star-shaped about `0` for `φ ≥ 0`. -/
theorem starConvex_deltaDomain (hφ : 0 ≤ φ) (R : ℝ) : StarConvex ℝ 0 (deltaDomain φ R) := by
  rw [starConvex_zero_iff]
  intro z hz t ht ht'
  have hφ' : φ ≤ π := (deltaDomain_nonempty_iff.1 ⟨z, hz⟩).2.le
  rw [mem_deltaDomain_iff_re_lt hφ hφ'] at hz ⊢
  refine ⟨?_, re_smul_sub_one_lt (Real.cos_le_one φ) ht ht' hz.2⟩
  rw [norm_smul, Real.norm_of_nonneg ht]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht').trans_lt hz.1

/-- The open unit disc lies in `Δ(φ, R)` for `φ ≤ π / 2` and `R ≥ 1`. -/
theorem ball_subset_deltaDomain (hφ : φ ≤ π / 2) (hR : 1 ≤ R) :
    ball (0 : ℂ) 1 ⊆ deltaDomain φ R := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hre : (z - 1).re < 0 := by
    rw [sub_re, one_re]
    linarith [(re_le_norm z).trans_lt hz]
  refine ⟨hz.trans_le hR, fun h => ?_, hφ.trans_lt (not_le.1 fun h => ?_)⟩
  · rw [h, norm_one] at hz
    exact lt_irrefl _ hz
  · exact hre.not_ge (abs_arg_le_pi_div_two_iff.1 h)

/-- The point `1` is in the closure of `Δ(φ, R)` for `φ < π` and `R ≥ 1`: the points `1 - δ`,
`0 < δ < 1`, are in the domain. -/
theorem one_mem_closure_deltaDomain (hφ : φ < π) (hR : 1 ≤ R) :
    (1 : ℂ) ∈ closure (deltaDomain φ R) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hδ : 0 < min ε 1 / 2 := by positivity
  have hδ1 : min ε 1 / 2 < 1 := by linarith [min_le_right ε 1]
  have hδε : min ε 1 / 2 < ε := by linarith [min_le_left ε 1]
  refine ⟨((1 - min ε 1 / 2 : ℝ) : ℂ), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [ofReal_ne_one]
    linarith
  · rw [show ((1 - min ε 1 / 2 : ℝ) : ℂ) - 1 = ((-(min ε 1 / 2) : ℝ) : ℂ) by push_cast; ring,
      arg_ofReal_of_neg (neg_neg_of_pos hδ), abs_of_pos Real.pi_pos]
    exact hφ
  · rw [dist_eq, show (1 : ℂ) - ((1 - min ε 1 / 2 : ℝ) : ℂ) = ((min ε 1 / 2 : ℝ) : ℂ) by
      push_cast; ring, norm_real, Real.norm_of_nonneg hδ.le]
    exact hδε

/-- **Basic geometry of the Δ-domain**: for `0 ≤ φ ≤ π / 2` and `R ≥ 1`, `Δ(φ, R)` is open,
star-shaped about `0`, contains the open unit disc and has `1` in its closure. -/
theorem deltaDomain_basic (hφ : 0 ≤ φ) (hφ' : φ ≤ π / 2) (hR : 1 ≤ R) :
    IsOpen (deltaDomain φ R) ∧ StarConvex ℝ 0 (deltaDomain φ R) ∧
      ball (0 : ℂ) 1 ⊆ deltaDomain φ R ∧ (1 : ℂ) ∈ closure (deltaDomain φ R) :=
  ⟨isOpen_deltaDomain φ R, starConvex_deltaDomain hφ R, ball_subset_deltaDomain hφ' hR,
    one_mem_closure_deltaDomain (by linarith [Real.pi_pos]) hR⟩

/-- For `z` in a Δ-domain with `φ ≥ 0`, the number `1 - z` is off the ray `(-∞, 0]`, so that the
principal `(1 - z) ^ α` and `log (1 - z)` are holomorphic there. -/
theorem one_sub_mem_slitPlane_of_mem_deltaDomain (hφ : 0 ≤ φ) (hz : z ∈ deltaDomain φ R) :
    1 - z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  rw [not_or, not_lt, not_not, sub_re, sub_im, one_re, one_im] at h
  have harg : arg (z - 1) = 0 :=
    arg_eq_zero_iff.2 ⟨by rw [sub_re, one_re]; linarith [h.1],
      by rw [sub_im, one_im]; linarith [h.2]⟩
  have hlt := hz.2.2
  rw [harg, abs_zero] at hlt
  exact hφ.not_gt hlt

/-! ### The Δ-domain at `ζ` -/

/-- The Δ-domain at `ζ`: the set of `z` with `z / ζ ∈ Δ(φ, R)`, which for `ζ ≠ 0` is the image
of `Δ(φ, R)` under `z ↦ ζ z` (`deltaDomainAt_eq_image`). -/
def deltaDomainAt (ζ : ℂ) (φ R : ℝ) : Set ℂ :=
  {z | z / ζ ∈ deltaDomain φ R}

/-- The defining set of `deltaDomainAt`. -/
theorem deltaDomainAt_def (ζ : ℂ) (φ R : ℝ) :
    deltaDomainAt ζ φ R = {z | z / ζ ∈ deltaDomain φ R} :=
  (rfl)

/-- Membership in the Δ-domain at `ζ`. -/
theorem mem_deltaDomainAt : z ∈ deltaDomainAt ζ φ R ↔ z / ζ ∈ deltaDomain φ R :=
  Iff.rfl

/-- The Δ-domain at `1` is `Δ(φ, R)`. -/
@[simp]
theorem deltaDomainAt_one (φ R : ℝ) : deltaDomainAt 1 φ R = deltaDomain φ R := by
  ext z
  rw [mem_deltaDomainAt, div_one]

/-- At `ζ = 0` the definition degenerates: since `z / 0 = 0`, the set is everything when
`0 ∈ Δ(φ, R)`, that is for `R > 0` and `φ < π`. -/
theorem deltaDomainAt_zero (hφ : φ < π) (hR : 0 < R) : deltaDomainAt 0 φ R = univ :=
  eq_univ_of_forall fun z => by
    rw [mem_deltaDomainAt, div_zero]
    exact zero_mem_deltaDomain_iff.2 ⟨hR, hφ⟩

/-- The Δ-domain at `ζ` is empty for `φ ≥ π`. -/
theorem deltaDomainAt_eq_empty_of_pi_le (ζ : ℂ) (hφ : π ≤ φ) (R : ℝ) :
    deltaDomainAt ζ φ R = ∅ := by
  rw [deltaDomainAt_def, deltaDomain_eq_empty_of_pi_le hφ]
  rfl

/-- For `ζ ≠ 0` the Δ-domain at `ζ` is the image of `Δ(φ, R)` under `z ↦ ζ z`. -/
theorem deltaDomainAt_eq_image (hζ : ζ ≠ 0) (φ R : ℝ) :
    deltaDomainAt ζ φ R = (fun w => ζ * w) '' deltaDomain φ R := by
  ext z
  rw [mem_deltaDomainAt, mem_image]
  refine ⟨fun h => ⟨z / ζ, h, mul_div_cancel₀ z hζ⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  rwa [mul_div_cancel_left₀ w hζ]

/-- The Δ-domain at `ζ` grows when the angle decreases and the radius increases. -/
theorem deltaDomainAt_mono (ζ : ℂ) (hφ : φ' ≤ φ) (hR : R ≤ R') :
    deltaDomainAt ζ φ R ⊆ deltaDomainAt ζ φ' R' :=
  fun _ hz => deltaDomain_mono hφ hR hz

/-- For `ζ ≠ 0` the Δ-domain at `ζ` lies in the open disc of radius `R ‖ζ‖`. -/
theorem deltaDomainAt_subset_ball (hζ : ζ ≠ 0) :
    deltaDomainAt ζ φ R ⊆ ball 0 (R * ‖ζ‖) := by
  intro z hz
  have h := hz.1
  rwa [norm_div, div_lt_iff₀ (norm_pos_iff.2 hζ), ← mem_ball_zero_iff] at h

/-- For `ζ ≠ 0` the point `ζ` is not in a Δ-domain at `ζ`. -/
theorem self_notMem_deltaDomainAt (hζ : ζ ≠ 0) : ζ ∉ deltaDomainAt ζ φ R := by
  rw [mem_deltaDomainAt, div_self hζ]
  exact one_notMem_deltaDomain

/-- The Δ-domain at `ζ` is open, for all `ζ`, `φ` and `R`. -/
theorem isOpen_deltaDomainAt (ζ : ℂ) (φ R : ℝ) : IsOpen (deltaDomainAt ζ φ R) :=
  (isOpen_deltaDomain φ R).preimage (continuous_id.div_const ζ)

/-- The Δ-domain at `ζ` is star-shaped about `0` for `φ ≥ 0`. -/
theorem starConvex_deltaDomainAt (ζ : ℂ) (hφ : 0 ≤ φ) (R : ℝ) :
    StarConvex ℝ 0 (deltaDomainAt ζ φ R) := by
  rw [starConvex_zero_iff]
  intro z hz t ht ht'
  rw [mem_deltaDomainAt, smul_div_assoc]
  exact starConvex_zero_iff.1 (starConvex_deltaDomain hφ R) hz ht ht'

/-- The open disc of radius `‖ζ‖` lies in the Δ-domain at `ζ` for `φ ≤ π / 2` and `R ≥ 1`. -/
theorem ball_subset_deltaDomainAt (ζ : ℂ) (hφ : φ ≤ π / 2) (hR : 1 ≤ R) :
    ball (0 : ℂ) ‖ζ‖ ⊆ deltaDomainAt ζ φ R := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  refine ball_subset_deltaDomain hφ hR (mem_ball_zero_iff.2 ?_)
  rwa [norm_div, div_lt_one ((norm_nonneg z).trans_lt hz)]

/-- The point `ζ` is in the closure of the Δ-domain at `ζ` for `φ < π` and `R ≥ 1`. -/
theorem self_mem_closure_deltaDomainAt (ζ : ℂ) (hφ : φ < π) (hR : 1 ≤ R) :
    ζ ∈ closure (deltaDomainAt ζ φ R) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · rw [deltaDomainAt_zero hφ (one_pos.trans_le hR), closure_univ]
    exact mem_univ 0
  · have h := map_mem_closure (f := fun w : ℂ => ζ * w) (t := deltaDomainAt ζ φ R)
      (by fun_prop) (one_mem_closure_deltaDomain hφ hR) fun w hw => by
        rwa [mem_deltaDomainAt, mul_div_cancel_left₀ w hζ]
    rwa [mul_one] at h

end TauCeti
