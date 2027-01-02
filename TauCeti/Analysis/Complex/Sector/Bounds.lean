/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Bornology.BoundedOperation
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Norm and argument bounds in complex sectors

For a complex number `s` and a real `t`, the norm of the translate `s + t` satisfies
`√c * (‖s‖ + t) ≤ ‖s + t‖` whenever `(2c - 1) ‖s‖ ≤ re s` and `c ≤ 1`
(`Complex.sqrt_mul_norm_add_le_norm_add_ofReal`). For `0 ≤ c`, the bound
`c * (‖s‖ + t) ≤ ‖s + t‖` holds for every real `t`
(`Complex.mul_norm_add_le_norm_add_ofReal`), and when `‖s‖ + t ≥ 0` the `√c` form is the sharper
one. More sharply,
`cos (arg z / 2) * (‖z‖ + t) ≤ ‖z + t‖` for every `z : ℂ` and `t : ℝ`, and on the closed sector
`|arg z| ≤ π - δ` with `0 ≤ δ` the sharp constant is `sin (δ / 2)`
(`Complex.sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le`). The squared constant
`(1 - cos δ) / 2 = sin (δ / 2) ^ 2` gives a bound for every real `t`
(`Complex.mul_norm_add_le_norm_add_ofReal_of_abs_arg_le`), which the `sin (δ / 2)` form
strengthens when `‖z‖ + t ≥ 0`; for `0 < δ` and `t ≥ 0` this bounds the
reciprocal, `‖z + t‖⁻¹ ≤ sin (δ / 2)⁻¹ (‖z‖ + t)⁻¹`
(`TauCeti.inv_norm_add_ofReal_le_of_abs_arg_le`), using `0 < sin (δ / 2)`
(`TauCeti.sin_half_pos_of_abs_arg_le`). For `z` in the sector
`Re z ≤ c ‖z‖`, `c < 1`, around the negative real axis,
`(1 - max c (-1)) / 2 * (t + ‖z‖) ≤ ‖t - z‖` for `0 ≤ t`, and in multiplicative form
`(1 - max c (-1)) / 2 * (1 + ‖z‖ t) ≤ ‖1 - z t‖` for `0 ≤ t`
(`Complex.mul_one_add_le_norm_one_sub_mul`).
For `0 ≤ ρ` the distance of `ρ e^{iφ}` from `-1` is at least `sin δ` when `|φ| ≤ π - δ` with `0 ≤ δ`
(`TauCeti.sin_le_norm_one_add_ofReal_mul_exp_mul_I`), so it is bounded below along every ray
`|φ| < π` (`TauCeti.exists_pos_le_norm_one_add_ofReal_mul_exp_mul_I`).
On a half plane `Re z ≤ r₀` with `Q ≥ 4 r₀` or `‖z‖ ≥ 8 r₀`, a real `Q` satisfies
`(Q + ‖z‖) / 4 ≤ ‖Q - z‖` (`Complex.add_norm_div_four_le_norm_ofReal_sub`).
These inequalities control reciprocal kernels in sectorial and Stieltjes integrals and resolvent
symbols. A nonzero point of such a sector, with `0 < δ`, lies in the slit plane, as does every
point of an exterior sector `{z : ℂ | r < ‖z‖ ∧ |arg z| < θ}` with `0 ≤ r` and `θ ≤ π`
(`Complex.setOf_lt_norm_and_abs_arg_lt_subset_inter_slitPlane`), and every
sector `{z : ℂ | |arg z| < α ∧ r < ‖z‖}` is preconnected
(`Complex.isPreconnected_setOf_abs_arg_lt_and_lt_norm`).

On `|arg z| ≤ π - δ` with `-π / 2 ≤ δ`, a nonnegative real translate satisfies
`sin (min δ (π / 2)) * ‖z‖ ≤ ‖z + t‖`
(`Complex.sin_min_mul_norm_le_norm_add_ofReal_of_abs_arg_le`). If `0 ≤ Re z`, translating to
the right does not decrease the norm. If `Re z < 0`, the distance to the real axis is at least
`sin δ * ‖z‖`. This bound is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/GeneralizedHypergeometric/Confluence.lean`
(`mul_norm_le_norm_add_natCast_of_arg`).

For open discs centered in a sector, the tangent angle from the origin to `Metric.ball c r` is
controlled by `r / ‖c‖`: when `0 ≤ δ` and `r ≤ ‖c‖ * sin δ` (with `arg c ± δ` avoiding the
branch cut), every `z ∈ Metric.ball c r` satisfies `|arg z - arg c| < δ`
(`Complex.abs_arg_sub_arg_lt_of_mem_ball`), placing the whole disc inside an open sector
(`Complex.arg_mem_Ioo_of_mem_ball`).

Discs whose radii are a fixed multiple `c ≤ 1 / 2` of the norm of their centers, centered at
the points of a closed sector `|arg z| ≤ θ'`, stay inside every larger open sector `|arg w| < θ`,
by compactness of the arc of unit directions of the closed sector, and on such discs the norms
are comparable to the norm of the center (`TauCeti.exists_pos_forall_mem_closedBall_abs_arg_lt`;
the disc at the vertex is the vertex itself). Discs centered at points with `2 A < ‖z‖` also lie
in `{A < ‖w‖}`, hence in the truncated sector `{A < ‖w‖, |arg w| < θ}`
(`TauCeti.closedBall_subset_setOf_lt_norm_and_abs_arg_lt`). The disc statements and proofs are
adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMFMathlib/Analysis/Complex/Sector.lean`, where
the sectors may have any bisector.

For `b ≠ 0` the closed sector `{z ≠ 0 | |arg z| ≤ b}` without its vertex consists of limit points of
the open sector `{z ≠ 0 | |arg z| < b}` (`TauCeti.setOf_abs_arg_le_subset_closure`), so a function
continuous on it is determined there by its values on the open sector.

`Complex.tendsto_add_const_cobounded_sector` transports a fixed complex translation to any
wider sector at infinity. In particular, such translations eventually lie in the slit plane
(`Complex.eventually_add_mem_slitPlane_cobounded_sector`). The sector is empty exactly when
`π < δ` (`Complex.setOf_abs_arg_le_pi_sub_eq_empty_iff`), and its filter at infinity is
nontrivial exactly when `δ ≤ π` (`Complex.cobounded_inf_principal_abs_arg_le_pi_sub_neBot_iff`).
The positive real ray tends to infinity in every such nonempty sector
(`Complex.tendsto_ofReal_atTop_cobounded_sector`), and the ray `x e^{iθ}` does so in every closed
sector `|arg z| ≤ θ'` with `|θ| ≤ θ'` (`Complex.tendsto_ofReal_mul_exp_mul_I_cobounded_sector`).

For nonzero `z` with `|arg z| ≤ θ`, rotation by `φ` with `θ + |φ| < π` adds `φ` to the principal
argument and bounds the absolute argument by `θ + |φ|`
(`Complex.arg_mul_exp_mul_I_of_abs_arg_le`).
Multiplication by `u ≠ 0` carries infinity along a set to infinity in a closed sector as soon as
it carries the nonzero points of the set into the sector
(`Complex.tendsto_const_mul_cobounded_sector`). For `c > 0`, `z ↦ (c z)⁻¹` carries infinity in a
closed sector to the vertex of the same sector
(`Complex.tendsto_inv_ofReal_mul_cobounded_sector`).
-/

public section

open Complex Real

namespace Complex

/-- The closed sector `|arg z| ≤ π - δ` is empty exactly when `π < δ`. -/
@[simp]
theorem setOf_abs_arg_le_pi_sub_eq_empty_iff {δ : ℝ} :
    {z : ℂ | |arg z| ≤ π - δ} = ∅ ↔ π < δ := by
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hzero := h 0
    simp only [arg_zero, abs_zero, not_le] at hzero
    linarith
  · intro h z hz
    linarith [abs_nonneg (arg z)]

/-- If `(2c - 1) ‖s‖ ≤ re s` with `c ≤ 1`, then `√c * (‖s‖ + t) ≤ ‖s + t‖` for every real `t`.
For nonnegative `c` and `t` this sharpens `Complex.mul_norm_add_le_norm_add_ofReal`. -/
theorem sqrt_mul_norm_add_le_norm_add_ofReal {s : ℂ} {c t : ℝ}
    (hc1 : c ≤ 1) (hs : (2 * c - 1) * ‖s‖ ≤ s.re) :
    Real.sqrt c * (‖s‖ + t) ≤ ‖s + t‖ := by
  by_cases hc : 0 ≤ c
  · by_cases ht : 0 ≤ t
    · have h : c * (‖s‖ + t) ^ 2 ≤ ‖s + t‖ ^ 2 := by
        rw [norm_add_ofReal_sq]
        nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg (‖s‖ - t)),
          mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * t)]
      have h2 : (Real.sqrt c * (‖s‖ + t)) ^ 2 ≤ ‖s + t‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc]
        exact h
      nlinarith [norm_nonneg (s + t), Real.sqrt_nonneg c, norm_nonneg s]
    · have hrev : ‖s‖ + t ≤ ‖s + t‖ := by
        simpa only [norm_neg, norm_real, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge ht),
          sub_neg_eq_add] using norm_sub_norm_le s (-(t : ℂ))
      calc Real.sqrt c * (‖s‖ + t) ≤ Real.sqrt c * ‖s + t‖ :=
            mul_le_mul_of_nonneg_left hrev (Real.sqrt_nonneg c)
        _ ≤ ‖s + t‖ := mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hc1)
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hc), zero_mul]
    exact norm_nonneg _

/-- If `(2c - 1) ‖s‖ ≤ re s` with `0 ≤ c ≤ 1`, then `c * (‖s‖ + t) ≤ ‖s + t‖` for every real
`t`. -/
theorem mul_norm_add_le_norm_add_ofReal {s : ℂ} {c t : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hs : (2 * c - 1) * ‖s‖ ≤ s.re) :
    c * (‖s‖ + t) ≤ ‖s + t‖ := by
  rcases le_or_gt 0 (‖s‖ + t) with hst | hst
  · refine le_trans ?_ (sqrt_mul_norm_add_le_norm_add_ofReal hc1 hs)
    have hle : c ≤ Real.sqrt c := by
      rw [Real.le_sqrt hc hc]
      nlinarith
    exact mul_le_mul_of_nonneg_right hle hst
  · exact (mul_nonpos_of_nonneg_of_nonpos hc hst.le).trans (norm_nonneg _)

/-- On the closed sector `|arg s| ≤ π - δ`, translation by a real `t` satisfies
`((1 - cos δ) / 2) * (‖s‖ + t) ≤ ‖s + t‖`. -/
theorem mul_norm_add_le_norm_add_ofReal_of_abs_arg_le {s : ℂ} {δ t : ℝ}
    (hδ : 0 ≤ δ) (hs : |s.arg| ≤ Real.pi - δ) :
    ((1 - Real.cos δ) / 2) * (‖s‖ + t) ≤ ‖s + t‖ := by
  apply mul_norm_add_le_norm_add_ofReal
  · linarith [Real.cos_le_one δ]
  · linarith [Real.neg_one_le_cos δ]
  · have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s.arg)
      (by linarith : Real.pi - δ ≤ Real.pi) hs
    rw [Real.cos_abs, Real.cos_pi_sub] at hcos
    have h := mul_le_mul_of_nonneg_left hcos (norm_nonneg s)
    rw [norm_mul_cos_arg] at h
    nlinarith

/-- On the sector `Re z ≤ c ‖z‖`, the difference `t - z` with a nonnegative real `t` satisfies
`(1 - max c (-1)) / 2 * (t + ‖z‖) ≤ ‖t - z‖`. For `c < 1` this keeps `t - z` away from `0`; for
`c ≥ 1` the left side is nonpositive. -/
theorem mul_add_norm_le_norm_ofReal_sub {z : ℂ} {c t : ℝ} (ht : 0 ≤ t) (hz : z.re ≤ c * ‖z‖) :
    (1 - max c (-1)) / 2 * (t + ‖z‖) ≤ ‖(t : ℂ) - z‖ := by
  rcases le_or_gt 1 c with hc | hc
  · have : (1 - max c (-1)) / 2 ≤ 0 := by linarith [le_max_left c (-1)]
    nlinarith [norm_nonneg ((t : ℂ) - z), norm_nonneg z]
  have hnegOne : (-1 : ℝ) < 1 := by norm_num
  have h := mul_norm_add_le_norm_add_ofReal (s := -z) (c := (1 - max c (-1)) / 2) (t := t)
    (by linarith [max_lt hc hnegOne]) (by linarith [le_max_right c (-1)])
    (by
      rw [norm_neg, neg_re]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left c (-1)) (norm_nonneg z)])
  rwa [norm_neg, neg_add_eq_sub, add_comm ‖z‖ t] at h

/-- **The half plane estimate.** For a real `Q` and `z` in the half plane `Re z ≤ r₀`, the
difference `Q - z` satisfies `(Q + ‖z‖) / 4 ≤ ‖Q - z‖`, provided `Q ≥ 4 r₀` or `‖z‖ ≥ 8 r₀`. For
`r₀ > 0` the half plane contains a neighbourhood of the closed negative real axis, `0` included,
unlike the sectors of `Complex.mul_add_norm_le_norm_ofReal_sub`. -/
theorem add_norm_div_four_le_norm_ofReal_sub {Q r₀ : ℝ} {z : ℂ}
    (hz : z.re ≤ r₀) (h : 4 * r₀ ≤ Q ∨ 8 * r₀ ≤ ‖z‖) :
    (Q + ‖z‖) / 4 ≤ ‖(Q : ℂ) - z‖ := by
  rcases lt_or_ge Q 0 with hQ | hQ
  · -- For `Q < 0`, the triangle inequality gives `Q + ‖z‖ ≤ ‖Q - z‖`.
    have := norm_sub_norm_le z (Q : ℂ)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonpos hQ.le] at this
    linarith [norm_nonneg ((Q : ℂ) - z)]
  rcases le_or_gt (4 * r₀) Q with hQ4 | hQ4
  · -- Then `Re (Q - z) ≥ Q / 2 + |Re z|`, and `‖Q - z‖ ≥ |Im z|`.
    have hre := Complex.re_le_norm ((Q : ℂ) - z)
    have him := Complex.abs_im_le_norm ((Q : ℂ) - z)
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at him
    have hz' := Complex.norm_le_abs_re_add_abs_im z
    have : Q / 2 + |z.re| ≤ Q - z.re := by
      rcases le_or_gt z.re 0 with h0 | h0
      · rw [abs_of_nonpos h0]
        linarith
      · rw [abs_of_pos h0]
        linarith
    linarith [norm_nonneg z]
  · -- Then `‖z‖ ≥ 8 r₀ > 2 Q`.
    have h8 : 8 * r₀ ≤ ‖z‖ := h.resolve_left (not_le.2 hQ4)
    have : ‖z‖ - Q ≤ ‖(Q : ℂ) - z‖ := by
      have := norm_sub_norm_le z (Q : ℂ)
      rwa [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hQ] at this
    linarith

/-- On the sector `Re r ≤ c ‖r‖`, the numbers `1 - r t` with a nonnegative real `t` satisfy
`(1 - max c (-1)) / 2 * (1 + ‖r‖ t) ≤ ‖1 - r t‖`, which keeps them away from `0` for `c < 1`. -/
theorem mul_one_add_le_norm_one_sub_mul {c : ℝ} {r : ℂ} (hr : r.re ≤ c * ‖r‖) {t : ℝ}
    (ht : 0 ≤ t) : (1 - max c (-1)) / 2 * (1 + ‖r‖ * t) ≤ ‖1 - r * t‖ := by
  have hnorm : ‖r * t‖ = ‖r‖ * t := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have h := mul_add_norm_le_norm_ofReal_sub (z := r * t) zero_le_one (by
    rw [hnorm]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hr ht)
  rwa [hnorm, Complex.ofReal_one] at h

/-- For every complex `z` and real `t`,
`‖z + t‖² - (cos (arg z / 2) * (‖z‖ + t))² = (sin (arg z / 2) * (‖z‖ - t))²`. -/
theorem norm_add_ofReal_sq_sub_cos_half_arg_sq (z : ℂ) (t : ℝ) :
    ‖z + (t : ℂ)‖ ^ 2 - (Real.cos (z.arg / 2) * (‖z‖ + t)) ^ 2 =
      (Real.sin (z.arg / 2) * (‖z‖ - t)) ^ 2 := by
  have hre : z.re = ‖z‖ * (2 * Real.cos (z.arg / 2) ^ 2 - 1) := by
    rw [← norm_mul_cos_arg z, ← Real.cos_two_mul]
    ring_nf
  have hcs := Real.sin_sq_add_cos_sq (z.arg / 2)
  rw [norm_add_ofReal_sq, hre]
  linear_combination -((‖z‖ - t) ^ 2) * hcs

/-- Because `arg z ∈ (-π, π]`, the half-angle cosine `cos (arg z / 2)` is always nonnegative. -/
theorem cos_half_arg_nonneg (z : ℂ) : 0 ≤ Real.cos (z.arg / 2) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [neg_pi_lt_arg z], by linarith [arg_le_pi z]⟩

/-- The half-angle cosine `cos (arg z / 2)` is strictly positive iff `z` does not lie on the
negative real axis (`arg z ≠ π`). -/
theorem cos_half_arg_pos_iff {z : ℂ} : 0 < Real.cos (z.arg / 2) ↔ z.arg ≠ Real.pi := by
  refine ⟨fun h hpi ↦ ?_, fun hne ↦ ?_⟩
  · rw [hpi, Real.cos_pi_div_two] at h
    exact lt_irrefl 0 h
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_pi_lt_arg z],
      by linarith [lt_of_le_of_ne (arg_le_pi z) hne]⟩

/-- Every point of the slit plane has `0 < cos (arg z / 2)`. -/
theorem cos_half_arg_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < Real.cos (z.arg / 2) :=
  cos_half_arg_pos_iff.mpr (mem_slitPlane_iff_arg.mp hz).1

/-- For every complex `z` and real `t`, `|cos (arg z / 2) * (‖z‖ + t)| ≤ ‖z + t‖`. -/
theorem abs_cos_half_arg_mul_norm_add_le_norm_add_ofReal (z : ℂ) (t : ℝ) :
    |Real.cos (z.arg / 2) * (‖z‖ + t)| ≤ ‖z + (t : ℂ)‖ := by
  have hsq : (Real.cos (z.arg / 2) * (‖z‖ + t)) ^ 2 ≤ ‖z + (t : ℂ)‖ ^ 2 := by
    linarith [norm_add_ofReal_sq_sub_cos_half_arg_sq z t,
      sq_nonneg (Real.sin (z.arg / 2) * (‖z‖ - t))]
  simpa only [abs_norm] using sq_le_sq.mp hsq

/-- Sharp half-angle translation lower bound: `cos (arg z / 2) * (‖z‖ + t) ≤ ‖z + t‖` for every
complex `z` and real `t`. -/
theorem cos_half_arg_mul_norm_add_le_norm_add_ofReal (z : ℂ) (t : ℝ) :
    Real.cos (z.arg / 2) * (‖z‖ + t) ≤ ‖z + (t : ℂ)‖ :=
  (le_abs_self _).trans (abs_cos_half_arg_mul_norm_add_le_norm_add_ofReal z t)

/-- On the closed sector `|arg z| ≤ π - δ` with `0 ≤ δ`, the half-angle cosine satisfies
`sin (δ / 2) ≤ cos (arg z / 2)`. -/
theorem sin_half_le_cos_half_arg_of_abs_arg_le {z : ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hs : |z.arg| ≤ Real.pi - δ) :
    Real.sin (δ / 2) ≤ Real.cos (z.arg / 2) := by
  have hle : |z.arg / 2| ≤ Real.pi / 2 - δ / 2 := by
    rw [abs_div, abs_two]
    linarith
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (z.arg / 2))
    (by linarith [Real.pi_pos]) hle
  rwa [Real.cos_abs, Real.cos_pi_div_two_sub] at hcos

/-- On the closed sector `|arg z| ≤ π - δ` with `0 ≤ δ`, every real translate `z + t` satisfies
`sin (δ / 2) * (‖z‖ + t) ≤ ‖z + t‖`. -/
theorem sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le {z : ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hs : |z.arg| ≤ Real.pi - δ) (t : ℝ) :
    Real.sin (δ / 2) * (‖z‖ + t) ≤ ‖z + (t : ℂ)‖ := by
  have hδπ : δ ≤ Real.pi := by linarith [abs_nonneg z.arg]
  have hsin : 0 ≤ Real.sin (δ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rcases le_or_gt 0 (‖z‖ + t) with hzt | hzt
  · exact (mul_le_mul_of_nonneg_right (sin_half_le_cos_half_arg_of_abs_arg_le hδ hs) hzt).trans
      (cos_half_arg_mul_norm_add_le_norm_add_ofReal z t)
  · exact (mul_nonpos_of_nonneg_of_nonpos hsin hzt.le).trans (norm_nonneg _)

/-- On the closed sector `|arg z| ≤ π - δ` with `-π / 2 ≤ δ`, every translate of `z` by a
nonnegative real `t` satisfies `sin (min δ (π / 2)) * ‖z‖ ≤ ‖z + t‖`. The constant is `1` when
`π / 2 ≤ δ` and `sin δ` otherwise; it is positive exactly when `0 < δ`. -/
theorem sin_min_mul_norm_le_norm_add_ofReal_of_abs_arg_le {z : ℂ} {δ t : ℝ}
    (hδ : -(π / 2) ≤ δ) (hs : |arg z| ≤ π - δ) (ht : 0 ≤ t) :
    Real.sin (min δ (π / 2)) * ‖z‖ ≤ ‖z + (t : ℂ)‖ := by
  rcases le_or_gt 0 z.re with hre | hre
  · -- For `0 ≤ Re z`, adding `t` does not decrease the norm.
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.sin_le_one _)).trans ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_ofReal_sq]
    nlinarith [mul_nonneg ht hre]
  · -- Otherwise `π / 2 < |arg z| ≤ π - δ`, and `‖z‖ sin δ ≤ |Im z| ≤ ‖z + t‖`.
    have harg : π / 2 < |arg z| := lt_of_not_ge fun h => hre.not_ge (abs_arg_le_pi_div_two_iff.1 h)
    rw [min_eq_left (by linarith)]
    have hsin : Real.sin δ ≤ |Real.sin (arg z)| := by
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two hδ
        (by linarith) (by linarith : δ ≤ π - |arg z|)
      rw [Real.sin_pi_sub] at hmono
      rwa [Real.abs_sin_eq_sin_abs_of_abs_le_pi (abs_arg_le_pi z)]
    calc Real.sin δ * ‖z‖ ≤ |Real.sin (arg z)| * ‖z‖ := by gcongr
      _ = |z.im| := by rw [← norm_mul_sin_arg, abs_mul, abs_norm, mul_comm]
      _ ≤ ‖z + (t : ℂ)‖ := by simpa using abs_im_le_norm (z + t)

/-- A nonzero complex number with `|arg s| < π` lies in the slit plane. -/
theorem mem_slitPlane_of_abs_arg_lt {s : ℂ} (hs : |s.arg| < Real.pi) (hs0 : s ≠ 0) :
    s ∈ slitPlane :=
  mem_slitPlane_iff_arg.mpr ⟨fun h ↦ by rw [h, abs_of_pos Real.pi_pos] at hs; exact hs.false, hs0⟩

/-- A nonzero complex number in the closed sector `|arg s| ≤ π - δ`, with `0 < δ`, lies in the
slit plane. -/
theorem mem_slitPlane_of_abs_arg_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : |s.arg| ≤ Real.pi - δ)
    (hs0 : s ≠ 0) : s ∈ slitPlane :=
  mem_slitPlane_of_abs_arg_lt (by linarith) hs0

/-- For `0 ≤ r` and `θ ≤ π`, the open exterior sector `{z : ℂ | r < ‖z‖ ∧ |arg z| < θ}` lies in
the slit exterior `{z | r < ‖z‖} ∩ slitPlane`. -/
theorem setOf_lt_norm_and_abs_arg_lt_subset_inter_slitPlane {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ≤ Real.pi) : {z : ℂ | r < ‖z‖ ∧ |z.arg| < θ} ⊆ {z | r < ‖z‖} ∩ slitPlane :=
  fun _ hz ↦ ⟨hz.1, mem_slitPlane_of_abs_arg_lt (hz.2.trans_le hθ)
    (norm_pos_iff.1 (hr.trans_lt hz.1))⟩

/-- Every sector `{z : ℂ | |arg z| < α ∧ r < ‖z‖}` is preconnected. -/
theorem isPreconnected_setOf_abs_arg_lt_and_lt_norm {α r : ℝ} :
    IsPreconnected {z : ℂ | |z.arg| < α ∧ r < ‖z‖} := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hφ : Continuous φ := by fun_prop
  -- Realize the sector as the continuous polar image of `(Ici 0 ∩ Ioi r) ×ˢ Ioo (-α) α`.
  have himg : φ '' ((Set.Ici 0 ∩ Set.Ioi r) ×ˢ Set.Ioo (-α) α) =
      {z : ℂ | |z.arg| < α ∧ r < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hrρ⟩, hθ⟩, rfl⟩
      have hnorm : ‖φ (ρ, θ)‖ = ρ := by
        simp [φ, abs_of_nonneg hρ0]
      refine ⟨?_, by rwa [hnorm]⟩
      rcases lt_or_ge Real.pi α with hα | hα
      · exact (abs_arg_le_pi _).trans_lt hα
      · rcases hρ0.eq_or_lt with rfl | hρ_pos
        · simp only [φ, ofReal_zero, zero_mul, arg_zero, abs_zero]
          linarith [hθ.1, hθ.2]
        · have harg : (φ (ρ, θ)).arg = θ := by
            rw [arg_ofReal_mul hρ_pos _, arg_exp_mul_I, toIocMod_eq_self]
            exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          rw [harg]
          exact abs_lt.mpr hθ
    · rintro ⟨harg, hnorm⟩
      exact ⟨(‖z‖, z.arg), ⟨⟨norm_nonneg z, hnorm⟩, abs_lt.mp harg⟩, norm_mul_exp_arg_mul_I z⟩
  rw [← himg]
  exact ((Set.ordConnected_Ici.inter Set.ordConnected_Ioi).isPreconnected.prod
    isPreconnected_Ioo).image φ hφ.continuousOn

/-- **Tangent-angle bound on `ball 1 (sin δ)`.** If `0 ≤ δ` and `‖u‖ < sin δ`, then
`|(1 + u).arg| < δ`; the bound is sharp for `δ ≤ π / 2`. -/
theorem abs_arg_one_add_lt_of_norm_lt_sin {u : ℂ} {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hu : ‖u‖ < Real.sin δ) :
    |(1 + u).arg| < δ := by
  have hre_lt : |u.re| < 1 :=
    (abs_re_le_norm u).trans_lt (hu.trans_le (Real.sin_le_one δ))
  have hre_pos : 0 < (1 + u).re := by simp; linarith [(abs_lt.mp hre_lt).1]
  have harg_pi : |(1 + u).arg| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.mpr (.inl hre_pos)
  rcases le_or_gt δ (Real.pi / 2) with hδ₁ | hδ₁
  swap
  · exact harg_pi.trans hδ₁
  have hu_sq : Real.sin (1 + u).arg ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 := norm_circleMap_sub_circleMap_sq 0 ‖1 + u‖ 1 (1 + u).arg 0
    have hcm : circleMap 0 1 0 = 1 := by simp [circleMap_zero]
    rw [circleMap_zero_norm_arg, hcm, add_sub_cancel_left, one_pow, mul_one, sub_zero] at h1
    have hcs := Real.sin_sq_add_cos_sq (1 + u).arg
    nlinarith [sq_nonneg (‖1 + u‖ - Real.cos (1 + u).arg)]
  have hsin_lt : Real.sin |(1 + u).arg| < Real.sin δ := by
    have hsq : Real.sin |(1 + u).arg| ^ 2 < Real.sin δ ^ 2 := by
      rw [← sq_abs (Real.sin (1 + u).arg),
        Real.abs_sin_eq_sin_abs_of_abs_le_pi (abs_arg_le_pi _)] at hu_sq
      exact hu_sq.trans_lt (sq_lt_sq' (by linarith [norm_nonneg u]) hu)
    have hnn₁ : 0 ≤ Real.sin |(1 + u).arg| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    have hnn₂ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ₀ (by linarith [Real.pi_pos])
    nlinarith
  by_contra! hge
  exact (Real.strictMonoOn_sin.le_iff_le
    ⟨by linarith [hδ₀, Real.pi_pos], hδ₁⟩
    ⟨by linarith [abs_nonneg (1 + u).arg, Real.pi_pos], harg_pi.le⟩).mpr hge |>.not_gt hsin_lt

/-- If `z ∈ Metric.ball c r` with `r ≤ ‖c‖ * sin δ` (`0 ≤ δ`) and `[arg c - δ, arg c + δ]`
lies in `[-π, π]`, then `|arg z - arg c| < δ`. -/
theorem abs_arg_sub_arg_lt_of_mem_ball {c z : ℂ} {r δ : ℝ}
    (hδ₀ : 0 ≤ δ)
    (hlo : -Real.pi ≤ c.arg - δ) (hhi : c.arg + δ ≤ Real.pi)
    (hr : r ≤ ‖c‖ * Real.sin δ) (hz : z ∈ Metric.ball c r) :
    |z.arg - c.arg| < δ := by
  have hz_lt : ‖z - c‖ < r := mem_ball_iff_norm.mp hz
  have hc : c ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_mul] at hr
    linarith [norm_nonneg (z - c)]
  set u : ℂ := (z - c) / c
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hu_lt : ‖u‖ < Real.sin δ := by
    rw [norm_div, div_lt_iff₀ hc_pos, mul_comm]
    exact hz_lt.trans_le hr
  have harg_u : |(1 + u).arg| < δ := abs_arg_one_add_lt_of_norm_lt_sin hδ₀ hu_lt
  have h1u_ne : 1 + u ≠ 0 := by
    intro h0
    have : ‖u‖ = 1 := by
      have hu_eq : u = -1 := eq_neg_of_add_eq_zero_right h0
      simp [hu_eq]
    linarith [Real.sin_le_one δ]
  have hz_eq : z = c * (1 + u) := by
    dsimp [u]
    field_simp
    ring
  have hIoc : c.arg + (1 + u).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := abs_lt.mp harg_u
    exact ⟨by linarith, by linarith⟩
  rw [hz_eq, arg_mul hc h1u_ne hIoc]
  simpa using harg_u

/-- **Sector containment for an open disc.** If `θ₁` and `θ₂` lie in `[-π, π]`, and
`0 ≤ δ ≤ min (arg c - θ₁) (θ₂ - arg c)` with `r ≤ ‖c‖ * sin δ`, then every
`z ∈ Metric.ball c r` satisfies `z.arg ∈ Set.Ioo θ₁ θ₂`. -/
theorem arg_mem_Ioo_of_mem_ball {θ₁ θ₂ : ℝ} {c z : ℂ} {r δ : ℝ}
    (hθ₁ : -Real.pi ≤ θ₁) (hθ₂ : θ₂ ≤ Real.pi)
    (hδ₀ : 0 ≤ δ)
    (hd₁ : δ ≤ c.arg - θ₁) (hd₂ : δ ≤ θ₂ - c.arg)
    (hr : r ≤ ‖c‖ * Real.sin δ) (hz : z ∈ Metric.ball c r) :
    z.arg ∈ Set.Ioo θ₁ θ₂ := by
  have h := abs_lt.mp <| abs_arg_sub_arg_lt_of_mem_ball hδ₀
    (by linarith) (by linarith) hr hz
  exact ⟨by linarith, by linarith⟩

end Complex

namespace TauCeti

open Complex Metric Set

/-- A closed sector `|arg z| ≤ π - δ` with `0 < δ` has `0 < sin (δ / 2)`: the sector forces
`δ ≤ π`. -/
theorem sin_half_pos_of_abs_arg_le {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : |z.arg| ≤ Real.pi - δ) :
    0 < Real.sin (δ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_nonneg z.arg, Real.pi_pos])

/-- On the closed sector `|arg z| ≤ π - δ` with `0 < δ`, the reciprocal of every nonnegative real
translate satisfies `‖z + t‖⁻¹ ≤ sin (δ / 2)⁻¹ (‖z‖ + t)⁻¹`. -/
theorem inv_norm_add_ofReal_le_of_abs_arg_le {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hs : |z.arg| ≤ Real.pi - δ) {t : ℝ} (ht : 0 ≤ t) :
    ‖z + (t : ℂ)‖⁻¹ ≤ (Real.sin (δ / 2))⁻¹ * (‖z‖ + t)⁻¹ := by
  rw [← mul_inv]
  rcases (add_nonneg (norm_nonneg z) ht).eq_or_lt with h | h
  · -- `‖z‖ + t = 0` forces `z = 0` and `t = 0`, and both sides vanish
    have hz : z = 0 := norm_eq_zero.mp (by linarith [norm_nonneg z])
    have ht0 : t = 0 := by linarith [norm_nonneg z]
    simp [hz, ht0]
  · exact inv_anti₀ (mul_pos (sin_half_pos_of_abs_arg_le hδ hs) h)
      (sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ.le hs t)

/-- On the ray of direction `φ` with `|φ| ≤ π - δ` and `0 ≤ δ`, the points `ρ e^{iφ}`, `0 ≤ ρ`, have
distance at least `sin δ` from `-1`. -/
theorem sin_le_norm_one_add_ofReal_mul_exp_mul_I {φ δ : ℝ} (hδ : 0 ≤ δ) (hφ : |φ| ≤ π - δ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : Real.sin δ ≤ ‖1 + (ρ : ℂ) * exp (φ * I)‖ := by
  have hsq := sq_norm_ofReal_add_mul_exp 1 ρ φ
  rw [ofReal_one] at hsq
  -- `cos φ ≥ -cos δ`, and `1 - 2 ρ cos δ + ρ² ≥ sin² δ`
  have hcos : -Real.cos δ ≤ Real.cos φ := by
    rw [← Real.cos_pi_sub, ← Real.cos_abs φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith) hφ
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [Real.sin_sq_add_cos_sq δ, sq_nonneg (ρ - Real.cos δ),
    mul_le_mul_of_nonneg_left hcos hρ]

/-- Along a ray of direction `|φ| < π` the points `ρ e^{iφ}`, `0 ≤ ρ`, stay away from `-1`. -/
theorem exists_pos_le_norm_one_add_ofReal_mul_exp_mul_I {φ : ℝ} (hφ : |φ| < π) :
    ∃ c > 0, ∀ ρ : ℝ, 0 ≤ ρ → c ≤ ‖1 + (ρ : ℂ) * exp (φ * I)‖ := by
  have hcos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hφ).1], by linarith [(abs_lt.1 hφ).2]⟩
  exact ⟨_, hcos, fun ρ hρ => (le_mul_of_one_le_left hcos.le (by linarith)).trans
    (one_add_mul_cos_div_two_le_norm_one_add_ofReal_mul_exp_mul_I φ ρ)⟩

/-- For `θ' < θ ≤ π`, the closed balls of radius `c ‖z‖` around the points `z` of the closed
sector `|arg z| ≤ θ'` stay in the open sector `|arg w| < θ`, for some `0 < c ≤ 1 / 2`. -/
private theorem exists_pos_forall_mem_closedBall_abs_arg_lt_of_le_pi {θ θ' : ℝ} (hθ : θ ≤ π)
    (hθ' : θ' < θ) : ∃ c > 0, c ≤ 1 / 2 ∧ ∀ z : ℂ, |z.arg| ≤ θ' →
      ∀ w ∈ closedBall z (c * ‖z‖), |w.arg| < θ := by
  let K : Set ℂ := (fun φ : ℝ => exp (φ * I)) '' Icc (-θ') θ'
  let U : Set ℂ := slitPlane ∩ (fun z : ℂ => |z.arg|) ⁻¹' Iio θ
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hU : IsOpen U := continuousOn_arg.abs.isOpen_inter_preimage isOpen_slitPlane isOpen_Iio
  have hKU : K ⊆ U := by
    rintro _ ⟨φ, hφ, rfl⟩
    have ha : (exp (φ * I)).arg = φ := by
      rw [arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith [hφ.1, hφ.2]
    refine ⟨mem_slitPlane_iff_arg.mpr ⟨by linarith [hφ.2], exp_ne_zero _⟩, ?_⟩
    rw [Set.mem_preimage, ha, Set.mem_Iio, abs_lt]
    constructor <;> linarith [hφ.1, hφ.2]
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, fun z harg w hw => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, mul_zero, closedBall_zero, mem_singleton_iff] at hw
    rw [hw]
    exact harg.trans_lt hθ'
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzr : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz0.ne'
  rw [mem_closedBall, dist_eq_norm] at hw
  have hunit : z / (‖z‖ : ℂ) ∈ K := by
    refine ⟨z.arg, abs_le.mp harg, ?_⟩
    rw [eq_div_iff hzr, mul_comm, norm_mul_exp_arg_mul_I]
  have hdist : dist (w / (‖z‖ : ℂ)) (z / (‖z‖ : ℂ)) ≤ δ := by
    rw [dist_eq_norm, ← sub_div, norm_div, norm_real, Real.norm_of_nonneg hz0.le]
    exact ((div_le_iff₀ hz0).mpr hw).trans (min_le_left _ _)
  have hwU := (hδU (mem_cthickening_of_dist_le _ _ _ K hunit hdist)).2
  rwa [Set.mem_preimage, Set.mem_Iio, arg_div_ofReal w hz0] at hwU

/-- For `θ' < θ` there is `0 < c ≤ 1 / 2` such that the closed balls of radius `c ‖z‖` around
the points `z` of the closed sector `|arg z| ≤ θ'` stay in the open sector `|arg w| < θ`, and the
norms in these balls lie between `‖z‖ / 2` and `2 ‖z‖`. -/
theorem exists_pos_forall_mem_closedBall_abs_arg_lt {θ θ' : ℝ} (hθ' : θ' < θ) :
    ∃ c > 0, c ≤ 1 / 2 ∧ ∀ z : ℂ, |z.arg| ≤ θ' → ∀ w ∈ closedBall z (c * ‖z‖),
      |w.arg| < θ ∧ ‖z‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖z‖ := by
  obtain ⟨c, hc, hc2, h⟩ : ∃ c > 0, c ≤ 1 / 2 ∧ ∀ z : ℂ, |z.arg| ≤ θ' →
      ∀ w ∈ closedBall z (c * ‖z‖), |w.arg| < θ := by
    rcases le_or_gt θ π with hθ | hθ
    · exact exists_pos_forall_mem_closedBall_abs_arg_lt_of_le_pi hθ hθ'
    · exact ⟨1 / 2, by norm_num, le_rfl, fun _ _ w _ => (abs_arg_le_pi w).trans_lt hθ⟩
  refine ⟨c, hc, hc2, fun z harg w hw => ⟨h z harg w hw, ?_⟩⟩
  rw [mem_closedBall, dist_eq_norm] at hw
  have hnear : ‖w - z‖ ≤ ‖z‖ / 2 := hw.trans (by nlinarith [norm_nonneg z])
  have h1 := norm_le_norm_add_norm_sub z w
  have h2 := norm_le_norm_add_norm_sub w z
  rw [norm_sub_rev] at h1
  constructor <;> linarith

/-- If `c ≤ 1 / 2`, the closed ball of radius `c ‖z‖` around `z` lies in the open sector
`|arg w| < θ`, and `2 A < ‖z‖`, then the ball lies in the truncated sector
`{A < ‖w‖, |arg w| < θ}`: its points have norm at least `‖z‖ / 2`. -/
theorem closedBall_subset_setOf_lt_norm_and_abs_arg_lt {θ A c : ℝ} {z : ℂ} (hc : c ≤ 1 / 2)
    (hball : ∀ w ∈ closedBall z (c * ‖z‖), |w.arg| < θ) (hz : 2 * A < ‖z‖) :
    closedBall z (c * ‖z‖) ⊆ {w | A < ‖w‖ ∧ |w.arg| < θ} := fun w hw => by
  refine ⟨?_, hball w hw⟩
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hw
  have h := norm_sub_norm_le z w
  have hcz := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
  linarith

/-- For `b ≠ 0`, every point of the closed sector `{z ≠ 0 | |arg z| ≤ b}` without the vertex is a
limit of points of the open sector `{z ≠ 0 | |arg z| < b}`. For `b = 0` the first set is the
positive real ray and the second is empty. -/
theorem setOf_abs_arg_le_subset_closure {b : ℝ} (hb : b ≠ 0) :
    {z : ℂ | z ≠ 0 ∧ |arg z| ≤ b} ⊆ closure {z : ℂ | z ≠ 0 ∧ |arg z| < b} := by
  rintro z ⟨hz₀, hz⟩
  have hb₀ : 0 < b := ((abs_nonneg _).trans hz).lt_of_ne' hb
  -- Shrink the argument of `z` by a factor `s < 1` and let `s` tend to one.
  have hcont : Continuous fun s : ℝ ↦ (‖z‖ : ℂ) * exp ((s * arg z : ℝ) * I) := by fun_prop
  have hone : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  have h := map_mem_closure hcont hone (t := {z : ℂ | z ≠ 0 ∧ |arg z| < b}) fun s hs ↦ ?_
  · simpa only [one_mul, norm_mul_exp_arg_mul_I] using h
  have hs' : |s * arg z| = s * |arg z| := by rw [abs_mul, abs_of_nonneg hs.1]
  have hpi : |s * arg z| ≤ π :=
    hs'.trans_le ((mul_le_of_le_one_left (abs_nonneg _) hs.2.le).trans (abs_arg_le_pi z))
  refine ⟨by simp [hz₀], ?_⟩
  rw [abs_arg_ofReal_mul_exp_mul_I (norm_pos_iff.2 hz₀) hpi, hs']
  nlinarith [hs.1, hs.2, abs_nonneg (arg z)]

end TauCeti

namespace Complex

open Filter Bornology Topology

/-- Rotating a nonzero point of `|arg z| ≤ θ` by `φ` adds `φ` to the principal argument and
keeps its absolute value at most `θ + |φ|` whenever this bound is strictly below `π`. -/
theorem arg_mul_exp_mul_I_of_abs_arg_le {z : ℂ} {θ φ : ℝ} (hz0 : z ≠ 0) (hz : |arg z| ≤ θ)
    (h : θ + |φ| < π) :
    arg (z * exp (φ * I)) = arg z + φ ∧ |arg (z * exp (φ * I))| ≤ θ + |φ| := by
  have hb := (abs_add_le (arg z) φ).trans (add_le_add_left hz |φ|)
  obtain ⟨hl, hu⟩ := abs_lt.mp (hb.trans_lt h)
  have he := (arg_mul_exp_mul_I_eq_add_iff (φ := φ) hz0).2 ⟨hl, hu.le⟩
  exact ⟨he, he ▸ hb⟩

/-- The ray `x e^{iθ}` tends to infinity in every closed sector `|arg z| ≤ θ'` with `|θ| ≤ θ'`. -/
theorem tendsto_ofReal_mul_exp_mul_I_cobounded_sector {θ θ' : ℝ} (hθ : |θ| ≤ θ') :
    Tendsto (fun x : ℝ => (x : ℂ) * exp (θ * I)) atTop
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ θ'}) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real] using
      tendsto_norm_atTop_atTop
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rcases le_total |θ| π with h | h
    · exact (abs_arg_ofReal_mul_exp_mul_I hx h).trans_le hθ
    · exact (abs_arg_le_pi _).trans (h.trans hθ)

/-- The positive real ray tends to infinity in every closed sector `|arg z| ≤ π - δ`
with `δ ≤ π`, including the boundary case `δ = π`. -/
theorem tendsto_ofReal_atTop_cobounded_sector {δ : ℝ} (hδ : δ ≤ π) :
    Tendsto (fun x : ℝ => (x : ℂ)) atTop
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ}) := by
  simpa using tendsto_ofReal_mul_exp_mul_I_cobounded_sector (θ := 0) (θ' := π - δ)
    (by simpa using hδ)

/-- The filter at infinity in the closed sector `|arg z| ≤ π - δ` is nontrivial exactly
when `δ ≤ π`, including the positive real ray at `δ = π`. -/
@[simp]
theorem cobounded_inf_principal_abs_arg_le_pi_sub_neBot_iff {δ : ℝ} :
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ}).NeBot ↔ δ ≤ π := by
  constructor
  · intro h
    by_contra! hδ
    exact h.ne (by simp [(setOf_abs_arg_le_pi_sub_eq_empty_iff).2 hδ])
  · intro hδ
    exact (tendsto_ofReal_atTop_cobounded_sector hδ).neBot

/-- Translation by a fixed complex number sends infinity in a closed sector into infinity
in every strictly wider closed sector. -/
theorem tendsto_add_const_cobounded_sector (a : ℂ) {θ θ' : ℝ} (hθ : θ' < θ) :
    Tendsto (fun z : ℂ => z + a) (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ θ'})
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ θ}) := by
  obtain ⟨c, hc, -, hball⟩ := TauCeti.exists_pos_forall_mem_closedBall_abs_arg_lt hθ
  refine tendsto_inf.2 ⟨(tendsto_add_const_cobounded a).mono_left inf_le_left, ?_⟩
  rw [tendsto_principal, eventually_inf_principal]
  filter_upwards [(tendsto_norm_cobounded_atTop.atTop_mul_const hc).eventually_ge_atTop ‖a‖]
    with z hz harg
  have hmem : z + a ∈ Metric.closedBall z (c * ‖z‖) := by
    simpa [Metric.mem_closedBall, dist_eq_norm, mul_comm] using hz
  exact (hball z harg (z + a) hmem).1.le

/-- Every fixed complex translate of a closed sector avoiding the negative real axis
lies eventually in the slit plane as its norm tends to infinity. -/
theorem eventually_add_mem_slitPlane_cobounded_sector (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π - δ}, z + a ∈ slitPlane := by
  have hangle : π - δ < π - δ / 2 := by linarith
  have hshift := tendsto_add_const_cobounded_sector a hangle
  apply hshift.eventually
  filter_upwards [(eventually_ne_cobounded 0).filter_mono inf_le_left,
    (eventually_mem_principal {z : ℂ | |arg z| ≤ π - δ / 2}).filter_mono inf_le_right]
    with z hz0 hz
  exact mem_slitPlane_of_abs_arg_le (half_pos hδ) hz hz0

/-- Multiplication by `u ≠ 0` carries the filter at infinity along a set `S` to the filter at
infinity in the closed sector `|arg w| ≤ θ`, when it carries the nonzero points of `S` into the
sector. -/
theorem tendsto_const_mul_cobounded_sector {u : ℂ} (hu : u ≠ 0) {S : Set ℂ} {θ : ℝ}
    (hS : ∀ z ∈ S, z ≠ 0 → |arg (u * z)| ≤ θ) :
    Tendsto (fun z : ℂ => u * z) (cobounded ℂ ⊓ 𝓟 S) (cobounded ℂ ⊓ 𝓟 {w : ℂ | |arg w| ≤ θ}) := by
  refine tendsto_inf.2 ⟨(tendsto_mul_left_cobounded hu).mono_left inf_le_left,
    tendsto_principal.2 ?_⟩
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self S)] with z hz0 hz
  exact hS z hz hz0

/-- For `c > 0`, as `z → ∞` in the closed sector `|arg z| ≤ θ`, `(c z)⁻¹ → 0` in the same
sector. -/
theorem tendsto_inv_ofReal_mul_cobounded_sector {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    Tendsto (fun z : ℂ => (c * z)⁻¹) (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ θ})
      (𝓝 0 ⊓ 𝓟 {w : ℂ | |arg w| ≤ θ}) := by
  refine tendsto_inf.2 ⟨(tendsto_inv₀_cobounded.comp
    (tendsto_mul_left_cobounded (ofReal_ne_zero.2 hc.ne'))).mono_left inf_le_left,
    tendsto_principal.2 ?_⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  simpa only [Set.mem_ofPred_eq, abs_arg_inv, arg_ofReal_mul hc z] using hz

/-- If `θ + |φ| ≤ π - δ` and `δ > 0`, then for all sufficiently large `z` in `|arg z| ≤ θ`,
rotation by `φ` adds `φ` to the principal argument and sends `z` into the sector `|arg| ≤ π - δ`. -/
theorem eventually_arg_mul_exp_mul_I_cobounded_sector {θ φ δ : ℝ}
    (hφ : θ + |φ| ≤ π - δ) (hδ : 0 < δ) :
    ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ θ},
      arg (z * exp (φ * I)) = arg z + φ ∧ |arg (z * exp (φ * I))| ≤ π - δ := by
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : |arg z| ≤ θ)
  have h : |arg z + φ| ≤ π - δ := (abs_add_le _ _).trans (by linarith)
  have harg : arg (z * exp (φ * I)) = arg z + φ :=
    (arg_mul_exp_mul_I_eq_add_iff hz0).2
      ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
  exact ⟨harg, harg ▸ h⟩

end Complex
