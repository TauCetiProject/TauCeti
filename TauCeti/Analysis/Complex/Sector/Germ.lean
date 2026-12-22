/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Analysis.Complex.Angle
import TauCeti.Analysis.Normed.Module.Ray
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Euclidean.Angle.Unoriented.Basic
import TauCeti.Topology.Frontier

/-!
# Planar sets that coincide with a sector near a point

A set `K ⊆ ℂ` is a *sector of opening `α ∈ (0, 2π)` at `c`*, with unit bisector `u`, when near
`c` it consists of the points `z` with `|arg ((z - c) / u)| ≤ α / 2`
(`TauCeti.IsSectorAt K c u α`). The bisector and the opening are determined by the germ of `K` at
`c`, so a set has a well-defined opening at `c` (`TauCeti.sectorAngle`).

The main existence result is `TauCeti.isSectorAt_or_isSectorAt_neg`: let `K` be a closed set and
`c` a point of its frontier lying in the closure of its interior, and suppose that near `c` the
frontier of `K` consists of the two rays from `c` at angle `δ ∈ (0, π)` from a unit direction `m`.
Then `K` is a sector at `c`, of opening `2 * δ` around `m` or `2 * π - 2 * δ` around `-m`. For
`δ = π / 2` the two rays form a line and `K` is a half-plane near `c`.

## Main definitions

* `TauCeti.IsSectorAt K c u α`: near `c`, the set `K` is the closed sector at `c` with unit
  bisector `u` and opening `α ∈ (0, 2π)`.
* `TauCeti.sectorAngle K c`: the opening of `K` at `c`, with junk value `0` when `K` is not a sector
  at `c`.

## Main results

* `TauCeti.IsSectorAt.eq_and_eq`: the bisector and the opening are unique.
* `TauCeti.isSectorAt_or_isSectorAt_neg`, `TauCeti.exists_isSectorAt_of_segment`: a closed set
  bounded near `c` by two rays, or by two segments from `c`, is a sector at `c`.
* `TauCeti.IsSectorAt.closure_compl`: the closed complementary sector has opening `2 * π - α`.
* `TauCeti.IsSectorAt.eq_or_eq_neg_of_frontier`: two sectors with the same frontier near `c`
  are equal or complementary near `c`.
* `TauCeti.IsSectorAt.le_pi_of_convex`: the opening of a convex set is at most `π`.
-/

public section

open Complex Filter InnerProductGeometry Metric Set Topology
open scoped Real

namespace TauCeti

variable {K K' : Set ℂ} {c : ℂ} {u v : Circle} {α β : ℝ}

/-- The set `K` **is a sector at `c`** with unit bisector `u` and opening `α ∈ (0, 2π)`: near `c`,
it consists of the points `z` with `|arg ((z - c) / u)| ≤ α / 2`. -/
structure IsSectorAt (K : Set ℂ) (c : ℂ) (u : Circle) (α : ℝ) : Prop where
  /-- The opening of a sector lies strictly between `0` and `2π`. -/
  mem_Ioo : α ∈ Ioo 0 (2 * π)
  /-- Near `c`, the set is the closed sector. -/
  eventually_mem_iff : ∀ᶠ z in 𝓝 c, z ∈ K ↔ |((z - c) / u).arg| ≤ α / 2

/-- A sector is described by the unoriented angle with its bisector. -/
theorem isSectorAt_iff_angle : IsSectorAt K c u α ↔
    α ∈ Ioo 0 (2 * π) ∧ c ∈ K ∧ ∀ᶠ z in 𝓝[≠] c, z ∈ K ↔ angle (z - c) (u : ℂ) ≤ α / 2 := by
  refine ⟨fun h => ⟨h.mem_Ioo, ?_, ?_⟩, fun ⟨h, hc, he⟩ => ⟨h, ?_⟩⟩
  · rw [h.eventually_mem_iff.self_of_nhds]
    simpa using half_pos h.mem_Ioo.1 |>.le
  · filter_upwards [h.eventually_mem_iff.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz hzc
    rw [hz, ← angle_eq_abs_arg (sub_ne_zero.2 hzc) u.coe_ne_zero]
  · rw [eventually_nhdsWithin_iff] at he
    filter_upwards [he] with z hz
    by_cases hzc : z = c
    · subst hzc
      simpa [hc] using half_pos h.1 |>.le
    · rw [hz hzc, ← angle_eq_abs_arg (sub_ne_zero.2 hzc) u.coe_ne_zero]

namespace IsSectorAt

/-- The vertex of a sector lies in the set. -/
theorem mem (h : IsSectorAt K c u α) : c ∈ K :=
  (isSectorAt_iff_angle.1 h).2.1

/-- Being a sector at `c` depends only on the germ of the set at `c`. -/
theorem congr (h : IsSectorAt K c u α) (hK : ∀ᶠ z in 𝓝 c, z ∈ K ↔ z ∈ K') :
    IsSectorAt K' c u α :=
  ⟨h.mem_Ioo, by filter_upwards [h.eventually_mem_iff, hK] with z h₁ h₂; rw [← h₂, h₁]⟩

/-- Along a ray from the vertex, a sector contains the points near the vertex exactly when the
direction of the ray is at angle at most `α / 2` from the bisector. -/
theorem eventually_add_mul_mem_iff (h : IsSectorAt K c u α) {w : ℂ} (hw : w ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, c + t * w ∈ K ↔ angle w (u : ℂ) ≤ α / 2 := by
  have hT := (tendsto_add_smul_nhdsGT_nhdsNE (c := c) hw).congr fun t => by rw [Complex.real_smul]
  filter_upwards [hT.eventually (isSectorAt_iff_angle.1 h).2.2, self_mem_nhdsWithin]
    with t ht (ht0 : 0 < t)
  rw [ht, add_sub_cancel_left, ← Complex.real_smul, angle_smul_left_of_pos _ _ ht0]

/-- Two sectors with the same germ have the same directions. -/
private theorem angle_le_iff (h : IsSectorAt K c u α) (h' : IsSectorAt K c v β) {w : ℂ}
    (hw : w ≠ 0) : angle w (u : ℂ) ≤ α / 2 ↔ angle w (v : ℂ) ≤ β / 2 := by
  obtain ⟨t, h₁, h₂⟩ :=
    ((h.eventually_add_mul_mem_iff hw).and (h'.eventually_add_mul_mem_iff hw)).exists
  rw [← h₁, h₂]

end IsSectorAt

/-- A direction at an angle strictly between `0` and `π` from `u` can be turned away from `u`. -/
private theorem frequently_lt_angle {w : ℂ} (hw : w ≠ 0) (h0 : 0 < angle w (u : ℂ))
    (hπ : angle w (u : ℂ) < π) : ∃ᶠ w' in 𝓝 w, angle w (u : ℂ) < angle w' (u : ℂ) := by
  set θ := (w / u).arg
  have hθ : angle w (u : ℂ) = |θ| := Complex.angle_eq_abs_arg hw u.coe_ne_zero
  rw [hθ] at h0 hπ ⊢
  have hT : Tendsto (fun t : ℝ => (‖w‖ : ℂ) * (u * exp ((θ * (1 + t) : ℝ) * I))) (𝓝[>] 0) (𝓝 w) :=
    ((by fun_prop : Continuous fun t : ℝ => (‖w‖ : ℂ) * (u * exp ((θ * (1 + t) : ℝ) * I))).tendsto'
      0 w (by simpa using norm_mul_mul_exp_arg_div_mul_I w u)).mono_left nhdsWithin_le_nhds
  refine hT.frequently (Eventually.frequently ?_)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, |θ| * (1 + t) < π :=
    (((by fun_prop : Continuous fun t : ℝ => |θ| * (1 + t)).tendsto' 0 |θ| (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hπ
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have habs : |θ * (1 + t)| = |θ| * (1 + t) := by rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + t)]
  have hlt := abs_lt.1 (habs ▸ ht)
  rw [angle_ofReal_mul_mul_exp_mul_I u (norm_pos_iff.2 hw) ⟨hlt.1, hlt.2.le⟩, habs]
  nlinarith

namespace IsSectorAt

/-- The direction of the side of a sector at argument `s * α / 2`, for `s = ±1`, is on the side
of every other description of the sector. -/
private theorem angle_side (h : IsSectorAt K c u α) (h' : IsSectorAt K c v β) {t : ℝ}
    (ht : |t| = α / 2) : angle ((u : ℂ) * exp (t * I)) (v : ℂ) = β / 2 := by
  have hα := h.mem_Ioo
  have hw : (u : ℂ) * exp (t * I) ≠ 0 := mul_ne_zero u.coe_ne_zero (exp_ne_zero _)
  have hlt : |t| < π := by linarith [hα.2]
  have hangle : angle ((u : ℂ) * exp (t * I)) (u : ℂ) = α / 2 := by
    have := angle_ofReal_mul_mul_exp_mul_I u one_pos ⟨(abs_lt.1 hlt).1, (abs_lt.1 hlt).2.le⟩
    rwa [ofReal_one, one_mul, ht] at this
  refine le_antisymm ((h.angle_le_iff h' hw).1 hangle.le) ?_
  by_contra! hcon
  have hf := frequently_lt_angle hw (hangle ▸ half_pos hα.1) (hangle ▸ ht ▸ hlt)
  obtain ⟨w', h₁, h₂, h₃⟩ := (hf.and_eventually
    (((continuousAt_angle_left (v : ℂ) hw).eventually_lt_const hcon).and
      (eventually_ne_nhds hw))).exists
  exact (hangle ▸ h₁).not_ge ((h.angle_le_iff h' h₃).2 h₂.le)

/-- If the two unit directions `u * exp (± i t)`, for `sin t ≠ 0`, are at the same angle from `v`,
then `v = u` or `v = -u`. -/
private theorem eq_or_eq_neg_of_angle_eq {t : ℝ} (ht : Real.sin t ≠ 0)
    (h : angle ((u : ℂ) * exp (t * I)) (v : ℂ) = angle ((u : ℂ) * exp ((-t : ℝ) * I)) (v : ℂ)) :
    v = u ∨ v = -u := by
  -- The two directions are at the same angle from `v`, so `u / v` is real.
  have hre (t : ℝ) : Real.cos (angle ((u : ℂ) * exp (t * I)) (v : ℂ)) =
      ((u : ℂ) * starRingEnd ℂ v).re * Real.cos t -
        ((u : ℂ) * starRingEnd ℂ v).im * Real.sin t := by
    simp [cos_angle, Complex.inner, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.mul_re]
    ring
  have him : ((u : ℂ) * starRingEnd ℂ v).im = 0 := by
    have h₃ := (hre t).symm.trans ((congrArg Real.cos h).trans (hre (-t)))
    rw [Real.cos_neg, Real.sin_neg] at h₃
    have : ((u : ℂ) * starRingEnd ℂ v).im * Real.sin t = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right ht
  have hcoe : ((u / v : Circle) : ℂ) = (u : ℂ) * starRingEnd ℂ v := by
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  have hnorm := Circle.normSq_coe (u / v)
  rw [Complex.normSq_apply, hcoe, him, mul_zero, add_zero] at hnorm
  rcases mul_self_eq_one_iff.1 hnorm with h₃ | h₃
  · refine .inl (div_eq_one.1 (Circle.ext ?_)).symm
    exact hcoe.trans (Complex.ext (by simpa using h₃) (by simpa using him))
  · have h₄ : ((u / v : Circle) : ℂ) = -1 :=
      hcoe.trans (Complex.ext (by simpa using h₃) (by simpa using him))
    rw [Circle.coe_div, div_eq_iff v.coe_ne_zero] at h₄
    exact .inr (Circle.ext (by rw [Circle.coe_neg, h₄]; ring))

/-- **The bisector and the opening of a sector are unique.** -/
theorem eq_and_eq (h : IsSectorAt K c u α) (h' : IsSectorAt K c v β) : u = v ∧ α = β := by
  have hα := h.mem_Ioo
  have hpos : |α / 2| = α / 2 := abs_of_pos (half_pos hα.1)
  have hsin : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hα.1) (by linarith [hα.2])).ne'
  obtain rfl | rfl := eq_or_eq_neg_of_angle_eq hsin
    ((h.angle_side h' hpos).trans (h.angle_side h' (by rw [abs_neg, hpos])).symm)
  · have h₃ := h.angle_side h hpos
    have h₄ := h.angle_side h' hpos
    exact ⟨rfl, by linarith⟩
  · -- The bisector `u` is in the sector and `-u` is not.
    exfalso
    have h₅ := (h.angle_le_iff h' u.coe_ne_zero).1
      (by rw [angle_self u.coe_ne_zero]; exact (half_pos hα.1).le)
    rw [Circle.coe_neg, angle_neg_right, angle_self u.coe_ne_zero] at h₅
    linarith [h'.mem_Ioo.2]

/-- Near the vertex, the interior of a sector is the open sector. -/
theorem eventually_mem_interior_iff (h : IsSectorAt K c u α) :
    ∀ᶠ z in 𝓝[≠] c, z ∈ interior K ↔ |((z - c) / u).arg| < α / 2 := by
  have hα := h.mem_Ioo
  have he := (isSectorAt_iff_angle.1 h).2.2
  rw [eventually_nhdsWithin_iff] at he ⊢
  filter_upwards [he.eventually_nhds] with z hz hzc
  have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
  have hcont : Tendsto (fun w : ℂ => w - c) (𝓝 z) (𝓝 (z - c)) :=
    (continuous_id.sub continuous_const).tendsto z
  rw [← angle_eq_abs_arg hzc' u.coe_ne_zero]
  constructor
  · intro hzi
    have hle := (hz.self_of_nhds hzc).1 (interior_subset hzi)
    refine hle.lt_of_ne fun heq => ?_
    have hf := frequently_lt_angle hzc' (heq ▸ half_pos hα.1) (by rw [heq]; linarith [hα.2])
    have hf' : ∃ᶠ w in 𝓝 z, angle (z - c) (u : ℂ) < angle (w - c) (u : ℂ) := by
      have hT : Tendsto (fun w' : ℂ => w' + c) (𝓝 (z - c)) (𝓝 z) :=
        (by fun_prop : Continuous fun w' : ℂ => w' + c).tendsto' _ _ (by simp)
      exact hT.frequently (by simpa using hf)
    have hK : ∀ᶠ w in 𝓝 z, w ∈ K := mem_interior_iff_mem_nhds.1 hzi
    obtain ⟨w, h₁, h₂, h₃, h₄⟩ :=
      (hf'.and_eventually (hK.and (hz.and (eventually_ne_nhds hzc)))).exists
    exact (heq ▸ h₁).not_ge ((h₃ h₄).1 h₂)
  · intro hlt
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hz, eventually_ne_nhds hzc,
      ((continuousAt_angle_left (u : ℂ) hzc').tendsto.comp hcont).eventually_lt_const hlt]
      with w h₁ h₂ h₃
    exact (h₁ h₂).2 (le_of_lt h₃)

/-- The vertex of a sector is not an interior point. -/
theorem notMem_interior (h : IsSectorAt K c u α) : c ∉ interior K := by
  intro hc
  have hT := (tendsto_add_smul_nhdsGT_nhdsNE (c := c) (neg_ne_zero.2 u.coe_ne_zero)).congr
    fun t => by rw [Complex.real_smul]
  have hK := (h.eventually_add_mul_mem_iff (neg_ne_zero.2 u.coe_ne_zero)).and
    ((hT.mono_right nhdsWithin_le_nhds).eventually (mem_interior_iff_mem_nhds.1 hc))
  obtain ⟨t, h₁, h₂⟩ := hK.exists
  have := h₁.1 h₂
  rw [angle_neg_left, angle_self u.coe_ne_zero] at this
  linarith [h.mem_Ioo.2]

/-- Near the vertex, the frontier of a sector consists of its two sides. -/
theorem eventually_mem_frontier_iff (h : IsSectorAt K c u α) :
    ∀ᶠ z in 𝓝[≠] c, z ∈ frontier K ↔ |((z - c) / u).arg| = α / 2 := by
  have he := (isSectorAt_iff_angle.1 h).2.2
  rw [eventually_nhdsWithin_iff] at he
  -- Near the vertex, the interior of the complement is the open complementary sector.
  have hc : ∀ᶠ z in 𝓝[≠] c, z ∈ interior Kᶜ ↔ α / 2 < |((z - c) / u).arg| := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [he.eventually_nhds, he] with z hz hz' hzc
    have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
    have hcont : Tendsto (fun w : ℂ => w - c) (𝓝 z) (𝓝 (z - c)) :=
      (continuous_id.sub continuous_const).tendsto z
    rw [← angle_eq_abs_arg hzc' u.coe_ne_zero]
    constructor
    · exact fun hzi => lt_of_not_ge fun hle => interior_subset hzi ((hz' hzc).2 hle)
    · intro hlt
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hz, eventually_ne_nhds hzc,
        ((continuousAt_angle_left (u : ℂ) hzc').tendsto.comp hcont).eventually_const_lt hlt]
        with w h₁ h₂ h₃ hw
      exact h₃.not_ge ((h₁ h₂).1 hw)
  filter_upwards [h.eventually_mem_interior_iff, hc] with z h₁ h₂
  rw [frontier, closure_eq_compl_interior_compl, Set.mem_sdiff, mem_compl_iff, h₁, h₂, not_lt,
    not_lt, ← le_antisymm_iff]

/-- **A sector is determined up to complement by its sides.** If the frontiers of two sectors at
`c` agree near `c`, then the sectors have the same bisector and opening, or they are
complementary, with opposite bisectors and openings `α` and `2 * π - α`. -/
theorem eq_or_eq_neg_of_frontier (h : IsSectorAt K c u α) (h' : IsSectorAt K' c v β)
    (hf : ∀ᶠ z in 𝓝 c, z ∈ frontier K ↔ z ∈ frontier K') :
    v = u ∧ β = α ∨ v = -u ∧ β = 2 * π - α := by
  have hα := h.mem_Ioo
  -- The two sectors have the same side directions.
  have hside {w : ℂ} (hw : w ≠ 0) (hwu : angle w (u : ℂ) = α / 2) : angle w (v : ℂ) = β / 2 := by
    have hT := tendsto_add_smul_nhdsGT_nhdsNE (c := c) hw
    obtain ⟨t, h₁, h₂, h₃, ht0⟩ := ((hT.eventually (h.eventually_mem_frontier_iff)).and
      ((hT.eventually (h'.eventually_mem_frontier_iff)).and
        ((hT.eventually (eventually_nhdsWithin_of_eventually_nhds hf)).and
          self_mem_nhdsWithin))).exists
    have ht : (0 : ℝ) < t := ht0
    have hne : c + t • w - c ≠ 0 := by simp [ht.ne', hw]
    rw [← angle_eq_abs_arg hne (Circle.coe_ne_zero _), add_sub_cancel_left,
      angle_smul_left_of_pos _ _ ht] at h₁ h₂
    exact h₂.1 (h₃.1 (h₁.2 hwu))
  have hpos : |α / 2| = α / 2 := abs_of_pos (half_pos hα.1)
  have hlt : |α / 2| < π := by linarith [hα.2]
  have hdir {t : ℝ} (ht : |t| = α / 2) :
      angle ((u : ℂ) * exp (t * I)) (v : ℂ) = β / 2 ∧
        angle ((u : ℂ) * exp (t * I)) (u : ℂ) = α / 2 := by
    have hlt' := abs_lt.1 (ht.trans_lt (hpos ▸ hlt))
    have := angle_ofReal_mul_mul_exp_mul_I u one_pos ⟨hlt'.1, hlt'.2.le⟩
    rw [ofReal_one, one_mul, ht] at this
    exact ⟨hside (mul_ne_zero u.coe_ne_zero (exp_ne_zero _)) this, this⟩
  have h₁ := hdir hpos
  have h₂ := hdir (t := -(α / 2)) (by rw [abs_neg, hpos])
  have hsin : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos hα.1) (by linarith [hα.2])).ne'
  obtain rfl | rfl := eq_or_eq_neg_of_angle_eq hsin (h₁.1.trans h₂.1.symm)
  · exact .inl ⟨rfl, by linarith [h₁.1, h₁.2]⟩
  · refine .inr ⟨rfl, ?_⟩
    have h₃ := h₁.1
    rw [Circle.coe_neg, angle_neg_right, h₁.2] at h₃
    linarith

/-- **The closed complement of a sector** is the sector with the opposite bisector and the
opening `2 * π - α`. -/
theorem closure_compl (h : IsSectorAt K c u α) :
    IsSectorAt (closure Kᶜ) c (-u) (2 * π - α) := by
  rw [isSectorAt_iff_angle, _root_.closure_compl]
  refine ⟨⟨by linarith [h.mem_Ioo.2], by linarith [h.mem_Ioo.1]⟩, h.notMem_interior, ?_⟩
  filter_upwards [h.eventually_mem_interior_iff, self_mem_nhdsWithin] with z hz hzc
  rw [mem_compl_iff, hz, ← angle_eq_abs_arg (sub_ne_zero.2 hzc) u.coe_ne_zero, Circle.coe_neg,
    angle_neg_right, not_lt]
  constructor <;> intro <;> linarith

/-- **The opening of a convex set is at most `π`.** -/
theorem le_pi_of_convex (h : IsSectorAt K c u α) (hK : Convex ℝ K) : α ≤ π := by
  by_contra! hα
  have hα2 := h.mem_Ioo.2
  set ε := π - α / 2 with hε
  have hε0 : 0 < ε := by linarith
  -- The directions `-u * exp (± i ε)` lie in the sector, but their midpoint is a multiple of `-u`.
  have hmem (t : ℝ) (ht : |t| = ε) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, c + r * ((-u : Circle) * exp (t * I)) ∈ K := by
    filter_upwards [h.eventually_add_mul_mem_iff
      (mul_ne_zero (-u).coe_ne_zero (exp_ne_zero (t * I)))] with r hr
    have hlt := abs_lt.1 (by linarith : |t| < π)
    have := angle_ofReal_mul_mul_exp_mul_I (-u) one_pos ⟨hlt.1, hlt.2.le⟩
    rw [ofReal_one, one_mul, ht, Circle.coe_neg u, angle_neg_right] at this
    rw [hr, Circle.coe_neg]
    linarith
  have hcos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hout := h.eventually_add_mul_mem_iff (w := Real.cos ε * -(u : ℂ))
    (mul_ne_zero (ofReal_ne_zero.2 hcos.ne') (neg_ne_zero.2 u.coe_ne_zero))
  obtain ⟨r, h₁, h₂, h₃⟩ := ((hmem ε (abs_of_pos hε0)).and
    ((hmem (-ε) (by rw [abs_neg, abs_of_pos hε0])).and hout)).exists
  have hmid : c + r * (Real.cos ε * -(u : ℂ)) ∈ K := by
    convert hK h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) using 1
    simp only [Complex.real_smul, exp_mul_I, Circle.coe_neg, ofReal_cos, ofReal_neg,
      Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have := h₃.1 hmid
  rw [← Complex.real_smul, angle_smul_left_of_pos _ _ hcos, angle_neg_left,
    angle_self u.coe_ne_zero] at this
  linarith

end IsSectorAt

/-! ### Existence -/

/-- In a small disc, the points at angle less than `δ` from a direction form a connected set. -/
private theorem isPreconnected_ball_inter_angle_lt (c : ℂ) (r : ℝ) (m : Circle) (δ : ℝ) :
    IsPreconnected (ball c r ∩ {z | z ≠ c ∧ angle (z - c) (m : ℂ) < δ}) := by
  have h : ball c r ∩ {z | z ≠ c ∧ angle (z - c) (m : ℂ) < δ} =
      {z | z ∈ ball c r ∧ z ≠ c ∧ |((z - c) / m).arg| < δ} := by
    ext z
    refine and_congr_right fun _ => and_congr_right fun hzc => ?_
    rw [angle_eq_abs_arg (sub_ne_zero.2 hzc) m.coe_ne_zero]
  rw [h, ← image_polar_rectangle_eq m.coe_ne_zero]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

/-- If near `c` the frontier of `K` consists of two rays from `c`, then `c` is in the frontier. -/
private theorem mem_frontier_of_eventually_angle {m : Circle} {δ : ℝ} (hδ : δ ∈ Ioo 0 π)
    (hf : ∀ᶠ z in 𝓝[≠] c, z ∈ frontier K ↔ angle (z - c) (m : ℂ) = δ) : c ∈ frontier K := by
  have hT := (tendsto_add_smul_nhdsGT_nhdsNE (c := c)
    (mul_ne_zero m.coe_ne_zero (exp_ne_zero ((δ : ℂ) * I)))).congr fun t => by
      rw [Complex.real_smul]
  refine isClosed_frontier.mem_of_tendsto (hT.mono_right nhdsWithin_le_nhds) ?_
  filter_upwards [hT.eventually hf, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [ht, add_sub_cancel_left,
    angle_ofReal_mul_mul_exp_mul_I m ht0 ⟨by linarith [hδ.1, Real.pi_pos], hδ.2.le⟩,
    abs_of_pos hδ.1]

/-- If in a disc about `c` the set `K` contains the closed sector of half-opening `δ` around `m`
and misses the complementary open sector, then `K` is a sector at `c`. -/
private theorem isSectorAt_of_ball {r : ℝ} (hr : 0 < r) (hc : c ∈ K) {m : Circle} {δ : ℝ}
    (hδ : δ ∈ Ioo 0 π) (h₁ : ∀ z ∈ ball c r, z ≠ c → angle (z - c) (m : ℂ) ≤ δ → z ∈ K)
    (h₂ : ∀ z ∈ ball c r, z ≠ c → δ < angle (z - c) (m : ℂ) → z ∉ K) :
    IsSectorAt K c m (2 * δ) := by
  refine isSectorAt_iff_angle.2 ⟨⟨by linarith [hδ.1], by linarith [hδ.2]⟩, hc, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds c hr),
    self_mem_nhdsWithin] with z hz hzc
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact ⟨fun hzK => not_lt.1 fun h => h₂ z hz hzc h hzK, h₁ z hz hzc⟩

/-- **A closed set bounded near `c` by two rays is a sector at `c`.** Let `c` lie in the closure
of the interior of the closed set `K`, and suppose that near `c` the frontier of `K` consists of
the two rays from `c` at angle `δ ∈ (0, π)` from the direction `m`. Then `K` is a sector at `c`:
either the one of opening `2 * δ` around `m`, or the one of opening `2 * π - 2 * δ` around `-m`. -/
theorem isSectorAt_or_isSectorAt_neg (hK : IsClosed K) (hc : c ∈ closure (interior K))
    {m : Circle} {δ : ℝ} (hδ : δ ∈ Ioo 0 π)
    (hf : ∀ᶠ z in 𝓝[≠] c, z ∈ frontier K ↔ angle (z - c) (m : ℂ) = δ) :
    IsSectorAt K c m (2 * δ) ∨ IsSectorAt K c (-m) (2 * π - 2 * δ) := by
  have hcf := mem_frontier_of_eventually_angle hδ hf
  have hcK : c ∈ K := hK.frontier_subset hcf
  obtain ⟨r, hr, hrf⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hf)
  have hneg (z : ℂ) : angle (z - c) ((-m : Circle) : ℂ) = π - angle (z - c) (m : ℂ) := by
    rw [Circle.coe_neg, angle_neg_right]
  -- The two open sectors miss the frontier.
  have h₁ := (isPreconnected_ball_inter_angle_lt c r m δ)
    |>.subset_interior_or_subset_compl_of_isClosed hK (Set.disjoint_left.2
      fun z ⟨hz, hzc, hlt⟩ hzf => hlt.ne ((hrf z hz hzc).1 hzf))
  have h₂ := (isPreconnected_ball_inter_angle_lt c r (-m) (π - δ))
    |>.subset_interior_or_subset_compl_of_isClosed hK (Set.disjoint_left.2
      fun z ⟨hz, hzc, hlt⟩ hzf => by
        rw [hneg, (hrf z hz hzc).1 hzf] at hlt
        exact lt_irrefl _ hlt)
  have hin {z : ℂ} (hz : z ∈ ball c r) (hzc : z ≠ c) (h : angle (z - c) (m : ℂ) = δ) : z ∈ K :=
    hK.frontier_subset ((hrf z hz hzc).2 h)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · -- Then `c` would be an interior point.
    exfalso
    have hsub : ball c r ⊆ K := fun z hz => by
      by_cases hzc : z = c
      · exact hzc ▸ hcK
      rcases lt_trichotomy (angle (z - c) (m : ℂ)) δ with h | h | h
      · exact interior_subset (h₁ ⟨hz, hzc, h⟩)
      · exact hin hz hzc h
      · exact interior_subset (h₂ ⟨hz, hzc, by rw [hneg]; linarith⟩)
    exact hcf.2 (interior_maximal hsub isOpen_ball (mem_ball_self hr))
  · exact .inl (isSectorAt_of_ball hr hcK hδ (fun z hz hzc h => h.lt_or_eq.elim
      (fun h => interior_subset (h₁ ⟨hz, hzc, h⟩)) (hin hz hzc))
      fun z hz hzc h => h₂ ⟨hz, hzc, by rw [hneg]; linarith⟩)
  · refine .inr (mul_sub 2 π δ ▸ isSectorAt_of_ball hr hcK ⟨sub_pos.2 hδ.2, by linarith [hδ.1]⟩
      (fun z hz hzc h => ?_) fun z hz hzc h => h₁ ⟨hz, hzc, by rw [hneg] at h; linarith⟩)
    rw [hneg, sub_le_sub_iff_left] at h
    exact h.lt_or_eq.elim (fun h => interior_subset (h₂ ⟨hz, hzc, by rw [hneg]; linarith⟩))
      fun h => hin hz hzc h.symm
  · -- Then no point near `c` would be interior.
    exfalso
    obtain ⟨z, hz, hzi⟩ := mem_closure_iff_nhds.1 hc _ (ball_mem_nhds c hr)
    have hzc : z ≠ c := fun h => hcf.2 (h ▸ hzi)
    rcases lt_trichotomy (angle (z - c) (m : ℂ)) δ with h | h | h
    · exact h₁ ⟨hz, hzc, h⟩ (interior_subset hzi)
    · exact ((hrf z hz hzc).2 h).2 hzi
    · exact h₂ ⟨hz, hzc, by rw [hneg]; linarith⟩ (interior_subset hzi)

/-- Polar coordinates of two complex numbers centred on the bisector `m` of their
directions: `t` is the oriented angle from `a` to `b`. -/
private theorem exists_eq_norm_mul_exp_half {a b : ℂ} (ha : a ≠ 0) :
    ∃ m : Circle, a = (‖a‖ : ℂ) * (m * exp ((-((b / a).arg / 2) : ℝ) * I)) ∧
      b = (‖b‖ : ℂ) * (m * exp (((b / a).arg / 2 : ℝ) * I)) := by
  set t := (b / a).arg
  have hba : b = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * (a * exp (t * I)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (b / a)
    rw [norm_div] at h
    rw [mul_left_comm, h, mul_div_cancel₀ _ ha]
  refine ⟨Circle.exp (a.arg + t / 2), ?_, ?_⟩
  · rw [Circle.coe_exp, ← Complex.exp_add, ← add_mul, ← ofReal_add, add_neg_cancel_right,
      Complex.norm_mul_exp_arg_mul_I]
  · have ha0 : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha)
    have h : a * exp (t * I) =
        ‖a‖ * (Circle.exp (a.arg + t / 2) * exp ((t / 2 : ℝ) * I)) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I a]
      rw [Circle.coe_exp, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h, ofReal_div, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ ha0] at hba
    exact hba

/-- **Two rays with different directions are the points at a fixed angle from their bisector.**
For nonzero complex numbers `a` and `b` not on the same ray there are a unit direction `m` and
`δ ∈ (0, π / 2]`, half the angle between `a` and `b`, such that the nonzero vectors at angle `δ`
from `m` are the positive multiples of `a` and `b`. -/
theorem exists_forall_angle_eq_iff_sameRay {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ¬ SameRay ℝ a b) :
    ∃ (m : Circle) (δ : ℝ), δ ∈ Ioc 0 (π / 2) ∧ angle a b = 2 * δ ∧
      ∀ w : ℂ, w ≠ 0 → (angle w (m : ℂ) = δ ↔ SameRay ℝ w a ∨ SameRay ℝ w b) := by
  have hray (r : ℝ) (hr : 0 ≤ r) (z : ℂ) : SameRay ℝ ((r : ℂ) * z) z := by
    rw [← Complex.real_smul]
    exact SameRay.sameRay_nonneg_smul_left z hr
  obtain ⟨m, ha', hb'⟩ := exists_eq_norm_mul_exp_half (b := b) ha
  set t := (b / a).arg
  have ht : t ∈ Ioc (-π) π := Complex.arg_mem_Ioc _
  have ht0 : t ≠ 0 := fun h => hab <| by
    rw [ha', hb', h]
    simp only [zero_div, neg_zero]
    exact (hray _ (norm_nonneg a) _).trans (hray _ (norm_nonneg b) _).symm
      fun h => absurd h (mul_ne_zero m.coe_ne_zero (exp_ne_zero _))
  have hle : |t / 2| ≤ π / 2 := by
    rw [abs_div, abs_two]
    linarith [abs_le.2 ⟨ht.1.le, ht.2⟩]
  have hangle {r s : ℝ} (hr : 0 < r) (hs : |s| = |t / 2|) :
      angle ((r : ℂ) * (m * exp (s * I))) (m : ℂ) = |t / 2| := by
    have hlt := abs_lt.1 (by linarith [Real.pi_pos] : |s| < π)
    rw [angle_ofReal_mul_mul_exp_mul_I m hr ⟨hlt.1, hlt.2.le⟩, hs]
  refine ⟨m, |t / 2|, ⟨abs_pos.2 (by simpa using ht0), hle⟩, ?_, fun w hw => ⟨fun h => ?_, ?_⟩⟩
  · rw [angle_comm, Complex.angle_eq_abs_arg hb ha, abs_div, abs_two]
    ring
  · rw [Complex.angle_eq_abs_arg hw m.coe_ne_zero, abs_eq_abs] at h
    have hwm := (norm_mul_mul_exp_arg_div_mul_I w m).symm
    rcases h with h | h
    · rw [h] at hwm
      rw [hwm, hb']
      exact .inr ((hray _ (norm_nonneg w) _).trans (hray _ (norm_nonneg b) _).symm
        fun h => absurd h (mul_ne_zero m.coe_ne_zero (exp_ne_zero _)))
    · rw [h] at hwm
      rw [hwm, ha']
      exact .inl ((hray _ (norm_nonneg w) _).trans (hray _ (norm_nonneg a) _).symm
        fun h => absurd h (mul_ne_zero m.coe_ne_zero (exp_ne_zero _)))
  · rintro (h | h)
    · obtain ⟨r, hr, rfl⟩ := h.symm.exists_pos_left ha hw
      rw [angle_smul_left_of_pos _ _ hr, ha']
      exact hangle (norm_pos_iff.2 ha) (abs_neg _)
    · obtain ⟨r, hr, rfl⟩ := h.symm.exists_pos_left hb hw
      rw [angle_smul_left_of_pos _ _ hr, hb']
      exact hangle (norm_pos_iff.2 hb) rfl

/-- Two segments from `c` meeting only at `c` have different directions. -/
theorem not_sameRay_of_segment_inter_subset {a b : ℂ} (ha : a ≠ c) (hb : b ≠ c)
    (hab : segment ℝ c a ∩ segment ℝ c b ⊆ {c}) : ¬ SameRay ℝ (a - c) (b - c) := by
  intro h
  have hT := tendsto_add_smul_nhdsGT_nhdsNE (c := c) (sub_ne_zero.2 ha)
  obtain ⟨t, h₁, h₂, h₃, ht⟩ := ((hT.eventually (eventually_mem_segment_iff_sameRay ha)).and
    ((hT.eventually (eventually_mem_segment_iff_sameRay hb)).and ((hT.eventually
      self_mem_nhdsWithin).and self_mem_nhdsWithin))).exists
  have hray : SameRay ℝ (c + t • (a - c) - c) (a - c) := by
    rw [add_sub_cancel_left]
    exact SameRay.sameRay_nonneg_smul_left _ (le_of_lt ht)
  exact h₃ (hab ⟨h₁.2 hray, h₂.2 (hray.trans h fun h0 => absurd h0 (sub_ne_zero.2 ha))⟩)

/-- **A closed set bounded near `c` by two segments is a sector at `c`.** Let `c` lie in the
closure of the interior of the closed set `K`, and suppose that near `c` the frontier of `K` is the
union of two segments `[c, a]` and `[c, b]` in different directions. Then `K` is a sector at `c`,
whose opening is the angle between the two segments or `2 * π` minus this angle. -/
theorem exists_isSectorAt_of_segment (hK : IsClosed K) (hc : c ∈ closure (interior K)) {a b : ℂ}
    (ha : a ≠ c) (hb : b ≠ c) (hab : ¬ SameRay ℝ (a - c) (b - c))
    (hf : ∀ᶠ z in 𝓝 c, z ∈ frontier K ↔ z ∈ segment ℝ c a ∪ segment ℝ c b) :
    ∃ α u, IsSectorAt K c u α ∧
      (α = angle (a - c) (b - c) ∨ α = 2 * π - angle (a - c) (b - c)) := by
  obtain ⟨m, δ, hδ, hangle, hray⟩ := exists_forall_angle_eq_iff_sameRay (sub_ne_zero.2 ha)
    (sub_ne_zero.2 hb) hab
  rw [hangle]
  have hδπ : δ ∈ Ioo 0 π := ⟨hδ.1, by linarith [hδ.2, Real.pi_pos]⟩
  rcases isSectorAt_or_isSectorAt_neg hK hc (m := m) hδπ (by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hf,
      eventually_mem_segment_iff_sameRay ha, eventually_mem_segment_iff_sameRay hb,
      self_mem_nhdsWithin] with z h₁ h₂ h₃ hzc
    rw [h₁, mem_union, h₂, h₃, hray _ (sub_ne_zero.2 hzc)]) with h | h
  · exact ⟨_, _, h, .inl rfl⟩
  · exact ⟨_, _, h, .inr rfl⟩

/-! ### The opening of a set at a point -/

open Classical in
/-- The **opening** `α ∈ (0, 2π)` of a set `K ⊆ ℂ` at a point `c` where `K` is a sector, and `0`
when `K` is not a sector at `c`. -/
noncomputable def sectorAngle (K : Set ℂ) (c : ℂ) : ℝ :=
  if h : ∃ α u, IsSectorAt K c u α then h.choose else 0

/-- The opening of a sector is its opening. -/
theorem IsSectorAt.sectorAngle_eq (h : IsSectorAt K c u α) : sectorAngle K c = α := by
  have hex : ∃ α u, IsSectorAt K c u α := ⟨α, u, h⟩
  rw [sectorAngle, dite_eq_left hex]
  obtain ⟨v, hv⟩ := hex.choose_spec
  exact (hv.eq_and_eq h).2

/-- If a set is a sector at `c`, then it is a sector at `c` whose opening is `sectorAngle K c`. -/
theorem exists_isSectorAt_sectorAngle (h : ∃ α u, IsSectorAt K c u α) :
    ∃ u, IsSectorAt K c u (sectorAngle K c) :=
  let ⟨_, u, hu⟩ := h
  ⟨u, by rwa [hu.sectorAngle_eq]⟩

/-- At a point where a set is a sector, its opening lies in `(0, 2π)`. -/
theorem sectorAngle_mem_Ioo (h : ∃ α u, IsSectorAt K c u α) : sectorAngle K c ∈ Ioo 0 (2 * π) :=
  let ⟨_, hu⟩ := exists_isSectorAt_sectorAngle h
  hu.mem_Ioo

/-- The opening is `0` at a point where the set is not a sector. -/
theorem sectorAngle_eq_zero_of_forall_not_isSectorAt (h : ∀ α u, ¬ IsSectorAt K c u α) :
    sectorAngle K c = 0 :=
  dite_eq_right fun ⟨α, u, hu⟩ => h α u hu

/-- The opening is `0` at a point that is not a frontier point. -/
theorem sectorAngle_eq_zero_of_notMem_frontier (hc : c ∉ frontier K) : sectorAngle K c = 0 :=
  sectorAngle_eq_zero_of_forall_not_isSectorAt fun _ _ h =>
    hc ⟨subset_closure h.mem, h.notMem_interior⟩

/-- The opening of a convex set is at most `π` at every point. -/
theorem sectorAngle_le_pi_of_convex (hK : Convex ℝ K) (c : ℂ) : sectorAngle K c ≤ π := by
  by_cases h : ∃ α u, IsSectorAt K c u α
  · obtain ⟨α, u, hu⟩ := h
    exact hu.sectorAngle_eq ▸ hu.le_pi_of_convex hK
  · push Not at h
    exact (sectorAngle_eq_zero_of_forall_not_isSectorAt h).trans_le Real.pi_pos.le

/-- The opening of a set at a point depends only on the germ of the set there. -/
theorem sectorAngle_congr (hK : ∀ᶠ z in 𝓝 c, z ∈ K ↔ z ∈ K') :
    sectorAngle K c = sectorAngle K' c := by
  by_cases h : ∃ α u, IsSectorAt K c u α
  · obtain ⟨α, u, hu⟩ := h
    rw [hu.sectorAngle_eq, (hu.congr hK).sectorAngle_eq]
  · push Not at h
    rw [sectorAngle_eq_zero_of_forall_not_isSectorAt h,
      sectorAngle_eq_zero_of_forall_not_isSectorAt fun α u hu =>
        h α u (hu.congr (hK.mono fun _ => Iff.symm))]

end TauCeti
