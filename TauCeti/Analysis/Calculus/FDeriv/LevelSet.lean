/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SMulRight
import TauCeti.Topology.Order.LocalExtr

/-!
# Boundaries of regular scalar superlevel sets

On a real topological vector space, a real-valued function whose Fréchet derivative does not vanish
on a level `{x | u x = t}` has no local maxima there. Consequently, when `{x | t ≤ u x}` is closed,
the closure of the strict superlevel set `{x | t < u x}` is `{x | t ≤ u x}`, and when in addition
`{x | t < u x}` is open, its frontier is the level set `{x | u x = t}`. This identifies the
boundary of domains selected by regular values without requiring a norm, global continuity, or a
choice of normal vector field.

A differentiable real function that takes a value above `a` and a value at most `a` has a point
of the band `a < u < b` at which its derivative does not vanish
(`Differentiable.exists_fderiv_ne_zero_of_le_of_lt`): otherwise it is locally constant on the
band, so one of its levels inside the band is open and closed.

Near a point `x` where a real function on a real normed space has a nonzero strict Fréchet
derivative, every neighbourhood contains an open neighbourhood meeting both `{y | u y ≤ u x}` and
`{y | u y < u x}` in path-connected sets
(`HasStrictFDerivAt.exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt`), without completeness
or finite-dimensionality: along a direction where the derivative is `1`, `u` is locally monotone.

On a set where a scalar function `φ` is constant, a derivative of another map is only relevant on
the kernel of the derivative of `φ`: it may be replaced by every linear map with the same values
there (`HasFDerivWithinAt.of_apply_eq_on_ker`).
-/

public section

open Metric Set TauCeti
open scoped Topology unitInterval

section Superlevel

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {u : E → ℝ} {t : ℝ}

/-- The closure of a strict superlevel set is the non-strict superlevel set if `{x | t ≤ u x}` is
closed and the derivative is nonzero everywhere on the level `{x | u x = t}`. -/
theorem IsClosed.closure_setOfPred_lt_eq_of_fderiv_ne_zero (hclosed : IsClosed {x | t ≤ u x})
    (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) :
    closure {x | t < u x} = {x | t ≤ u x} :=
  closure_setOfPred_lt_eq_iff.2 ⟨hclosed, fun x hx hmax ↦
    hreg x hx (IsLocalExtr.fderiv_eq_zero' (.inr hmax))⟩

/-- The frontier of a strict superlevel set is its level set if `{x | t < u x}` is open,
`{x | t ≤ u x}` is closed, and the derivative is nonzero everywhere on the level
`{x | u x = t}`. -/
theorem IsOpen.frontier_setOfPred_lt_eq_of_fderiv_ne_zero (hopen : IsOpen {x | t < u x})
    (hclosed : IsClosed {x | t ≤ u x}) (hreg : ∀ x, u x = t → fderiv ℝ u x ≠ 0) :
    frontier {x | t < u x} = {x | u x = t} := by
  rw [frontier_setOfPred_lt_eq_iff, ← closure_setOfPred_lt_eq_iff]
  exact ⟨hopen, hclosed.closure_setOfPred_lt_eq_of_fderiv_ne_zero hreg⟩

end Superlevel

section Kernel

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {φ : E → 𝕜} {φ' : E →L[𝕜] 𝕜}
  {A B : E →L[𝕜] F} {s : Set E} {x : E}

open Asymptotics in
/-- **Derivatives within a level set only matter on the kernel.** Let `φ` be a scalar function with
derivative `φ'` at `x` within `s` which is constant on `s`, with the value `φ x`. If `B` is a
derivative of `f` at `x` within `s`, so is every `A` which agrees with `B` on the kernel of `φ'`. -/
theorem HasFDerivWithinAt.of_apply_eq_on_ker (hB : HasFDerivWithinAt f B s x)
    (hφ : HasFDerivWithinAt φ φ' s x) (hs : ∀ y ∈ s, φ y = φ x)
    (hAB : ∀ w, φ' w = 0 → A w = B w) : HasFDerivWithinAt f A s x := by
  -- The two maps differ by a multiple of `φ'`, which vanishes to first order on `s`.
  obtain ⟨Y, hY⟩ := ContinuousLinearMap.exists_eq_smulRight (ζ := φ') (A := A - B)
    fun w hw ↦ sub_eq_zero.2 (hAB w hw)
  have hlin : (fun y ↦ (A - B) (y - x)) =o[𝓝[s] x] fun y ↦ y - x := by
    refine ((ContinuousLinearMap.toSpanSingleton 𝕜 Y).isBigO_comp _ _).trans_isLittleO
      (hasFDerivWithinAt_iff_isLittleO.1 hφ).neg_left |>.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hY, hs y hy]
    simp
  refine hasFDerivWithinAt_iff_isLittleO.2
    (((hasFDerivWithinAt_iff_isLittleO.1 hB).sub hlin).congr_left fun y ↦ ?_)
  rw [sub_apply]
  abel

end Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}

/-- A differentiable real function on a real normed space that takes a value at most `a` and a
value above `a` has a point of the band `a < u < b` at which its derivative does not vanish. -/
theorem Differentiable.exists_fderiv_ne_zero_of_le_of_lt (hu : Differentiable ℝ u) {a b : ℝ}
    (hab : a < b) {x y : E} (hx : u x ≤ a) (hy : a < u y) :
    ∃ z, a < u z ∧ u z < b ∧ fderiv ℝ u z ≠ 0 := by
  by_contra! h
  -- A level `c` strictly inside the band and below `u y` is attained, and is open and closed.
  set c := (a + min (u y) b) / 2 with hc
  have hac : a < c := by linarith [lt_min hy hab, hc]
  have hcb : c < b := by linarith [min_le_right (u y) b, hc]
  obtain ⟨z, hz⟩ : c ∈ range u :=
    intermediate_value_univ x y hu.continuous ⟨by linarith, by linarith [min_le_left (u y) b, hc]⟩
  have hopen := (isOpen_Ioo.preimage hu.continuous).isOpen_inter_preimage_of_fderiv_eq_zero
    hu.differentiableOn (fun w hw ↦ h w hw.1 hw.2) {c}
  have hlevel : u ⁻¹' Ioo a b ∩ u ⁻¹' {c} = u ⁻¹' {c} :=
    inter_eq_right.mpr fun w hw ↦ by
      rw [mem_preimage, mem_singleton_iff] at hw
      rw [mem_preimage, hw]
      exact ⟨hac, hcb⟩
  rw [hlevel] at hopen
  rcases isClopen_iff.mp ⟨isClosed_singleton.preimage hu.continuous, hopen⟩ with h' | h'
  · exact (eq_empty_iff_forall_notMem.mp h' z) hz
  · have : u x = c := eq_univ_iff_forall.mp h' x
    linarith

/-- A cylinder `⋃ t ∈ (-ε, ε), ball (x + t • v) δ` meets any downward-closed sublevel set
`{y | P (u y)}` in a path-connected set, provided `u` is monotone along `v` on the cylinder and
strictly below `c` on the slice `t = -ε / 2`. -/
private theorem isPathConnected_biUnion_ball_inter_of_mono {x v : E} {ε δ c : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hmono : ∀ {w t₁ t₂}, w ∈ ball x δ → t₁ ∈ Ioo (-ε) ε → t₂ ∈ Ioo (-ε) ε → t₁ ≤ t₂ →
      u (w + t₁ • v) ≤ u (w + t₂ • v))
    (hlow : ∀ {w}, w ∈ ball x δ → u (w + (-ε / 2) • v) < c)
    {P : ℝ → Prop} (hP : ∀ s t, s ≤ t → P t → P s) (hPlt : ∀ s, s < c → P s) :
    IsPathConnected ((⋃ t ∈ Ioo (-ε) ε, ball (x + t • v) δ) ∩ {y | P (u y)}) := by
  set V : Set E := ⋃ t ∈ Ioo (-ε) ε, ball (x + t • v) δ
  have hV_mem : ∀ {w t}, w ∈ ball x δ → t ∈ Ioo (-ε) ε → w + t • v ∈ V := fun {w t} hw ht ↦
    mem_biUnion ht (add_mem_ball_add_iff.2 hw)
  have hhalf : -ε / 2 ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  refine ⟨x + (-ε / 2) • v, ⟨hV_mem (mem_ball_self hδ) hhalf, hPlt _ (hlow (mem_ball_self hδ))⟩,
    fun y ⟨hyV, hyP⟩ ↦ ?_⟩
  obtain ⟨t, ht, hyb⟩ := mem_iUnion₂.mp hyV
  set w := y - t • v
  have hw : w ∈ ball x δ := add_mem_ball_add_iff.1 (sub_add_cancel y (t • v) ▸ hyb)
  have hyw : w + t • v = y := sub_add_cancel y (t • v)
  have hseg1 : JoinedIn (V ∩ {z | P (u z)}) (w + (-ε / 2) • v) y := by
    refine JoinedIn.ofLine (f := fun s : ℝ ↦ w + ((1 - s) * (-ε / 2) + s * t) • v)
      (by fun_prop) (by simp) (by simpa using hyw) ?_
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    set t' := (1 - s) * (-ε / 2) + s * t with ht'_def
    have ht' : t' ∈ Ioo (-ε) ε := convex_Ioo (-ε) ε hhalf ht (by linarith) hs0 (by linarith)
    refine ⟨hV_mem hw ht', ?_⟩
    rcases le_total t (-ε / 2) with hle | hle
    · exact hPlt _ ((hmono hw ht' hhalf (by nlinarith [ht'_def])).trans_lt (hlow hw))
    · exact hP _ _ (hmono hw ht' ht (by nlinarith [ht'_def])) (hyw.symm ▸ hyP)
  have hseg2 : JoinedIn (V ∩ {z | P (u z)}) (x + (-ε / 2) • v) (w + (-ε / 2) • v) := by
    refine JoinedIn.ofLine (f := fun s : ℝ ↦ ((1 - s) • x + s • w) + (-ε / 2) • v)
      (by fun_prop) (by simp) (by simp) ?_
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hsw : (1 - s) • x + s • w ∈ ball x δ :=
      (convex_ball x δ) (mem_ball_self hδ) hw (by linarith) hs0 (by linarith)
    exact ⟨hV_mem hsw hhalf, hPlt _ (hlow hsw)⟩
  exact hseg2.trans hseg1

/-- From a uniform first-order remainder bound on `ball x r` around a unit-derivative direction `v`,
`u` is monotone along `v` on an inscribed cylinder `⋃ t ∈ (-ε, ε), ball (x + t • v) δ` and
strictly below `u x` on the slice `t = -ε / 2`. -/
private theorem exists_mono_and_lt_of_strictFDeriv_bound {u' : E →L[ℝ] ℝ} {x v : E} {r : ℝ}
    (hv : u' v = 1) (hr : 0 < r)
    (hbound : ApproximatesLinearOn u u' (ball x r) (NNReal.mk (1 / (2 * ‖v‖)) (by positivity))) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
      (∀ {w t}, w ∈ ball x δ → t ∈ Ioo (-ε) ε → w + t • v ∈ ball x r) ∧
      (∀ {w t₁ t₂}, w ∈ ball x δ → t₁ ∈ Ioo (-ε) ε → t₂ ∈ Ioo (-ε) ε → t₁ ≤ t₂ →
        u (w + t₁ • v) ≤ u (w + t₂ • v)) ∧
      (∀ {w}, w ∈ ball x δ → u (w + (-ε / 2) • v) < u x) := by
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hv
  -- Budget: `ε = r / (2‖v‖)` and `δ ≤ r / 2` keep the cylinder in `ball x r`; on the slice
  -- `t = -ε / 2`, the `ε / 2` decrease dominates the `ε / 4` remainder and `L ‖x - w‖ < ε / 8`
  -- Lipschitz drift.
  set ε := r / (2 * ‖v‖); set L := ‖u'‖ + 1 / (2 * ‖v‖); set δ := min (r / 2) (ε / (8 * L))
  have hε : 0 < ε := by positivity
  have hL : 0 < L := by positivity
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hmem : ∀ {w t}, w ∈ ball x δ → t ∈ Ioo (-ε) ε → w + t • v ∈ ball x r := fun {w t} hw ht ↦ by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have h1 : ‖(w + t • v) - x‖ ≤ ‖w - x‖ + |t| * ‖v‖ := by
      simpa only [add_sub_right_comm, norm_smul, Real.norm_eq_abs] using norm_add_le (w - x) (t • v)
    have h2 : |t| * ‖v‖ < ε * ‖v‖ := mul_lt_mul_of_pos_right (abs_lt.2 ht) hv_norm
    have h3 : ε * ‖v‖ = r / 2 := by simp only [ε]; field_simp
    linarith [min_le_left (r / 2) (ε / (8 * L))]
  refine ⟨ε, hε, δ, hδ, hmem, fun {w t₁ t₂} hw h₁ h₂ hle ↦ ?_, fun {w} hw ↦ ?_⟩
  · have hdiff : (w + t₂ • v) - (w + t₁ • v) = (t₂ - t₁) • v := by rw [sub_smul]; abel
    have hb := hbound _ (hmem hw h₂) _ (hmem hw h₁)
    simp only [Real.norm_eq_abs, NNReal.coe_mk, hdiff, map_smul, hv, smul_eq_mul, mul_one,
      norm_smul (t₂ - t₁) v, Real.norm_of_nonneg (sub_nonneg.2 hle)] at hb
    have hmul : 1 / (2 * ‖v‖) * ((t₂ - t₁) * ‖v‖) = (t₂ - t₁) / 2 := by field_simp
    linarith [(abs_le.mp hb).1]
  · have hb := hbound _ (mem_ball_self hr) _ (hmem hw (t := -ε / 2) ⟨by linarith, by linarith⟩)
    have hdiff : x - (w + (-ε / 2) • v) = (x - w) + (ε / 2) • v := by rw [neg_div, neg_smul]; abel
    have h1 : -‖u'‖ * ‖x - w‖ ≤ u' (x - w) := by
      have := (abs_le.mp (Real.norm_eq_abs _ ▸ u'.le_opNorm (x - w))).1; linarith
    have h2 : ‖(x - w) + (ε / 2) • v‖ ≤ ‖x - w‖ + (ε / 2) * ‖v‖ := by
      simpa only [norm_smul (ε / 2) v, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2)] using
        norm_add_le (x - w) ((ε / 2) • v)
    have h3 : 1 / (2 * ‖v‖) * (‖x - w‖ + ε / 2 * ‖v‖) = 1 / (2 * ‖v‖) * ‖x - w‖ + ε / 4 := by
      field_simp; ring
    have hLwx : L * ‖x - w‖ < ε / 8 := by
      have hwx : ‖x - w‖ < ε / (8 * L) := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact (mem_ball.mp hw).trans_le (min_le_right _ _)
      calc L * ‖x - w‖ < L * (ε / (8 * L)) := mul_lt_mul_of_pos_left hwx hL
        _ = ε / 8 := by field_simp
    simp only [Real.norm_eq_abs, NNReal.coe_mk, hdiff, map_add, map_smul, hv, smul_eq_mul,
      mul_one] at hb
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (2 * ‖v‖))
    have : L * ‖x - w‖ = ‖u'‖ * ‖x - w‖ + 1 / (2 * ‖v‖) * ‖x - w‖ := by simp only [L, add_mul]
    linarith [(abs_le.mp hb).1]

/-- Near a point `x` where a real-valued function `u` has a nonzero strict Fréchet derivative,
every neighbourhood of `x` contains an open neighbourhood `V` of `x` whose intersections with both
`{y | u y ≤ u x}` and `{y | u y < u x}` are path-connected. -/
theorem HasStrictFDerivAt.exists_isOpen_isPathConnected_inter_setOfPred_le_and_lt
    {u' : E →L[ℝ] ℝ} {x : E} (hu : HasStrictFDerivAt u u' x) (hu' : u' ≠ 0)
    {W : Set E} (hW : W ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      IsPathConnected (V ∩ {y | u y ≤ u x}) ∧ IsPathConnected (V ∩ {y | u y < u x}) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, u' v₀ ≠ 0 := by
    by_contra! h; exact hu' (ContinuousLinearMap.ext h)
  set v : E := (u' v₀)⁻¹ • v₀
  have hv : u' v = 1 := by simp [v, hv₀]
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hv
  obtain ⟨s, hs, happrox⟩ := hu.approximates_deriv_on_nhds
    (c := NNReal.mk (1 / (2 * ‖v‖)) (by positivity))
    (Or.inr (NNReal.coe_pos.1 (by simp only [NNReal.coe_mk]; positivity)))
  obtain ⟨r, hr, hrsW⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs hW)
  obtain ⟨ε, hε, δ, hδ, hmem, hmono, hlow⟩ := exists_mono_and_lt_of_strictFDeriv_bound hv hr
    (happrox.mono_set (hrsW.trans inter_subset_left))
  refine ⟨⋃ t ∈ Ioo (-ε) ε, ball (x + t • v) δ, isOpen_biUnion fun _ _ ↦ isOpen_ball,
    mem_biUnion (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩) (by simp [hδ]), fun y hy ↦ ?_,
    isPathConnected_biUnion_ball_inter_of_mono hε hδ hmono hlow (fun _ _ ↦ le_trans)
      (fun _ ↦ le_of_lt),
    isPathConnected_biUnion_ball_inter_of_mono hε hδ hmono hlow (fun _ _ ↦ lt_of_le_of_lt)
      (fun _ ↦ id)⟩
  obtain ⟨t, ht, hyb⟩ := mem_iUnion₂.mp hy
  have hw : y - t • v ∈ ball x δ := add_mem_ball_add_iff.1 (sub_add_cancel y (t • v) ▸ hyb)
  exact (hrsW (sub_add_cancel y (t • v) ▸ hmem hw ht)).2
