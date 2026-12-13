/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Greenian
public import TauCeti.Analysis.PDE.GreenFunction.HalfSpace

/-!
# The Green function of a half-space and bounded planar Greenian sets

Let `H = {y | 0 < ⟪v, y⟫}` be the open half-space on the positive side of the hyperplane with unit
normal `v` in `ℝⁿ`, and write `x*` for the reflection of `x` in the hyperplane. For `n ≥ 3` and a
pole `x ∈ H`, the greatest harmonic minorant of `Φ(· - x)` on `H` is the image corrector
`Φ(· - x*)` (`TauCeti.greatestHarmonicMinorant_halfSpace`), so the Green function of `H` is the
method-of-images kernel `TauCeti.halfSpaceGreenKernel n v` off the diagonal
(`TauCeti.greenFunction_halfSpace`).

The corrector is a minorant because the half-space Green kernel is positive. For the converse,
every harmonic minorant `h` satisfies `h - Φ(· - x*) ≤ G(x, ·)` on `H`, and `G(x, ·)` vanishes on
the hyperplane and is at most `Φ(· - x)`, which tends to `0` at infinity. On the bounded sets
`H ∩ ball 0 R` the comparison principle `TauCeti.SubharmonicOn.le_of_forall_frontier_eventually_le`
gives `h ≤ Φ(· - x*) + ε` once `R` is large, for every `ε > 0`.

In the plane, every bounded open set `Ω` is Greenian (`TauCeti.isGreenian_of_isBounded`): the
constant `-(2π)⁻¹ log (diam Ω)` is a harmonic minorant of `Φ(· - x) = -(2π)⁻¹ log ‖· - x‖`.

## Main statements

* `TauCeti.greatestHarmonicMinorant_halfSpace`: for `n ≥ 3` the greatest harmonic minorant of
  `Φ(· - x)` on `H` is `Φ(· - x*)`.
* `TauCeti.greenFunction_halfSpace`: for `n ≥ 3` the Green function of `H` is
  `halfSpaceGreenKernel n v`.
* `TauCeti.isGreenian_of_isBounded`: a bounded open subset of `ℝ²` is Greenian.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, 2001, Sections 4.1 and 4.2 (Example 4.1.4 for the half-space).
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Metric Filter Topology Set
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "U" => {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1}

/-- For `n ≥ 3` the Newtonian kernel is at most any `ε > 0` far enough from the origin. -/
private theorem exists_forall_le_norm_newtonianKernel_le (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∀ w : E, r ≤ ‖w‖ → newtonianKernel n w ≤ ε := by
  have hlim : Tendsto (fun t : ℝ ↦ ((n : ℝ) * ((n : ℝ) - 2) *
      MeasureTheory.volume.real (ball (0 : E) 1))⁻¹ * t ^ (2 - (n : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := (n : ℝ) - 2)
      (by have : (3 : ℝ) ≤ n := (by exact_mod_cast hn); linarith)).const_mul
        ((n : ℝ) * ((n : ℝ) - 2) * MeasureTheory.volume.real (ball (0 : E) 1))⁻¹
    rw [mul_zero] at h
    exact h.congr fun t ↦ by rw [neg_sub]
  obtain ⟨r, hr⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hε))
  exact ⟨r, fun w hw ↦ by rw [newtonianKernel_def]; exact hr _ hw⟩

/-- The image corrector `Φ(· - x*)` of a pole `x` in the open half-space is harmonic on the open
half-space. -/
private theorem harmonicOnNhd_newtonianKernel_sub_reflection {v : U} {x : E}
    (hx : 0 < ⟪(v : E), x⟫_ℝ) :
    HarmonicOnNhd (fun z ↦ newtonianKernel n (z - (ℝ ∙ (v : E))ᗮ.reflection x))
      {z : E | 0 < ⟪(v : E), z⟫_ℝ} := fun z (hz : 0 < _) ↦
  harmonicAt_newtonianKernel_sub n (ne_reflection_orthogonal_singleton_of_inner_ne_neg
    (by linarith))

/-- For `n ≥ 3`, a function `h` harmonic on the open half-space `H` with
`h ≤ G(x, ·) + Φ(· - x*)` on `H ∖ {x}` lies below `Φ(· - x*) + ε` on `H`, for every `ε > 0`: on
`H ∩ ball 0 R` the comparison principle applies, since `G(x, ·)` vanishes on the hyperplane and is
at most `Φ(· - x) ≤ ε` on the sphere of a large radius `R`. -/
private theorem le_newtonianKernel_sub_reflection_add (hn : 3 ≤ n) {v : U} {x y : E}
    (hx : 0 < ⟪(v : E), x⟫_ℝ) (hy : 0 < ⟪(v : E), y⟫_ℝ) {h : E → ℝ}
    (hh : HarmonicOnNhd h {z : E | 0 < ⟪(v : E), z⟫_ℝ})
    (hle : ∀ z, 0 < ⟪(v : E), z⟫_ℝ → z ≠ x →
      h z ≤ halfSpaceGreenKernel n v x z + newtonianKernel n (z - (ℝ ∙ (v : E))ᗮ.reflection x))
    {ε : ℝ} (hε : 0 < ε) :
    h y ≤ newtonianKernel n (y - (ℝ ∙ (v : E))ᗮ.reflection x) + ε := by
  set H : Set E := {z : E | 0 < ⟪(v : E), z⟫_ℝ}
  have : NeZero n := ⟨by omega⟩
  have hne {z : E} (hz : 0 ≤ ⟪(v : E), z⟫_ℝ) : z ≠ (ℝ ∙ (v : E))ᗮ.reflection x :=
    ne_reflection_orthogonal_singleton_of_inner_ne_neg (by linarith)
  obtain ⟨r, hr⟩ := exists_forall_le_norm_newtonianKernel_le (n := n) hn hε
  set R := |r| + ‖x‖ + ‖y‖ + 1
  have hUo : IsOpen (H ∩ ball 0 R) := (isOpen_lt continuous_const (by fun_prop)).inter isOpen_ball
  have hxU : x ∈ H ∩ ball 0 R :=
    ⟨hx, mem_ball_zero_iff.2 (by linarith [norm_nonneg y, abs_nonneg r])⟩
  refine hh.subharmonicOn.mono inter_subset_left |>.le_of_forall_frontier_eventually_le
    (w := fun z ↦ newtonianKernel n (z - (ℝ ∙ (v : E))ᗮ.reflection x) + ε) hUo
    (isBounded_ball.subset inter_subset_right) (((harmonicOnNhd_newtonianKernel_sub_reflection
      hx).add (harmonicOnNhd_const ε)).neg.mono inter_subset_left).subharmonicOn
    (fun ξ hξ δ hδ ↦ ?_) y ⟨hy, mem_ball_zero_iff.2 (by linarith [norm_nonneg x, abs_nonneg r])⟩
  have hξU : ξ ∉ H ∩ ball 0 R := fun h ↦ (hUo.frontier_eq ▸ hξ).2 h
  have hξ0 : 0 ≤ ⟪(v : E), ξ⟫_ℝ := closure_minimal (s := H ∩ ball 0 R)
    (t := {z : E | 0 ≤ ⟪(v : E), z⟫_ℝ}) (fun z hz ↦ show 0 ≤ _ from le_of_lt hz.1)
    (isClosed_le continuous_const (by fun_prop)) (frontier_subset_closure hξ)
  have hξx : ξ ≠ x := fun h ↦ hξU (h ▸ hxU)
  -- `G(x, ξ) ≤ ε` on the frontier: `0` on the hyperplane, at most `Φ(ξ - x) ≤ ε` on the sphere
  have hGξ : halfSpaceGreenKernel n v x ξ ≤ ε := by
    rcases hξ0.eq_or_lt with h0 | h0
    · rw [halfSpaceGreenKernel_eq_zero_of_inner_eq_zero_right x h0.symm]; exact hε.le
    have hR : R ≤ ‖ξ‖ := by
      by_contra! h; exact hξU ⟨h0, mem_ball_zero_iff.2 h⟩
    rw [halfSpaceGreenKernel_def]
    have := newtonianKernel_pos n hn (sub_ne_zero.2 (hne hξ0))
    have := hr (ξ - x) (by linarith [norm_sub_norm_le ξ x, le_abs_self r, norm_nonneg y])
    linarith
  filter_upwards [nhdsWithin_le_nhds ((harmonicAt_halfSpaceGreenKernel hξx
    (hne hξ0)).1.continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))),
    nhdsWithin_le_nhds (eventually_ne_nhds hξx), self_mem_nhdsWithin] with z hzG hzx hz
  linarith [hle z hz.1 hzx]

/-- **The greatest harmonic minorant on a half-space**: for `n ≥ 3` and a pole `x` in the open
half-space `H = {y | 0 < ⟪v, y⟫}`, the greatest harmonic minorant of `Φ(· - x)` on `H` is the
image corrector `Φ(· - x*)`, with `x*` the reflection of `x` in the bounding hyperplane, at every
point of `H`. -/
theorem greatestHarmonicMinorant_halfSpace (hn : 3 ≤ n) {v : U} {x y : E}
    (hx : 0 < ⟪(v : E), x⟫_ℝ) (hy : 0 < ⟪(v : E), y⟫_ℝ) :
    greatestHarmonicMinorant (fun z ↦ fundamentalSolution n (z - x)) {z : E | 0 < ⟪(v : E), z⟫_ℝ}
      y = newtonianKernel n (y - (ℝ ∙ (v : E))ᗮ.reflection x) := by
  -- Off the pole, `Φ(z - x) = G(x, z) + Φ(z - x*)`.
  have hΦ (z : E) (hz : z ≠ x) : fundamentalSolution n (z - x) =
      ((halfSpaceGreenKernel n v x z + newtonianKernel n (z - (ℝ ∙ (v : E))ᗮ.reflection x) : ℝ) :
        EReal) := by
    rw [fundamentalSolution_of_ne_zero (by omega) (sub_ne_zero.2 hz), halfSpaceGreenKernel_def,
      sub_add_cancel]
  refine le_antisymm (greatestHarmonicMinorant_le fun h hh hle ↦ EReal.coe_le_coe_iff.2 ?_)
    (le_greatestHarmonicMinorant (harmonicOnNhd_newtonianKernel_sub_reflection hx)
      (fun z hz ↦ ?_) y)
  · refine le_of_forall_pos_le_add fun ε hε ↦
      le_newtonianKernel_sub_reflection_add hn hx hy hh (fun z hz hzx ↦ ?_) hε
    have := hle z hz
    rwa [hΦ z hzx, EReal.coe_le_coe_iff] at this
  · rcases eq_or_ne z x with rfl | hzx
    · rw [sub_self, fundamentalSolution_zero]
      exact le_top
    · rw [hΦ z hzx, EReal.coe_le_coe_iff]
      exact le_add_of_nonneg_left (halfSpaceGreenKernel_pos (by omega) hx hz hzx).le

/-- **The Green function of a half-space**: for `n ≥ 3`, the Green function of the open
half-space `H = {y | 0 < ⟪v, y⟫}` is the method-of-images kernel `halfSpaceGreenKernel n v x y`
for distinct `x` and `y` in `H`. -/
theorem greenFunction_halfSpace (hn : 3 ≤ n) {v : U} {x y : E} (hx : 0 < ⟪(v : E), x⟫_ℝ)
    (hy : 0 < ⟪(v : E), y⟫_ℝ) (hxy : x ≠ y) :
    greenFunction {z : E | 0 < ⟪(v : E), z⟫_ℝ} x y =
      ENNReal.ofReal (halfSpaceGreenKernel n v x y) := by
  rw [greenFunction_def, greatestHarmonicMinorant_halfSpace hn hx hy,
    fundamentalSolution_of_ne_zero (by omega) (sub_ne_zero.2 hxy), ← EReal.coe_sub,
    EReal.real_coe_toENNReal, halfSpaceGreenKernel_def, newtonianKernel_sub_comm]

/-- **Bounded planar open sets are Greenian**: in `ℝ²`, the constant `-(2π)⁻¹ log (diam Ω)` is a
harmonic minorant of `Φ(· - x) = -(2π)⁻¹ log ‖· - x‖` on a bounded open set `Ω`. -/
theorem isGreenian_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) : IsGreenian Ω := by
  refine isGreenian_iff.2 ⟨hΩ, fun x hx ↦ ⟨fun _ ↦ -(2 * Real.pi)⁻¹ * Real.log (diam Ω),
    harmonicOnNhd_const _, fun y hy ↦ ?_⟩⟩
  rcases eq_or_ne (y - x) 0 with h | h
  · rw [h, fundamentalSolution_zero]
    exact le_top
  rw [fundamentalSolution_two_of_ne_zero h, EReal.coe_le_coe_iff, neg_mul, neg_mul, neg_le_neg_iff]
  have hd : ‖y - x‖ ≤ diam Ω := by rw [← dist_eq_norm]; exact dist_le_diam_of_mem hb hy hx
  gcongr

end TauCeti
