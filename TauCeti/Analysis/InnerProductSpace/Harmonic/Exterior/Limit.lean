/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Bocher
import TauCeti.Analysis.InnerProductSpace.Harmonic.Kelvin
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Geometry.Euclidean.Inversion

/-!
# The limit at infinity of a harmonic function

In dimension `n ≥ 3`, a function `u` harmonic on `{‖x‖ > R}` and bounded below or bounded above
near infinity has a finite limit `c` there, and `u x - c = O(‖x‖ ^ (2 - n))`
(`TauCeti.exists_tendsto_cocompact_of_harmonicOnNhd_of_isBoundedUnder`).

A bound on one side is needed: a nonzero linear function is harmonic and has no limit at infinity.
The rate is attained by `‖x‖ ^ (2 - n)`.

## The argument

Let `u ≥ m` near infinity. The Kelvin transform `K[u - m](y) = ‖y‖ ^ (2 - n) (u (y / ‖y‖²) - m)` is
harmonic and nonnegative on a punctured ball about the origin, so by Bôcher's theorem
(`TauCeti.bocher`) it is `v y + b ‖y‖ ^ (2 - n)` with `v` harmonic across the origin. The Kelvin
transform is an involution, so `u x - m = ‖x‖ ^ (2 - n) v (x / ‖x‖²) + b` near infinity, where
`v (x / ‖x‖²)` tends to `v 0`. Hence `c = m + b`.

## References

* S. Axler, P. Bourdon and W. Ramey, *Harmonic function theory*, 2nd ed., Graduate Texts in
  Mathematics **137**, Springer, 2001, Theorems 4.8 and 4.10.
-/

public section

namespace TauCeti

open Asymptotics Bornology EuclideanGeometry Filter InnerProductSpace Metric Module Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : ℝ} {u : E → ℝ}

/-- A harmonic function on `{‖x‖ > R}` that is bounded below near infinity is, near infinity,
`c + ‖x‖ ^ (2 - n) v (x / ‖x‖²)` for a constant `c` and a function `v` continuous at `0`. -/
private theorem exists_eventually_eq_add_of_isBoundedUnder_ge (hE : 3 ≤ finrank ℝ E)
    (hu : HarmonicOnNhd u {x | R < ‖x‖}) (hb : IsBoundedUnder (· ≥ ·) (cocompact E) u) :
    ∃ (c : ℝ) (v : E → ℝ), ContinuousAt v 0 ∧
      ∀ᶠ x in cocompact E, u x = c + ‖x‖ ^ (2 - finrank ℝ E : ℝ) * v (inversion 0 1 x) := by
  obtain ⟨m, hm⟩ := hb
  rw [eventually_map, ← cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at hm
  obtain ⟨R₁, -, hR₁⟩ := hm
  set R' := max (max R R₁) 1
  have hR' : 0 < R' := one_pos.trans_le (le_max_right _ _)
  have hRR' : max R R₁ ≤ R' := le_max_left _ _
  -- The inversion carries the punctured ball of radius `R'⁻¹` into `{‖x‖ > R'}`.
  have hinv {y : E} (hy : y ∈ ball (0 : E) R'⁻¹ \ {0}) : R' < ‖inversion (0 : E) 1 y‖ := by
    simpa only [inv_inv] using
      (inv_lt_norm_inversion_iff (inv_pos.2 hR') hy.2).2 (mem_ball_zero_iff.1 hy.1)
  have hw : HarmonicOnNhd (u - fun _ ↦ m) {x | R < ‖x‖} := hu.sub (harmonicOnNhd_const m)
  obtain ⟨v, b, hv, -, h⟩ := bocher hE (ball_mem_nhds 0 (inv_pos.2 hR'))
    (hw.kelvinTransform.mono fun y hy ↦
      ⟨((le_max_left _ _).trans hRR').trans_lt (hinv hy), hy.2⟩)
    ⟨0, eventually_map.2 <| by
      filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 (inv_pos.2 hR')) {0}] with y hy
      rw [kelvinTransform_apply]
      exact smul_nonneg (by positivity)
        (sub_nonneg.2 (hR₁ (((le_max_right _ _).trans hRR').trans (hinv hy).le)))⟩
  refine ⟨m + b, v, (hv 0 (mem_ball_self (inv_pos.2 hR'))).1.continuousAt, ?_⟩
  rw [← cobounded_eq_cocompact]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R'] with x hx
  have hx0 : 0 < ‖x‖ := hR'.trans hx
  have hxne : x ≠ 0 := norm_pos_iff.1 hx0
  have key := h (inversion 0 1 x) ⟨mem_ball_zero_iff.2 ((norm_inversion_lt_inv_iff hR' hxne).2 hx),
    (inversion_eq_center one_ne_zero).not.2 hxne⟩
  have hK := kelvinTransform_kelvinTransform (u - fun _ ↦ m) hxne
  rw [kelvinTransform_apply, key, sub_zero, norm_inversion_zero_one, Real.inv_rpow hx0.le,
    smul_eq_mul, Pi.sub_apply] at hK
  have := Real.rpow_pos_of_pos hx0 (2 - finrank ℝ E : ℝ)
  field_simp at hK
  linarith

/-- **The limit at infinity.** In dimension `n ≥ 3`, a function harmonic on `{‖x‖ > R}` and bounded
below or bounded above near infinity has a finite limit `c` at infinity, and
`u x - c = O(‖x‖ ^ (2 - n))`. -/
theorem exists_tendsto_cocompact_of_harmonicOnNhd_of_isBoundedUnder (hE : 3 ≤ finrank ℝ E)
    (hu : HarmonicOnNhd u {x | R < ‖x‖})
    (hb : IsBoundedUnder (· ≥ ·) (cocompact E) u ∨ IsBoundedUnder (· ≤ ·) (cocompact E) u) :
    ∃ c : ℝ, Tendsto u (cocompact E) (𝓝 c) ∧
      (fun x ↦ u x - c) =O[cocompact E] fun x ↦ ‖x‖ ^ (2 - finrank ℝ E : ℝ) := by
  have hE' : (3 : ℝ) ≤ finrank ℝ E := mod_cast hE
  wlog hb' : IsBoundedUnder (· ≥ ·) (cocompact E) u generalizing u
  · have hneg : IsBoundedUnder (· ≥ ·) (cocompact E) (-u) :=
      isBoundedUnder_ge_neg.2 (hb.resolve_left hb')
    obtain ⟨c, hc, hO⟩ := this hu.neg (.inl hneg) hneg
    exact ⟨-c, by simpa using hc.neg, hO.neg_left.congr_left fun x ↦ by simp; ring⟩
  obtain ⟨c, v, hv, h⟩ := exists_eventually_eq_add_of_isBoundedUnder_ge hE hu hb'
  have hinv : Tendsto (inversion (0 : E) 1) (cocompact E) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_norm_cocompact_atTop (E := E)).inv_tendsto_atTop.congr fun x ↦
      (norm_inversion_zero_one x).symm
  have hO : (fun x ↦ u x - c) =O[cocompact E] fun x ↦ ‖x‖ ^ (2 - finrank ℝ E : ℝ) := by
    have := (isBigO_refl (fun x : E ↦ ‖x‖ ^ (2 - finrank ℝ E : ℝ)) (cocompact E)).mul
      ((hv.tendsto.comp hinv).isBigO_one ℝ)
    simp only [mul_one] at this
    exact this.congr' (h.mono fun x hx ↦ by simp [hx]) .rfl
  refine ⟨c, tendsto_sub_nhds_zero_iff.1 (hO.trans_tendsto ?_), hO⟩
  exact cobounded_eq_cocompact (α := E) ▸ tendsto_norm_rpow_cobounded (by linarith)

end TauCeti
