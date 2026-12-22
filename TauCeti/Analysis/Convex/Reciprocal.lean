/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.SupportingChord
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Concave functions with reciprocal symmetry

For a function concave on a set containing `a < 1` and a neighborhood of `1`,
reciprocal symmetry `w t = t ^ p * w t⁻¹` eventually to the left of `1` gives
`p * w 1 ≤ 2 * slope w 1 a`. The exponent is arbitrary, and no differentiability
of the concave function is assumed.

This is the secant estimate used in the scalar lower bound for martingale transform
constants; the power-difference consequence is in
`TauCeti.Analysis.SpecialFunctions.Pow.Burkholder`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 337–343.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. 12 (1984), §§14–15.
-/

public section

open Set Filter
open scoped Topology

namespace ConcaveOn

private noncomputable def reciprocalSecantGap (w : ℝ → ℝ) (p a t : ℝ) : ℝ :=
  t ^ p * w 1 + slope w 1 a * (t ^ (p - 1) - t ^ p) - w 1 - slope w 1 a * (t - 1)

private lemma reciprocal_secant_gap_nonneg {w : ℝ → ℝ} {s : Set ℝ} {p a t : ℝ}
    (hw : ConcaveOn ℝ s w) (ha_mem : a ∈ s) (h1 : 1 ∈ s) (ht_mem : t ∈ s)
    (hinv_mem : t⁻¹ ∈ s) (hs : w t = t ^ p * w t⁻¹)
    (hat : a < t) (ht : t < 1) (ht₀ : 0 < t) :
    0 ≤ reciprocalSecantGap w p a t := by
  have ha : a < 1 := hat.trans ht
  have hinv : 1 < t⁻¹ := (one_lt_inv₀ ht₀).2 ht
  -- The secant gives a lower bound inside [a, 1] and an upper bound beyond 1.
  have hleft := hw.slope_anti h1
    ⟨ha_mem, by simpa using ha.ne⟩ ⟨ht_mem, by simpa using ht.ne⟩ hat.le
  have hl := (div_le_iff_of_neg (sub_neg.2 ht)).1 (by
    simpa only [slope_def_field] using hleft)
  have hright := hw.neg.add_secant_mul_sub_le h1 ha_mem hinv_mem ha.ne
    (fun h ↦ False.elim (not_lt_of_ge hinv.le h)) (fun _ ↦ (ha.trans hinv).le)
  have hr : w t⁻¹ - w 1 ≤ slope w 1 a * (t⁻¹ - 1) := by
    simp only [Pi.neg_apply] at hright
    rw [slope_def_field]
    linear_combination hright
  have hmul := mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg ht₀.le p)
  rw [mul_sub, ← hs] at hmul
  have hpow : t ^ p * t⁻¹ = t ^ (p - 1) := by
    rw [Real.rpow_sub_one ht₀.ne', div_eq_mul_inv]
  have hrewrite : t ^ p * (slope w 1 a * (t⁻¹ - 1)) =
      slope w 1 a * (t ^ (p - 1) - t ^ p) := by
    linear_combination slope w 1 a * hpow
  rw [hrewrite] at hmul
  rw [← slope_def_field] at hl
  dsimp [reciprocalSecantGap]
  linarith

/-- If `w` is concave on `s`, `a ∈ s` with `a < 1`, and `1 ∈ interior s`, reciprocal
symmetry eventually to the left of `1` gives `p * w 1 ≤ 2 * slope w 1 a`.
The exponent is arbitrary, and differentiability of `w` is not required. -/
theorem mul_le_two_mul_slope_of_reciprocal {w : ℝ → ℝ} {s : Set ℝ} {p a : ℝ}
    (hw : ConcaveOn ℝ s w) (ha_mem : a ∈ s) (h1 : 1 ∈ interior s)
    (hs : ∀ᶠ t in 𝓝[<] 1, w t = t ^ p * w t⁻¹) (ha : a < 1) :
    p * w 1 ≤ 2 * slope w 1 a := by
  let m := slope w 1 a
  let g := reciprocalSecantGap w p a
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ p) p 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := p) (x := 1) (Or.inl one_ne_zero))
  have hp' : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) (p - 1) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := p - 1) (x := 1) (Or.inl one_ne_zero))
  have hg : HasDerivAt g (p * w 1 - 2 * m) 1 := by
    convert ((hp.mul_const (w 1)).add ((hp'.sub hp).const_mul m)).sub_const (w 1) |>.sub
      ((hasDerivAt_id 1).sub_const 1 |>.const_mul m) using 1
    · ext t
      dsimp [g, reciprocalSecantGap]
    · ring
  have hg₁ : g 1 = 0 := by simp [g, reciprocalSecantGap]
  have hmem : s ∈ 𝓝 (1 : ℝ) := mem_interior_iff_mem_nhds.mp h1
  have hinv : ∀ᶠ t in 𝓝 (1 : ℝ), t⁻¹ ∈ s :=
    (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).eventually (by simpa using hmem)
  have hmin : IsLocalMinOn g (Iic 1) 1 := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp hs, hmem, hinv,
      eventually_gt_nhds (max_lt ha zero_lt_one)] with t hrec ht hinvt hlow ht1
    rcases lt_or_eq_of_le ht1 with ht1 | rfl
    · rw [hg₁]
      exact reciprocal_secant_gap_nonneg hw ha_mem (interior_subset h1) ht hinvt
        (hrec ht1) (max_lt_iff.mp hlow).1 ht1 (max_lt_iff.mp hlow).2
    · exact le_rfl
  have hle := hmin.hasDerivWithinAt_Iic_nonpos hg.hasDerivWithinAt
  linarith

end ConcaveOn
