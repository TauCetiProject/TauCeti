/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle

/-!
# Tangents to semicircular geodesic lines

At any parameter of a semicircular geodesic line, the velocity is a nonzero real multiple of
the radius vector multiplied by `Complex.I`.

## Main declarations

* `TauCeti.UpperHalfPlane.exists_velocity_eq_smul_I_mul_sub_circleCenter` uses the center
  determined by two points of distinct real parts on the line.
* `TauCeti.UpperHalfPlane.exists_velocity_eq_smul_I_mul_sub_add_div_two` uses the midpoint of
  the two finite ideal endpoints of the line.
-/

public section

open UpperHalfPlane
open scoped MatrixGroups OnePoint

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-- Given two points `p` and `q` of distinct real parts on a geodesic line, its velocity at `p`
is a nonzero real multiple of `Complex.I` times the radius from `circleCenter p q` to `p`. -/
theorem exists_velocity_eq_smul_I_mul_sub_circleCenter {g : PSL(2, ℝ)} {p q : ℍ}
    {s : ℝ} (hp : geodesicLine g s = p) (hq : q ∈ Set.range (geodesicLine g))
    (hpq : p.re ≠ q.re) :
    ∃ μ : ℝ, μ ≠ 0 ∧ velocity g s = μ • (Complex.I * ((p : ℂ) - circleCenter p q)) := by
  obtain ⟨t, rfl⟩ := hq
  subst p
  obtain ⟨μ, hμ, hv⟩ := exists_velocity_geodesicBetween_zero_eq hpq
  have hμ' : μ ≠ 0 := left_ne_zero_of_mul hμ.ne
  rw [← Complex.real_smul] at hv
  have hst : s ≠ t := fun h ↦ hpq (h ▸ rfl)
  rcases lt_or_gt_of_ne hst with hst | hts
  · rw [geodesicBetween_geodesicLine_of_lt g hst, velocity_mul_dilation, add_zero] at hv
    exact ⟨μ, hμ', hv⟩
  · have hbetween : geodesicBetween (geodesicLine g s) (geodesicLine g t) =
        (g * pslS) * ↑(dilation (-s)) := by
      simpa only [geodesicLine_mul_pslS, neg_neg] using
        geodesicBetween_geodesicLine_of_lt (g * pslS) (neg_lt_neg hts)
    rw [hbetween, velocity_mul_dilation, add_zero, velocity_mul_pslS, neg_neg] at hv
    exact ⟨-μ, neg_ne_zero.2 hμ', by rw [neg_smul μ (_ : ℂ), ← hv, neg_neg]⟩

/-- The velocity of the geodesic line from the finite ideal endpoint `a` to `b` is a nonzero
real multiple of `Complex.I` times the radius from `(a + b) / 2` to the current point. -/
theorem exists_velocity_eq_smul_I_mul_sub_add_div_two {g : PSL(2, ℝ)} {a b : ℝ}
    (ha : g • ((0 : ℝ) : OnePoint ℝ) = a) (hb : g • (∞ : OnePoint ℝ) = b) {p : ℍ} {s : ℝ}
    (hp : geodesicLine g s = p) :
    ∃ μ : ℝ, μ ≠ 0 ∧ velocity g s = μ • (Complex.I * ((p : ℂ) - ((a + b) / 2 : ℝ))) := by
  let q := geodesicLine g (s + 1)
  have hp' : p ∈ Set.range (geodesicLine g) := ⟨s, hp⟩
  have hq : q ∈ Set.range (geodesicLine g) := Set.mem_range_self (s + 1)
  have hpq : p.re ≠ q.re := fun hre ↦
    (lt_add_one s).ne (geodesicLine_injective g
      (hp.trans (injOn_re_range_geodesicLine ha hb hp' hq hre)))
  have hc : circleCenter p q = (a + b) / 2 := by
    apply circleCenter_eq_of_normSq_eq hpq
    rw [normSq_sub_eq_of_mem_range_geodesicLine ha hb hp',
      normSq_sub_eq_of_mem_range_geodesicLine ha hb hq]
    ring
  simpa only [hc] using exists_velocity_eq_smul_I_mul_sub_circleCenter hp hq hpq

end TauCeti.UpperHalfPlane
