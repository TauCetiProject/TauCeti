/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Data.Set.Finite

/-!
# Maximal dilations in the Bombieri–Lagarias argument

For a set meeting every disc about `1` in finitely many points,
`TauCeti.setOf_le_norm_div_sub_one_subset_closedBall` gives finiteness of the superlevel
sets of `z ↦ ‖z / (z - 1)‖` above `1`. If the set contains a point strictly to the
right of the critical line other than the pole, `Set.exists_finite_maximal_norm_div_sub_one`
isolates the finitely many points of maximal modulus with a strict gap to all remaining points.

## References

* E. Bombieri and J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*,
  J. Number Theory 77 (1999), Theorem 1.
-/

public section

namespace Set

/-- On a set meeting each disc around `1` in finitely many points and containing a non-pole point
strictly to the right of the critical line, the maximum modulus `M` of `z / (z - 1)` is
attained at finitely many points. At all other points the modulus is bounded by a common
`r ∈ (1, M)`. -/
theorem exists_finite_maximal_norm_div_sub_one (s : Set ℂ)
    (hs : ∀ R : ℝ, (s ∩ Metric.closedBall 1 R).Finite)
    (hex : ∃ z ∈ s, z ≠ 1 ∧ 1 / 2 < z.re) :
    ∃ r M : ℝ, 1 < r ∧ r < M ∧ IsGreatest ((fun z ↦ ‖z / (z - 1)‖) '' s) M ∧
      {z ∈ s | ‖z / (z - 1)‖ = M}.Finite ∧ ∀ z ∈ s, ‖z / (z - 1)‖ ≠ M → ‖z / (z - 1)‖ ≤ r := by
  obtain ⟨z, hz, hz1, hzre⟩ := hex
  let w (u : ℂ) : ℝ := ‖u / (u - 1)‖
  have hw : 1 < w z := (Complex.one_lt_norm_div_sub_one_iff z).mpr ⟨hz1, hzre⟩
  obtain ⟨a, ha, haz⟩ := exists_between hw
  have hfinite : {u ∈ s | a < w u}.Finite :=
    (hs (1 / (a - 1))).subset fun u ⟨hu, hau⟩ ↦
      ⟨hu, TauCeti.setOf_le_norm_div_sub_one_subset_closedBall ha hau.le⟩
  obtain ⟨r, M, har, hrM, hM, hfin, hbound⟩ :=
    s.exists_isGreatest_image_and_gap_of_finite_superlevel w hfinite ⟨z, hz, haz⟩
  exact ⟨r, M, ha.trans_le har, hrM, hM, hfin, hbound⟩

end Set
