/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Propagation
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# A projection of infinite propagation on the integers

The coordinates decay geometrically in both directions, but none vanish.
-/

public section

open scoped ENNReal

namespace lp

/-- The square-summable sequence with coordinates `2^(-|n|)`. -/
noncomputable def bilateralGeometric : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun n => (2⁻¹ : ℂ) ^ n.natAbs, by
    apply (memℓp_gen_iff (by norm_num)).mpr
    have h := TauCeti.summable_pow_natAbs (r := (2⁻¹ : ℝ) ^ 2) (by norm_num) (by norm_num)
    simpa [Real.rpow_two, ← pow_mul, Nat.mul_comm] using h⟩

/-- The line spanned by the bilateral geometric sequence has a projection of infinite
propagation, even though the spanning vector decays exponentially. -/
theorem propagation_starProjection_bilateralGeometric :
    (ℂ ∙ bilateralGeometric).starProjection.propagation = ∞ := by
  rw [ContinuousLinearMap.propagation_starProjection_singleton]
  have hs : {n | bilateralGeometric n ≠ 0} = Set.univ := by
    ext n
    change (2⁻¹ : ℂ) ^ n.natAbs ≠ 0 ↔ n ∈ Set.univ
    simp
  rw [hs, Metric.ediam_univ_of_noncompact]

end lp
