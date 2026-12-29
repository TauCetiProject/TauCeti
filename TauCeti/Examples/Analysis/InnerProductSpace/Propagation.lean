/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Propagation
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# A projection of infinite propagation on the integers

The vector with coordinates `2^(-|n|)` in `ℓ²(ℤ)` has full support. The projection
onto its span therefore gives a rank-one operator of infinite propagation.
-/

public section

open scoped ENNReal

namespace TauCeti.Examples.Propagation

/-- The square-summable sequence with coordinates `2^(-|n|)`. -/
noncomputable def bilateralGeometric : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun n => (2⁻¹ : ℂ) ^ n.natAbs,
    Memℓp.of_norm_le_geometric_natAbs (C := 1) (r := 2⁻¹) (by norm_num)
      (fun n => by simp) (by norm_num)⟩

/-- The coordinates decay geometrically with distance from the origin. -/
@[simp]
theorem bilateralGeometric_apply (n : ℤ) : bilateralGeometric n = (2⁻¹ : ℂ) ^ n.natAbs :=
  (rfl)

/-- The line spanned by the bilateral geometric sequence has a projection of infinite
propagation, even though the spanning vector decays exponentially. -/
theorem propagation_starProjection_bilateralGeometric :
    (ℂ ∙ bilateralGeometric).starProjection.propagation = ∞ := by
  rw [ContinuousLinearMap.propagation_starProjection_singleton]
  have hs : {n | bilateralGeometric n ≠ 0} = Set.univ := by
    ext n
    simp
  rw [hs, Metric.ediam_univ_of_noncompact]

end TauCeti.Examples.Propagation
