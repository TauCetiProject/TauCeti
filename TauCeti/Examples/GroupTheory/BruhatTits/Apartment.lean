/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.GroupTheory.BruhatTits.AffineWeylGroup
import TauCeti.GroupTheory.BruhatTits.Facet.Action
import TauCeti.GroupTheory.BruhatTits.SL2

/-!
# The action on the apartment of `SL₂`

For a real valuation of a field, an element `m = u' u u''` of the reflection coset of a root `a` of
`SL₂`, with `u ∈ U a` of value `0` and `u', u'' ∈ U (-a)`, fixes the base point of the apartment. If
the valuation has value group `ℤ`, the affine Weyl group contains the translations by the coroots.
-/

namespace TauCeti.BruhatTits

open DynkinType

variable {K : Type*} [Field K] (ω : AddValuation K (WithTop ℝ))
  (hω : ∃ x : K, x ≠ 0 ∧ ω x ≠ 0)

/-- An element of the reflection coset given by a root group element of value `0` fixes the base
point. -/
example {i : Fin (1 * (1 + 1))} {m : (RootDatum.sl2 ℝ K).weylNormalizer}
    (hm : (m : Matrix.SpecialLinearGroup (Fin 2) K) ∈ (Valuation.sl2 ℝ ω hω).reflectionSet i 0) :
    Apartment.action (Valuation.sl2 ℝ ω hω) m (Apartment.base _) = Apartment.base _ := by
  rw [Apartment.action_apply_eq_self_iff, Apartment.val_base,
    Valuation.smul_eq_shift_of_mem_reflectionSet hm]
  simp

/-- If `ω (Kˣ) = ℤ`, the translations by the coroots lie in the affine Weyl group. -/
example (hℤ : {r : ℝ | ∃ x : K, x ≠ 0 ∧ ω x = r} = Set.range (Int.cast : ℤ → ℝ))
    (i : Fin (1 * (1 + 1))) :
    AffineEquiv.constVAdd ℝ (Apartment (Valuation.sl2 ℝ ω hω)) ((sl2RootPairing ℝ).coroot i) ∈
      (Valuation.sl2 ℝ ω hω).affineWeylGroup := by
  have hΓ (i) : (Valuation.sl2 ℝ ω hω).primedValueSet i = Set.range (Int.cast : ℤ → ℝ) := by
    rw [Valuation.primedValueSet_eq_valueSet, Valuation.valueSet_sl2, hℤ]
  rw [Valuation.mem_affineWeylGroup_iff hΓ]
  refine ⟨?_, ?_⟩
  · rw [AffineEquiv.linear_constVAdd]
    exact one_mem _
  · simpa using Submodule.subset_span (Set.mem_range_self i)

end TauCeti.BruhatTits
