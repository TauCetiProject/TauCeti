/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Linear maps that vanish on all but one member of a family of submodules

Let `w` be a family of submodules of `M`, and let `φ` be a linear map on `M` that vanishes on `w j`
for every `j ≠ i`. This file describes `φ ∘ T` for an endomorphism `T` of `M` that preserves the
members of the family, or shifts them. If `M` is graded by the `w j`, this is the action of an
algebra on a weight space of a dual module, for a dual formed with an antipode or with an
anti-involution.

## Main results

* `Submodule.comp_eq_smul_of_iSup_eq_top`: if the `w j` span `M`, and `T` preserves them and acts on
  `w i` by the scalar `c`, then `φ ∘ T = c • φ`.
* `Submodule.apply_map_eq_zero_of_map_mem_add`: if `T` maps `w j` into `w (j + d)` for every `j`,
  then `φ ∘ T` vanishes on `w j` for every `j ≠ i - d`.
-/

public section

namespace Submodule

variable {R M N ι : Type*} [AddCommMonoid M] {i : ι}

/-- Let the submodules `w j` span `M`, and let `φ` vanish on `w j` for every `j ≠ i`. If `T` acts on
`w i` by the scalar `c` and maps `w j` into itself for every `j ≠ i`, then `φ ∘ T = c • φ`. -/
theorem comp_eq_smul_of_iSup_eq_top [CommSemiring R] [Module R M] [AddCommMonoid N] [Module R N]
    {w : ι → Submodule R M} (hw : ⨆ j, w j = ⊤) {φ : M →ₗ[R] N} (hφ : ∀ j ≠ i, ∀ m ∈ w j, φ m = 0)
    {T : M →ₗ[R] M} {c : R} (hc : ∀ m ∈ w i, T m = c • m) (hT : ∀ j ≠ i, ∀ m ∈ w j, T m ∈ w j) :
    φ ∘ₗ T = c • φ := by
  refine hom_ext_of_iSup_eq_top hw fun j m hm => ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply]
  by_cases h : j = i
  · subst h
    rw [hc m hm, map_smul]
  · rw [hφ j h _ (hT j h m hm), hφ j h m hm, smul_zero]

/-- Let `φ` vanish on `w j` for every `j ≠ i`, and let `T` map `w j` into `w (j + d)` for every `j`.
Then `φ ∘ T` vanishes on `w j` for every `j ≠ i - d`. The maps `φ` and `T` need not be linear. -/
theorem apply_map_eq_zero_of_map_mem_add [Semiring R] [Module R M] [Zero N] [AddGroup ι]
    {w : ι → Submodule R M} {φ : M → N} (hφ : ∀ j ≠ i, ∀ m ∈ w j, φ m = 0) {T : M → M} {d : ι}
    (hT : ∀ j, ∀ m ∈ w j, T m ∈ w (j + d)) {j : ι} (hj : j ≠ i - d) {m : M} (hm : m ∈ w j) :
    φ (T m) = 0 :=
  hφ _ (fun h => hj (eq_sub_of_add_eq h)) _ (hT j m hm)

end Submodule
