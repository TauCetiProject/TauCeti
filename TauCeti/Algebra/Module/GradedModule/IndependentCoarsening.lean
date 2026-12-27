/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Coarsening an independent family of submodules

Let `ℳ : ι → Submodule R M` be a family of submodules and `f : ι → κ` a map of index types. The
pieces of `coarsenGrading ℳ f` have the same supremum as the pieces of `ℳ`, and over a ring they are
independent if the pieces of `ℳ` are. No decomposition of `M` is needed, so this applies to families
that do not span `M`. For an internal direct sum see `DirectSum.IsInternal.iSup_fiber`.

These statements are not in `Algebra/Module/GradedModule/Coarsen.lean`, which 27,221 modules import
directly or indirectly (December 2026), to keep that file unchanged.

## Main results

* `TauCeti.iSup_coarsenGrading`: coarsening preserves the supremum of a family.
* `TauCeti.iSupIndep_coarsenGrading`: coarsening preserves independence.
-/

public section

namespace TauCeti

variable {R M ι κ : Type*}

/-- Coarsening a family of submodules does not change its supremum. -/
@[simp]
theorem iSup_coarsenGrading [Semiring R] [AddCommMonoid M] [Module R M] (ℳ : ι → Submodule R M)
    (f : ι → κ) : ⨆ k, coarsenGrading ℳ f k = ⨆ i, ℳ i :=
  le_antisymm (iSup_le fun _ => coarsenGrading_le_iff.mpr fun _ _ => le_iSup ℳ _)
    (iSup_le fun i => (le_coarsenGrading ℳ f i).trans (le_iSup _ (f i)))

/-- **Coarsening an independent family of submodules along any map of index types gives an
independent family.** -/
theorem iSupIndep_coarsenGrading [Ring R] [AddCommGroup M] [Module R M] {ℳ : ι → Submodule R M}
    (h : iSupIndep ℳ) (f : ι → κ) : iSupIndep (coarsenGrading ℳ f) := fun k =>
  (h.disjoint_biSup_biSup (s := f ⁻¹' {k}) (t := (f ⁻¹' {k})ᶜ) disjoint_compl_right).mono
    (coarsenGrading_le_iff.mpr fun _ hi => le_biSup ℳ (Set.mem_preimage.mpr hi))
    (iSup₂_le fun _ hj => coarsenGrading_le_iff.mpr fun i hi =>
      le_biSup ℳ (show i ∈ (f ⁻¹' {k})ᶜ from fun hk => hj (hi.symm.trans hk)))

end TauCeti
