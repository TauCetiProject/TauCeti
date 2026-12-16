/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Module.Cotrace.Support
public import TauCeti.Algebra.Module.Injective.Envelope.CompositionFactor
public import TauCeti.Algebra.Module.Injective.Envelope.ModuleCat

/-!
# Support detected by injective envelopes

Given a family of simple modules and their injective envelopes, orthogonality to the
envelopes outside a set of labels excludes precisely the corresponding simple subquotients.
For modules of finite length this is a condition on Jordan–Hölder multiplicities.
In particular, for a complete family of simple representatives the cotrace gives the
largest submodule supported on the allowed labels.

Simplicity and envelope data are needed only outside the set.
The family need not be finite. The tests concern the listed labels, so they apply also to
a partial list of simple modules or to a family with repetitions.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {L E : I → ModuleCat.{v} R}
  (s : Set I) {ι : ∀ j, j ∉ s → (L j ⟶ E j)}
  (hL : ∀ j, j ∉ s → Simple (L j)) (hι : ∀ j hj, IsInjectiveEnvelope (ι j hj).hom)
  (M : ModuleCat.{v} R)

include hL hι

/-- Excluding maps to the injective envelopes outside a set is equivalent to excluding
the corresponding simple subquotients. -/
theorem leftOrthogonal_iff_forall_simple_subquotient :
    (ObjectProperty.ofObj fun j : {j // j ∉ s} ↦ E j).leftOrthogonal M ↔
      ∀ j, (∃ (N : Submodule R M) (q : N →ₗ[R] L j), Function.Surjective q) → j ∈ s := by
  rw [Module.leftOrthogonal_ofObj_compl_iff_forall_mem_of_exists_linearMap_ne_zero]
  refine forall_congr' fun j ↦ not_imp_not.symm.trans
    ((imp_congr_right fun hj ↦ not_congr ?_).trans not_imp_not)
  have := hL j hj
  exact ((hι j hj).exists_surjective_from_submodule_iff_exists_ne_zero M).symm

/-- For a finite-length module the same orthogonality is detected by composition factors. -/
theorem leftOrthogonal_iff_jordanHolderMultiplicity [IsNoetherian R M] [IsArtinian R M] :
    (ObjectProperty.ofObj fun j : {j // j ∉ s} ↦ E j).leftOrthogonal M ↔
      ∀ j, jordanHolderMultiplicity R M (L j) ≠ 0 → j ∈ s := by
  rw [Module.leftOrthogonal_ofObj_compl_iff_forall_mem_of_exists_linearMap_ne_zero]
  refine forall_congr' fun j ↦ not_imp_not.symm.trans
    ((imp_congr_right fun hj ↦ not_congr ?_).trans not_imp_not)
  have := hL j hj
  exact ((hι j hj).jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero M).symm

/-- A finite-length submodule lies in the cotrace exactly when its composition factors
among the listed simples have allowed labels. The ambient module can have arbitrary length. -/
theorem le_cotraceFamily_iff_jordanHolderMultiplicity (p : Submodule R M)
    [IsNoetherian R p] [IsArtinian R p] :
    p ≤ Module.cotraceFamily R (fun j : {j // j ∉ s} ↦ ↥(E j)) M ↔
      ∀ j, jordanHolderMultiplicity R p (L j) ≠ 0 → j ∈ s := by
  let F := fun j : {j // j ∉ s} ↦ E j
  have : ∀ j, Injective (F j) := fun j ↦ (hι j j.property).injective_obj
  exact (Module.le_cotraceFamily_iff_leftOrthogonal F M p).trans
    (leftOrthogonal_iff_jordanHolderMultiplicity s hL hι (ModuleCat.of R p))

end TauCeti
