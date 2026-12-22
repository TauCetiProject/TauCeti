/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Unbounded K-flat resolutions of module complexes

Every cochain complex of modules over a commutative ring, without any boundedness assumption,
receives a quasi-isomorphism from a K-flat complex with flat terms. Such a resolution computes the
derived tensor product of unbounded complexes of modules. This is the case of
`CochainComplex.exists_quasiIso_isKFlat` in which every module is covered by the free module
on its elements.

## References

* The Stacks Project, More on Algebra, Section 15.60, K-flat complexes.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]

/-- Every possibly unbounded complex of modules over a commutative ring admits a
quasi-isomorphism from a K-flat complex with flat terms. The terms of a K-flat complex need not be
flat in general. -/
theorem exists_quasiIso_isKFlat_flat_moduleCat (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (π : P ⟶ K),
      QuasiIso π ∧ P.IsKFlat ∧ ∀ n, Module.Flat R (P.X n) := by
  -- sequential colimits of modules are exact, also for the small index category `ℕ`
  have : AB5OfSize.{0, 0} (ModuleCat.{u} R) := AB5OfSize_of_univLE.{0, 0, u, u} _
  -- every module `X` is covered by the free module `X →₀ R`
  let p (X : ModuleCat.{u} R) : ModuleCat.of R (X →₀ R) ⟶ X :=
    ModuleCat.ofHom (Finsupp.linearCombination R id)
  have (X : ModuleCat.{u} R) : Epi (p X) :=
    (ModuleCat.epi_iff_surjective _).2 (Finsupp.linearCombination_id_surjective R X)
  exact ⟨kFlatResolution _ p K, kFlatResolution.π _ p K, inferInstance, inferInstance, fun n ↦
    (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).2 inferInstance⟩

/-- Every possibly unbounded complex of modules over a commutative ring admits a
quasi-isomorphism from a K-flat complex. -/
theorem exists_quasiIso_isKFlat_moduleCat (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (π : P ⟶ K), QuasiIso π ∧ P.IsKFlat :=
  let ⟨P, π, hπ, hP, _⟩ := exists_quasiIso_isKFlat_flat_moduleCat K
  ⟨P, π, hπ, hP⟩

end CochainComplex
