/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Length
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Copower
import TauCeti.Algebra.Category.ModuleCat.Copower
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic
import TauCeti.CategoryTheory.Abelian.Fitting
import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Semiperfect

/-!
# Copower flags on finite-length modules

For an arbitrary family of indecomposable left modules, allowing summands of infinite
direct sums as factors gives exactly the ordinary filtered objects among modules of
finite length. This includes all finitely generated modules over a left Artinian ring.

The family members need not have finite length. Each factor of the given flag has finite
length as a subquotient of the ambient module. Its inclusion into a direct sum uses only
finitely many copies, and the factor then decomposes as a finite sum of copies of the
corresponding indecomposable. Refining the flag gives ordinary factors.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

universe v w

/-- On a finite-length left module, a finite flag by summands of copowers of
indecomposables is equivalent to an ordinary flag by those indecomposables.
This works for any exact structure on the category of modules. The indexing types for the
copowers can lie in the same universe as the modules or in a smaller one. -/
theorem hasCopowerFlag_iff_of_isFiniteLength {R I : Type*} [Ring R]
    (E : ExactStructure (ModuleCat.{max v w} R)) {Θ : I → ModuleCat.{max v w} R}
    (hΘ : ∀ i, Indecomposable (Θ i)) {M : ModuleCat.{max v w} R} (hM : IsFiniteLength R M) :
    E.hasCopowerFlag.{v} Θ M ↔ E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure M := by
  refine ⟨fun h ↦ ?_, E.hasFiniteFlag_le_hasCopowerFlag Θ M⟩
  obtain ⟨n, ⟨F⟩⟩ := (E.prop_hasFiniteFlag_iff _ _).mp h
  refine F.hasFiniteFlag_of_factors fun j ↦ ?_
  obtain ⟨i, J, ⟨r⟩⟩ := retractsOfCopowers_iff.mp (F.factor j)
  have := (F.isDeflation j).epi
  have hstep := (ModuleCat.isFiniteLength R).prop_of_mono (F.filtration.ι.app j.succ)
    ((ModuleCat.isFiniteLength_iff M).mpr hM)
  have hpiece := IsFiniteLength.of_surjective ((ModuleCat.isFiniteLength_iff _).mp hstep)
    ((ModuleCat.epi_iff_surjective (F.π j)).mp inferInstance)
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hpiece
  have := isSemiperfectRing_end_of_length_ne_top (ModuleCat.length_ne_top (F.piece j))
  obtain ⟨m, ⟨e⟩⟩ := (hΘ i).additiveClosure_iff_exists_iso_biproduct.mp
    r.additiveClosure_of_finite
  exact (E.hasFiniteFlag _).prop_of_iso e.symm
    ((E.hasFiniteFlag _).prop_of_isColimit_cofan (biproduct.isColimit _)
      fun _ ↦ hasFiniteFlag.of_label E Θ i)

end TauCeti.ExactStructure
