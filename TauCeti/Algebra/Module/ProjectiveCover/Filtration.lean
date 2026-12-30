/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import TauCeti.Algebra.Category.ModuleCat.Artinian
import TauCeti.Algebra.Category.ModuleCat.Noetherian
import TauCeti.CategoryTheory.Abelian.SerreClass.Noetherian
import TauCeti.CategoryTheory.Subobject.Simple

/-!
# Simple flags and support

The support condition tested by labelled projectives makes sense without a length
bound. A finite flag by the allowed simples imposes precisely the additional
condition of finite length. This lets one pass between support and presentations
specified by simple flags.
-/

public section

open CategoryTheory

namespace TauCeti.LabelledCovers

open ExactStructure

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

/-- A flag with labels in `s ⊆ t` has support in `t` if each allowed factor maps
to its labelled simple with kernel supported in `t`. The maps need not be surjective. -/
theorem filteredBy_le_supportedOn_of_ker {W : I → ModuleCat.{v} R} {s t : Set I}
    (hst : s ⊆ t) (h : ∀ j ∈ s, ∃ b : W j ⟶ D.L j,
      D.supportedOn t (ModuleCat.of R (LinearMap.ker b.hom))) :
    filteredBy W s ≤ D.supportedOn t := by
  refine filteredBy_le_iff.mpr ?_
  intro j hj
  obtain ⟨b, hb⟩ := h j hj
  apply (D.supportedOn t).prop_X₂_of_exact (ShortComplex.exact_kernel b)
  · exact (D.supportedOn t).prop_of_iso (ModuleCat.kernelIsoKer b).symm hb
  · exact (D.supportedOn_simple_iff t j).mpr (hst hj)

/-- A finite flag by the simples labelled in `s` is equivalent to finite length
and support on `s`. -/
theorem filteredBy_iff_isFiniteLength_and_supportedOn (s : Set I) (M : ModuleCat.{v} R) :
    filteredBy D.L s M ↔ IsFiniteLength R M ∧ D.supportedOn s M := by
  constructor
  · intro h
    refine ⟨?_, (filteredBy_le_iff
      (L := D.L) (Q := D.supportedOn s) (s := s)).mpr
      (fun i hi ↦ (D.supportedOn_simple_iff s i).mpr hi) M h⟩
    rw [isFiniteLength_iff_isNoetherian_isArtinian, ← ModuleCat.isNoetherianObject_iff,
      ← ModuleCat.isArtinianObject_iff]
    exact ⟨isNoetherianObject.is_of_prop <|
      (filteredBy_le_iff (L := D.L) (Q := isNoetherianObject) (s := s)).mpr
        (fun i _ ↦ (isNoetherianObject_of_simple (D.L i)).prop) M h,
      (filteredBy_le_iff (L := D.L) (Q := isArtinianObject) (s := s)).mpr
        (fun i _ ↦ (isArtinianObject_of_simple (D.L i)).prop) M h⟩
  · rintro ⟨hf, hs⟩
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hf
    exact D.prop_of_supportedOn hs _ fun _ hi ↦ filteredBy_apply hi

end TauCeti.LabelledCovers
