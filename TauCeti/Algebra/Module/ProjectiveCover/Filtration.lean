/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Extensions
public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal

/-!
# Simple flags and support

The support condition tested by labelled projectives makes sense without a length
bound. A finite flag by the allowed simples imposes precisely the additional
condition of finite length. This lets one pass between support and presentations
specified by simple flags.

When the factors map to their labelled simples, a nonzero map from a covering
projective detects a surjection onto the corresponding simple if its label is
absent from the kernels.
-/

public section

open CategoryTheory CategoryTheory.Limits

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

/-- If the kernels over the labelled simples exclude `i`, a nonzero map from `D.P i`
to a filtered module forces the factor at `i` to surject onto its simple. -/
theorem epi_of_filteredBy_of_ne_zero {W : I → ModuleCat.{v} R} {s : Set I}
    {M : ModuleCat.{v} R} {i : I} (p : ∀ j, W j ⟶ D.L j)
    (hs : ∀ j ∈ s, D.supportedOn {i}ᶜ (ModuleCat.of R (LinearMap.ker (p j).hom)))
    (hf : filteredBy W s M) (u : D.P i ⟶ M) (hu : u ≠ 0) : Epi (p i) := by
  apply epi_of_ne_zero_to_simple
  intro hp
  refine hu (hf.hom_eq_zero_of_tgt ?_ u)
  intro X hX f
  obtain ⟨j, hj, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff W).mp hX
  have hz : (f ≫ e.hom) ≫ p j = 0 := by
    by_cases h : i = j
    · subst j
      rw [hp, comp_zero]
    exact (D.supportedOn_iff {j} _).mp ((D.supportedOn_simple_iff {j} j).mpr rfl) i h _
  obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' (ModuleCat.kernelIsLimit (p j)) (f ≫ e.hom) hz
  have hg0 : g = 0 := (D.supportedOn_iff _ _).mp (hs j hj) i (by simp) g
  apply (comp_eq_zero_iff_of_mono e.hom).mp
  rw [← hg, hg0, zero_comp]

/-- A finite flag by the simples labelled in `s` is equivalent to finite length
and support on `s`. -/
theorem filteredBy_iff_isFiniteLength_and_supportedOn (s : Set I) (M : ModuleCat.{v} R) :
    filteredBy D.L s M ↔ IsFiniteLength R M ∧ D.supportedOn s M := by
  constructor
  · intro h
    refine ⟨?_, (filteredBy_le_iff
      (L := D.L) (Q := D.supportedOn s) (s := s)).mpr
      (fun i hi ↦ (D.supportedOn_simple_iff s i).mpr hi) M h⟩
    refine (ModuleCat.isFiniteLength_iff M).mp
      ((filteredBy_le_iff (L := D.L) (Q := ModuleCat.isFiniteLength R) (s := s)).mpr
        (fun i _ ↦ ?_) M h)
    rw [ModuleCat.isFiniteLength_iff, ← Module.length_ne_top_iff, Module.length_eq_one]
    exact ENat.one_ne_top
  · rintro ⟨hf, hs⟩
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hf
    exact D.prop_of_supportedOn hs _ fun _ hi ↦ filteredBy_apply hi

end TauCeti.LabelledCovers
