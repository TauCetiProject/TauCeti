/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.RingTheory.Length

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

/-- A finite flag by the simples labelled in `s` is equivalent to finite length
and support on `s`. -/
theorem filteredBy_iff_isFiniteLength_and_supportedOn (s : Set I) (M : ModuleCat.{v} R) :
    filteredBy D.L s M ↔ IsFiniteLength R M ∧ D.supportedOn s M := by
  constructor
  · intro h
    refine ⟨?_, (filteredBy_le_iff
      (L := D.L) (Q := D.supportedOn s) (s := s)).mpr
      (fun i hi ↦ (D.supportedOn_simple_iff s i).mpr hi) M h⟩
    rw [← Module.length_ne_top_iff]
    refine h.induction_on (motive := fun X : ModuleCat.{v} R ↦ Module.length R X ≠ ⊤) ?_ ?_
    · intro X hX
      rw [Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hX)]
      exact ENat.zero_ne_top
    intro S hS h₁ h₃
    obtain ⟨i, -, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff D.L).mp h₃
    have hs := (abelian_conflation S).mp hS
    refine length_ne_top_of_exact (f := S.f.hom) (g := S.g.hom)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hs.exact) h₁ ?_
    rw [e.toLinearEquiv.length_eq, Module.length_eq_one]
    exact ENat.one_ne_top
  · rintro ⟨hf, hs⟩
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hf
    exact D.prop_of_supportedOn hs _ fun _ hi ↦ filteredBy_apply hi

end TauCeti.LabelledCovers
