/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import TauCeti.Algebra.Category.ModuleCat.LeftPerfect
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.ProjectiveCover

/-!
# Detecting projective dimension by a single degree of Ext

Over a left perfect ring every nonzero module has a simple quotient and every module
has a projective cover. Dimension shifting along these covers detects projective
dimension by Ext into simples, even for modules of infinite length. Essentiality
ensures that the shift works all the way down to degree zero.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti

universe t u v w

variable {R : Type u} [Ring R] [IsLeftPerfectRing R]

/-- A module over a left perfect ring has projective dimension strictly less than
`n` if and only if all its degree-`n` extensions into labelled simples vanish. -/
theorem LabelledCovers.hasProjectiveDimensionLT_iff_forall_ext_simple_eq_zero {I : Type w}
    (D : LabelledCovers.{u, v} R I) [Small.{v} R] [HasExt.{t} (ModuleCat.{v} R)]
    (M : ModuleCat.{v} R) (n : ℕ) :
    HasProjectiveDimensionLT M n ↔ ∀ i, ∀ x : Ext.{t} M (D.L i) n, x = 0 := by
  refine ⟨fun _ _ x ↦ x.eq_zero_of_hasProjectiveDimensionLT n le_rfl, ?_⟩
  induction n generalizing M with
  | zero =>
    intro h
    rw [hasProjectiveDimensionLT_zero_iff_isZero]
    by_contra hM
    obtain ⟨S, hS, p, hp⟩ := M.exists_epi_simple_of_isLeftPerfectRing hM
    obtain ⟨i, ⟨e⟩⟩ := D.complete S
    exact Simple.not_isZero (D.L i) (IsZero.of_epi_eq_zero (p ≫ e.hom)
      ((Ext.mk₀_eq_zero_iff _).mp (h i (Ext.mk₀ _))))
  | succ n ih =>
    intro h
    obtain ⟨P, π, hP, hπ⟩ := (hasProjectiveCover_iff M).mp
      ((hasProjectiveCover_iff_exists_isProjectiveCover M).mpr
        (IsLeftPerfectRing.exists_isProjectiveCover M))
    have := hπ.epi
    have hs := kernelSequence_shortExact π
    refine hs.hasProjectiveDimensionLT_X₃ n (ih (kernel π) ?_)
      (inferInstanceAs (HasProjectiveDimensionLT P (n + 1)))
    intro i x
    cases n with
    | zero =>
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (kernel π) (D.L i)).surjective x
      obtain ⟨g, hg⟩ := hs.exists_f_comp_eq_of_ext_eq_zero (h i) f
      exact (Ext.mk₀_eq_zero_iff _).mpr (hg.symm.trans (hπ.kernel_ι_comp_eq_zero_of_simple g))
    | succ n =>
      have : Projective (ShortComplex.kernelSequence π).X₂ := hP
      exact hs.ext_X₁_eq_zero_of_ext_X₃_eq_zero (h i) x

end TauCeti
