/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
import TauCeti.Algebra.Category.ModuleCat.Simple
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Projective.Cover
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.Jacobson.TNilpotent

/-!
# Detecting projective dimension by a single degree of Ext

Over a semiprimary ring every nonzero module has a simple quotient and every module
has a projective cover. Dimension shifting along these covers detects projective
dimension by Ext into simples, even for modules of infinite length. Essentiality
ensures that the shift works all the way down to degree zero.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti

universe t u v w

variable {R : Type u} [Ring R] [IsSemiprimaryRing R]

/-- Every nonzero module over a semiprimary ring has a simple quotient.
The radical quotient is nonzero by nilpotence and has a simple quotient by
semisimplicity. -/
theorem _root_.ModuleCat.exists_epi_simple_of_isSemiprimaryRing (M : ModuleCat.{v} R)
    (hM : ¬ IsZero M) : ∃ S : ModuleCat.{v} R, Simple S ∧ ∃ f : M ⟶ S, Epi f := by
  let N := Ring.jacobson R • (⊤ : Submodule R M)
  have := isSemisimpleModule_quotient_jacobson_smul_top R M
  have h : ¬ IsZero (ModuleCat.of R (M ⧸ N)) := by
    intro hz
    have hN : N = ⊤ := Submodule.Quotient.subsingleton_iff.mp
      (ModuleCat.isZero_iff_subsingleton.mp hz)
    have hs : IsSuperfluous N := isSuperfluous_smul_top_of_isNilpotent
      IsSemiprimaryRing.isNilpotent
    rw [hN] at hs
    exact hM (ModuleCat.isZero_iff_subsingleton.mpr
      ((Submodule.subsingleton_iff R).mp (isSuperfluous_top_iff.mp hs)))
  obtain ⟨S, hS, p, hp⟩ := ModuleCat.exists_epi_simple _ h
  let q : M ⟶ ModuleCat.of R (M ⧸ N) := ModuleCat.ofHom N.mkQ
  have : Epi q := (ModuleCat.epi_iff_surjective q).mpr N.mkQ_surjective
  exact ⟨S, hS, q ≫ p, inferInstance⟩

/-- A module over a semiprimary ring has projective dimension strictly less than
`n` if and only if all its degree-`n` extensions into labelled simples vanish. -/
theorem LabelledCovers.hasProjectiveDimensionLT_iff_ext_simple {I : Type w}
    (D : LabelledCovers.{u, v} R I) [Small.{v} R] [HasExt.{t} (ModuleCat.{v} R)]
    (M : ModuleCat.{v} R) (n : ℕ) :
    HasProjectiveDimensionLT M n ↔ ∀ i, ∀ x : Ext.{t} M (D.L i) n, x = 0 := by
  refine ⟨fun _ _ x ↦ x.eq_zero_of_hasProjectiveDimensionLT n le_rfl, ?_⟩
  induction n generalizing M with
  | zero =>
    intro h
    rw [hasProjectiveDimensionLT_zero_iff_isZero]
    by_contra hM
    obtain ⟨S, hS, p, hp⟩ := M.exists_epi_simple_of_isSemiprimaryRing hM
    obtain ⟨i, ⟨e⟩⟩ := D.complete S
    exact Simple.not_isZero (D.L i) (IsZero.of_epi_eq_zero (p ≫ e.hom)
      ((Ext.mk₀_eq_zero_iff _).mp (h i (Ext.mk₀ _))))
  | succ n ih =>
    intro h
    obtain ⟨P, π, hP, hπ⟩ := (hasProjectiveCover_iff M).mp
      ((hasProjectiveCover_iff_exists_isProjectiveCover M).mpr (exists_isProjectiveCover R M))
    have := hπ.epi
    have hs := kernelSequence_shortExact π
    refine hs.hasProjectiveDimensionLT_X₃ n (ih (kernel π) ?_)
      (inferInstanceAs (HasProjectiveDimensionLT P (n + 1)))
    intro i x
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hs (D.L i) x (add_comm 1 n) (h i _)
    -- In degree zero every map to a simple kills the kernel of the cover.
    -- In positive degrees the extension group from the projective already vanishes.
    dsimp only [ShortComplex.kernelSequence] at y hy
    rw [← hy]
    cases n with
    | zero =>
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective P (D.L i)).surjective y
      rw [Ext.mk₀_comp_mk₀, hπ.kernel_ι_comp_eq_zero_of_simple f, Ext.mk₀_zero]
    | succ n => rw [Ext.eq_zero_of_projective y, Ext.comp_zero]

end TauCeti
