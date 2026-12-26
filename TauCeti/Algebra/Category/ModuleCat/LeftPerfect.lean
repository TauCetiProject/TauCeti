/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Simple
public import TauCeti.RingTheory.Jacobson.LeftPerfect
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Simple quotients over left perfect rings

The radical quotient of a nonzero module is nonzero by left T-nilpotence
and semisimple by semilocality. No finite generation assumption is needed.
-/

public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti

universe u v

/-- Every nonzero module over a left perfect ring admits an epimorphism to a simple module. -/
theorem exists_epi_simple_of_isLeftPerfectRing {R : Type u} [Ring R] [IsLeftPerfectRing R]
    (M : ModuleCat.{v} R) (hM : ¬ IsZero M) :
    ∃ S : ModuleCat.{v} R, Simple S ∧ ∃ f : M ⟶ S, Epi f := by
  let N := Ring.jacobson R • (⊤ : Submodule R M)
  have := isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) M
  have h : ¬ IsZero (ModuleCat.of R (M ⧸ N)) := by
    intro hz
    have hN : N = ⊤ := Submodule.Quotient.subsingleton_iff.mp
      (ModuleCat.isZero_iff_subsingleton.mp hz)
    exact hM (ModuleCat.isZero_iff_subsingleton.mpr
      (IsLeftPerfectRing.isLeftTNilpotent.subsingleton_of_smul_top_eq_top hN))
  obtain ⟨S, hS, p, hp⟩ := ModuleCat.exists_epi_simple _ h
  have := ModuleCat.epi_as_hom''_mkQ N
  exact ⟨S, hS, ModuleCat.ofHom N.mkQ ≫ p, inferInstance⟩

end ModuleCat
