/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.NumberTheory.ModularForms.Integral.Hecke.Basic
import TauCeti.NumberTheory.ModularForms.Integral.Span
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Subfield

/-!
# Checks for the weight-one lattice of forms integral at every cusp

Let `𝓞` be the ring of integers of `ℚ(ζ_N)` inside `ℂ`, and `L ⊆ M₁(Γ₁(N))` the forms whose
expansions at every cusp have coefficients in `𝓞`. Then `L` is a finite free `ℤ`-module, the cusp
forms in `L` span `S₁(Γ₁(N))` over `ℂ`, and `L` is stable under the diamond operators and under
`Tₚ` for primes `p ∤ N`: the lattice of Deligne–Serre's Proposition 2.7 in weight one.
-/

public section

open CongruenceSubgroup Matrix.SpecialLinearGroup HeckeRing.GL2

namespace TauCeti.Examples.IntegralSpan

/-- In weight one, the forms on `Γ₁(N)` whose expansions at every cusp have coefficients in the
ring of integers of `ℚ(ζ_N)` form a finite free `ℤ`-module, whose cusp forms span `S₁(Γ₁(N))` and
which is stable under the diamond operators and under `Tₚ` for every prime `p ∤ N`. -/
example (N : ℕ) [NeZero N] :
    Module.Finite ℤ (TauCeti.ModularForm.integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓
      (IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod N)}).toSubfield.toSubring)
      ((Gamma1 N).map (mapGL ℝ)) 1) ∧
    Module.Free ℤ (TauCeti.ModularForm.integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓
      (IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod N)}).toSubfield.toSubring)
      ((Gamma1 N).map (mapGL ℝ)) 1) ∧
    Submodule.span ℂ ((TauCeti.ModularForm.integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓
      (IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod N)}).toSubfield.toSubring)
      ((Gamma1 N).map (mapGL ℝ)) 1 : Set (ModularForm ((Gamma1 N).map (mapGL ℝ)) 1)) ∩
        ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) 1) =
      ModularForm.cuspFormSubmodule ((Gamma1 N).map (mapGL ℝ)) 1 ∧
    (∀ (d : (ZMod N)ˣ) f, f ∈ TauCeti.ModularForm.integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓
      (IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod N)}).toSubfield.toSubring)
      ((Gamma1 N).map (mapGL ℝ)) 1 →
      TauCeti.diamondOp 1 d f ∈ TauCeti.ModularForm.integralAtCusps
        ((integralClosure ℤ ℂ).toSubring ⊓
          (IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod N)}).toSubfield.toSubring)
        ((Gamma1 N).map (mapGL ℝ)) 1) ∧
    (∀ (p : ℕ) (hp : p.Prime), p.Coprime N → ∀ f,
      f ∈ TauCeti.ModularForm.integralAtCusps ((integralClosure ℤ ℂ).toSubring ⊓
        (IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod N)}).toSubfield.toSubring)
        ((Gamma1 N).map (mapGL ℝ)) 1 →
      heckeTNat 1 p (_hn := ⟨hp.ne_zero⟩) f ∈ TauCeti.ModularForm.integralAtCusps
        ((integralClosure ℤ ℂ).toSubring ⊓
          (IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod N)}).toSubfield.toSubring)
        ((Gamma1 N).map (mapGL ℝ)) 1) := by
  -- `ℚ(ζ_N)` is finite over `ℚ`, so its ring of integers is a finitely generated `ℤ`-module
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ZMod.stdAddChar (1 : ZMod N)}) :=
    IntermediateField.adjoin.finiteDimensional
      (((ZMod.isPrimitiveRoot_stdAddChar_one N).isIntegral (NeZero.pos N)).tower_top)
  exact ⟨inferInstance, inferInstance,
    TauCeti.ModularForm.span_integralAtCusps_inter_cuspFormSubmodule (Gamma_le_Gamma1 N)
      (IntermediateField.subset_adjoin ℚ _ rfl),
    fun d _ hf ↦ TauCeti.ModularForm.diamondOp_mem_integralAtCusps d hf,
    fun _ hp hpN _ hf ↦ TauCeti.ModularForm.heckeTNat_mem_integralAtCusps hp hpN le_rfl hf⟩

end TauCeti.Examples.IntegralSpan
