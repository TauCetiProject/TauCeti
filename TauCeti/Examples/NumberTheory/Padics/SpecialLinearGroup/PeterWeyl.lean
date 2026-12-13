/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Padics.SpecialLinearGroup.FirstCongruence
import TauCeti.NumberTheory.Padics.SpecialLinearGroup.PeterWeyl

/-!
# Regression example: the algebraic Peter–Weyl theorem on `G₁^m`

This example checks from a downstream module that, for every prime `p` (including `p = 2`) and
the product `G₁^m ≤ SL₂(ℤ_p)^m` of first congruence subgroups, there is a surjective
`ℚ_p`-algebra map `ℚ_p ⊗ ℤ_p[[G₁^m]] → End(⨂ᵢ Sym^{kᵢ}(ℚ_p²))` through which each group element
acts by the algebraic representation.
-/

open Matrix TauCeti
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]

example (m : ℕ) (k : Fin m → ℕ) :
    ∃ Φ : ℚ_[p] ⊗[ℤ_[p]] completedGroupAlgebra ℤ_[p] (firstCongruenceProduct (Fin 2) p (Fin m))
        →ₐ[ℚ_[p]] Module.End ℚ_[p] (⨂[ℚ_[p]] i, Sym[ℚ_[p]]^(k i)(Fin 2 → ℚ_[p])),
      (∀ h, Φ (1 ⊗ₜ completedGroupAlgebra.of ℤ_[p] _ h) =
        PiTensorProduct.map fun i ↦ symPowerRep ℚ_[p] 2 (k i)
          (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (h.val i)))) ∧
      Function.Surjective Φ :=
  exists_surjective_algHom_end_symPower (isOpen_firstCongruenceProduct _ p _) k ℚ_[p]
