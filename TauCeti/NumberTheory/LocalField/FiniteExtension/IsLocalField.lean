/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic

/-!
# Finite extensions of local fields are local fields

A finite extension of a local field, archimedean or not, is a local field. This file is separate
from `TauCeti.NumberTheory.LocalField.FiniteExtension.Basic`, so that the theory of nonarchimedean
local fields does not import the analysis of `ℂ`.

## Main results

* `TauCeti.finiteExtension_isLocalField`: a finite extension of any local field is a local field.
-/

public section

namespace TauCeti

/-- **A finite extension of a local field is a local field.** In the nonarchimedean case this is
`TauCeti.finiteExtension_isNonarchimedeanLocalField`; a finite extension of a field isomorphic to
`ℝ` is isomorphic to `ℝ` or `ℂ`, and a finite extension of a field isomorphic to `ℂ` is
isomorphic to `ℂ`. -/
theorem finiteExtension_isLocalField {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (hK : IsLocalField K) : IsLocalField L := by
  rw [isLocalField_iff]
  rcases (isLocalField_iff K).1 hK with ⟨hval, htop, hloc⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · let := hval
    let := htop
    have := hloc
    exact Or.inl ⟨_, _, finiteExtension_isNonarchimedeanLocalField K L⟩
  · let : Algebra ℝ L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
    have : FiniteDimensional ℝ L :=
      Module.Finite.of_equiv_equiv e (RingEquiv.refl L)
        (by ext; simp [RingHom.algebraMap_toAlgebra])
    rcases Real.nonempty_algEquiv_or L with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · exact Or.inr (Or.inl ⟨φ.toRingEquiv⟩)
    · exact Or.inr (Or.inr ⟨φ.toRingEquiv⟩)
  · let : Algebra ℂ L := ((algebraMap K L).comp e.symm.toRingHom).toAlgebra
    have : FiniteDimensional ℂ L :=
      Module.Finite.of_equiv_equiv e (RingEquiv.refl L)
        (by ext; simp [RingHom.algebraMap_toAlgebra])
    exact Or.inr (Or.inr ⟨(RingEquiv.ofBijective (algebraMap ℂ L)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L))).symm⟩)

end TauCeti
