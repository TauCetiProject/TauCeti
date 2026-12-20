/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.NumberTheory.Padics.UnitsCharacter
public import TauCeti.RepresentationTheory.Smooth.Induction.KlingenLevel
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Klingen invariants of unramified principal series of `GSp₄(ℚ_p)` and `GL₂(ℚ_p)`

Let `a_j` be nonzero complex numbers, one for each diagonal entry of a matrix in `GSp(l ⊕ l, ℚ_p)`.
The character `b ↦ ∏ j, a_j ^ v(b_jj)` of the Borel subgroup is unramified.

* For `GSp₄(ℚ_p)`, the Borel subgroup and the Klingen parahoric subgroup have `4` double cosets, and
  the Klingen invariants of the smooth induction of the character have dimension `4`.
* For `l` with one element, `GSp(l ⊕ l, ℚ_p)` is `GL₂(ℚ_p)` and the Klingen parahoric subgroup is
  the Iwahori subgroup of the matrices that are upper triangular modulo `p`. The invariants have
  dimension `2`.
-/

public section

open Module Representation

namespace TauCeti.Examples.KlingenLevel

open GSp

variable {p : ℕ} [Fact p.Prime]

/-- The character `t ↦ ∏ j, a j ^ v(t j)` of `ι → ℚ_pˣ`. -/
noncomputable def unramifiedTorusCharacter {ι : Type*} [Fintype ι] (a : ι → ℂˣ) :
    (ι → ℚ_[p]ˣ) →* ℂˣ :=
  ∏ j, (unramifiedCharacter ℚ_[p] (a j)).toMonoidHom.comp (Pi.evalMonoidHom _ j)

/-- The character `t ↦ ∏ j, a j ^ v(t j)` is trivial on `ι → ℤ_pˣ`. -/
theorem unramifiedTorusCharacter_unitsMap {ι : Type*} [Fintype ι] (a : ι → ℂˣ) (u : ι → ℤ_[p]ˣ) :
    unramifiedTorusCharacter (p := p) a (fun j ↦ Units.map (algebraMap ℤ_[p] ℚ_[p]) (u j)) = 1 := by
  have h (v : ℤ_[p]ˣ) : Units.map (algebraMap ℤ_[p] ℚ_[p]) v = padicIntUnitsInclusion p v :=
    Units.ext (by simp)
  simp [unramifiedTorusCharacter, MonoidHom.finsetProd_apply, h,
    -unramifiedCharacter_apply, unramifiedCharacter_padicIntUnitsInclusion]

/-- The Borel subgroup and the Klingen parahoric subgroup of `GSp₄(ℚ_p)` have `4` double cosets. -/
example : Nat.card (DoubleCoset.Quotient (borel (Fin 2) ℚ_[p] : Set (GSp (Fin 2) ℚ_[p]))
    ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
      (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p])))) = 4 := by
  rw [natCard_doubleCosetQuotient_borel_map_klingenLevel, Fintype.card_fin]

/-- The Klingen invariants of an unramified principal series of `GSp₄(ℚ_p)` have dimension `4`. -/
example (a : Fin 2 ⊕ Fin 2 → ℂˣ) :
    let σ := ofLinearCharacter ((unramifiedTorusCharacter a).comp (borelDiag (Fin 2) ℚ_[p]))
    finrank ℂ (invariants (V := (σ.coind (borel (Fin 2) ℚ_[p]).subtype).smoothVectors.toSubmodule)
      ((σ.coind (borel (Fin 2) ℚ_[p]).subtype).smoothVectors.toRepresentation.comp
        ((klingenLevel (Fin 2) (PadicInt.toZMod (p := p)) 0).map
          (map (Fin 2) (algebraMap ℤ_[p] ℚ_[p]))).subtype)) = 4 :=
  finrank_invariants_smoothVectors_coind_borelDiag_klingenLevel_toZMod
    (unramifiedTorusCharacter_unitsMap a) 0

/-- The Iwahori invariants of an unramified principal series of `GL₂(ℚ_p)` have dimension `2`. -/
example (a : Fin 1 ⊕ Fin 1 → ℂˣ) :
    let σ := ofLinearCharacter ((unramifiedTorusCharacter a).comp (borelDiag (Fin 1) ℚ_[p]))
    finrank ℂ (invariants (V := (σ.coind (borel (Fin 1) ℚ_[p]).subtype).smoothVectors.toSubmodule)
      ((σ.coind (borel (Fin 1) ℚ_[p]).subtype).smoothVectors.toRepresentation.comp
        ((klingenLevel (Fin 1) (PadicInt.toZMod (p := p)) 0).map
          (map (Fin 1) (algebraMap ℤ_[p] ℚ_[p]))).subtype)) = 2 :=
  finrank_invariants_smoothVectors_coind_borelDiag_klingenLevel_toZMod
    (unramifiedTorusCharacter_unitsMap a) 0

end TauCeti.Examples.KlingenLevel
