/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.NormNum
import TauCeti.Examples.RingTheory.BlochGroup.Exterior
import TauCeti.RingTheory.BlochGroup.FiveTermCertificate
public import TauCeti.RingTheory.BlochGroup.Exterior

/-!
# Checks for five-term certificates

The rational pair `(2, 3)` checks the order of the five arguments and the signs.
The symbol `[-1]` over the integers shows why a general ring map need not transport
a certificate on the unreduced presentation.
-/

namespace TauCeti.FiveTermCertificateChecks

open FiveTermCertificate FreeAddCommGroup

/-- The indicator of the pair `(2, 3)` certifies this exact free expression over the rationals. -/
example :
    Valid (A := ℚ) (Finsupp.single ⟨(2, 3), by rw [isFiveTermAdmissible_iff_ne]; norm_num⟩ 1, 0)
      (preBlochRawSymbol 2 - preBlochRawSymbol 3 + preBlochRawSymbol (3 / 2) -
        preBlochRawSymbol (3 / 4) + preBlochRawSymbol (1 / 2)) := by
  rw [valid_iff, eval_single_pair, one_smul, preBlochFiveTerm_def]
  norm_num [Ring.inverse_eq_inv]

/-- Integral certificates remain valid equalities after reduction, including at `n = 0`. -/
example {A : Type*} [CommRing A] {z : FreeAddCommGroup Aˣ} {c : FiveTermCertificate A}
    (h : c.Valid z) (n : ℕ) : ModN.mkQ n (preBloch.mk A z) = 0 := by
  rw [h.mk_eq_zero, map_zero]

/-- One is a free generator even though a certificate kills its class. -/
example {F : Type*} [Field F] :
    Valid (A := F) (0, Finsupp.single ⟨1, by simp⟩ 1) (of 1) ∧
      (of (1 : Fˣ) : FreeAddCommGroup Fˣ) ≠ 0 := by
  simp [valid_iff, of_ne_zero]

/-- The inversion symbol at two has nonzero exterior boundary. Its second summand
has diagonal boundary, so the first summand already has nonzero exterior boundary. -/
public theorem preBlochSymbol_two_notMem_exteriorBlochGroup_rat :
    preBlochSymbol (2 : ℚ) ∉ exteriorBlochGroup ℚ := by
  intro h
  apply ExteriorBlochGroupChecks.preBlochInvSymbol_two_notMem_exteriorBlochGroup_rat
  rw [preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv]
  refine add_mem h ?_
  rw [mem_exteriorBlochGroup, preBloch.boundary_preBlochSymbol_mk0 (by norm_num)
    (by norm_num)]
  have heq : Units.mk0 (1 - (2 : ℚ)⁻¹) (by norm_num) = Units.mk0 (2 : ℚ)⁻¹ (by norm_num) := by
    ext
    norm_num
  rw [heq, antisymSquare.toExterior_mk_self]

/-- No certificate can evaluate to `[2]` over the rationals. -/
example (c : FiveTermCertificate ℚ) : ¬c.Valid (preBlochRawSymbol 2) := by
  intro h
  apply preBlochSymbol_two_notMem_exteriorBlochGroup_rat
  rw [← preBloch.mk_preBlochRawSymbol, h.mk_eq_zero]
  exact zero_mem _

/-- The relation `[-1]` over the integers is lost on passing to the rationals. -/
example :
    (∃ c : FiveTermCertificate ℤ, c.Valid (preBlochRawSymbol (-1))) ∧
      ¬∃ d : FiveTermCertificate ℚ, d.Valid
        (FreeAddCommGroup.map (Units.map (Int.castRingHom ℚ : ℤ →* ℚ))
          (preBlochRawSymbol (-1))) := by
  constructor
  · have h : ¬IsUnit (1 - ((-1 : ℤˣ) : ℤ)) := by norm_num [Int.isUnit_iff]
    refine ⟨(0, Finsupp.single ⟨-1, h⟩ 1), ?_⟩
    rw [valid_iff, eval_single_killedUnit, one_smul, ← preBlochRawSymbol_coe]
    simp
  · rintro ⟨d, hd⟩
    have hz := hd.mk_eq_zero
    rw [map_preBlochRawSymbol _ isUnit_one.neg] at hz
    norm_num at hz
    have h := blochGroup_le_exteriorBlochGroup ℚ
      (preBlochSymbol_add_preBlochSymbol_one_sub_mem_blochGroup (2 : ℚ))
    norm_num [hz] at h
    exact preBlochSymbol_two_notMem_exteriorBlochGroup_rat (mem_exteriorBlochGroup.mpr h)

end TauCeti.FiveTermCertificateChecks
