/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.ComplexityClasses
public import TauCeti.Computability.SAT.Certificate
public import TauCeti.Computability.SAT.TableauReduction

/-!
# The Cook–Levin theorem

The verifier tableau gives a polynomial-time reduction from every binary language in NP to
CNF satisfiability. Together with the SAT certificate verifier, this proves NP-completeness.

The reduction follows the bounded verifier tableau in Arora and Barak,
*Computational Complexity: A Modern Approach* (2007 web draft), Theorem 2.10(1) and Lemma 2.12.
Here the tableau records Mathlib TM2 stacks and their finite local transitions. The SAT verifier
reads binary variable names directly and lists the true variables in its certificate.
-/

public section

namespace TauCeti.Propositional

open TauCeti.Computability

/-- CNF satisfiability under the canonical binary encoding belongs to NP. -/
theorem satLang_inNP : Computability.InNP satLang := by
  let R : Language Bool := {bits | CNFCertificateVerifier.checkPair bits = true}
  have mem_R (bits) : bits ∈ R ↔ CNFCertificateVerifier.checkPair bits = true := Iff.rfl
  refine inNP_iff.mpr ⟨R, ?_, Polynomial.X, fun x => ?_⟩
  · refine inP_iff.mpr ⟨_, CNFCertificateVerifier.isPolyTime_checkPair, fun bits => ?_⟩
    rw [mem_R]
    cases CNFCertificateVerifier.checkPair bits <;> decide
  · simpa only [mem_R, Polynomial.eval_X] using mem_satLang_iff_exists_certificate x

/-- The Cook–Levin theorem: every language in NP reduces to CNF satisfiability. -/
theorem polyTimeReducible_satLang_of_inNP {L : Language Bool} (hL : InNP L) :
    PolyTimeReducible L satLang := by
  obtain ⟨R, hR, p, hL⟩ := inNP_iff.mp hL
  obtain ⟨f, hf, hR⟩ := inP_iff.mp hR
  obtain ⟨m⟩ := isPolyTime_iff.mp hf
  exact polyTimeReducible_iff.mpr ⟨verifierSATCode m p, isPolyTime_verifierSATCode m p, fun x => by
    simpa only [verifierSATCode_mem_satLang_iff, ← hR] using hL x⟩

/-- The canonical satisfiability language is NP-hard. -/
theorem satLang_npHard : NPHard satLang :=
  npHard_iff.mpr (fun _ => polyTimeReducible_satLang_of_inNP)

/-- CNF satisfiability under the canonical binary encoding is NP-complete. -/
theorem satLang_npComplete : NPComplete satLang :=
  npComplete_iff.mpr ⟨satLang_inNP, satLang_npHard⟩

end TauCeti.Propositional
