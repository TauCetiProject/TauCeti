/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.FrobeniusCoset.Splitting
public import TauCeti.NumberTheory.FrobeniusRiesz.AdmissiblePair
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.NumberTheory.DirichletCharacter.Primitive

/-!
# Split ramification on a cyclic host

The quadratic character detects the whole inertia at the exceptional prime if all the other
characters defining the cyclotomic quotient are unramified there. At every other ramified prime,
a split prime of the quadratic subfield contributes no Frobenius elements off the quadratic
kernel. This supplies the local hypotheses for the prime-power decomposition of the restricted
Riesz sum.

The split-inertia conditions are those in Levent Alpöge's `Deduction.CH.HostFactsS` in
`Development/AutomorphicArithmetic/DedekindLFunctions/SplitInertia.lean` of the
[published formalization](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005).
-/

public section

open DirichletCharacter

namespace TauCeti.IsAdmissibleAuxiliaryPair

open Multiquadratic

variable {B : ℝ} {a q d : ℕ}

/-- The discriminant `-d` of the quadratic subfield specified by an admissible pair is
fundamental. -/
theorem isFundamentalDiscr_neg (h : IsAdmissibleAuxiliaryPair B a q d) :
    Int.IsFundamentalDiscr (-(d : ℤ)) := by
  have hmod := h.d_mod_eight
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  rw [← oddPrimeDiscriminant_of_mod_four_eq_three (by omega : d % 4 = 3)]
  exact (isPrimeDiscriminant_oddPrimeDiscriminant h.d_prime hodd).isFundamentalDiscr

/-- The cyclotomic split-ramification conditions for an admissible pair. Away from `d`, every
prime factor of the ambient level is `2`, the first auxiliary prime `q`, or a prime at most `B`.
The pullback of `χ` is the quadratic character of discriminant `-d`. The kernel inclusion holds
when the quotient is cut out by this character and characters of level prime to `d`. Then the
inertia at `d` has exactly two elements, and at every other ramified prime both inertia and the
first Frobenius coset lie in the quadratic kernel. -/
theorem cyclotomic_split_ramification (h : IsAdmissibleAuxiliaryPair B a q d)
    {N : ℕ} [NeZero N] {G : Type*} [Group G]
    (f : (ZMod N)ˣ →* G) (χ : G →* ℤˣ)
    (hdN : d ∣ N)
    (hpull : MulChar.ofUnitHom (χ.comp f) =
      (fundamentalDiscriminantChar _ h.isFundamentalDiscr_neg).changeLevel (by simpa using hdN))
    (hker : (ZMod.unitsMap (Nat.ordCompl_dvd N d)).ker ⊓ (χ.comp f).ker ≤ f.ker)
    (hN : ∀ p : ℕ, p.Prime → p ∣ N → p ≠ d → p = 2 ∨ p = q ∨ (p : ℝ) ≤ B) :
    χ * χ = 1 ∧
      (∃ σ : G, (f.cyclotomicInertia d : Set G) = {1, σ} ∧ χ σ ≠ 1) ∧
      ∀ {p} (hp : p.Prime), p ≠ d → f.cyclotomicInertia p ≠ ⊥ →
        ∀ g ∈ f.frobeniusCoset hp 1, f.cyclotomicInertia p ≤ χ.ker ∧ χ g = 1 := by
  have hψ := isPrimitive_fundamentalDiscriminantChar h.isFundamentalDiscr_neg
  have hχ : χ * χ = 1 := MonoidHom.ext fun g ↦ Int.units_mul_self (χ g)
  refine ⟨hχ, ?_, ?_⟩
  · have hdcond : d ∣ conductor (MulChar.ofUnitHom (χ.comp f)) := by
      rw [hpull, conductor_changeLevel, (isPrimitive_def _).mp hψ]
      simp
    obtain ⟨σ, hσ, -, hσne⟩ := f.exists_coe_cyclotomicInertia_eq_pair χ h.d_prime hχ hdcond hker
    exact ⟨σ, hσ, hσne⟩
  · intro p hp hpd hI g hg
    have hpN : p ∣ N := not_not.mp (hI ∘ f.cyclotomicInertia_eq_bot_of_not_dvd)
    have hs : kroneckerSym (-(d : ℤ)) (p : ℤ) = 1 := by
      rcases hN p hp hpN hpd with rfl | hsmall
      · have hd := h.d_mod_eight
        have hmod : (-(d : ℤ)) % 8 = 1 := by omega
        rw [Nat.cast_ofNat, kroneckerSym_two_right, ZMod.χ₈_int_mod_eight, hmod]
        decide
      · exact h.kroneckerSym_eq_one hp hsmall
    apply f.cyclotomicInertia_le_ker_and_apply_eq_one_of_primitiveCharacter_apply_eq_one χ hp hg
    rw [← Int.cast_natCast, ← hψ.apply_intCast_eq_primitiveCharacter_of_changeLevel_eq
      (by simpa using hdN) hpull.symm, fundamentalDiscriminantChar_intCast]
    exact hs

end TauCeti.IsAdmissibleAuxiliaryPair
