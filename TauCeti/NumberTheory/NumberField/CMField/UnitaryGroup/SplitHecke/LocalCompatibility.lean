/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.LocalConditions
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic

/-!
# Local conditions on Galois representations attached to unitary eigenforms

Let `E` be a CM field, `ℓ` a prime and `ι : ℂ ≃+* ℚ_ℓᵃˡᵍ`, and let `φ` be a vector of a complex
representation of the finite adelic unitary group `G_f` of rank `n`, for instance an algebraic
modular form. This file defines when an `ℓ`-adic representation of `Gal(Eᵃˡᵍ/E)` is compatible with
`φ` at a place `A` of `Eᵃˡᵍ` over a finite place `w` of `E` (`TauCeti.GaloisRep.IsCompatibleAt`): it
is good at `A` (unramified, or `B_max`-admissible above `ℓ`), has given Hodge–Tate jumps, and, if
`w` is split, the Hecke polynomial of `φ` at `w` kills every geometric Frobenius element. Above `ℓ`
the last condition is one on the linear Frobenius of the periods
(`TauCeti.GaloisRep.PolyKillsAt`). Away from `ℓ` the conditions are the classical ones: inertia acts
trivially, and Frobenius is a root of the Hecke polynomial.

## Main definitions

* `TauCeti.GaloisRep.IsCompatibleAt ι ρ φ J w r A`: the local conditions on `r` at `A` over `w`.

## Main results

* `TauCeti.GaloisRep.IsCompatibleAt.apply_eq_one`: away from `ℓ`, inertia acts trivially.
* `TauCeti.GaloisRep.IsCompatibleAt.aeval_eq_zero`: away from `ℓ`, the Hecke polynomial annihilates
  the action of every geometric Frobenius element.

## References

Adapted from `New.GaloisRep.IsCompatibleAt` in
`src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField IsDedekindDomain Polynomial TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.GaloisRep

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {W : Type*} [AddCommMonoid W] [Module ℂ W] {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)

/-- The **local conditions** at a place `A` of `Ω = Eᵃˡᵍ` over `w`, for a vector `φ` of `ρ`,
multisets of jumps `J` and a representation `r` of `Gal(Ω/E)`: `r` is good at `A`, has the jumps
`J` at `A`, and, if `w` is split and `φ` has Hecke polynomial `Q` at `w`, `ι Q` kills `r` at
every geometric Frobenius element `s` at `A`. -/
def IsCompatibleAt (ρ : Representation ℂ (finiteAdelicUnitaryGroup E (Fin n)) W) (φ : W)
    (J : (E →+* ℂ) → Multiset ℤ) (w : HeightOneSpectrum (𝓞 E))
    (r : Representation (PadicAlgCl ℓ) (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
      (Fin n → PadicAlgCl ℓ))
    (A : ValuationSubring (AlgebraicClosure E)) : Prop :=
  IsGoodAt E r A ∧ HasJumpsAt E r A ι J ∧
    ∀ (hw : w.conjPlace ≠ w) (Q : ℂ[X]), ρ.HasSplitHeckePolynomialAt w hw φ Q →
      ∀ s : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E,
        A.IsFrob (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (Nat.card (𝓞 E ⧸ w.asIdeal)) s⁻¹ →
          PolyKillsAt E r A s (Q.map ι.toRingHom)

/-- Restate the good, jump and polynomial clauses of local compatibility. -/
theorem isCompatibleAt_iff (ρ : Representation ℂ (finiteAdelicUnitaryGroup E (Fin n)) W) (φ : W)
    (J : (E →+* ℂ) → Multiset ℤ) (w : HeightOneSpectrum (𝓞 E))
    (r : Representation (PadicAlgCl ℓ) (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
      (Fin n → PadicAlgCl ℓ))
    (A : ValuationSubring (AlgebraicClosure E)) :
    IsCompatibleAt ι ρ φ J w r A ↔
  IsGoodAt E r A ∧ HasJumpsAt E r A ι J ∧
    ∀ (hw : w.conjPlace ≠ w) (Q : ℂ[X]), ρ.HasSplitHeckePolynomialAt w hw φ Q →
      ∀ s : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E,
        A.IsFrob (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (Nat.card (𝓞 E ⧸ w.asIdeal)) s⁻¹ →
          PolyKillsAt E r A s (Q.map ι.toRingHom) :=
  Iff.rfl

section Consequences

variable {ι} {ρ : Representation ℂ (finiteAdelicUnitaryGroup E (Fin n)) W} {φ : W}
  {J : (E →+* ℂ) → Multiset ℤ} {w : HeightOneSpectrum (𝓞 E)}
  {r : Representation (PadicAlgCl ℓ) (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
    (Fin n → PadicAlgCl ℓ)}
  {A : ValuationSubring (AlgebraicClosure E)}

/-- Local compatibility implies good reduction. -/
theorem IsCompatibleAt.isGoodAt (h : IsCompatibleAt ι ρ φ J w r A) : IsGoodAt E r A :=
  h.1

/-- Local compatibility gives the specified Hodge–Tate jumps. -/
theorem IsCompatibleAt.hasJumpsAt (h : IsCompatibleAt ι ρ φ J w r A) :
    HasJumpsAt E r A ι J :=
  h.2.1

/-- Local compatibility gives the split Hecke polynomial at each geometric Frobenius. -/
theorem IsCompatibleAt.polyKillsAt (h : IsCompatibleAt ι ρ φ J w r A)
    (hw : w.conjPlace ≠ w) {Q : ℂ[X]} (hQ : ρ.HasSplitHeckePolynomialAt w hw φ Q)
    {s : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hs : A.IsFrob (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
      (Nat.card (𝓞 E ⧸ w.asIdeal)) s⁻¹) : PolyKillsAt E r A s (Q.map ι.toRingHom) :=
  h.2.2 hw Q hQ s hs

/-- At a place away from `ℓ`, a representation satisfying the local conditions is unramified. -/
theorem IsCompatibleAt.apply_eq_one (h : IsCompatibleAt ι ρ φ J w r A)
    (hℓ : A.valuation (ℓ : AlgebraicClosure E) = 1)
    {s : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hs : s ∈ A.inertiaGroup (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)) : r s = 1 :=
  (isGoodAt_iff_of_valuation_eq_one hℓ).1 h.isGoodAt s hs

/-- At a place away from `ℓ` over a split place `w` where `φ` has Hecke polynomial `Q`, a
representation satisfying the local conditions sends every geometric Frobenius element to a root
of `ι Q`. -/
theorem IsCompatibleAt.aeval_eq_zero (h : IsCompatibleAt ι ρ φ J w r A)
    (hℓ : A.valuation (ℓ : AlgebraicClosure E) = 1) (hw : w.conjPlace ≠ w) {Q : ℂ[X]}
    (hQ : ρ.HasSplitHeckePolynomialAt w hw φ Q) {s : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hs : A.IsFrob (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E)
      (Nat.card (𝓞 E ⧸ w.asIdeal)) s⁻¹) :
    aeval (r s) (Q.map ι.toRingHom) = 0 :=
  (polyKillsAt_iff_of_valuation_eq_one hℓ).1 (h.polyKillsAt hw hQ hs)

end Consequences

end TauCeti.GaloisRep
