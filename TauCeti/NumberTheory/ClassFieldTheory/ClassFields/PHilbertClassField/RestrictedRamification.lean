/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PHilbertClassField.Basic
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# The `p`-Hilbert class field and restricted ramification

The `p`-Hilbert class field `H` of a number field `K` is unramified over `K`. If `K` is an extension
of `F` unramified outside a set `S` of finite places, then so is `H`, and `H` lies in the maximal
extension of `F` unramified outside `S`. For example, the `p`-Hilbert class field of `ℚ(ζ_{p ^ n})`
lies in the maximal extension of `ℚ` unramified outside `p`.

## Main results

* `TauCeti.ClassFieldTheory.fieldRange_le_maxUnramifiedOutside_of_algEquiv_pHilbertClassField`:
  the inclusion of the `p`-Hilbert class field in the maximal extension unramified outside `S`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6.
-/

public section

open NumberField IsDedekindDomain TauCeti.RestrictedRamification

namespace TauCeti.ClassFieldTheory

variable {p : ℕ} {K : Type} [Field K] [NumberField K] {H : Type*} [Field H] [Algebra K H]
  (e : pHilbertClassField p K ≃ₐ[K] H) {F : Type*} [Field F] [Algebra F K] [Algebra F H]
  [IsScalarTower F K H]

include e in
/-- **The `p`-Hilbert class field and restricted ramification.** If `K/F` is unramified outside `S`,
then the `p`-Hilbert class field of `K` lies in the maximal extension of `F` unramified outside
`S`. -/
theorem fieldRange_le_maxUnramifiedOutside_of_algEquiv_pHilbertClassField
    {Ω : Type*} [Field Ω] [Algebra F Ω] [Algebra H Ω] [IsScalarTower F H Ω]
    {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal) :
    (IsScalarTower.toAlgHom F H Ω).fieldRange ≤ maxUnramifiedOutside F Ω S := by
  let f := IsScalarTower.toAlgHom F H Ω
  have : CharZero F := (algebraMap F K).charZero
  have : FiniteDimensional F K := .right ℚ F K
  have : FiniteDimensional K H := e.toLinearEquiv.finiteDimensional
  have : FiniteDimensional F H := .trans F K H
  have : FiniteDimensional F f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
  refine le_maxUnramifiedOutside fun v hv ↦
    ((RingOfIntegers.mapAlgEquiv f.equivFieldRange).isUnramifiedIn_iff v.asIdeal).1
      fun P _ hP ↦ ?_
  have := hS v hv (P.under (𝓞 K)) inferInstance ⟨hP.over.trans (Ideal.under_under P).symm⟩
  have := isUnramifiedAt_of_algEquiv_pHilbertClassField e P
  exact .comp (P.under (𝓞 K)) P

end TauCeti.ClassFieldTheory
