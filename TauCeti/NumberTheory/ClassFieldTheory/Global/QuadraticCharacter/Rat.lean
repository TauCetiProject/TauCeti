/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# The quadratic Hecke character over the rationals

For a quadratic field of discriminant `D`, the Artin sign on a uniformizer at a prime
`ℓ ∤ D` is the value of `TauCeti.Multiquadratic.fundamentalDiscriminantChar` at `ℓ`.
These prime values determine the finite-order Hecke character, since the primes outside
the support of a modulus generate its ray class group.

`quadraticHeckeCharacter_rat` identifies the Artin character with the image of the
discriminant character under `TauCeti.GlobalNumberFields.HeckeCharacter.ofDirichletCharacter`.
Its real component takes the value `sign D` at `-1`. Its conductor has finite part `(D)`
and contains the real place exactly when `D < 0`.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Example 3.11 (the conductor).
-/

public section

namespace TauCeti.ClassFieldTheory

open _root_.NumberField NumberField.QuadraticField IsDedekindDomain
open Algebra.IsQuadraticExtension Multiquadratic GlobalNumberFields
open GlobalNumberFields.HeckeCharacter

variable (E : Type) [Field E] [CharZero E] [Algebra.IsQuadraticExtension ℚ E]

/-- At a rational prime not dividing the discriminant, the quadratic idele class character
on any uniformizer equals the discriminant character at the prime. -/
theorem quadraticIdeleClassCharacter_rat_ofAdicCompletion_of_isUniformizer
    {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr E)
    {π : (v.adicCompletion ℚ)ˣ} (hπ : IsUniformizer (v.adicCompletion ℚ) π) :
    (quadraticIdeleClassCharacter ℚ E (IdeleClassGroup.ofAdicCompletion (𝓞 ℚ) ℚ v π) : ℤ) =
      fundamentalDiscriminantChar (discr E) (isFundamentalDiscr_discr E)
        (Ideal.absNorm v.asIdeal) := by
  let ℓ := Ideal.absNorm v.asIdeal
  have : Fact ℓ.Prime := ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal v⟩
  have hE := finrank_eq_two ℚ E
  have hχ := (fundamentalDiscriminantChar_discr_eq_zero_iff_dvd hE ℓ).not.mpr hv
  obtain ⟨Q, hQ, hQv⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  have hQℓ := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
  have hun := (isUnramifiedIn_iff_fundamentalDiscriminantChar_discr_ne_zero hE ℓ).mpr hχ
  have := (Ideal.isUnramifiedAt_ringOfIntegers_rat_iff Q).mpr (hun Q hQ hQℓ)
  rcases (fundamentalDiscriminantChar_isQuadratic (isFundamentalDiscr_discr E) ℓ).resolve_left hχ
    with h | h
  · rw [h, Units.val_eq_one,
      quadraticIdeleClassCharacter_ofAdicCompletion_eq_one_iff_of_isUniformizer E v Q hπ,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
    refine (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (Ideal.span {(ℓ : ℤ)}) Q ?_).2
    rw [RingOfIntegers.rank, hE]
    exact (fundamentalDiscriminantChar_discr_eq_one_iff hE ℓ).mp h
  · rw [h, Units.val_eq_neg_one,
      quadraticIdeleClassCharacter_ofAdicCompletion_eq_neg_one_iff_of_isUniformizer E v Q hπ,
      Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
    rw [← span_natCast_eq_of_fundamentalDiscriminantChar_discr_eq_neg_one hE ℓ Q h,
      inertiaDeg_span_natCast_of_fundamentalDiscriminantChar_discr_eq_neg_one hE ℓ h]

/-- The quadratic Hecke character over `ℚ` is the Hecke character attached to the
complex realization of the Dirichlet character of the field discriminant. -/
theorem quadraticHeckeCharacter_rat :
    quadraticHeckeCharacter ℚ E =
      ofDirichletCharacter (discr E).natAbs (Int.natAbs_ne_zero.mpr (discr_ne_zero E))
        (fundamentalDiscriminantCharCast ℂ (discr E) (isFundamentalDiscr_discr E)) := by
  let 𝔪 := ratModulus (discr E).natAbs (Int.natAbs_ne_zero.mpr (discr_ne_zero E))
  rw [ofDirichletCharacter_eq_ofRayClassCharacter]
  apply ContinuousMonoidHom.toMonoidHom_injective
  refine ideleClassGroup_hom_ext_of_isOpen_ker (𝔪 := 𝔪)
    (isOpen_ker_of_isFiniteOrder (isFiniteOrder_quadraticHeckeCharacter ℚ E))
    (isOpen_ker_ofRayClassCharacter _) fun v hv ↦ ?_
  obtain ⟨π, hπ⟩ := exists_isUniformizer (v.adicCompletion ℚ)
  refine ⟨π, hπ, ?_⟩
  simp only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]
  have hℓ : ¬ (Ideal.absNorm v.asIdeal : ℤ) ∣ discr E := by
    simpa only [𝔪, mem_support_rat_iff, absNorm_ratModulus_finitePart, Int.natCast_dvd] using hv
  rw [Units.ext_iff, ← finiteComponent_apply (ofRayClassCharacter _ _),
    finiteComponent_ofRayClassCharacter_of_isUniformizer _ hv hπ,
    onIdeals_ratDirichletEquiv_symm]
  simpa only [quadraticHeckeCharacter_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Int.coe_castRingHom, fundamentalDiscriminantCharCast_apply] using
    congrArg (Int.cast (R := ℂ))
      (quadraticIdeleClassCharacter_rat_ofAdicCompletion_of_isUniformizer E hℓ hπ)

/-- The real component of the quadratic Hecke character takes the sign of the field
discriminant at `-1`. -/
@[simp↓]
theorem coe_infiniteComponent_quadraticHeckeCharacter_rat_neg_one (w : InfinitePlace ℚ) :
    ((quadraticHeckeCharacter ℚ E).infiniteComponent w (-1) : ℂ) = (discr E).sign := by
  rw [quadraticHeckeCharacter_rat, coe_infiniteComponent_ofDirichletCharacter_neg_one,
    fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one]

/-- The finite part of the quadratic Hecke conductor over `ℚ` is the discriminant ideal. -/
@[simp↓]
theorem conductor_quadraticHeckeCharacter_rat_finitePart_eq_span :
    ((quadraticHeckeCharacter ℚ E).conductor
      (isFiniteOrder_quadraticHeckeCharacter ℚ E)).finitePart = Ideal.span {(discr E : 𝓞 ℚ)} := by
  simp only [quadraticHeckeCharacter_rat, conductor_ofDirichletCharacter_finitePart_eq_span,
    conductor_fundamentalDiscriminantCharCast, Ideal.span_singleton_intCast_eq_natAbs]

/-- The real place is absent from the quadratic Hecke conductor over `ℚ` exactly when the
field discriminant is positive. -/
@[simp]
theorem conductor_quadraticHeckeCharacter_rat_infinitePart_eq_empty_iff :
    ((quadraticHeckeCharacter ℚ E).conductor
      (isFiniteOrder_quadraticHeckeCharacter ℚ E)).infinitePart = ∅ ↔ 0 < discr E := by
  simp only [quadraticHeckeCharacter_rat, conductor_ofDirichletCharacter_infinitePart_eq_empty_iff,
    DirichletCharacter.Even, fundamentalDiscriminantCharCast_apply,
    fundamentalDiscriminantChar_neg_one, Int.cast_eq_one, Int.sign_eq_one_iff_pos]

end TauCeti.ClassFieldTheory
