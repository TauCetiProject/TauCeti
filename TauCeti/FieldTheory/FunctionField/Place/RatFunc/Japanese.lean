/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.RingTheory.Japanese
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.FieldTheory.FunctionField.AffineModel.Place
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.IntegralClosure.MvPolynomial

/-!
# The valuation rings of `k(x)` are Japanese

Every place `P` of the rational function field `k(x)` is the localization of a polynomial ring
at a prime: of `k[x]` at the prime of `P` when `P` is finite, and of `k[1/x]` at `(1/x)` when `P`
is the place at infinity. A polynomial ring in one variable over a field is Japanese, and so is
every localization of a Japanese domain. Hence the valuation ring `𝒪_P` is Japanese
(`TauCeti.Place.isJapanese_integers_ratFunc`): its integral closure in every finite extension of
`k(x)` is a finite `𝒪_P`-module, separable or not.

For the place at infinity this is the finiteness of the integral closure of
`𝒪_∞ = k[1/x]_{(1/x)}` in an algebraic function field `F / k(x)`, the ring of functions regular at
the poles of `x`. It is what makes the lattices of a divisor over `𝒪_∞` finitely generated.

## References

* Stacks Project, Tag 032G (localizations of Japanese domains) and Tag 032O (polynomial rings
  over Noetherian Japanese domains).
-/

public section

open Polynomial IsDedekindDomain

namespace TauCeti.Place

variable {k : Type*} [Field k]

/-- The valuation ring of the place at infinity of `k(x)` is Japanese: it is the localization of
`k[1/x]` at the prime `(1/x)`. -/
theorem isJapanese_integers_infty : Ring.IsJapanese (infty k).integers := by
  set y : RatFunc k := (RatFunc.X : RatFunc k)⁻¹
  have hy : Transcendental k y := RatFunc.transcendental_X.inv
  -- `A = k[1/x]` is a polynomial ring with fraction field `k(x)`
  let A := Algebra.adjoin k {y}
  have htop : (IntermediateField.adjoin k {y} : IntermediateField k (RatFunc k)) = ⊤ := by
    simp only [y, IntermediateField.adjoin_simple_inv, RatFunc.adjoin_X]
  have : IsFractionRing A (RatFunc k) :=
    IntermediateField.isFractionRing_algebra_adjoin_of_adjoin_eq_top htop
  let e : k[X] ≃ₐ[k] A := Polynomial.algEquivOfTranscendental k y hy
  have : Ring.IsJapanese A := e.toRingEquiv.isJapanese
  have : IsPrincipalIdealRing A := .of_surjective _ e.surjective
  -- `k[1/x]` is regular at infinity, and `𝒪_∞` is its localization at the centre of infinity
  have hR : ∀ r : A, algebraMap A (RatFunc k) r ∈ (infty k).integers := fun r ↦ by
    obtain ⟨r, hr⟩ := r
    induction hr using Algebra.adjoin_induction with
    | mem z hz =>
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact inv_X_mem_integers_infty
    | algebraMap c => exact (algebraMap k (infty k).integers c).property
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  let := (infty k).integersAlgebra hR
  have := (infty k).isScalarTower_integers hR
  have := (infty k).isLocalization_integers_center hR
  exact Ring.isJapanese_of_isLocalization ((infty k).center hR).asIdeal.primeCompl _

/-- **The valuation ring of every place of `k(x)` is Japanese**: its integral closure in every
finite extension of `k(x)` is a finite module. -/
instance isJapanese_integers_ratFunc (P : Place k (RatFunc k)) : Ring.IsJapanese P.integers := by
  rcases eq_infty_or_exists_eq_ofPrime P with rfl | ⟨p, rfl⟩
  · exact isJapanese_integers_infty
  · exact Ring.isJapanese_of_isLocalization p.asIdeal.primeCompl _

end TauCeti.Place
