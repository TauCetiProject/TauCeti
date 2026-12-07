/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.FrobeniusOrbit
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv

/-!
# Regular theta-characters and monic irreducible polynomials over finite fields

Let `k` be a finite field, `L` a finite field extension of `k` of degree `d = Module.finrank k L`,
`K` a nontrivial commutative `L`-algebra, and `T : MulChar K ℂ` a multiplicative character with
trivial kernel on `Lˣ`. Specializing the general correspondence `MulChar.regularFrobeniusOrbitEquiv`
to the group isomorphism `MulChar.thetaCharMulEquiv T hT : MulChar L ℂ ≃* Lˣ` identifies the
Frobenius orbits of regular characters of `L` over `k` with the monic irreducible polynomials
`P ∈ k[X]` of degree `d` with `P.coeff 0 ≠ 0`.

## Main definitions

* `MulChar.thetaCharRegularFrobeniusOrbitEquiv`: the bijection between monic irreducible
  polynomials `P ∈ k[X]` of degree `Module.finrank k L` with `P.coeff 0 ≠ 0` and Frobenius orbits
  of regular multiplicative characters of `L` over `k`, mediated by `T.thetaCharHom`.

## Main results

* `MulChar.isFrobeniusRegular_thetaCharHom_iff`: `T.thetaCharHom u` is regular over `k` iff
  `(minpoly k (u : L)).natDegree = Module.finrank k L`.
* `MulChar.isFrobeniusRegular_thetaCharHom_of_irreducible`: for an irreducible `P ∈ k[X]` of degree
  `Module.finrank k L` and root `u : Lˣ`, `T.thetaCharHom u` is regular over `k`.
* `MulChar.thetaCharRegularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero`,
  `MulChar.thetaCharRegularFrobeniusOrbitEquiv_symm_apply`: evaluation of
  `thetaCharRegularFrobeniusOrbitEquiv` and its inverse.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* New comparison results instantiating `MulChar.regularFrobeniusOrbitEquiv` with
  `MulChar.thetaCharHom` and `MulChar.thetaCharMulEquiv` from
  `TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv` (whose underlying `thetaChar` construction is
  adapted from `src/Lib/LocalGL/Green/TauFunctions.lean` in `grh-lean`,
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace MulChar

variable {k L K : Type*} [Field k] [Finite k] [Field L] [Finite L] [Algebra k L]
  [CommRing K] [Nontrivial K] [Algebra L K] (T : MulChar K ℂ)

/-- When `T : MulChar K ℂ` has trivial kernel on `Lˣ`, `T.thetaCharHom u` is regular over `k` if
and only if `u : Lˣ` has degree `Module.finrank k L` over `k`. -/
theorem isFrobeniusRegular_thetaCharHom_iff
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) (u : Lˣ) :
    IsFrobeniusRegular k (T.thetaCharHom u) ↔
      (minpoly k (u : L)).natDegree = Module.finrank k L :=
  isFrobeniusRegular_map_iff k (T.thetaCharHom_injective hT) u

/-- For an irreducible polynomial `P ∈ k[X]` of degree `Module.finrank k L` and a root `u : Lˣ` of
`P`, the character `T.thetaCharHom u` is regular over `k`. -/
theorem isFrobeniusRegular_thetaCharHom_of_irreducible
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {P : k[X]}
    (hirr : Irreducible P) (hdeg : P.natDegree = Module.finrank k L) {u : Lˣ}
    (hu : aeval (u : L) P = 0) :
    IsFrobeniusRegular k (T.thetaCharHom u) :=
  isFrobeniusRegular_map_of_irreducible k (T.thetaCharHom_injective hT) hirr hdeg hu

/-- The bijection between monic irreducible polynomials `P ∈ k[X]` of degree `Module.finrank k L`
with `P.coeff 0 ≠ 0` and Frobenius orbits of regular multiplicative characters of `L` over `k`,
mediated by `T.thetaCharMulEquiv hT`. -/
noncomputable def thetaCharRegularFrobeniusOrbitEquiv
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) :
    {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0} ≃
      {O : Finset (MulChar L ℂ) //
        ∃ χ : MulChar L ℂ, IsFrobeniusRegular k χ ∧
          O = TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ} :=
  regularFrobeniusOrbitEquiv k (T.thetaCharMulEquiv hT)

/-- Evaluating `thetaCharRegularFrobeniusOrbitEquiv` on a polynomial `P` with any root `u : Lˣ`
gives the Frobenius orbit of `T.thetaCharHom u`. -/
theorem thetaCharRegularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1)
    (P : {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0})
    {u : Lˣ} (hu : aeval (u : L) P.val = 0) :
    (T.thetaCharRegularFrobeniusOrbitEquiv hT P).val =
      TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) (T.thetaCharHom u) := by
  simpa [thetaCharRegularFrobeniusOrbitEquiv] using
    regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero k (T.thetaCharMulEquiv hT) P hu

/-- Evaluating `(T.thetaCharRegularFrobeniusOrbitEquiv hT).symm` on the Frobenius orbit of a
regular character `χ` gives `minpoly k (T.thetaCharMulEquiv hT χ : L)`. -/
@[simp]
theorem thetaCharRegularFrobeniusOrbitEquiv_symm_apply
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {χ : MulChar L ℂ}
    (hreg : IsFrobeniusRegular k χ) :
    ((T.thetaCharRegularFrobeniusOrbitEquiv hT).symm
      ⟨TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ, ⟨χ, hreg, rfl⟩⟩).val =
      minpoly k (T.thetaCharMulEquiv hT χ : L) :=
  regularFrobeniusOrbitEquiv_symm_apply k (T.thetaCharMulEquiv hT) hreg

end MulChar
