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
trivial kernel on `Lˣ`. Specializing `TauCeti.regularFrobeniusOrbitEquiv` to the group isomorphism
`MulChar.thetaCharMulEquiv T hT : MulChar L ℂ ≃* Lˣ` identifies the Frobenius orbits of regular
characters of `L` over `k` with the monic irreducible polynomials `P ∈ k[X]` of degree `d` with
`P.coeff 0 ≠ 0`.

## Main definitions

* `MulChar.thetaCharRegularFrobeniusOrbitEquiv`: the bijection between monic irreducible
  polynomials `P ∈ k[X]` of degree `Module.finrank k L` with `P.coeff 0 ≠ 0` and Frobenius orbits
  of regular multiplicative characters of `L` over `k`, mediated by `T.thetaCharHom`.

## Main results

* `MulChar.isFrobeniusRegular_thetaCharHom_iff`: `T.thetaCharHom u` is regular for `L / k` iff
  `(minpoly k (u : L)).natDegree = Module.finrank k L`.
* `MulChar.isFrobeniusRegular_thetaCharHom_of_irreducible`: for an irreducible `P ∈ k[X]` of degree
  `Module.finrank k L` and root `u : Lˣ`, `T.thetaCharHom u` is regular for `L / k`.
* `MulChar.thetaCharRegularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero`,
  `MulChar.mem_thetaCharRegularFrobeniusOrbitEquiv_iff`,
  `MulChar.thetaCharRegularFrobeniusOrbitEquiv_symm_apply`: evaluation and membership
  characterization of `thetaCharRegularFrobeniusOrbitEquiv` and its inverse.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* New comparison results instantiating `TauCeti.regularFrobeniusOrbitEquiv` with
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

/-- When `T : MulChar K ℂ` has trivial kernel on `Lˣ`, `T.thetaCharHom u` is Frobenius-regular for
`L / k` if and only if `u : Lˣ` has degree `Module.finrank k L` over `k`. -/
theorem isFrobeniusRegular_thetaCharHom_iff
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) (u : Lˣ) :
    TauCeti.IsFrobeniusRegular k L (T.thetaCharHom u) ↔
      (minpoly k (u : L)).natDegree = Module.finrank k L :=
  TauCeti.IsFrobeniusRegular.map_iff k L (T.thetaCharHom_injective hT) u

/-- For an irreducible polynomial `P ∈ k[X]` of degree `Module.finrank k L` and a root `u : Lˣ` of
`P`, the character `T.thetaCharHom u` is Frobenius-regular for `L / k`. -/
theorem isFrobeniusRegular_thetaCharHom_of_irreducible
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {P : k[X]}
    (hirr : Irreducible P) (hdeg : P.natDegree = Module.finrank k L) {u : Lˣ}
    (hu : aeval (u : L) P = 0) :
    TauCeti.IsFrobeniusRegular k L (T.thetaCharHom u) :=
  TauCeti.IsFrobeniusRegular.of_irreducible_map k L (T.thetaCharHom_injective hT) hirr hdeg hu

/-- The bijection between monic irreducible polynomials `P ∈ k[X]` of degree `Module.finrank k L`
with `P.coeff 0 ≠ 0` and Frobenius orbits of regular multiplicative characters of `L` over `k`,
mediated by `T.thetaCharMulEquiv hT`. -/
noncomputable def thetaCharRegularFrobeniusOrbitEquiv
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) :
    {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0} ≃
      {O : Finset (MulChar L ℂ) //
        ∃ χ : MulChar L ℂ, TauCeti.IsFrobeniusRegular k L χ ∧
          O = TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ} :=
  TauCeti.regularFrobeniusOrbitEquiv k L (T.thetaCharMulEquiv hT)

/-- Evaluating `thetaCharRegularFrobeniusOrbitEquiv` on a polynomial `P` with any root `u : Lˣ`
gives the Frobenius orbit of `T.thetaCharHom u`. -/
theorem thetaCharRegularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1)
    (P : {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0})
    {u : Lˣ} (hu : aeval (u : L) P.val = 0) :
    (T.thetaCharRegularFrobeniusOrbitEquiv hT P).val =
      TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) (T.thetaCharHom u) := by
  simpa [thetaCharRegularFrobeniusOrbitEquiv] using
    TauCeti.regularFrobeniusOrbitEquiv_apply_of_aeval_eq_zero k L (T.thetaCharMulEquiv hT) P hu

/-- A character `ψ : MulChar L ℂ` lies in the Frobenius orbit attached to `P` by
`T.thetaCharRegularFrobeniusOrbitEquiv hT` if and only if `T.thetaCharMulEquiv hT ψ` is a root
of `P`. -/
@[simp]
theorem mem_thetaCharRegularFrobeniusOrbitEquiv_iff
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1)
    (P : {P : k[X] // P.Monic ∧ Irreducible P ∧ P.natDegree = Module.finrank k L ∧ P.coeff 0 ≠ 0})
    (ψ : MulChar L ℂ) :
    ψ ∈ (T.thetaCharRegularFrobeniusOrbitEquiv hT P).val ↔
      aeval (T.thetaCharMulEquiv hT ψ : L) P.val = 0 :=
  TauCeti.mem_regularFrobeniusOrbitEquiv_iff k L (T.thetaCharMulEquiv hT) P ψ

/-- Evaluating `(T.thetaCharRegularFrobeniusOrbitEquiv hT).symm` on the Frobenius orbit of a
regular character `χ` gives `minpoly k (T.thetaCharMulEquiv hT χ : L)`. -/
@[simp]
theorem thetaCharRegularFrobeniusOrbitEquiv_symm_apply
    (hT : ∀ x : Lˣ, T (algebraMap L K x) = 1 → x = 1) {χ : MulChar L ℂ}
    (hreg : TauCeti.IsFrobeniusRegular k L χ) :
    ((T.thetaCharRegularFrobeniusOrbitEquiv hT).symm
      ⟨TauCeti.frobeniusOrbit (Nat.card k) (Module.finrank k L) χ, ⟨χ, hreg, rfl⟩⟩).val =
      minpoly k (T.thetaCharMulEquiv hT χ : L) :=
  TauCeti.regularFrobeniusOrbitEquiv_symm_apply k L (T.thetaCharMulEquiv hT) hreg

end MulChar
