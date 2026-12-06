/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.FrobeniusOrbit
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv

/-!
# Frobenius orbits of root-indexed multiplicative characters

Let `k` be a finite field with `q = Nat.card k` elements, `L` a finite field extension of `k`, `K`
a nontrivial commutative `L`-algebra, and `T : MulChar K ℂ` a multiplicative character. Through the
group homomorphism `MulChar.thetaCharHom T : Lˣ →* MulChar L ℂ` (which is injective — an
isomorphism, `MulChar.thetaCharMulEquiv` — when `T` has trivial kernel on `Lˣ`), every unit root
`x : Lˣ` of an irreducible polynomial `P ∈ k[X]` of degree `d` defines a multiplicative character
`T.thetaCharHom x` of `L`.

Specializing the general monoid-homomorphism results in `TauCeti.FieldTheory.Finite.FrobeniusOrbit`
to `T.thetaCharHom`, this file proves:

* `MulChar.thetaCharHom_pow_card_pow_injOn` and `MulChar.card_frobeniusOrbit_thetaCharHom`: the
  first `P.natDegree` Frobenius powers `(T.thetaCharHom x) ^ (q ^ i)` are pairwise distinct and
  form an orbit of cardinality `P.natDegree`. When `[L : k] = P.natDegree`, this says precisely
  that `θ_P := T.thetaCharHom x` is a regular character of `Lˣ`.
* `MulChar.frobeniusOrbit_thetaCharHom_eq_of_aeval_eq_zero`: the Frobenius orbit depends only on
  `P`, not on the choice of unit root `x : Lˣ`.
* `MulChar.disjoint_frobeniusOrbit_thetaCharHom`, `MulChar.eq_of_mem_frobeniusOrbit_thetaCharHom`,
  and `MulChar.eq_of_frobeniusOrbit_thetaCharHom_eq`: distinct monic irreducible polynomials over
  `k` with unit roots in `L` yield disjoint (and hence distinct) Frobenius orbits.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. **80**
  (1955), 402–447.

## Provenance

Builds on `MulChar.thetaCharHom` (`TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv`) and
`TauCeti.FieldTheory.Finite.MinpolyOrbit`, adapted from `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/LocalGL/Green/TauFunctions.lean`.
-/

public section

open Polynomial Finset

namespace MulChar

variable {k L K : Type*} [Field k] [Finite k] [Field L] [Finite L] [Algebra k L]
  [CommRing K] [Nontrivial K] [Algebra L K]

/-- For an irreducible polynomial `P ∈ k[X]` and a unit root `x : Lˣ` of `P`, the first
`P.natDegree` Frobenius powers `(T.thetaCharHom x) ^ (q ^ i)` (`i < P.natDegree`, `q = Nat.card k`)
are pairwise distinct. When `[L : k] = P.natDegree`, this is regularity of `T.thetaCharHom x` as a
character of `Lˣ`. -/
theorem thetaCharHom_pow_card_pow_injOn (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P : k[X]} (hP : Irreducible P) {x : Lˣ}
    (hx : aeval (x : L) P = 0) :
    Set.InjOn (fun i : ℕ ↦ (T.thetaCharHom x) ^ (Nat.card k ^ i))
      (Finset.range P.natDegree : Set ℕ) :=
  TauCeti.FiniteField.pow_card_pow_injOn_map T.thetaCharHom (thetaCharHom_injective T hT) hP hx

/-- The Frobenius orbit of length `P.natDegree` of `T.thetaCharHom x` for a unit root `x : Lˣ` of
an irreducible polynomial `P ∈ k[X]` has cardinality `P.natDegree`. When `[L : k] = P.natDegree`,
this gives the full Frobenius orbit of the regular character `T.thetaCharHom x`. -/
theorem card_frobeniusOrbit_thetaCharHom (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P : k[X]} (hP : Irreducible P) {x : Lˣ}
    (hx : aeval (x : L) P = 0) :
    (Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x)).card = P.natDegree :=
  TauCeti.FiniteField.card_frobeniusOrbit_map T.thetaCharHom (thetaCharHom_injective T hT) hP hx

/-- The Frobenius orbit of `T.thetaCharHom x` depends only on the irreducible polynomial `P ∈ k[X]`,
not on the choice of unit root `x : Lˣ`. -/
theorem frobeniusOrbit_thetaCharHom_eq_of_aeval_eq_zero (T : MulChar K ℂ)
    {P : k[X]} (hP : Irreducible P) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) P = 0) :
    Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x) =
      Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom y) :=
  TauCeti.FiniteField.frobeniusOrbit_map_eq_of_aeval_eq_zero T.thetaCharHom hP hx hy

/-- Distinct monic irreducible polynomials over `k` with unit roots in `L` yield disjoint Frobenius
orbits of characters on `L`. -/
theorem disjoint_frobeniusOrbit_thetaCharHom (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P Q : k[X]} (hPm : P.Monic)
    (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0) (hPQ : P ≠ Q) :
    Disjoint (Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x))
      (Monoid.frobeniusOrbit (Nat.card k) Q.natDegree (T.thetaCharHom y)) :=
  TauCeti.FiniteField.disjoint_frobeniusOrbit_map T.thetaCharHom (thetaCharHom_injective T hT) hPm
    hP hQm hQ hx hy hPQ

/-- If a unit root `y` of a monic irreducible `Q ∈ k[X]` gives a character `T.thetaCharHom y` lying
in the Frobenius orbit of `T.thetaCharHom x` for a monic irreducible `P ∈ k[X]`, then `P = Q`. -/
theorem eq_of_mem_frobeniusOrbit_thetaCharHom (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P Q : k[X]} (hPm : P.Monic)
    (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (hmem : T.thetaCharHom y ∈
      Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x)) : P = Q :=
  TauCeti.FiniteField.eq_of_mem_frobeniusOrbit_map T.thetaCharHom (thetaCharHom_injective T hT) hPm
    hP hQm hQ hx hy hmem

/-- Distinct monic irreducible polynomials over `k` with unit roots in `L` yield distinct Frobenius
orbits of characters on `L` (and hence distinct orbits of regular characters when
`[L : k] = P.natDegree = Q.natDegree`). -/
theorem eq_of_frobeniusOrbit_thetaCharHom_eq (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P Q : k[X]} (hPm : P.Monic)
    (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (heq : Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x) =
      Monoid.frobeniusOrbit (Nat.card k) Q.natDegree (T.thetaCharHom y)) : P = Q :=
  TauCeti.FiniteField.eq_of_frobeniusOrbit_map_eq T.thetaCharHom (thetaCharHom_injective T hT) hPm
    hP hQm hQ hx hy heq

end MulChar
