/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Group.FrobeniusOrbit
public import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Frobenius orbits of roots and monoid homomorphisms over finite fields

Let `k` be a finite field with `q = Nat.card k` elements and `L` a field extension of `k`. This
file connects `Monoid.frobeniusOrbit` to the finite-field Frobenius-orbit API in
`TauCeti.FieldTheory.Finite.MinpolyOrbit` and establishes orbit cardinality, root-independence,
and disjointness/separation for arbitrary monoid homomorphisms `f : Lˣ →* M`.

## Main declarations

* `TauCeti.FiniteField.frobeniusOrbit_eq_aroots_toFinset`: for an irreducible `P ∈ k[X]` and a
  root `x : L`, `Monoid.frobeniusOrbit (Nat.card k) P.natDegree x = (P.aroots L).toFinset`.
* `TauCeti.FiniteField.frobeniusOrbit_eq_finite_orbit_toFinset`: bridges `Monoid.frobeniusOrbit`
  to `(TauCeti.FiniteField.finite_orbit F x).toFinset` for an algebraic extension `E / F`.
* `TauCeti.FiniteField.image_val_frobeniusOrbit_eq_aroots_toFinset`: maps the unit orbit of a unit
  root `x : Lˣ` via `Units.coeHom L` to `(P.aroots L).toFinset`.
* `TauCeti.FiniteField.pow_card_pow_injOn_map`, `TauCeti.FiniteField.card_frobeniusOrbit_map`,
  `TauCeti.FiniteField.frobeniusOrbit_map_eq_of_aeval_eq_zero`,
  `TauCeti.FiniteField.disjoint_frobeniusOrbit_map`,
  `TauCeti.FiniteField.eq_of_mem_frobeniusOrbit_map`,
  `TauCeti.FiniteField.eq_of_frobeniusOrbit_map_eq`: orbit size, root-independence, and
  disjointness/separation for monoid homomorphisms `f : Lˣ →* M`.
-/

public section

open Polynomial Finset Monoid

namespace TauCeti

namespace FiniteField

section MonoidHomOrbit

variable {k L M : Type*} [Field k] [Finite k] [Field L] [Algebra k L] [Monoid M]

/-- For an irreducible polynomial `P ∈ k[X]` and a root `x : L` of `P`, the Frobenius orbit of `x`
of length `P.natDegree` equals `(P.aroots L).toFinset`. -/
theorem frobeniusOrbit_eq_aroots_toFinset [DecidableEq L] {P : k[X]} (hP : Irreducible P) {x : L}
    (hx : aeval x P = 0) :
    Monoid.frobeniusOrbit (Nat.card k) P.natDegree x = (P.aroots L).toFinset := by
  have := Fintype.ofFinite k
  ext z
  simp [Monoid.mem_frobeniusOrbit, TauCeti.FiniteField.aroots_eq_map_pow_card_pow hP hx,
    Nat.card_eq_fintype_card]

/-- For an irreducible polynomial `P ∈ k[X]` and a unit root `x : Lˣ` of `P`, the image of the
Frobenius orbit of `x` in `Lˣ` under `Units.coeHom L` equals `(P.aroots L).toFinset`. -/
theorem image_val_frobeniusOrbit_eq_aroots_toFinset [DecidableEq L] {P : k[X]} (hP : Irreducible P)
    {x : Lˣ} (hx : aeval (x : L) P = 0) :
    (Monoid.frobeniusOrbit (Nat.card k) P.natDegree x).image (Units.coeHom L) =
      (P.aroots L).toFinset := by
  rw [Monoid.image_frobeniusOrbit, Units.coeHom_apply, frobeniusOrbit_eq_aroots_toFinset hP hx]

/-- For an injective monoid homomorphism `f : Lˣ →* M`, an irreducible polynomial `P ∈ k[X]`, and a
unit root `x : Lˣ` of `P`, the first `P.natDegree` Frobenius powers `(f x) ^ (q ^ i)`
(`i < P.natDegree`, `q = Nat.card k`) are pairwise distinct. -/
theorem pow_card_pow_injOn_map (f : Lˣ →* M) (hf : Function.Injective f) {P : k[X]}
    (hP : Irreducible P) {x : Lˣ} (hx : aeval (x : L) P = 0) :
    Set.InjOn (fun i : ℕ ↦ (f x) ^ (Nat.card k ^ i)) (Finset.range P.natDegree : Set ℕ) := by
  have := Fintype.ofFinite k
  intro i hi j hj heq
  dsimp only at heq
  rw [← map_pow, ← map_pow] at heq
  have hval : (x : L) ^ (Fintype.card k ^ i) = (x : L) ^ (Fintype.card k ^ j) := by
    simpa [Nat.card_eq_fintype_card] using congrArg Units.val (hf heq)
  exact ((TauCeti.FiniteField.pow_card_pow_eq_pow_card_pow_iff hP hx).mp hval).eq_of_lt_of_lt
    (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

/-- For an injective monoid homomorphism `f : Lˣ →* M`, an irreducible polynomial `P ∈ k[X]`, and a
unit root `x : Lˣ` of `P`, the Frobenius orbit of `f x` of length `P.natDegree` has cardinality
`P.natDegree`. -/
theorem card_frobeniusOrbit_map (f : Lˣ →* M) (hf : Function.Injective f) {P : k[X]}
    (hP : Irreducible P) {x : Lˣ} (hx : aeval (x : L) P = 0) :
    (Monoid.frobeniusOrbit (Nat.card k) P.natDegree (f x)).card = P.natDegree :=
  Monoid.card_frobeniusOrbit_of_injOn (pow_card_pow_injOn_map f hf hP hx)

/-- For any monoid homomorphism `f : Lˣ →* M`, the Frobenius orbit of `f x` depends only on the
irreducible polynomial `P ∈ k[X]`, not on the choice of unit root `x : Lˣ`. -/
theorem frobeniusOrbit_map_eq_of_aeval_eq_zero (f : Lˣ →* M) {P : k[X]} (hP : Irreducible P)
    {x y : Lˣ} (hx : aeval (x : L) P = 0) (hy : aeval (y : L) P = 0) :
    Monoid.frobeniusOrbit (Nat.card k) P.natDegree (f x) =
      Monoid.frobeniusOrbit (Nat.card k) P.natDegree (f y) := by
  classical
  have hunits : Monoid.frobeniusOrbit (Nat.card k) P.natDegree x =
      Monoid.frobeniusOrbit (Nat.card k) P.natDegree y :=
    Finset.image_injective Units.val_injective
      ((image_val_frobeniusOrbit_eq_aroots_toFinset hP hx).trans
        (image_val_frobeniusOrbit_eq_aroots_toFinset hP hy).symm)
  rw [← Monoid.image_frobeniusOrbit f, ← Monoid.image_frobeniusOrbit f, hunits]

/-- For an injective monoid homomorphism `f : Lˣ →* M`, distinct monic irreducible polynomials
`P, Q ∈ k[X]` with unit roots `x, y : Lˣ` produce disjoint Frobenius orbits of `f x` and `f y`. -/
theorem disjoint_frobeniusOrbit_map (f : Lˣ →* M) (hf : Function.Injective f) {P Q : k[X]}
    (hPm : P.Monic) (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0) (hPQ : P ≠ Q) :
    Disjoint (Monoid.frobeniusOrbit (Nat.card k) P.natDegree (f x))
      (Monoid.frobeniusOrbit (Nat.card k) Q.natDegree (f y)) := by
  classical
  refine Finset.disjoint_left.mpr fun z hzP hzQ ↦ hPQ ?_
  rw [← Monoid.image_frobeniusOrbit f, Finset.mem_image] at hzP hzQ
  obtain ⟨u, huP, rfl⟩ := hzP
  obtain ⟨v, hvQ, hfv⟩ := hzQ
  cases hf hfv
  have hu_rootP : (u : L) ∈ (P.aroots L).toFinset :=
    image_val_frobeniusOrbit_eq_aroots_toFinset hP hx ▸
      Finset.mem_image_of_mem (Units.coeHom L) huP
  have hu_rootQ : (u : L) ∈ (Q.aroots L).toFinset :=
    image_val_frobeniusOrbit_eq_aroots_toFinset hQ hy ▸
      Finset.mem_image_of_mem (Units.coeHom L) hvQ
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hu_rootP hu_rootQ
  exact (minpoly.eq_of_irreducible_of_monic hP hu_rootP.right hPm).trans
    (minpoly.eq_of_irreducible_of_monic hQ hu_rootQ.right hQm).symm

/-- If `f : Lˣ →* M` is injective and `f y` lies in the Frobenius orbit of `f x` for unit roots
`x, y : Lˣ` of monic irreducible polynomials `P, Q ∈ k[X]`, then `P = Q`. -/
theorem eq_of_mem_frobeniusOrbit_map (f : Lˣ →* M) (hf : Function.Injective f) {P Q : k[X]}
    (hPm : P.Monic) (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (hmem : f y ∈ Monoid.frobeniusOrbit (Nat.card k) P.natDegree (f x)) : P = Q := by
  by_contra hPQ
  exact Finset.disjoint_left.mp (disjoint_frobeniusOrbit_map f hf hPm hP hQm hQ hx hy hPQ) hmem
    (Monoid.mem_frobeniusOrbit_self hQ.natDegree_pos (f y))

/-- For an injective monoid homomorphism `f : Lˣ →* M`, distinct monic irreducible polynomials over
`k` with unit roots in `L` yield distinct Frobenius orbits. -/
theorem eq_of_frobeniusOrbit_map_eq (f : Lˣ →* M) (hf : Function.Injective f) {P Q : k[X]}
    (hPm : P.Monic) (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (heq : Monoid.frobeniusOrbit (Nat.card k) P.natDegree (f x) =
      Monoid.frobeniusOrbit (Nat.card k) Q.natDegree (f y)) : P = Q :=
  eq_of_mem_frobeniusOrbit_map f hf hPm hP hQm hQ hx hy
    (heq ▸ Monoid.mem_frobeniusOrbit_self hQ.natDegree_pos (f y))

end MonoidHomOrbit

section AlgebraicBridge

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]

/-- For an algebraic extension `E / F` of a finite field `F`, the finite-step Frobenius orbit
`Monoid.frobeniusOrbit (Nat.card F) (minpoly F x).natDegree x` coincides with
`(TauCeti.FiniteField.finite_orbit F x).toFinset`. -/
theorem frobeniusOrbit_eq_finite_orbit_toFinset (x : E) :
    Monoid.frobeniusOrbit (Nat.card F) (minpoly F x).natDegree x =
      (TauCeti.FiniteField.finite_orbit F x).toFinset := by
  classical
  have hx : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  rw [frobeniusOrbit_eq_aroots_toFinset (minpoly.irreducible hx) (minpoly.aeval F x)]
  ext z
  simp [TauCeti.FiniteField.orbit_eq_rootSet_minpoly, mem_rootSet_of_ne (minpoly.ne_zero hx),
    minpoly.ne_zero hx]

end AlgebraicBridge

end FiniteField

end TauCeti
