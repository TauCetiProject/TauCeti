/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Frobenius orbits of monoid elements and root-indexed multiplicative characters

Let `k` be a finite field with `q = Nat.card k` elements, `L` a field extension of `k`, and
`f : Lˣ →* M` a monoid homomorphism. Given an irreducible polynomial `P ∈ k[X]` of degree `d` and
a unit root `x : Lˣ` of `P`, the Frobenius powering `x ↦ x ^ q` on `Lˣ` pushes forward along `f`
to `m ↦ m ^ q` on `M`.

Building on `TauCeti.FieldTheory.Finite.MinpolyOrbit`, this file defines the finite set
`Monoid.frobeniusOrbit q d a = {a ^ (q ^ i) | 0 ≤ i < d}` for any monoid element `a : M`, proves
its functoriality under monoid homomorphisms (`Monoid.image_frobeniusOrbit`), establishes the orbit
properties for arbitrary monoid homomorphisms `f : Lˣ →* M`, and specializes them to the group
homomorphism `MulChar.thetaCharHom T : Lˣ →* MulChar L ℂ` (which is injective — an isomorphism,
`MulChar.thetaCharMulEquiv` — when `T` has trivial kernel on `Lˣ`):

* `Monoid.frobeniusOrbit`, `Monoid.image_frobeniusOrbit`: the `d`-step `q`-th-power orbit of an
  element of a monoid and its compatibility with monoid homomorphisms.
* `Monoid.frobeniusOrbit_eq_aroots_toFinset`: for an irreducible `P ∈ k[X]` and a root `x : L` of
  `P`, the Frobenius orbit of `x` coincides with `(P.aroots L).toFinset`.
* `Monoid.pow_card_pow_injOn_map`, `Monoid.card_frobeniusOrbit_map`,
  `Monoid.frobeniusOrbit_map_eq_of_aeval_eq_zero`, `Monoid.eq_of_mem_frobeniusOrbit_map`,
  `Monoid.disjoint_frobeniusOrbit_map`, `Monoid.eq_of_frobeniusOrbit_map_eq`: orbit cardinality,
  root-independence, and disjointness/separation for monoid homomorphisms `f : Lˣ →* M`.
* `MulChar.thetaCharHom_pow_card_pow_injOn`, `MulChar.card_frobeniusOrbit_thetaCharHom`,
  `MulChar.frobeniusOrbit_thetaCharHom_eq_of_aeval_eq_zero`,
  `MulChar.eq_of_mem_frobeniusOrbit_thetaCharHom`, `MulChar.disjoint_frobeniusOrbit_thetaCharHom`,
  `MulChar.eq_of_frobeniusOrbit_thetaCharHom_eq`: the specializations to `T.thetaCharHom`. When
  `[L : k] = P.natDegree`, the cardinality statement says precisely that `θ_P := T.thetaCharHom x`
  is a regular character of `Lˣ`, and distinct monic irreducibles produce disjoint (hence distinct)
  Frobenius orbits.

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

namespace Monoid

section Orbit

variable {M N : Type*} [Monoid M] [Monoid N]

/-- The `d`-step `q`-th-power orbit `{a ^ (q ^ i) | 0 ≤ i < d}` of an element `a` in a monoid. -/
noncomputable def frobeniusOrbit (q d : ℕ) (a : M) : Finset M :=
  open scoped Classical in
  (Finset.range d).image fun i : ℕ ↦ a ^ (q ^ i)

/-- The Frobenius orbit of length `0` is empty. -/
@[simp]
theorem frobeniusOrbit_zero (q : ℕ) (a : M) : frobeniusOrbit q 0 a = ∅ := by
  classical
  simp [frobeniusOrbit]

/-- Membership in `Monoid.frobeniusOrbit q d a`. -/
@[simp]
theorem mem_frobeniusOrbit {q d : ℕ} {a b : M} :
    b ∈ frobeniusOrbit q d a ↔ ∃ i < d, a ^ (q ^ i) = b := by
  classical
  simp [frobeniusOrbit]

/-- Every element `a` belongs to its Frobenius orbit of positive length `d`. -/
theorem mem_frobeniusOrbit_self {q d : ℕ} (hd : 0 < d) (a : M) :
    a ∈ frobeniusOrbit q d a :=
  mem_frobeniusOrbit.mpr ⟨0, hd, by simp⟩

/-- A monoid homomorphism maps Frobenius orbits to Frobenius orbits. -/
@[simp]
theorem image_frobeniusOrbit [DecidableEq N] (f : M →* N) (q d : ℕ) (a : M) :
    (frobeniusOrbit q d a).image f = frobeniusOrbit q d (f a) := by
  classical
  ext b
  simp only [Finset.mem_image, mem_frobeniusOrbit]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (map_pow f a (q ^ i)).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨a ^ (q ^ i), ⟨i, hi, rfl⟩, map_pow f a (q ^ i)⟩

end Orbit

section FiniteFieldOrbit

variable {k L M : Type*} [Field k] [Finite k] [Field L] [Algebra k L] [Monoid M]

/-- For an irreducible polynomial `P ∈ k[X]` and a root `x : L` of `P`, the Frobenius orbit of `x`
of length `P.natDegree` equals `(P.aroots L).toFinset`. -/
theorem frobeniusOrbit_eq_aroots_toFinset [DecidableEq L] {P : k[X]} (hP : Irreducible P) {x : L}
    (hx : aeval x P = 0) :
    frobeniusOrbit (Nat.card k) P.natDegree x = (P.aroots L).toFinset := by
  classical
  have := Fintype.ofFinite k
  rw [TauCeti.FiniteField.aroots_eq_map_pow_card_pow hP hx, frobeniusOrbit,
    Nat.card_eq_fintype_card]
  ext z
  simp

/-- For an irreducible polynomial `P ∈ k[X]`, the Frobenius orbit of a unit root `x : Lˣ` depends
only on `P`, not on the choice of unit root `x`. -/
theorem frobeniusOrbit_units_eq_of_aeval_eq_zero {P : k[X]} (hP : Irreducible P) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) P = 0) :
    frobeniusOrbit (Nat.card k) P.natDegree x = frobeniusOrbit (Nat.card k) P.natDegree y := by
  classical
  have himg : (frobeniusOrbit (Nat.card k) P.natDegree x).image (Units.coeHom L) =
      (frobeniusOrbit (Nat.card k) P.natDegree y).image (Units.coeHom L) := by
    rw [image_frobeniusOrbit, image_frobeniusOrbit, Units.coeHom_apply, Units.coeHom_apply,
      frobeniusOrbit_eq_aroots_toFinset hP hx, frobeniusOrbit_eq_aroots_toFinset hP hy]
  exact Finset.image_injective Units.val_injective himg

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
    (frobeniusOrbit (Nat.card k) P.natDegree (f x)).card = P.natDegree := by
  classical
  rw [frobeniusOrbit, Finset.card_image_of_injOn (pow_card_pow_injOn_map f hf hP hx),
    Finset.card_range]

/-- For any monoid homomorphism `f : Lˣ →* M`, the Frobenius orbit of `f x` depends only on the
irreducible polynomial `P ∈ k[X]`, not on the choice of unit root `x : Lˣ`. -/
theorem frobeniusOrbit_map_eq_of_aeval_eq_zero (f : Lˣ →* M) {P : k[X]} (hP : Irreducible P)
    {x y : Lˣ} (hx : aeval (x : L) P = 0) (hy : aeval (y : L) P = 0) :
    frobeniusOrbit (Nat.card k) P.natDegree (f x) =
      frobeniusOrbit (Nat.card k) P.natDegree (f y) := by
  classical
  rw [← image_frobeniusOrbit f, ← image_frobeniusOrbit f,
    frobeniusOrbit_units_eq_of_aeval_eq_zero hP hx hy]

/-- For an injective monoid homomorphism `f : Lˣ →* M`, distinct monic irreducible polynomials
`P, Q ∈ k[X]` with unit roots `x, y : Lˣ` produce disjoint Frobenius orbits of `f x` and `f y`. -/
theorem disjoint_frobeniusOrbit_map (f : Lˣ →* M) (hf : Function.Injective f) {P Q : k[X]}
    (hPm : P.Monic) (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0) (hPQ : P ≠ Q) :
    Disjoint (frobeniusOrbit (Nat.card k) P.natDegree (f x))
      (frobeniusOrbit (Nat.card k) Q.natDegree (f y)) := by
  classical
  refine Finset.disjoint_left.mpr fun z hzP hzQ ↦ hPQ ?_
  rw [← image_frobeniusOrbit f, Finset.mem_image] at hzP hzQ
  obtain ⟨u, huP, rfl⟩ := hzP
  obtain ⟨v, hvQ, hfv⟩ := hzQ
  cases hf hfv
  have hu_rootP : (u : L) ∈ (P.aroots L).toFinset := by
    rw [← frobeniusOrbit_eq_aroots_toFinset hP hx, ← Units.coeHom_apply,
      ← image_frobeniusOrbit (Units.coeHom L)]
    exact Finset.mem_image_of_mem _ huP
  have hu_rootQ : (u : L) ∈ (Q.aroots L).toFinset := by
    rw [← frobeniusOrbit_eq_aroots_toFinset hQ hy, ← Units.coeHom_apply,
      ← image_frobeniusOrbit (Units.coeHom L)]
    exact Finset.mem_image_of_mem _ hvQ
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hu_rootP hu_rootQ
  exact (minpoly.eq_of_irreducible_of_monic hP hu_rootP.right hPm).trans
    (minpoly.eq_of_irreducible_of_monic hQ hu_rootQ.right hQm).symm

/-- If `f : Lˣ →* M` is injective and `f y` lies in the Frobenius orbit of `f x` for unit roots
`x, y : Lˣ` of monic irreducible polynomials `P, Q ∈ k[X]`, then `P = Q`. -/
theorem eq_of_mem_frobeniusOrbit_map (f : Lˣ →* M) (hf : Function.Injective f) {P Q : k[X]}
    (hPm : P.Monic) (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (hmem : f y ∈ frobeniusOrbit (Nat.card k) P.natDegree (f x)) : P = Q := by
  by_contra hPQ
  exact Finset.disjoint_left.mp (disjoint_frobeniusOrbit_map f hf hPm hP hQm hQ hx hy hPQ) hmem
    (mem_frobeniusOrbit_self hQ.natDegree_pos (f y))

/-- For an injective monoid homomorphism `f : Lˣ →* M`, distinct monic irreducible polynomials over
`k` with unit roots in `L` yield distinct Frobenius orbits. -/
theorem eq_of_frobeniusOrbit_map_eq (f : Lˣ →* M) (hf : Function.Injective f) {P Q : k[X]}
    (hPm : P.Monic) (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (heq : frobeniusOrbit (Nat.card k) P.natDegree (f x) =
      frobeniusOrbit (Nat.card k) Q.natDegree (f y)) : P = Q :=
  eq_of_mem_frobeniusOrbit_map f hf hPm hP hQm hQ hx hy
    (heq ▸ mem_frobeniusOrbit_self hQ.natDegree_pos (f y))

end FiniteFieldOrbit

end Monoid

namespace MulChar

section ThetaChar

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
  Monoid.pow_card_pow_injOn_map T.thetaCharHom (thetaCharHom_injective T hT) hP hx

/-- The Frobenius orbit of length `P.natDegree` of `T.thetaCharHom x` for a unit root `x : Lˣ` of
an irreducible polynomial `P ∈ k[X]` has cardinality `P.natDegree`. When `[L : k] = P.natDegree`,
this gives the full Frobenius orbit of the regular character `T.thetaCharHom x`. -/
theorem card_frobeniusOrbit_thetaCharHom (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P : k[X]} (hP : Irreducible P) {x : Lˣ}
    (hx : aeval (x : L) P = 0) :
    (Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x)).card = P.natDegree :=
  Monoid.card_frobeniusOrbit_map T.thetaCharHom (thetaCharHom_injective T hT) hP hx

/-- The Frobenius orbit of `T.thetaCharHom x` depends only on the irreducible polynomial `P ∈ k[X]`,
not on the choice of unit root `x : Lˣ`. -/
theorem frobeniusOrbit_thetaCharHom_eq_of_aeval_eq_zero (T : MulChar K ℂ)
    {P : k[X]} (hP : Irreducible P) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) P = 0) :
    Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x) =
      Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom y) :=
  Monoid.frobeniusOrbit_map_eq_of_aeval_eq_zero T.thetaCharHom hP hx hy

/-- Distinct monic irreducible polynomials over `k` with unit roots in `L` yield disjoint Frobenius
orbits of characters on `L`. -/
theorem disjoint_frobeniusOrbit_thetaCharHom (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P Q : k[X]} (hPm : P.Monic)
    (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0) (hPQ : P ≠ Q) :
    Disjoint (Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x))
      (Monoid.frobeniusOrbit (Nat.card k) Q.natDegree (T.thetaCharHom y)) :=
  Monoid.disjoint_frobeniusOrbit_map T.thetaCharHom (thetaCharHom_injective T hT) hPm hP hQm hQ hx
    hy hPQ

/-- If a unit root `y` of a monic irreducible `Q ∈ k[X]` gives a character `T.thetaCharHom y` lying
in the Frobenius orbit of `T.thetaCharHom x` for a monic irreducible `P ∈ k[X]`, then `P = Q`. -/
theorem eq_of_mem_frobeniusOrbit_thetaCharHom (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P Q : k[X]} (hPm : P.Monic)
    (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (hmem : T.thetaCharHom y ∈
      Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x)) : P = Q :=
  Monoid.eq_of_mem_frobeniusOrbit_map T.thetaCharHom (thetaCharHom_injective T hT) hPm hP hQm hQ hx
    hy hmem

/-- Distinct monic irreducible polynomials over `k` with unit roots in `L` yield distinct Frobenius
orbits of characters on `L` (and hence distinct orbits of regular characters when
`[L : k] = P.natDegree = Q.natDegree`). -/
theorem eq_of_frobeniusOrbit_thetaCharHom_eq (T : MulChar K ℂ)
    (hT : ∀ u : Lˣ, T (algebraMap L K u) = 1 → u = 1) {P Q : k[X]} (hPm : P.Monic)
    (hP : Irreducible P) (hQm : Q.Monic) (hQ : Irreducible Q) {x y : Lˣ}
    (hx : aeval (x : L) P = 0) (hy : aeval (y : L) Q = 0)
    (heq : Monoid.frobeniusOrbit (Nat.card k) P.natDegree (T.thetaCharHom x) =
      Monoid.frobeniusOrbit (Nat.card k) Q.natDegree (T.thetaCharHom y)) : P = Q :=
  Monoid.eq_of_frobeniusOrbit_map_eq T.thetaCharHom (thetaCharHom_injective T hT) hPm hP hQm hQ hx
    hy heq

end ThetaChar

end MulChar
