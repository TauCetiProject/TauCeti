/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.SeparableClosure
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FixedSubmodule
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The Frobenius over a finite base field

Let `K` be a finite field with `q` elements. Over any `K`-algebra `A` the `q`-power map is the
algebra endomorphism `FiniteField.frobeniusAlgHom K A`; its iterates raise every element to a
`q ^ n`-th power, and the elements they fix form a `K`-subalgebra. Both statements hold for every
`K`-algebra, with no characteristic hypothesis on `A`: `TauCeti.frobeniusFixedSubring` is the same
subset when `A` has exponential characteristic `p` and `q` is a power of `p`, but that hypothesis
fails for the zero ring, which a subgroup scheme still has to be evaluated at.

For a field extension `L` of `K` the range of the `q`-power map is a subfield over which `L` is
purely inseparable: every `x : L` has `x ^ q` in that image, and `q` is a power of the exponential
characteristic.

On a field of exponential characteristic `p` and order `p ^ 2` the Frobenius automorphism
`frobeniusEquiv K p`, sending `x` to `x ^ p`, is an involution. This is the field automorphism
behind Hermitian duality of codes over the field of four elements. More generally, on a field of
order `q ^ 2` any zero-preserving map acting as `x ↦ x ^ q` is an involution
(`involutive_of_natCard_eq_sq_of_eq_pow`), specializing on a field of exponential characteristic `p`
and order `p ^ (2 n)` to the iterated Frobenius `x ↦ x ^ p ^ n`, the conjugation of the field with
`q²` elements over the field with `q = p ^ n` elements behind the finite unitary groups. When
`3 ≤ q`, this quadratic Frobenius map also admits a nonzero skew-trace element `d + σ d = 0` and a
nonzero element `a` with `a ^ 2 ≠ σ a`.

## Main definitions

* `TauCeti.FiniteField.frobeniusFixedSubalgebra`: the subalgebra fixed by an iterate of the
  Frobenius.

## Main results

* `TauCeti.FiniteField.frobeniusAlgHom_pow_apply`: the `n`-th iterate is the `q ^ n`-power map.
* `TauCeti.FiniteField.sub_pow_natCard`: the `q`-power map is additive,
  `(x - y) ^ q = x ^ q - y ^ q`.
* `TauCeti.FiniteField.neg_pow_natCard`: the `q`-power map commutes with negation, in every
  `K`-algebra.
* `TauCeti.FiniteField.add_mul_pow_natCard`: the `q`-power map fixes coefficients from `K`,
  `(m + n * e) ^ q = m + n * e ^ q` for `m n : K`.
* `TauCeti.FiniteField.isLinearMap_pow_of_mem_powers_natCard`,
  `TauCeti.FiniteField.mem_powers_natCard_of_isLinearMap_pow`, and
  `TauCeti.FiniteField.isLinearMap_pow_iff_mem_powers_natCard`: over a finite field `F`, the power
  map `a ↦ a ^ i` is `F`-linear whenever `i` is a power of `Nat.card F`, and on any separably
  closed extension of `F` the converse holds as well.
* `TauCeti.FiniteField.pow_natCard_sq_eq_self_of_sq_eq_algebraMap`: in a ring without zero
  divisors, a square root of an element of `K` is fixed by the `q ^ 2`-power map.
* `TauCeti.FiniteField.mem_frobeniusFixedSubalgebra`: membership in the fixed subalgebra is the
  equation `a ^ q ^ n = a`.
* `TauCeti.FiniteField.finite_frobeniusFixedSubalgebra`: in a domain, a positive iterate fixes
  only finitely many elements.
* `TauCeti.FiniteField.isPurelyInseparable_fieldRange_frobeniusAlgHom`: `L` is purely
  inseparable over the field range of `FiniteField.frobeniusAlgHom K L`.
* `TauCeti.FiniteField.involutive_of_natCard_eq_sq_of_eq_pow`: on a field of order `q ^ 2`, any
  zero-preserving map acting as `x ↦ x ^ q` is an involution.
* `TauCeti.FiniteField.exists_ne_zero_add_eq_zero_of_natCard_eq_sq_of_eq_pow`: on a field of
  order `q ^ 2`, any map `σ` acting as `x ↦ x ^ q` admits a nonzero `d` with `d + σ d = 0`.
* `TauCeti.FiniteField.exists_ne_zero_sq_ne_of_natCard_eq_sq_of_eq_pow`: on a field of order
  `q ^ 2` with `3 ≤ q`, any map `σ` acting as `x ↦ x ^ q` admits a nonzero `a` with `a ^ 2 ≠ σ a`.
* `TauCeti.FiniteField.iterateFrobenius_involutive`: on a field of exponential characteristic `p`
  with `Nat.card K = p ^ (n * 2)`, the iterated Frobenius `x ↦ x ^ p ^ n` is an involution.
* `TauCeti.FiniteField.frobeniusEquiv_involutive`: on a field of exponential characteristic `p`
  with `Nat.card K = p ^ 2` and `[PerfectRing K p]` (automatic once `K` is finite), the Frobenius
  automorphism `x ↦ x ^ p` is an involution.
* `TauCeti.FiniteField.iterateFrobeniusEquiv_symm_mul_apply`: on a field with `p ^ f` elements,
  the inverse of the `(n * f)`-th Frobenius iterate is the identity.
* `TauCeti.FiniteField.exists_iterateFrobenius_ne_of_card_eq_sq`: on a field of exponential
  characteristic `p` with `Nat.card K = (p ^ n) ^ 2`, the iterated Frobenius `x ↦ x ^ p ^ n` is not
  the identity.
* `RingHom.exists_eq_iterateFrobenius`: every ring endomorphism of a finite field of
  exponential characteristic `p` is an iterated Frobenius `x ↦ x ^ p ^ n`.

The results from `involutive_of_natCard_eq_sq_of_eq_pow` to
`exists_iterateFrobenius_ne_of_card_eq_sq` do not assume `[Finite K]`: by
`TauCeti.finite_of_natCard_eq_pow`, their `Nat.card` equation implies it when `q ≠ 0`, and
`p ^ n ≠ 0` always holds.

## Mathematical context

This is the field-theoretic input to proving that the Frobenius isogeny `π_q` is purely inseparable
of degree `q`. Stating it before specializing to a curve keeps the argument independent of the
particular function field, just as the degree computation first identifies the field range of the
same `q`-power map.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.

`pow_natCard_sq_eq_self_of_sq_eq_algebraMap` generalizes `pow_prime_sq_eq_self_of_sq_eq` from
B. Braams, `lean-POLY`, `POLY/FactorizationAlgorithms/Zassenhaus.lean`
(<https://github.com/bjbraams/lean-POLY>), from `ZMod p` to any finite field.
-/

public section

namespace TauCeti.FiniteField

/-- **Raising to the order of a finite base field is additive**: in a `K`-algebra,
`(x - y) ^ q = x ^ q - y ^ q` for `q` the number of elements of `K`. -/
-- Not `@[simp]`: whenever a `Fintype K` instance is available, `Nat.card_eq_fintype_card` rewrites
-- the left-hand side to `(x - y) ^ Fintype.card K`, so the simpNF linter rejects the attribute.
theorem sub_pow_natCard (K A : Type*) [Field K] [Finite K] [CommRing A] [Algebra K A] (x y : A) :
    (x - y) ^ Nat.card K = x ^ Nat.card K - y ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa only [_root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_sub (_root_.FiniteField.frobeniusAlgHom K A) x y

/-- **Raising to the order of a finite base field commutes with negation**: in a `K`-algebra,
not necessarily commutative, `(-x) ^ q = -x ^ q` for `q` the number of elements of `K`, since
`(-1) ^ q = -1` in `K`. -/
-- Not `@[simp]`, for the same reason as `sub_pow_natCard`.
theorem neg_pow_natCard (K A : Type*) [Field K] [Finite K] [Ring A] [Algebra K A] (x : A) :
    (-x) ^ Nat.card K = -x ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  rw [neg_pow, ← map_one (algebraMap K A), ← map_neg, ← map_pow, Nat.card_eq_fintype_card,
    _root_.FiniteField.pow_card, map_neg, map_one, neg_one_mul]

/-- In a commutative algebra `L` over a finite field `K` of cardinality `q`, raising
`algebraMap K L m + algebraMap K L n * e` to the `q`-th power fixes `m` and `n`. -/
theorem add_mul_pow_natCard {K L : Type*} [Field K] [Finite K] [CommRing L] [Algebra K L]
    (m n : K) (e : L) :
    (algebraMap K L m + algebraMap K L n * e) ^ Nat.card K =
      algebraMap K L m + algebraMap K L n * e ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa only [map_mul, _root_.FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card,
    AlgHom.commutes] using
    map_add (_root_.FiniteField.frobeniusAlgHom K L) (algebraMap K L m) (algebraMap K L n * e)

/-- In a ring `L` without zero divisors over a finite field `K` of cardinality `q`, a square root
of an element of `K` is fixed by the `q ^ 2`-power map: `r ^ q = r` or `r ^ q = -r`. -/
theorem pow_natCard_sq_eq_self_of_sq_eq_algebraMap {K L : Type*} [Field K] [Finite K]
    [Ring L] [NoZeroDivisors L] [Algebra K L] {r : L} {c : K} (hr : r ^ 2 = algebraMap K L c) :
    r ^ Nat.card K ^ 2 = r := by
  let _ := Fintype.ofFinite K
  have hK (a : K) : a ^ Nat.card K = a := by
    rw [Nat.card_eq_fintype_card, _root_.FiniteField.pow_card]
  have hrq : (r ^ Nat.card K) ^ 2 = r ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hr, ← map_pow, hK]
  rw [sq, pow_mul]
  rcases ((Commute.refl r).pow_left _).sq_eq_sq_iff_eq_or_eq_neg.mp hrq with h | h
  · rw [h, h]
  · rw [h, neg_pow_natCard, h, neg_neg]

variable (K A : Type*) [Field K] [Fintype K] [CommRing A] [Algebra K A]

/-- The `n`-th iterate of the Frobenius over a finite base field raises every element to the
`(Nat.card K) ^ n`-th power. -/
theorem frobeniusAlgHom_pow_apply (n : ℕ) (x : A) :
    ((FiniteField.frobeniusAlgHom K A) ^ n) x = x ^ (Nat.card K) ^ n := by
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
    Nat.card_eq_fintype_card]

/-- **The subalgebra fixed by an iterate of the Frobenius over a finite base field**, the
equalizer of that iterate with the identity, that is, the solutions of `a ^ (Nat.card K) ^ n = a`.

For `K = 𝔽_q`, `A` an algebraic closure of `K` and `0 < n` this is the subfield of `q ^ n`
elements, but nothing of the sort is asserted here. Unlike `TauCeti.frobeniusFixedSubring`, which
reads the same subset off `iterateFrobenius`, this needs no exponential characteristic on `A`. -/
def frobeniusFixedSubalgebra (n : ℕ) : Subalgebra K A :=
  AlgHom.equalizer ((FiniteField.frobeniusAlgHom K A) ^ n) (AlgHom.id K A)

/-- The Frobenius-fixed subalgebra is the equalizer of the `n`-th Frobenius iterate with the
identity. -/
theorem frobeniusFixedSubalgebra_def (n : ℕ) :
    frobeniusFixedSubalgebra K A n =
      AlgHom.equalizer ((FiniteField.frobeniusAlgHom K A) ^ n) (AlgHom.id K A) := by
  rw [frobeniusFixedSubalgebra]

variable {K A}

/-- Membership in the Frobenius-fixed subalgebra is the equation `a ^ (Nat.card K) ^ n = a`. -/
@[simp]
theorem mem_frobeniusFixedSubalgebra {n : ℕ} {a : A} :
    a ∈ frobeniusFixedSubalgebra K A n ↔ a ^ (Nat.card K) ^ n = a := by
  rw [frobeniusFixedSubalgebra, AlgHom.mem_equalizer, frobeniusAlgHom_pow_apply, AlgHom.coe_id,
    id_eq]

/-- **In a domain, a positive iterate of the Frobenius fixes only finitely many elements**: they
are roots of the nonzero polynomial `X ^ (Nat.card K) ^ n - X`, so for `K = 𝔽_q` there are at
most `q ^ n` of them. -/
theorem finite_frobeniusFixedSubalgebra [IsDomain A] {n : ℕ} (hn : n ≠ 0) :
    Finite (frobeniusFixedSubalgebra K A n) := by
  have hq : 1 < Nat.card K ^ n := Nat.one_lt_pow hn Finite.one_lt_card
  refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_X_ne_zero (R := A) hq)).subset fun a ha => ?_)
  rw [SetLike.mem_coe, mem_frobeniusFixedSubalgebra] at ha
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, ha, sub_self]

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]

/-- **A field is purely inseparable over the image of its finite-base-field Frobenius**
(the field-theoretic statement in Silverman II.2.11(b)). Every element has its `q`-th power in
the image, where `q = Nat.card K` is a power of the exponential characteristic. -/
theorem isPurelyInseparable_fieldRange_frobeniusAlgHom :
    IsPurelyInseparable (FiniteField.frobeniusAlgHom K L).fieldRange L := by
  obtain ⟨p, _, n, hp, hcard⟩ := FiniteField.card' K
  have : ExpChar K p := .prime hp
  rw [isPurelyInseparable_iff_pow_mem _ p]
  intro x
  use n
  refine ⟨⟨x ^ p ^ (n : ℕ), ?_⟩, IntermediateField.algebraMap_apply _ _⟩
  rw [AlgHom.mem_fieldRange]
  use x
  rw [FiniteField.coe_frobeniusAlgHom, hcard]

/-! ### The Frobenius of a field of order `q ^ 2`, `p ^ 2`, or `p ^ (2 n)` -/

/-- In a field of order `q ^ 2`, any zero-preserving map acting as `a ↦ a ^ q` is an
involution. -/
theorem involutive_of_natCard_eq_sq_of_eq_pow {K F : Type*} [Field K] [FunLike F K K]
    [ZeroHomClass F K K] {σ : F} {q : ℕ} (hK : Nat.card K = q ^ 2) (hσ : ∀ a, σ a = a ^ q) :
    Function.Involutive σ := fun a ↦ by
  have hq : q ≠ 0 := fun h ↦ by simpa [h] using hσ 0
  have := finite_of_natCard_eq_pow hq hK
  rw [hσ, hσ, ← pow_mul, ← sq, ← hK, pow_natCard]

/-- In a field of order `q ^ 2`, any map `σ` acting as `a ↦ a ^ q` admits a nonzero element `d`
with `d + σ d = 0`. -/
theorem exists_ne_zero_add_eq_zero_of_natCard_eq_sq_of_eq_pow {K : Type*} [Field K] {σ : K → K}
    {q : ℕ} (hK : Nat.card K = q ^ 2) (hσ : ∀ a, σ a = a ^ q) :
    ∃ d : K, d ≠ 0 ∧ d + σ d = 0 := by
  simpa only [pow_zero, one_mul, hσ] using
    exists_ne_zero_add_neg_one_pow_mul_pow_eq_zero hK 0

/-- In a field of order `q ^ 2` with `3 ≤ q`, any map `σ` acting as `a ↦ a ^ q` admits a nonzero
element `a` with `a ^ 2 ≠ σ a`. -/
theorem exists_ne_zero_sq_ne_of_natCard_eq_sq_of_eq_pow {K : Type*} [Field K] {σ : K → K} {q : ℕ}
    (hq : 3 ≤ q) (hK : Nat.card K = q ^ 2) (hσ : ∀ a, σ a = a ^ q) :
    ∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ σ a := by
  have hq2 : 2 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
  simpa only [hσ] using exists_ne_zero_pow_ne_pow
    (F := K) (m := 2) (n := q) (by omega) (by rw [hK]; omega)

variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p]

/-- On a field of exponential characteristic `p` with `Nat.card K = p ^ (n * 2)`, the iterated
Frobenius `x ↦ x ^ p ^ n` is an involution. For the field with `q²` elements, `q = p ^ n`, this is
the involution `x ↦ x ^ q`. -/
theorem iterateFrobenius_involutive {n : ℕ} (hK : Nat.card K = p ^ (n * 2)) :
    Function.Involutive (iterateFrobenius K p n) :=
  involutive_of_natCard_eq_sq_of_eq_pow (q := p ^ n) (by rw [hK, pow_mul]) fun _ ↦
    iterateFrobenius_def ..

/-- On a field of exponential characteristic `p` with `Nat.card K = p ^ 2`, the Frobenius
automorphism `x ↦ x ^ p` is an involution: the case `n = 1` of `iterateFrobenius_involutive`.
The instance `[PerfectRing K p]` is needed to state `frobeniusEquiv K p`. Every finite field is
perfect, so a caller with only the `Nat.card` equation obtains it after deriving `Finite K` by
`TauCeti.finite_of_natCard_eq_pow`. -/
theorem frobeniusEquiv_involutive [PerfectRing K p] (hK : Nat.card K = p ^ 2) :
    Function.Involutive (frobeniusEquiv K p) := by
  have h := iterateFrobenius_involutive (K := K) (p := p) (n := 1) (by rwa [one_mul])
  rwa [iterateFrobenius_one, ← coe_frobeniusEquiv] at h

/-- On a field of exponential characteristic `p` with `p ^ f` elements, the inverse Frobenius
iterates at multiples of `f` are trivial, since `x ^ (p ^ f) ^ n = x`
(`TauCeti.FiniteField.forall_pow_pow_eq_self_iff_dvd`). -/
theorem iterateFrobeniusEquiv_symm_mul_apply [PerfectRing K p] {f : ℕ} (hK : Nat.card K = p ^ f)
    (n : ℕ) (a : K) : (iterateFrobeniusEquiv K p (n * f)).symm a = a := by
  have := finite_of_natCard_eq_pow (expChar_pos K p).ne' hK
  have hp : 1 < p :=
    lt_of_pow_lt_pow_left₀ f p.zero_le (by rw [one_pow, ← hK]; exact Finite.one_lt_card)
  rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  exact ((forall_pow_pow_eq_self_iff_dvd hp hK).2 (dvd_mul_left f n) a).symm

/-- On a field of exponential characteristic `p` with `Nat.card K = (p ^ n) ^ 2`, the iterated
Frobenius `x ↦ x ^ p ^ n` is not the identity. -/
theorem exists_iterateFrobenius_ne_of_card_eq_sq {n : ℕ}
    (hK : Nat.card K = (p ^ n) ^ 2) : ∃ s : K, iterateFrobenius K p n s ≠ s := by
  have := finite_of_natCard_eq_pow (expChar_pow_pos K p n).ne' hK
  have hq := one_lt_of_natCard_eq_pow (expChar_pow_pos K p n).ne' hK
  refine exists_iterateFrobenius_ne hq ?_
  rw [← Nat.cast_card, hK]
  exact_mod_cast lt_self_pow₀ hq one_lt_two

/-- If `i` is a power of `Nat.card F` for a finite field `F`, then `a ↦ a ^ i` is `F`-linear on
every commutative `F`-algebra `A`. -/
theorem isLinearMap_pow_of_mem_powers_natCard (F : Type*) {A : Type*} [Field F] [_root_.Finite F]
    [CommRing A] [Algebra F A] {i : ℕ} (hi : i ∈ Submonoid.powers (Nat.card F)) :
    IsLinearMap F (fun a : A ↦ a ^ i) := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨n, rfl⟩ := hi
  have hfun : (fun a : A ↦ a ^ Nat.card F ^ n) = ⇑(_root_.FiniteField.frobeniusAlgHom F A ^ n) := by
    funext a
    rw [frobeniusAlgHom_pow_apply]
  rw [hfun]
  exact (_root_.FiniteField.frobeniusAlgHom F A ^ n).toLinearMap.isLinear

/-- If `a ↦ a ^ i` is `F`-linear on a separably closed extension `k` of a finite field `F`, then
`i` is a power of `Nat.card F`.

Adapted from `New.Variety.mem_powers_card_of_isLinearMap_pow` in
`grh/src/Lib/Shimura/Deformation/TangentCount.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem mem_powers_natCard_of_isLinearMap_pow (F : Type*) {k : Type*} {i : ℕ} [Field F]
    [_root_.Finite F] [Field k] [Algebra F k] [IsSepClosed k]
    (h_lin : IsLinearMap F fun a : k ↦ a ^ i) :
    i ∈ Submonoid.powers (Nat.card F) := by
  let _ : Fintype F := Fintype.ofFinite F
  let P : Polynomial F := Polynomial.X ^ (Fintype.card F * i) - Polynomial.X
  have h_sep : P.Separable := galois_poly_separable _ _ (ringChar.dvd (by simp))
  have h_ne : Fintype.card F * i ≠ 0 ∧ Fintype.card F * i ≠ 1 := by
    simpa [Fintype.one_lt_card.ne'] using h_lin.map_zero
  have h_two : 2 ≤ Fintype.card F * i := (Nat.two_le_iff _).mpr h_ne
  let Φ : k →ₗ[F] k := h_lin.mk' _ ∘ₗ (_root_.FiniteField.frobeniusAlgHom F k).toLinearMap
  have h_roots : Polynomial.rootSet P k = (Φ.fixedSubmodule : Set k) := by
    ext a
    simp [Φ, P, Polynomial.mem_rootSet, h_sep.ne_zero, sub_eq_zero, ← pow_mul]
  let V : Submodule F k := Φ.fixedSubmodule.copy (Polynomial.rootSet P k) h_roots
  let _ : Fintype V := Polynomial.rootSetFintype P k
  have h_card : Fintype.card F * i = Fintype.card F ^ Module.finrank F V := calc
    Fintype.card F * i = P.natDegree := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact h_two
    _ = Fintype.card V :=
      (Polynomial.card_rootSet_eq_natDegree h_sep
        (IsSepClosed.splits_of_separable (P.map (algebraMap F k)) h_sep.map)).symm
    _ = Fintype.card F ^ Module.finrank F V := Module.card_eq_pow_finrank
  have h_pos : Module.finrank F V ≠ 0 := fun h_zero ↦ by simp [h_card, h_zero] at h_two
  have h_pow : Fintype.card F * Fintype.card F ^ (Module.finrank F V - 1) = Fintype.card F * i :=
    (mul_pow_sub_one h_pos _).trans h_card.symm
  exact ⟨Module.finrank F V - 1, by simpa [Nat.card_eq_fintype_card] using h_pow⟩

/-- On a separably closed extension `k` of a finite field `F`, the power map `a ↦ a ^ i` is
`F`-linear if and only if `i` is a power of `Nat.card F`. -/
theorem isLinearMap_pow_iff_mem_powers_natCard (F : Type*) {k : Type*} {i : ℕ} [Field F]
    [_root_.Finite F] [Field k] [Algebra F k] [IsSepClosed k] :
    IsLinearMap F (fun a : k ↦ a ^ i) ↔ i ∈ Submonoid.powers (Nat.card F) :=
  ⟨mem_powers_natCard_of_isLinearMap_pow F, isLinearMap_pow_of_mem_powers_natCard F⟩

end TauCeti.FiniteField

section

variable {K : Type*} [Field K] {p : ℕ} [ExpChar K p]

/-- **Every ring endomorphism of a finite field is an iterated Frobenius**: on a finite field of
exponential characteristic `p` it is `x ↦ x ^ p ^ n` for some `n`. Such an endomorphism is linear
over the prime field `ZMod p`, and the Frobenius generates these. -/
theorem RingHom.exists_eq_iterateFrobenius [_root_.Finite K] (f : K →+* K) :
    ∃ n : ℕ, f = iterateFrobenius K p n := by
  obtain _ | ⟨hp⟩ := ‹ExpChar K p›
  · exact absurd ‹_root_.Finite K›
      (not_finite_iff_infinite.2 (.of_injective _ Nat.cast_injective))
  have := Fact.mk hp
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let g : K →ₐ[ZMod p] K :=
    { f with commutes' := fun r ↦ DFunLike.congr_fun (Subsingleton.elim
        (f.comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) K)) r }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) K).2 g
  refine ⟨n, RingHom.ext fun x ↦ ?_⟩
  have hx := congr($hn x)
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card] at hx
  rw [iterateFrobenius_def]
  exact hx.symm

end

end
