/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.Algebra.Algebra.ZMod
import TauCeti.Algebra.Algebra.Hom.ZMod
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.PowAddSelf
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.RingTheory.Perfect.Basic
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
* `TauCeti.FiniteField.exists_ringHom_forall_apply_eq_pow_natCard`: the `q`-power map is a ring
  homomorphism.
* `TauCeti.FiniteField.perfectRing_natCard_iff`: for `K` of characteristic `p`, the `q`-power map
  of a commutative monoid is bijective exactly when its `p`-power map is.
* `TauCeti.FiniteField.sub_pow_natCard`: the `q`-power map is additive,
  `(x - y) ^ q = x ^ q - y ^ q`.
* `TauCeti.FiniteField.neg_pow_natCard`: the `q`-power map commutes with negation, in every
  `K`-algebra.
* `TauCeti.FiniteField.add_mul_pow_natCard`: the `q`-power map fixes coefficients from `K`,
  `(m + n * e) ^ q = m + n * e ^ q` for `m n : K`.
* `TauCeti.FiniteField.pow_natCard_sq_eq_self_of_sq_eq_algebraMap`: in a ring without zero
  divisors, a square root of an element of `K` is fixed by the `q ^ 2`-power map.
* `TauCeti.FiniteField.mem_frobeniusFixedSubalgebra`: membership in the fixed subalgebra is the
  equation `a ^ q ^ n = a`.
* `TauCeti.FiniteField.finite_frobeniusFixedSubalgebra`: in a domain, a positive iterate fixes
  only finitely many elements.
* `TauCeti.FiniteField.isPurelyInseparable_fieldRange_frobeniusAlgHom`: `L` is purely
  inseparable over the field range of `FiniteField.frobeniusAlgHom K L`.
* `TauCeti.FiniteField.map_zpow_apply_of_forall_apply_eq_pow`: a multiplicative map intertwines
  the integer powers of automorphisms acting as `x ↦ x ^ q`.
* `TauCeti.FiniteField.eq_of_forall_zpow_apply_eq`: for `1 < q`, the exponent of an integer
  power of an automorphism acting as `x ↦ x ^ q` is determined by its values on an infinite domain.
* `TauCeti.FiniteField.frobeniusAlgEquivFieldRange`: the automorphism `x ↦ x ^ q` of a perfect
  field over an extension `κ` of a field with `q` elements.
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

/-- For a finite field `K` of characteristic `p`, a commutative monoid is perfect for the order
of `K` exactly when it is perfect for `p`. -/
theorem perfectRing_natCard_iff (K : Type*) [Field K] [Finite K] (p : ℕ) [CharP K p] {M : Type*}
    [CommMonoid M] : PerfectRing M (Nat.card K) ↔ PerfectRing M p := by
  refine ⟨fun _ ↦ .of_dvd (n := Nat.card K) ?_, fun _ ↦ ?_⟩
  · rw [natCard_eq_pow_log K p]
    exact dvd_pow_self p (log_natCard_ne_zero K p)
  · rw [natCard_eq_pow_log K p]
    infer_instance

/-- **Raising to the order of a finite base field is a ring homomorphism** on every commutative
`K`-algebra. This is `FiniteField.frobeniusAlgHom`, stated for `Nat.card K` and without a
`Fintype K` instance. -/
theorem exists_ringHom_forall_apply_eq_pow_natCard (K A : Type*) [Field K] [Finite K] [CommRing A]
    [Algebra K A] : ∃ σ : A →+* A, ∀ x, σ x = x ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  exact ⟨(_root_.FiniteField.frobeniusAlgHom K A).toRingHom, fun x ↦ by simp⟩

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

section IntegerPowers

/-- Let `φ` and `ψ` be automorphisms acting as `x ↦ x ^ q`, for instance the Frobenius automorphisms
of two perfect algebras over a field with `q` elements. Every multiplicative map between the
algebras intertwines the integer powers of `φ` and `ψ`. -/
theorem map_zpow_apply_of_forall_apply_eq_pow {R S A B G : Type*} [CommSemiring R]
    [CommSemiring S] [Semiring A] [Semiring B] [Algebra R A] [Algebra S B] [FunLike G A B]
    [MonoidHomClass G A B] {φ : A ≃ₐ[R] A} {ψ : B ≃ₐ[S] B} {q : ℕ} (hφ : ∀ x, φ x = x ^ q)
    (hψ : ∀ x, ψ x = x ^ q) (f : G) (n : ℤ) (x : A) : f ((φ ^ n) x) = (ψ ^ n) (f x) :=
  apply_zpow_smul (f := f) (a := φ) (b := ψ)
    (fun x ↦ by rw [AlgEquiv.smul_def, AlgEquiv.smul_def, hφ, hψ, map_pow]) n x

/-- Let `φ` be an automorphism acting as `x ↦ x ^ q` with `1 < q`. If the integer powers `φ ^ a` and
`φ ^ b` agree on the image of an infinite domain under an injective ring homomorphism, then
`a = b`. -/
theorem eq_of_forall_zpow_apply_eq {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [CommRing B] [IsDomain B] [Infinite B] {f : B →+* A} (hf : Function.Injective f)
    {φ : A ≃ₐ[R] A} {q : ℕ} (hφ : ∀ x, φ x = x ^ q) (hq : 1 < q) {a b : ℤ}
    (h : ∀ x, (φ ^ a) (f x) = (φ ^ b) (f x)) : a = b := by
  by_contra hab
  have hm : (a - b).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (sub_ne_zero.2 hab)
  refine Polynomial.X_pow_sub_X_ne_zero (R := B) (Nat.one_lt_pow hm hq)
    (Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun x _ ↦ ?_))
  -- The power `φ ^ (a - b)` fixes `f x`, and hence so does `φ ^ (a - b).natAbs`.
  have hx : φ ^ (a - b) • f x = f x := by
    rw [sub_eq_neg_add, zpow_add, zpow_neg, mul_smul, inv_smul_eq_iff]
    simpa only [AlgEquiv.smul_def] using h x
  replace hx := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.2
    (Int.natCast_dvd.1 (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.1 hx))
  replace hx : f (x ^ q ^ (a - b).natAbs) = f x := by
    simpa only [AlgEquiv.smul_def, AlgEquiv.coe_pow, funext hφ, pow_iterate, map_pow] using hx
  simpa [sub_eq_zero] using hf hx

end IntegerPowers

section FieldRange

variable (k κ R : Type*) [Field k] [Fintype k] [Field κ] [Algebra k κ] [Field R] [PerfectField R]
  [Algebra κ R]

/-- **The Frobenius over the image of a finite field `k` in an extension `κ`**: the automorphism
`x ↦ x ^ q` of a perfect field `R` over `κ`, for `q` the number of elements of `k`. It is
`FiniteField.frobeniusAlgEquiv`, but it needs no `k`-algebra structure on `R`. -/
noncomputable def frobeniusAlgEquivFieldRange : R ≃ₐ[(algebraMap k κ).fieldRange] R :=
  let _ : Algebra k R := Algebra.compHom R (algebraMap k κ)
  .ofCommutes (FiniteField.frobeniusAlgEquiv k R (ringExpChar R)).toRingEquiv <| by
    rintro ⟨_, a, rfl⟩
    rw [AlgEquiv.coe_toRingEquiv, FiniteField.frobeniusAlgEquiv_apply, ← map_pow]
    refine congr_arg _ (Subtype.ext ?_)
    rw [SubmonoidClass.coe_pow, ← map_pow, FiniteField.pow_card]

@[simp]
theorem frobeniusAlgEquivFieldRange_apply (x : R) :
    frobeniusAlgEquivFieldRange k κ R x = x ^ Fintype.card k := by
  let _ : Algebra k R := Algebra.compHom R (algebraMap k κ)
  rw [frobeniusAlgEquivFieldRange, AlgEquiv.ofCommutes_apply, AlgEquiv.coe_toRingEquiv,
    FiniteField.frobeniusAlgEquiv_apply]

/-- For every `k`-algebra structure on `R`, the integer powers of the Frobenius over the image of
`k` in `κ` are those of the Frobenius over `k`. -/
theorem frobeniusAlgEquivFieldRange_zpow_apply [Algebra k R] (n : ℤ) (x : R) :
    (frobeniusAlgEquivFieldRange k κ R ^ n) x =
      (FiniteField.frobeniusAlgEquiv k R (ringExpChar R) ^ n) x := by
  simpa only [RingHom.id_apply] using
    map_zpow_apply_of_forall_apply_eq_pow (frobeniusAlgEquivFieldRange_apply k κ R)
      (FiniteField.frobeniusAlgEquiv_apply k R (ringExpChar R)) (RingHom.id R) n x

end FieldRange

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

end TauCeti.FiniteField

section

open FiniteField

variable {k L M : Type*} [Field k] [_root_.Finite k] [Field L] [Field M]
  [Algebra k L] [Algebra k M] [Algebra.IsAlgebraic k L] [Algebra.IsAlgebraic k M]

attribute [local instance low] Fintype.ofFinite

/-- An embedding over a finite field intertwines the arithmetic Frobenius powers. -/
theorem AlgHom.semiconj_frobeniusAlgEquivOfAlgebraic_pow (f : L →ₐ[k] M) (r : ℕ) :
    Function.Semiconj f (frobeniusAlgEquivOfAlgebraic k L ^ r : L ≃ₐ[k] L)
      (frobeniusAlgEquivOfAlgebraic k M ^ r : M ≃ₐ[k] M) := by
  intro x
  simp only [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow]

end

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
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) K).2
    (RingHom.equivZModAlgHom p K K f)
  refine ⟨n, RingHom.ext fun x ↦ ?_⟩
  have hx := congr($hn x)
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card,
    RingHom.equivZModAlgHom_apply_apply] at hx
  rw [iterateFrobenius_def]
  exact hx.symm

end

end
