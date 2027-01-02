/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Group.Irreducible.Lemmas
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Divisibility.Hom
import TauCeti.Algebra.Ring.Idempotent.Units

/-!
# Irreducibility under algebra isomorphisms, evaluation modulo an ideal and faithfulness

Irreducibility of a polynomial after extending its coefficients is invariant under an
isomorphism of algebras over the coefficient ring.

For a regular parameter `t` killed by an algebra map `ε : A →ₐ[R] B` with injective
scalar map `R → B`, evaluation at `t` reflects divisibility by powers of `X`
(`AlgHom.pow_dvd_aeval_iff`).

Since `x - c` divides `p(x) - p(c)`, a congruence `(x - c) e ≡ 0` modulo an ideal gives
`(p(x) - p(c)) e ≡ 0` for every polynomial `p` (`Polynomial.aeval_sub_algebraMap_eval_mul_mem`).
For an idempotent `e` commuting with `u`, evaluating a polynomial `P` at `u e` or `u (1 - e)`
splits as `P(u) e + P(0) • (1 - e)` or `P(u) (1 - e) + P(0) • e`
(`Polynomial.aeval_mul_of_isIdempotentElem`, `Polynomial.aeval_mul_one_sub_of_isIdempotentElem`),
and when `P(0)` is a unit and `P(u)` is invertible modulo `e`, `P(u (1 - e))` is a unit
(`Polynomial.isUnit_aeval_mul_one_sub_of_isIdempotentElem`). Polynomials congruent modulo a
polynomial vanishing at `x` take the same value at `x` (`Polynomial.aeval_eq_aeval_of_dvd_sub`).
More generally, polynomials congruent modulo `q` act identically on a right factor
killed by the evaluation of `q` (`Polynomial.aeval_mul_eq_aeval_mul_of_dvd_sub`).

For an `R[X]`-algebra `S` compatible with its `R`-algebra structure, the algebra map `R[X] → S` is
evaluation at the image of `X` (`Polynomial.algebraMap_eq_aeval`). Evaluating `f : R[X]` at a
polynomial `g` over an `R`-algebra `A` is composing the image of `f` in `A[X]` with `g`
(`Polynomial.aeval_eq_map_algebraMap_comp`). Evaluating a polynomial `F : R[X]` at the image of an
integer `m` in an `R`-algebra is the image of its value at `m`
(`Polynomial.aeval_intCast_eq_algebraMap_eval`); for an integer polynomial this is the integer cast
of its value (`Polynomial.aeval_intCast_eq_intCast_eval`); likewise, a rational polynomial at the
image of a rational number in a characteristic-zero division ring is the rational cast of its value
(`Polynomial.aeval_ratCast_eq_ratCast_eval`). For rational polynomials the values at
integers are rational, so a product of them has the same image in a field `C` whether it
is computed in one characteristic-zero field `A` or read in another coefficient field `B` of `C`
(`Finset.algebraMap_prod_aeval_intCast_eq_algebraMap_prod_ratCast_eval`).

A monic polynomial of positive degree dividing every polynomial that vanishes at `f : B` forces
`A` to act faithfully on `B` (`Polynomial.Monic.faithfulSMul_of_dvd`), evaluating `1 - C c * P`
at `u` recovers `c • P(u)` via `1 - (1 - C c * P)(u)` (`Polynomial.one_sub_aeval_one_sub_C_mul`),
evaluating `(1 - C a * X) ^ n` at `w` gives `(1 - a • w) ^ n`
(`Polynomial.aeval_one_sub_C_mul_X_pow`), and evaluating `r` read in the coordinate `v • (X - 1)`
at `B` gives `r(v • (B - 1))` (`Polynomial.aeval_map_comp_C_mul_X_sub_one`).

If `q(x) = 0` and `q` is coprime to `p`, a Bézout relation `a * q + b * p = 1` evaluated at `x`
shows that `p(x)` is a unit (`Polynomial.isUnit_aeval_of_isCoprime`). If `x` is nilpotent, it
suffices that `p(0)` is a unit (`Polynomial.isUnit_aeval_of_isNilpotent`). A product evaluation
`aeval x (p * q)` is a unit if and only if both factor evaluations are units
(`Polynomial.isUnit_aeval_mul_iff`). If `(A * B)(x) = 0` and
`u * A + v * B = 1`, then `(v * B)(x)` is idempotent
(`Polynomial.isIdempotentElem_aeval_mul_of_add_eq_one`): for an endomorphism `x`, it is the
projection onto the kernel of `A(x)` along the kernel of `B(x)`.

Evaluation at `a : R` yields scalar towers `R → R[X] → C`
(`Polynomial.isScalarTower_evalRingHom_left`) and `R[X] → R → C`
(`Polynomial.isScalarTower_evalRingHom_right`).

For commuting elements `a` and `b` of an algebra, `a - b` divides `p(a) - p(b)`
(`Commute.sub_dvd_aeval_sub_aeval`). Evaluating a polynomial at left or right multiplication by
`y` is left or right multiplication by its value at `y` (`LinearMap.aeval_mulLeft`,
`LinearMap.aeval_mulRight`).

## Attribution

`Polynomial.aeval_map_comp_C_mul_X_sub_one` is ported from a step of
`New.exists_isNormRoot_and_mem_of_mem` in
`src/Lib/GaloisRep/BaseChange/CongruenceLevelMatching.lean` of the Riemann Hypothesis repository
(<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0).
-/

public section

namespace TauCeti

open Polynomial

/-- Extending coefficients to isomorphic algebras preserves irreducibility. -/
theorem irreducible_map_iff_of_algEquiv {F K K' : Type*} [CommSemiring F] [Semiring K]
    [Semiring K'] [Algebra F K] [Algebra F K'] (ψ : K ≃ₐ[F] K') (g : F[X]) :
    Irreducible (g.map (algebraMap F K)) ↔ Irreducible (g.map (algebraMap F K')) := by
  have hψ : (ψ.toRingEquiv : K →+* K').comp (algebraMap F K) = algebraMap F K' :=
    RingHom.ext ψ.commutes
  rw [← MulEquiv.irreducible_iff (mapEquiv ψ.toRingEquiv), mapEquiv_apply, Polynomial.map_map,
    hψ]

end TauCeti

open Polynomial in
/-- If `ε : A →ₐ[R] B` kills a regular element `t` and `algebraMap R B` is injective, then
`t ^ n` divides `aeval t p` exactly when `X ^ n` divides `p`. -/
theorem AlgHom.pow_dvd_aeval_iff {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (ε : A →ₐ[R] B)
    (hi : Function.Injective (algebraMap R B)) {t : A} (he : ε t = 0)
    (ht : IsLeftRegular t) (p : R[X]) (n : ℕ) :
    t ^ n ∣ Polynomial.aeval t p ↔ Polynomial.X ^ n ∣ p := by
  refine ⟨?_, fun hd ↦ by simpa using map_dvd (Polynomial.aeval t) hd⟩
  have hreg : IsRegular (Polynomial.aeval (R := R) t Polynomial.X) := by
    rw [Polynomial.aeval_X]
    exact (Commute.isRegular_iff (Commute.all _)).mpr ht
  intro hd
  refine TauCeti.pow_dvd_of_map_pow_dvd (Polynomial.aeval t) hreg ?_ (by simpa using hd)
  intro q hq
  rw [Polynomial.aeval_X] at hq
  obtain ⟨y, hy⟩ := hq
  have hz : ε (Polynomial.aeval t q) = 0 := by rw [hy, map_mul, he, zero_mul]
  rw [← Polynomial.aeval_algHom_apply ε, he, ← Polynomial.coeff_zero_eq_aeval_zero',
    map_eq_zero_iff _ hi] at hz
  exact Polynomial.X_dvd_iff.mpr hz

namespace Polynomial

/-- For an `R[X]`-algebra `S` whose `R`-algebra structure factors through `R[X]`, the algebra map
`R[X] → S` is evaluation at the image of `X`. -/
theorem algebraMap_eq_aeval {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    [Algebra R[X] S] [IsScalarTower R R[X] S] (f : R[X]) :
    algebraMap R[X] S f = aeval (algebraMap R[X] S X) f := by
  rw [← IsScalarTower.coe_toAlgHom' R, aeval_algHom_apply, aeval_X_left_apply]

/-- Evaluating `f : R[X]` at a polynomial `g : A[X]` over an `R`-algebra `A` is composing the
image of `f` in `A[X]` with `g`. -/
theorem aeval_eq_map_algebraMap_comp {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (f : R[X]) (g : A[X]) :
    aeval g f = (f.map (algebraMap R A)).comp g := by
  rw [comp_eq_aeval, aeval_def, aeval_def, eval₂_map, IsScalarTower.algebraMap_eq R A A[X]]

/-- Evaluating a polynomial `F : R[X]` at the image of an integer `m` in an `R`-algebra `A` is the
image of `F(m)`. -/
theorem aeval_intCast_eq_algebraMap_eval {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (F : R[X]) (m : ℤ) :
    aeval (m : A) F = algebraMap R A (F.eval (m : R)) := by
  rw [← eval_map_algebraMap, eval_intCast_map]

/-- Evaluating an integer polynomial `F` at the image of an integer `m` in a ring `A` is the image
of the integer `F(m)`. -/
theorem aeval_intCast_eq_intCast_eval {A : Type*} [Ring A] (F : ℤ[X]) (m : ℤ) :
    aeval (m : A) F = ((F.eval m : ℤ) : A) := by
  rw [aeval_intCast_eq_algebraMap_eval, eq_intCast, Int.cast_id]

/-- Evaluating a rational polynomial `P` at the image of a rational number `x` in a
characteristic-zero division ring `A` is the image of the rational number `P(x)`. -/
theorem aeval_ratCast_eq_ratCast_eval {A : Type*} [DivisionRing A] [CharZero A] (P : ℚ[X])
    (x : ℚ) : aeval (x : A) P = ((P.eval x : ℚ) : A) := by
  rw [← eq_ratCast (algebraMap ℚ A) x, aeval_algebraMap_apply_eq_algebraMap_eval, eq_ratCast]

/-- Values of rational polynomials at integers are rational: for `Pⱼ : ℚ[X]` and integers `zⱼ`,
the image in a field `C` of `∏ⱼ Pⱼ(zⱼ)`, computed in a characteristic-zero field `A`, is
the image of the rational number `∏ⱼ Pⱼ(zⱼ)` read in any other field `B` of coefficients of
`C`. -/
theorem _root_.Finset.algebraMap_prod_aeval_intCast_eq_algebraMap_prod_ratCast_eval
    {ι A B C : Type*} [Field A] [CharZero A] [Field B] [Field C] [Algebra A C] [Algebra B C]
    (s : Finset ι) (P : ι → ℚ[X]) (z : ι → ℤ) :
    algebraMap A C (∏ j ∈ s, aeval (z j : A) (P j)) =
      algebraMap B C (∏ j ∈ s, (((P j).eval (z j : ℚ) : ℚ) : B)) := by
  simp only [map_prod, aeval_intCast_eq_algebraMap_eval, eq_ratCast, map_ratCast]

/-- If `(x - c) e` lies in an ideal `K`, then so does `(p(x) - p(c)) e` for every polynomial `p`,
since `x - c` divides `p(x) - p(c)`. -/
theorem aeval_sub_algebraMap_eval_mul_mem {R S : Type*} [CommSemiring R] [CommRing S]
    [Algebra R S] {K : Ideal S} {x e : S} {c : R} (he : (x - algebraMap R S c) * e ∈ K)
    (p : R[X]) : (aeval x p - algebraMap R S (p.eval c)) * e ∈ K := by
  obtain ⟨w, hw⟩ := sub_dvd_eval_sub x (algebraMap R S c) (p.map (algebraMap R S))
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] at hw
  rw [hw, mul_right_comm]
  exact K.mul_mem_right w he

/-- Evaluating a polynomial `P` at `u * e` for a commuting idempotent `e` splits along `e` and
`1 - e` as `P(u) * e + P.coeff 0 • (1 - e)`. -/
theorem aeval_mul_of_isIdempotentElem {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {u e : A} (he : IsIdempotentElem e) (hue : Commute u e) (P : R[X]) :
    aeval (u * e) P = aeval u P * e + P.coeff 0 • (1 - e) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, coeff_add, add_mul, add_smul, hp, hq]
    abel
  | monomial n a =>
    cases n with
    | zero =>
      simp only [monomial_zero_left, aeval_C, coeff_C_zero, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, ← smul_add, add_sub_cancel]
    | succ k =>
      simp only [aeval_monomial, coeff_monomial_succ, zero_smul, add_zero, hue.mul_pow,
        he.pow_succ_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Evaluating a polynomial `P` at `u * (1 - e)` for a commuting idempotent `e` splits along
`1 - e` and `e` as `P(u) * (1 - e) + P.coeff 0 • e`. -/
theorem aeval_mul_one_sub_of_isIdempotentElem {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {u e : A} (he : IsIdempotentElem e) (hue : Commute u e) (P : R[X]) :
    aeval (u * (1 - e)) P = aeval u P * (1 - e) + P.coeff 0 • e := by
  simpa only [sub_sub_cancel] using
    aeval_mul_of_isIdempotentElem he.one_sub ((Commute.one_right u).sub_right hue) P

/-- If `e` is a commuting idempotent for `u`, `P(0)` is a unit, and `P(u)` is invertible modulo
`e`, then `P(u * (1 - e))` is invertible. -/
theorem isUnit_aeval_mul_one_sub_of_isIdempotentElem {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {u e w : A} {P : R[X]} (he : IsIdempotentElem e) (hue : Commute u e)
    (hP0 : IsUnit (P.coeff 0)) (hw₁ : aeval u P * w = 1 - e) (hw₂ : w * aeval u P = 1 - e) :
    IsUnit (aeval (u * (1 - e)) P) := by
  obtain ⟨d, hd⟩ := hP0.map (algebraMap R A)
  have hde : Commute (d : A) e := by rw [hd]; exact Algebra.commutes _ _
  rw [aeval_mul_one_sub_of_isIdempotentElem he hue, add_comm (aeval u P * (1 - e)),
    Algebra.smul_def, ← hd]
  refine he.isUnit_mul_add_mul_one_sub (v := ↑d⁻¹ * e)
    (d.mul_inv_cancel_left e) ?_ hw₁ hw₂
  rw [mul_assoc, ← hde.eq, Units.inv_mul_cancel_left]

/-- If a monic polynomial `p` over `A` of positive degree divides every polynomial over `A`
that vanishes at `f : B`, then `A` acts faithfully on `B`: a nonzero constant is not divisible
by `p`. -/
theorem Monic.faithfulSMul_of_dvd {A B : Type*} [CommRing A] [Ring B] [Algebra A B] {p : A[X]}
    (hp : p.Monic) (hpos : 0 < p.natDegree) {f : B} (hdvd : ∀ q : A[X], aeval f q = 0 → p ∣ q) :
    FaithfulSMul A B := by
  rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  exact hp.not_dvd_of_natDegree_lt (C_ne_zero.mpr ha0) (by rwa [natDegree_C])
    (hdvd _ (by rwa [aeval_C]))

/-- Two polynomials congruent modulo `q` have equal evaluations at `x` after right
multiplication by `z`, provided that the evaluation of `q` at `x` kills `z`. -/
theorem aeval_mul_eq_aeval_mul_of_dvd_sub {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    {x z : B} {q p r : R[X]} (hq : aeval x q * z = 0) (h : q ∣ p - r) :
    aeval x p * z = aeval x r * z := by
  obtain ⟨s, hs⟩ := h
  rw [mul_comm q s] at hs
  simpa only [map_sub, sub_mul, map_mul, mul_assoc, hq, mul_zero, sub_eq_zero] using
    congrArg (fun f : R[X] ↦ aeval x f * z) hs

/-- Two polynomials congruent modulo a polynomial `r` vanishing at `x` take the same value at `x`:
if `r(x) = 0` and `r ∣ p - q`, then `p(x) = q(x)`. -/
theorem aeval_eq_aeval_of_dvd_sub {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x : A}
    {r p q : R[X]} (hr : aeval x r = 0) (h : r ∣ p - q) : aeval x p = aeval x q := by
  simpa only [mul_one] using
    aeval_mul_eq_aeval_mul_of_dvd_sub (x := x) (z := 1) (by simpa only [mul_one] using hr) h

/-- Evaluating `1 - C c * P` at `u` satisfies `1 - aeval u (1 - C c * P) = c • aeval u P`. -/
theorem one_sub_aeval_one_sub_C_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (u : A) (c : R) (P : R[X]) :
    1 - aeval u (1 - C c * P) = c • aeval u P := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluating `(1 - C a * X) ^ n` at `w` gives `(1 - a • w) ^ n`. -/
theorem aeval_one_sub_C_mul_X_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (w : A) (a : R) (n : ℕ) :
    aeval w ((1 - C a * X) ^ n) = (1 - a • w) ^ n := by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Reading a polynomial `r` over `O` in the coordinate `v • (X - 1)`: the value at `B` of `r` with
coefficients in `R`, composed with `C v * (X - 1)`, is the value of `r` at `v • (B - 1)`. -/
theorem aeval_map_comp_C_mul_X_sub_one {O R A : Type*} [CommSemiring O] [CommRing R] [Ring A]
    [Algebra O R] [Algebra R A] [Algebra O A] [IsScalarTower O R A] (r : O[X]) (v : R) (B : A) :
    aeval B ((r.map (algebraMap O R)).comp (C v * (X - 1))) = aeval (v • (B - 1)) r := by
  rw [aeval_comp, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def]
  simp [Algebra.smul_def]

/-- Evaluation at `a : R` yields a scalar tower `R → R[X] → C`. -/
theorem isScalarTower_evalRingHom_left (R C : Type*) [CommSemiring R] [Semiring C]
    [Algebra R C] (a : R) :
    letI := Algebra.compHom C (evalRingHom a)
    IsScalarTower R R[X] C :=
  letI := Algebra.compHom C (evalRingHom a)
  IsScalarTower.of_algebraMap_eq fun r ↦ by simp [Algebra.compHom_algebraMap_apply]

/-- Evaluation at `a : R` yields a scalar tower `R[X] → R → C`. -/
theorem isScalarTower_evalRingHom_right (R C : Type*) [CommSemiring R] [Semiring C]
    [Algebra R C] (a : R) :
    letI := Algebra.compHom R (evalRingHom a)
    letI := Algebra.compHom C (evalRingHom a)
    IsScalarTower R[X] R C :=
  letI := Algebra.compHom R (evalRingHom a)
  letI := Algebra.compHom C (evalRingHom a)
  IsScalarTower.of_algebraMap_eq fun p ↦ by simp [Algebra.compHom_algebraMap_apply]

section Bezout

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S] {x : S}

/-- The evaluation of a product of polynomials at `x` is a unit if and only if both factor
evaluations are units. -/
theorem isUnit_aeval_mul_iff {p q : R[X]} :
    IsUnit (aeval x (p * q)) ↔ IsUnit (aeval x p) ∧ IsUnit (aeval x q) := by
  rw [map_mul, ((Commute.all p q).map (aeval x)).isUnit_mul_iff]

/-- If `q(x) = 0` and `q` is coprime to `p`, then `p(x)` is a unit. -/
theorem isUnit_aeval_of_isCoprime {p q : R[X]} (hq : aeval x q = 0) (h : IsCoprime q p) :
    IsUnit (aeval x p) := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : aeval x b * aeval x p = 1 := by simpa [hq] using congrArg (aeval x) hab
  have h2 : aeval x p * aeval x b = 1 := by rw [← map_mul, mul_comm, map_mul, h1]
  exact isUnit_iff_exists.2 ⟨_, h2, h1⟩

/-- If `(A * B)(x) = 0` and `u * A + v * B = 1`, then `(v * B)(x)` is idempotent. -/
theorem isIdempotentElem_aeval_mul_of_add_eq_one {A B u v : R[X]} (huv : u * A + v * B = 1)
    (hx : aeval x (A * B) = 0) : IsIdempotentElem (aeval x (v * B)) := by
  have hvBuA : v * B * (u * A) = u * v * (A * B) := by ring
  refine (IsIdempotentElem.of_mul_add (b := aeval x (u * A)) ?_ ?_).1
  · rw [← map_mul, hvBuA, map_mul, hx, mul_zero]
  · rw [← map_add, add_comm, huv, map_one]

/-- A polynomial with invertible constant coefficient takes invertible values at nilpotent
elements. -/
theorem isUnit_aeval_of_isNilpotent {R S : Type*} [CommSemiring R] [Ring S] [Algebra R S] {x : S}
    (hx : IsNilpotent x) {p : R[X]} (hp : IsUnit (p.coeff 0)) : IsUnit (aeval x p) := by
  have hcomm : Commute x (aeval x p.divX) := by
    simpa using (Commute.all (X : R[X]) p.divX).map (aeval x)
  have h : aeval x p = algebraMap R S (p.coeff 0) + x * aeval x p.divX := by
    have h := congrArg (aeval x) (X_mul_divX_add p).symm
    rwa [map_add, map_mul, aeval_X, aeval_C, add_comm] at h
  rw [h]
  exact (hcomm.isNilpotent_mul_right hx).isUnit_add_left_of_commute (hp.map _)
    (Algebra.commutes _ _).symm

end Bezout

end Polynomial

namespace Commute

open Polynomial

/-- For commuting elements `a` and `b` of an algebra, `a - b` divides `p(a) - p(b)`. -/
theorem sub_dvd_aeval_sub_aeval {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {a b : A}
    (h : Commute a b) (p : R[X]) : a - b ∣ aeval a p - aeval b p := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  obtain ⟨c, hc⟩ := h.sub_dvd_pow_sub_pow i
  exact ⟨p.coeff i • c, by rw [← smul_sub, hc, mul_smul_comm]⟩

end Commute

namespace LinearMap

open Polynomial

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Evaluating a polynomial at left multiplication by `y` is left multiplication by its value
at `y`. -/
@[simp]
theorem aeval_mulLeft (y : A) (p : R[X]) : aeval (mulLeft R y) p = mulLeft R (aeval y p) :=
  aeval_algHom_apply (Algebra.lmul R A) y p

/-- Evaluating a polynomial at right multiplication by `x` is right multiplication by its value
at `x`. -/
@[simp]
theorem aeval_mulRight (x : A) (p : R[X]) : aeval (mulRight R x) p = mulRight R (aeval x p) := by
  ext a
  simp [aeval_eq_sum_range, pow_mulRight, Finset.mul_sum]

end LinearMap
