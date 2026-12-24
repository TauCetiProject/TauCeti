/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The coordinate ring of an elliptic curve is a Dedekind domain

For a Weierstrass curve `W` over a field `F` the coordinate ring `F[W] = F[X, Y]/(W(X, Y))` is a
free `F[X]`-module of rank two, so it is noetherian of dimension at most one for free. The content
of this file is the remaining, and only nontrivial, Dedekind axiom: `F[W]` is **integrally closed**
whenever `W` is elliptic.

The proof is the quadratic-extension calculation, run at one prime at a time. Writing
`s = a₁X + a₃` and `c = X³ + a₂X² + a₄X + a₆`, the coordinate ring carries the conjugation
`y ↦ -y - s` — the coordinate-ring form of Mathlib's `WeierstrassCurve.Affine.negY` — and an
element `z` of the function field integral over `F[X]` may be written `(p + qy)/d`. Its trace
`(2p - qs)/d` and its norm `(p² - pqs - q²c)/d²` again lie in `F(X)` and are again integral, so
`F[X]` being integrally closed forces `d ∣ 2p - qs` and `d² ∣ p² - pqs - q²c`. That divisibility
input alone forces `d ∣ p` and `d ∣ q`, which says exactly `z ∈ F[W]`.

The last step is where the curve enters, and it is a genuine use of nonsingularity rather than a
discriminant computation, so no characteristic is special. Suppose a prime `π` divides `d` but not
`q`, and let `k = F[X]/(π)`. Choosing `g` with `p ≡ gq` modulo `π`, the two divisibilities say that
`π²` divides `H = g² - gs - c` and that `π` divides `2g - s`. Then `π ∣ H` and `π ∣ H'`, and
reading `H' = g'(2g - s) - a₁g - c'` modulo `π` turns those into

* `(x₀, β)` lies on `W` over `k`, where `x₀` is the image of `X` and `β` the image of `-g`;
* `W_Y(x₀, β) = 2β + a₁x₀ + a₃ = 0`, which is `π ∣ 2g - s`;
* `W_X(x₀, β) = a₁β - (3x₀² + 2a₂x₀ + a₄) = 0`, which is `π ∣ a₁g + c'`.

That is a singular point of an elliptic curve, which is absurd. The argument is uniform in the
characteristic, unlike the familiar route through `Squarefree (4X³ + b₂X² + 2b₄X + b₆)`: in
characteristic two that polynomial is the square `(a₁X + a₃)²`.

## Main definitions

* `WeierstrassCurve.Affine.CoordinateRing.conj`: the conjugation involution of `R[W]` over
  `R[X]`, sending `y` to `-y - (a₁X + a₃)`.

## Main results

* `WeierstrassCurve.Affine.CoordinateRing.mul_conj`: `x * conj x` is the norm of `x`.
* `WeierstrassCurve.Affine.CoordinateRing.add_conj`: `x + conj x` is the trace of `x`.
* `WeierstrassCurve.Affine.CoordinateRing.trace_smul_basis`: the trace on the basis `{1, Y}`.
* `WeierstrassCurve.Affine.isIntegralClosure_coordinateRing`: the coordinate ring of an elliptic
  curve over a field is the integral closure of `F[X]` in the function field.
* `WeierstrassCurve.Affine.isIntegrallyClosed_coordinateRing`: the coordinate ring of an
  elliptic curve over a field is integrally closed.
* `WeierstrassCurve.Affine.dimensionLEOne_coordinateRing`: the coordinate ring over a field has
  dimension at most one.
* `WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed`: an integrally
  closed coordinate ring is a Dedekind domain.
* `WeierstrassCurve.Affine.isDedekindDomain_coordinateRing`: the coordinate ring of an elliptic
  curve over a field is a Dedekind domain.

The three statements about an elliptic curve are instances, so `[W.IsElliptic]` alone supplies
them. Integral closedness is the normality input to the induced map on points
`Isogeny.toPointHom`, and the Dedekind property is what identifies the affine places of the
function field with the maximal ideals of the coordinate ring.

## Provenance

Not ported; these are direct proofs. Mathlib knows the coordinate ring, its `R[X]`-basis `{1, Y}`
and the norm of `p • 1 + q • Y` (`WeierstrassCurve.Affine.CoordinateRing.norm_smul_basis`), all of
which are used here, but has no normality or Dedekind statement about it. The trace calculation
follows the basis computation in `CoordinateRing.norm_smul_basis`.

`isDedekindDomain_coordinateRing_of_isIntegrallyClosed` asks normality and nothing else because
the coordinate ring is module-finite over `F[X]`, which carries Noetherianity and dimension at
most one across; for an elliptic curve `isIntegrallyClosed_coordinateRing` then supplies the
normality.
-/

public section

open Polynomial Polynomial.Bivariate

namespace WeierstrassCurve.Affine

open CoordinateRing

namespace CoordinateRing

/-! ## Conjugation on the coordinate ring -/

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

/-- Substituting `-Y - (a₁X + a₃)` for `Y` leaves the Weierstrass polynomial unchanged: the two
roots of `W(X, ·)` are `y` and its conjugate `-y - (a₁X + a₃)`. -/
lemma eval₂_negPolynomial_polynomial :
    W.polynomial.eval₂ (C : R[X] →+* R[X][Y]) W.negPolynomial = W.polynomial := by
  rw [polynomial, negPolynomial]
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
  ring1

/-- **The class of a constant polynomial is its image under `algebraMap`.** `AdjoinRoot.mk_C` in
the `algebraMap` spelling that rewriting wants.

Public because it is the canonical form of an identity that consumers otherwise re-prove: it is
the coordinate-ring half of every `mk W (C p)` computation, and composing it with
`IsScalarTower.algebraMap_apply` carries the class all the way into the function field. -/
lemma mk_C_eq_algebraMap (r : R[X]) :
    mk W (C r) = algebraMap R[X] W.CoordinateRing r := by
  simp [AdjoinRoot.algebraMap_eq]

private lemma smul_mk_eq_mk
    (p q : R[X]) (f : R[X][Y]) :
    p • (1 : W.CoordinateRing) + q • mk W f = mk W (C p + C q * f) := by
  simp only [smul, mul_one, ← map_mul, ← map_add]

private noncomputable def conjHom : W.CoordinateRing →ₐ[R[X]] W.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.polynomial (Algebra.ofId R[X] W.CoordinateRing)
    (mk W W.negPolynomial) <| by
      have h := Polynomial.hom_eval₂ W.polynomial (C : R[X] →+* R[X][Y]) (mk W) W.negPolynomial
      rw [eval₂_negPolynomial_polynomial, AdjoinRoot.mk_self] at h
      exact h.symm

@[simp]
private lemma conjHom_mk_Y :
    conjHom W (AdjoinRoot.root W.polynomial) = mk W W.negPolynomial :=
  AdjoinRoot.liftAlgHom_root ..

@[simp]
private lemma conjHom_mk_C (r : R[X]) :
    conjHom W (AdjoinRoot.of W.polynomial r) = mk W (C r) := by
  simpa only [AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_C] using (conjHom W).commutes r

private lemma conjHom_conjHom (x : W.CoordinateRing) : conjHom W (conjHom W x) = x := by
  have h : (conjHom W).comp (conjHom W) = AlgHom.id R[X] W.CoordinateRing := by
    refine AdjoinRoot.algHom_ext ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, conjHom_mk_Y, negPolynomial, map_sub,
      map_neg, AdjoinRoot.mk_X, AdjoinRoot.mk_C, conjHom_mk_C]
    ring
  exact DFunLike.congr_fun h x

/-- The conjugation involution of the coordinate ring `R[W]` over `R[X]`, sending `y` to
`-y - (a₁X + a₃)`. It is the coordinate-ring form of `WeierstrassCurve.Affine.negY`: the pullback
of the involution `(x, y) ↦ (x, -y - a₁x - a₃)` of the curve. -/
noncomputable def conj : W.CoordinateRing ≃ₐ[R[X]] W.CoordinateRing :=
  AlgEquiv.ofAlgHom (conjHom W) (conjHom W)
    (AlgHom.ext fun x => conjHom_conjHom W x) (AlgHom.ext fun x => conjHom_conjHom W x)

private lemma conj_apply (x : W.CoordinateRing) : conj W x = conjHom W x := by
  simp only [conj, AlgEquiv.ofAlgHom_apply]

/-- Conjugation sends the coordinate `y` to `-y - (a₁X + a₃)`. -/
@[simp]
lemma conj_mk_Y : conj W (AdjoinRoot.root W.polynomial) = mk W W.negPolynomial := by
  rw [conj_apply, conjHom_mk_Y]

/-- Conjugation fixes the coefficient ring `R[X]`. -/
@[simp]
lemma conj_mk_C (r : R[X]) : conj W (AdjoinRoot.of W.polynomial r) = mk W (C r) := by
  rw [conj_apply, conjHom_mk_C]

/-- Conjugation is an involution. -/
@[simp]
lemma conj_conj (x : W.CoordinateRing) : conj W (conj W x) = x := by
  simpa only [conj_apply] using conjHom_conjHom W x

/-- In the basis `{1, Y}`, conjugation sends the element with coordinates `(p, q)` to the
polynomial representative `p + q * W.negPolynomial`. -/
lemma conj_smul_basis (p q : R[X]) :
    conj W (p • (1 : W.CoordinateRing) + q • mk W Y) =
      mk W (C p + C q * W.negPolynomial) := by
  rw [smul_mk_eq_mk]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, conj_mk_C, conj_mk_Y]

/-- The trace of an element with coordinates `(p, q)` in the basis `{1, Y}`. -/
lemma trace_smul_basis (p q : R[X]) :
    Algebra.trace R[X] W.CoordinateRing (p • (1 : W.CoordinateRing) + q • mk W Y) =
      2 * p - q * (C W.a₁ * X + C W.a₃) := by
  simp_rw [Algebra.trace_eq_matrix_trace (CoordinateRing.basis W), Matrix.trace_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, basis_zero, mul_one, basis_one, smul_basis_mul_Y, map_add,
    add_apply, map_smul, smul_apply, ← basis_zero, ← basis_one,
    Module.Basis.repr_self_apply, ite_eq_left, one_ne_zero, zero_ne_one, ite_false, smul_eq_mul]
  ring1

/-- The sum of an element of the coordinate ring and its conjugate is its trace. -/
@[simp]
lemma add_conj (x : W.CoordinateRing) :
    x + conj W x = algebraMap R[X] W.CoordinateRing (Algebra.trace R[X] W.CoordinateRing x) := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq x
  rw [trace_smul_basis, conj_smul_basis, smul_mk_eq_mk, ← map_add, ← mk_C_eq_algebraMap]
  congr 1
  simp only [negPolynomial, map_sub, map_mul, map_ofNat]
  ring1

/-- The product of an element of the coordinate ring and its conjugate is its norm. -/
@[simp]
lemma mul_conj (x : W.CoordinateRing) :
    x * conj W x = algebraMap R[X] W.CoordinateRing (Algebra.norm R[X] x) := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq x
  rw [conj_smul_basis, ← mk_C_eq_algebraMap, AdjoinRoot.mk_C, coe_norm_smul_basis,
    smul_mk_eq_mk, ← map_mul, negPolynomial]

end CoordinateRing

/-! ## The divisibility core -/

section CommRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

/-- **The `X`-derivative vanishes as well.** Write `H = g² - gs - c` for the Weierstrass polynomial
read at `Y = -g`. A square divisor of `H` divides its derivative, and that derivative splits as
`H' = g'(2g - s) - (a₁g + c')`, so a divisor of `2g - s` is left dividing `a₁g + c'`. Modulo `π`
this says `W_X` vanishes at the point once `W_Y` does.

Neither primality of `π` nor any field structure is used: this is the chain rule and
`Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd`. -/
private theorem dvd_a₁_mul_add_of_dvd_two_mul_sub_of_sq_dvd
    {π g : R[X]}
    (hs : π ∣ 2 * g - (C W.a₁ * X + C W.a₃))
    (hsq : π ^ 2 ∣ g ^ 2 - g * (C W.a₁ * X + C W.a₃) -
      (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) :
    π ∣ C W.a₁ * g + (3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄) := by
  have hd : derivative (g ^ 2 - g * (C W.a₁ * X + C W.a₃) -
      (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) =
      derivative g * (2 * g - (C W.a₁ * X + C W.a₃)) -
        (C W.a₁ * g + (3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄)) := by
    simp only [derivative_sub, derivative_mul, derivative_pow, derivative_add, derivative_C,
      derivative_X, map_ofNat, Nat.cast_ofNat]
    ring1
  have hd' : π ∣ derivative g * (2 * g - (C W.a₁ * X + C W.a₃)) -
      (C W.a₁ * g + (3 * X ^ 2 + 2 * C W.a₂ * X + C W.a₄)) := by
    rw [← hd]
    simpa using Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hsq
  simpa using dvd_sub (hs.mul_left (derivative g)) hd'

/-- **No non-unit square divides `H = g² - gs - c` once the non-unit divides `2g - s`.** This is
where the curve enters, and it is the one step that uses ellipticity. In the nonzero quotient ring
`k = R[X]/(π)` the three divisibilities say that `(x₀, β)` lies on `W` over `k`, with `x₀` the
image of `X` and `β` that of `-g`, and that both partial derivatives vanish there:

* `π ∣ H` gives the equation of `W`;
* `π ∣ 2g - s` gives `W_Y(x₀, β) = 2β + a₁x₀ + a₃ = 0`;
* `π ∣ a₁g + c'` gives `W_X(x₀, β) = a₁β - (3x₀² + 2a₂x₀ + a₄) = 0`; this is the third divisibility
  and it comes from the other two, by `dvd_a₁_mul_add_of_dvd_two_mul_sub_of_sq_dvd`.

That is a singular point of an elliptic curve. The argument is uniform in the characteristic,
unlike the route through `Squarefree (4X³ + b₂X² + 2b₄X + b₆)`, and needs no primality of `π` and
no field structure on `k`: nonsingularity of every point of an elliptic curve holds over any
nonzero commutative ring. -/
private theorem not_sq_dvd_of_dvd_two_mul_sub
    [W.IsElliptic] {π g : R[X]} (hπ : ¬IsUnit π)
    (hs : π ∣ 2 * g - (C W.a₁ * X + C W.a₃)) :
    ¬π ^ 2 ∣ g ^ 2 - g * (C W.a₁ * X + C W.a₃) -
      (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  intro hsq
  have : Nontrivial (AdjoinRoot π) :=
    ⟨⟨1, 0, fun h => hπ (isUnit_of_dvd_one (AdjoinRoot.mk_eq_zero.mp (by rwa [map_one])))⟩⟩
  have hev : ∀ r : R[X], π ∣ r → aeval (AdjoinRoot.root π) r = 0 := fun r hr => by
    rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_eq_zero.mpr hr
  have h₁ := hev _ ((dvd_pow_self π two_ne_zero).trans hsq)
  have h₂ := hev _ hs
  have h₃ := hev _ (dvd_a₁_mul_add_of_dvd_two_mul_sub_of_sq_dvd W hs hsq)
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, aeval_C, aeval_X] at h₁ h₂ h₃
  have key : (W.map (algebraMap R (AdjoinRoot π))).Nonsingular (AdjoinRoot.root π)
      (-aeval (AdjoinRoot.root π) g) := equation_iff_nonsingular.mp <| by
    rw [equation_iff']
    simp only [_root_.WeierstrassCurve.map_a₁, _root_.WeierstrassCurve.map_a₂,
      _root_.WeierstrassCurve.map_a₃, _root_.WeierstrassCurve.map_a₄,
      _root_.WeierstrassCurve.map_a₆]
    linear_combination h₁
  rw [nonsingular_iff'] at key
  refine key.2.elim (fun h => h ?_) fun h => h ?_
  · simp only [_root_.WeierstrassCurve.map_a₁, _root_.WeierstrassCurve.map_a₂,
      _root_.WeierstrassCurve.map_a₄]
    linear_combination -h₃
  · simp only [_root_.WeierstrassCurve.map_a₁, _root_.WeierstrassCurve.map_a₃]
    linear_combination -h₂

end CommRing

section Field

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- **Away from `q`, the pair `(p, q)` collapses to a single `g`.** A prime not dividing `q` is
invertible in the residue field, so `p ≡ gq` modulo `π` for some `g`; substituting that into the
trace and norm divisibilities and cancelling the factors of `q` — legitimate since `π` is prime
and misses `q` — leaves the same two divisibilities for the pair `(g, 1)`.

This step is pure divisibility bookkeeping: the curve is not used, and `W` need not be
elliptic. -/
private theorem exists_dvd_two_mul_sub_and_sq_dvd_of_not_dvd
    {π p q : F[X]} (hπ : Prime π)
    (hq : ¬π ∣ q) (ht : π ∣ 2 * p - q * (C W.a₁ * X + C W.a₃))
    (hn : π ^ 2 ∣ p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) :
    ∃ g : F[X], π ∣ 2 * g - (C W.a₁ * X + C W.a₃) ∧
      π ^ 2 ∣ g ^ 2 - g * (C W.a₁ * X + C W.a₃) -
        (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  have : Fact (Irreducible π) := ⟨hπ.irreducible⟩
  have hqk : AdjoinRoot.mk π q ≠ 0 := fun h => hq (AdjoinRoot.mk_eq_zero.mp h)
  -- choose `g` with `p ≡ g * q` modulo `π`
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (AdjoinRoot.mk π p / AdjoinRoot.mk π q)
  obtain ⟨p₁, hp₁⟩ : π ∣ p - g * q := AdjoinRoot.mk_eq_zero.mp <| by
    rw [map_sub, map_mul, hg, div_mul_cancel₀ _ hqk, sub_self]
  -- transport the two divisibilities to `g`
  obtain ⟨f, hf⟩ : π ∣ 2 * g - (C W.a₁ * X + C W.a₃) := by
    have hprod : π ∣ q * (2 * g - (C W.a₁ * X + C W.a₃)) := by
      obtain ⟨t₁, ht₁⟩ := ht
      exact ⟨t₁ - 2 * p₁, by linear_combination ht₁ - 2 * hp₁⟩
    exact (hπ.dvd_or_dvd hprod).resolve_left hq
  refine ⟨g, ⟨f, hf⟩, ?_⟩
  refine hπ.pow_dvd_of_dvd_mul_left (a := q ^ 2) 2 (fun h => hq (hπ.dvd_of_dvd_pow h)) ?_
  obtain ⟨n₁, hn₁⟩ := hn
  exact ⟨n₁ - p₁ * q * f - p₁ ^ 2, by
    linear_combination hn₁ -
      (p + g * q + π * p₁ - q * (C W.a₁ * X + C W.a₃)) * hp₁ - π * p₁ * q * hf⟩

/-- Over a field, a prime dividing the trace `2p - qs` and whose square divides the norm
`p² - pqs - q²c` divides both `p` and `q`. This is where the curve enters: the alternative is a
singular point of `W` over the residue field of the prime. -/
private theorem dvd_and_dvd_of_prime
    [W.IsElliptic] {π p q : F[X]} (hπ : Prime π)
    (ht : π ∣ 2 * p - q * (C W.a₁ * X + C W.a₃))
    (hn : π ^ 2 ∣ p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) :
    π ∣ p ∧ π ∣ q := by
  have hq : π ∣ q := by
    by_contra hq
    obtain ⟨g, hs, hsq⟩ := exists_dvd_two_mul_sub_and_sq_dvd_of_not_dvd W
        hπ hq ht hn
    exact not_sq_dvd_of_dvd_two_mul_sub W hπ.not_isUnit hs hsq
  refine ⟨?_, hq⟩
  obtain ⟨q₁, rfl⟩ := hq
  refine hπ.dvd_of_dvd_pow (n := 2) ?_
  obtain ⟨n₁, hn₁⟩ := dvd_trans (dvd_pow_self π two_ne_zero) hn
  exact ⟨n₁ + p * q₁ * (C W.a₁ * X + C W.a₃) +
    π * q₁ ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆), by linear_combination hn₁⟩

/-- The divisibility core: a denominator dividing the trace and whose square divides the norm
divides both coordinates. -/
private theorem dvd_and_dvd
    [W.IsElliptic] (d : F[X]) : ∀ p q : F[X], d ≠ 0 →
    d ∣ 2 * p - q * (C W.a₁ * X + C W.a₃) →
    d ^ 2 ∣ p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) →
    d ∣ p ∧ d ∣ q := by
  refine UniqueFactorizationMonoid.induction_on_prime d (fun p q hd => absurd rfl hd)
    (fun u hu p q _ _ _ => ⟨hu.dvd, hu.dvd⟩) fun a π ha hπ ih p q _ ht hn => ?_
  obtain ⟨hp, hq⟩ := dvd_and_dvd_of_prime W hπ ((dvd_mul_right π a).trans
      ht)
    (dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_right π a) 2) hn)
  obtain ⟨p', rfl⟩ := hp
  obtain ⟨q', rfl⟩ := hq
  have ht' : a ∣ 2 * p' - q' * (C W.a₁ * X + C W.a₃) := by
    refine (mul_dvd_mul_iff_left hπ.ne_zero).mp ?_
    have htrace : π * (2 * p' - q' * (C W.a₁ * X + C W.a₃)) =
        2 * (π * p') - π * q' * (C W.a₁ * X + C W.a₃) := by ring
    rw [htrace]
    exact ht
  have hn' : a ^ 2 ∣ p' ^ 2 - p' * q' * (C W.a₁ * X + C W.a₃) -
      q' ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
    refine (mul_dvd_mul_iff_left (pow_ne_zero 2 hπ.ne_zero)).mp ?_
    have hnorm : π ^ 2 * (p' ^ 2 - p' * q' * (C W.a₁ * X + C W.a₃) -
        q' ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) =
        (π * p') ^ 2 - π * p' * (π * q') * (C W.a₁ * X + C W.a₃) -
          (π * q') ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by ring
    rw [hnorm, ← mul_pow]
    exact hn
  obtain ⟨hp', hq'⟩ := ih p' q' ha ht' hn'
  exact ⟨mul_dvd_mul_left π hp', mul_dvd_mul_left π hq'⟩

end Field

/-! ## Trace and norm divisibility over the function field -/

section FunctionField

open TauCeti (dvd_of_isIntegral_div)

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

/-- The conjugation involution of the total fraction ring of `R[W]` over `R[X]`. -/
private noncomputable def conjFunctionField :
    W.FunctionField ≃ₐ[R[X]] W.FunctionField :=
  IsFractionRing.algEquivOfAlgEquiv (CoordinateRing.conj W)

variable [IsDomain R]

/-- Conjugation moves only the numerator of `b / d`, because it fixes `R[X]`. -/
private theorem conjFunctionField_apply_div
    (b : W.CoordinateRing) (d : R[X]) :
    conjFunctionField W (algebraMap W.CoordinateRing W.FunctionField b /
        algebraMap R[X] W.FunctionField d) =
      algebraMap W.CoordinateRing W.FunctionField
          (CoordinateRing.conj W b) /
        algebraMap R[X] W.FunctionField d := by
  rw [map_div₀, conjFunctionField,
      IsFractionRing.algEquivOfAlgEquiv_algebraMap, AlgEquiv.commutes]

variable [IsIntegrallyClosed R]

/-- **The trace of an integral quotient is divisible by the denominator.** For `w = b / d` with `b`
in the coordinate ring and `d` in `R[X]`, writing `b = p + q Y` in the basis, the trace of `w` is
`w + σw = (2p - q(a₁X + a₃)) / d`, whose numerator is the trace of `b`. Both summands are integral
over `R[X]`, hence so is the quotient, and that forces `d ∣ 2p - q(a₁X + a₃)`.

Ellipticity of `W` is not needed here, and is not assumed. -/
private theorem dvd_trace_of_isIntegral_div
    {b : W.CoordinateRing} {d p q : R[X]}
    (hd0 : d ≠ 0) (hpq : p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y = b)
    (hz : IsIntegral R[X] (algebraMap W.CoordinateRing W.FunctionField b /
      algebraMap R[X] W.FunctionField d)) :
    d ∣ 2 * p - q * (C W.a₁ * X + C W.a₃) := by
  refine dvd_of_isIntegral_div (L := W.FunctionField) hd0 ?_
  have hsum : algebraMap R[X] W.FunctionField (2 * p - q * (C W.a₁ * X + C W.a₃)) /
      algebraMap R[X] W.FunctionField d =
      algebraMap W.CoordinateRing W.FunctionField b / algebraMap R[X] W.FunctionField d +
        conjFunctionField W (algebraMap W.CoordinateRing W.FunctionField b /
          algebraMap R[X] W.FunctionField d) := by
    rw [conjFunctionField_apply_div, ← add_div, ← map_add,
      IsScalarTower.algebraMap_apply R[X] W.CoordinateRing W.FunctionField, ← hpq,
      CoordinateRing.add_conj, CoordinateRing.trace_smul_basis]
  rw [hsum]
  exact hz.add (hz.map (conjFunctionField W : W.FunctionField →ₐ[R[X]]
      W.FunctionField))

/-- **The norm of an integral quotient is divisible by the square of the denominator.** The
companion of `dvd_trace_of_isIntegral_div`: the norm of `w = b / d` is
`w · σw = Norm(b) / d²`, and `Norm(b)` is `p² - pq(a₁X + a₃) - q²(X³ + a₂X² + a₄X + a₆)` in the
basis. Integrality of that product forces `d² ∣ Norm(b)`.

Ellipticity of `W` is not needed here either. -/
private theorem sq_dvd_norm_of_isIntegral_div
    {b : W.CoordinateRing} {d p q : R[X]}
    (hd0 : d ≠ 0) (hpq : p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y = b)
    (hz : IsIntegral R[X] (algebraMap W.CoordinateRing W.FunctionField b /
      algebraMap R[X] W.FunctionField d)) :
    d ^ 2 ∣ p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  refine dvd_of_isIntegral_div (L := W.FunctionField) (pow_ne_zero 2 hd0) ?_
  have hnorm : Algebra.norm R[X] b = p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
    rw [← hpq, norm_smul_basis]
  have hprod : algebraMap R[X] W.FunctionField (p ^ 2 - p * q * (C W.a₁ * X + C W.a₃) -
      q ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) /
      algebraMap R[X] W.FunctionField (d ^ 2) =
      (algebraMap W.CoordinateRing W.FunctionField b / algebraMap R[X] W.FunctionField d) *
        conjFunctionField W (algebraMap W.CoordinateRing W.FunctionField b /
          algebraMap R[X] W.FunctionField d) := by
    rw [conjFunctionField_apply_div, div_mul_div_comm, ← map_mul, ← hnorm,
      CoordinateRing.mul_conj,
      ← IsScalarTower.algebraMap_apply R[X] W.CoordinateRing W.FunctionField, map_pow, pow_two]
  rw [hprod]
  exact hz.mul (hz.map (conjFunctionField W : W.FunctionField →ₐ[R[X]]
      W.FunctionField))

end FunctionField

/-! ## Integral closedness -/

section IntegrallyClosed

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- Every element of the function field of an elliptic curve that is integral over `F[X]` already
lies in the coordinate ring. -/
private theorem exists_algebraMap_eq
    [W.IsElliptic] {z : W.FunctionField}
    (hz : IsIntegral F[X] z) :
    ∃ b : W.CoordinateRing, algebraMap W.CoordinateRing W.FunctionField b = z := by
  -- write `z = b / d` with `b` in the coordinate ring and `d` in `F[X]`; the function field is
  -- the localisation at the image of `nonZeroDivisors F[X]`, so the denominator is a polynomial
  obtain ⟨⟨b, m, hm⟩, hbm⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid W.CoordinateRing (nonZeroDivisors F[X])) z
  obtain ⟨d, hd, rfl⟩ := hm
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hdK : algebraMap F[X] W.FunctionField d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] W.FunctionField)).mpr hd0
  obtain rfl : algebraMap W.CoordinateRing W.FunctionField b /
      algebraMap F[X] W.FunctionField d = z := by
    rw [eq_comm, eq_div_iff hdK,
      IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField, hbm]
  -- the trace and the norm of `z`
  obtain ⟨p, q, hpq⟩ := exists_smul_basis_eq b
  have htr := dvd_trace_of_isIntegral_div W hd0 hpq hz
  have hnm := sq_dvd_norm_of_isIntegral_div W hd0 hpq hz
  -- conclude
  obtain ⟨hdp, hdq⟩ := dvd_and_dvd W d p q hd0 htr hnm
  obtain ⟨p', rfl⟩ := hdp
  obtain ⟨q', rfl⟩ := hdq
  refine ⟨p' • 1 + q' • CoordinateRing.mk W Y, ?_⟩
  rw [eq_div_iff hdK, IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    ← map_mul, ← hpq]
  congr 1
  simp only [smul, ← CoordinateRing.mk_C_eq_algebraMap, map_mul]
  ring1

variable {W} in
/-- **The coordinate ring of an elliptic curve is the integral closure of `F[X]` in its function
field.** An element of `F(W)` integral over `F[X]` lies in `F[W]`, and conversely every element of
`F[W]` is integral over `F[X]`, since `F[W]` is a finite `F[X]`-module. -/
instance isIntegralClosure_coordinateRing [W.IsElliptic] :
    IsIntegralClosure W.CoordinateRing F[X] W.FunctionField where
  algebraMap_injective := FaithfulSMul.algebraMap_injective _ _
  isIntegral_iff :=
    ⟨exists_algebraMap_eq W, by
      rintro ⟨b, rfl⟩
      exact (Algebra.IsIntegral.isIntegral b).algebraMap⟩

variable {W} in
/-- **The coordinate ring of an elliptic curve is integrally closed.** This is the normality half
of the statement that it is a Dedekind domain, and the input that the induced map on points of an
isogeny consumes. -/
instance isIntegrallyClosed_coordinateRing [W.IsElliptic] : IsIntegrallyClosed W.CoordinateRing :=
  have := IsIntegrallyClosedIn.of_isIntegralClosure F[X] (A := W.CoordinateRing)
    (B := W.FunctionField)
  IsIntegrallyClosed.of_isIntegrallyClosedIn W.CoordinateRing W.FunctionField

/-- **The coordinate ring has dimension at most one**, being integral over `F[X]`. -/
theorem dimensionLEOne_coordinateRing : Ring.DimensionLEOne W.CoordinateRing :=
  have : Algebra.IsIntegral F[X] W.CoordinateRing := .of_finite _ _
  .of_isIntegral F[X] _

/-- **An integrally closed coordinate ring is a Dedekind domain.** -/
theorem isDedekindDomain_coordinateRing_of_isIntegrallyClosed
    [IsIntegrallyClosed W.CoordinateRing] : IsDedekindDomain W.CoordinateRing :=
  -- the coordinate ring is finite over `F[X]`, hence Noetherian, so only normality is assumed
  { __ := W.dimensionLEOne_coordinateRing }

variable {W} in
/-- **The coordinate ring of an elliptic curve is a Dedekind domain.** -/
instance isDedekindDomain_coordinateRing [W.IsElliptic] : IsDedekindDomain W.CoordinateRing :=
  isDedekindDomain_coordinateRing_of_isIntegrallyClosed W

end IntegrallyClosed

end WeierstrassCurve.Affine
