/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Automorphism
public import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism
public import TauCeti.FieldTheory.FunctionField.Hermitian.WeierstrassGaps
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.FunctionField.Automorphism.WeierstrassGaps

/-!
# The automorphism orbit of the place at infinity of a Hermitian function field

Let `x, y` be Hermitian coordinates on `F / K` with parameter `q = p ^ n ≥ 3`, where `p` is the
exponential characteristic of `K`, so `F = K(x, y)` with `x` transcendental and
`y ^ q + y = x ^ (q + 1)`. Let `P_∞` be the unique pole of `x`. This file shows that the orbit of
`P_∞` under the `K`-automorphisms of `F` has at most `q ^ 3 + 1` elements: every other place in the
orbit is the rational place at a point `(a, b)` of the affine curve with `a ^ (q ^ 2) = a`, and
distinct places of the orbit lie over distinct such points.

The argument uses the tangent function `T = y - b - a ^ q (x - a)` at a rational place `Q ≠ P_∞`
with `x(Q) = a`, `y(Q) = b`. It satisfies `T ^ q + T = (x - a) ^ q (x - a ^ (q ^ 2))`, its only pole
is `P_∞`, of order at most `q + 1`, and so it has at most `q + 1` zeros counted with degree.

* The Weierstrass semigroup at `P_∞` is `⟨q, q + 1⟩`, whose largest gap is `2g - 1 = q ^ 2 - q - 1`.
  Hence `(q - 2)(q + 1) P_∞ = (2g - 2) P_∞` is a canonical divisor.
* If `Q = σ P_∞`, the divisor `(q - 2)(q + 1) Q` is canonical as well, so
  `(q - 2)(q + 1) (Q - P_∞)` is the divisor of a function `z`.
* If `T` had a zero of order exactly `q` at `Q`, then `T ^ (q - 2) / z` would have a pole of order
  `q - 2` at `Q` and no other pole. But `q - 2` is a gap at `P_∞`, hence at `Q`.
* So `T` has a zero of order `q + 1` at `Q`. Comparing with
  `ord_Q T = q · ord_Q (x - a) + ord_Q (x - a ^ (q ^ 2))` forces `a ^ (q ^ 2) = a`.

Two places of the orbit over the same point would both be zeros of order `q + 1` of the same
tangent, which is impossible. Finally the points `(a, b)` with `a ^ (q ^ 2) = a` and
`b ^ q + b = a ^ (q + 1)` number at most `q ^ 2 · q = q ^ 3`.

## Main results

* `TauCeti.encard_setOf_pow_eq_self_and_pow_add_self_eq_pow_le`: over a domain, the system
  `a ^ (q ^ 2) = a`, `b ^ q + b = a ^ (q + 1)` has at most `q ^ 3` solutions.
* `TauCeti.IsHermitianCoordinates.divisorClass_zsmul_ofPoint_eq_canonicalClass`: when `q = 0` in
  `K`, the divisor `(q - 2)(q + 1) P_∞` is canonical.
* `TauCeti.IsHermitianCoordinates.pow_pow_sq_eq_self_of_mem_orbit`: a place `Q ≠ P_∞` in the orbit
  of `P_∞` has `x(Q) ^ (q ^ 2) = x(Q)`.
* `TauCeti.IsHermitianCoordinates.ord_sub_sub_mul_sub_eq_of_mem_orbit`: at such a place the tangent
  `y - b - a ^ q (x - a)` has a zero of order `q + 1`.
* `TauCeti.IsHermitianCoordinates.encard_orbit_le`: the orbit of `P_∞` has at most `q ^ 3 + 1`
  elements.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.6.2, Theorem 1.6.8 and Section 6.4.
* H. Stichtenoth, *Über die Automorphismengruppe eines algebraischen Funktionenkörpers von
  Primzahlcharakteristik. Teil II*, Arch. Math. 24 (1973), 615--631.
-/

public section

open TauCeti.AlgebraicGeometry

namespace TauCeti

section Parameters

open _root_.Polynomial

/-- Over a domain, the system `a ^ (q ^ 2) = a`, `b ^ q + b = a ^ (q + 1)` has at most `q ^ 3`
solutions: at most `q ^ 2` values of `a`, each with at most `q` values of `b`. Over an algebraic
closure of `𝔽_q` these are the `q ^ 3` affine `𝔽_{q ^ 2}`-rational points of the Hermitian
curve. -/
theorem encard_setOf_pow_eq_self_and_pow_add_self_eq_pow_le {R : Type*} [CommRing R] [IsDomain R]
    {q : ℕ} (hq : 1 < q) :
    {u : R × R | u.1 ^ q ^ 2 = u.1 ∧ u.2 ^ q + u.2 = u.1 ^ (q + 1)}.encard ≤ (q ^ 3 : ℕ) := by
  classical
  have hq2 : 1 < q ^ 2 := Nat.one_lt_pow two_ne_zero hq
  have hA : (X ^ q ^ 2 - X : R[X]).natDegree = q ^ 2 := natDegree_X_pow_sub_X hq2
  have hA0 : (X ^ q ^ 2 - X : R[X]) ≠ 0 := X_pow_sub_X_ne_zero hq2
  have hB (c : R) : (X ^ q + X - C c : R[X]).natDegree = q := by
    rw [add_sub_assoc, natDegree_add_eq_left_of_natDegree_lt] <;>
      simp [hq]
  have hB0 (c : R) : (X ^ q + X - C c : R[X]) ≠ 0 := fun h0 ↦ by
    have := hB c
    rw [h0, natDegree_zero] at this
    omega
  let A := (X ^ q ^ 2 - X : R[X]).roots.toFinset
  let B (a : R) := ((X ^ q + X - C (a ^ (q + 1)) : R[X]).roots.toFinset).image (Prod.mk a)
  calc {u : R × R | u.1 ^ q ^ 2 = u.1 ∧ u.2 ^ q + u.2 = u.1 ^ (q + 1)}.encard
      ≤ ((A.biUnion B : Finset (R × R)) : Set (R × R)).encard := by
        refine Set.encard_le_encard fun u ⟨ha, hb⟩ ↦ ?_
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, A, B,
          Multiset.mem_toFinset, mem_roots hA0, mem_roots (hB0 _), Finset.mem_image]
        exact ⟨u.1, by simp [ha], u.2, by simp [hb], rfl⟩
    _ ≤ (q ^ 3 : ℕ) := by
        rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
        calc (A.biUnion B).card ≤ A.card * q := Finset.card_biUnion_le_card_mul _ _ _ fun a _ ↦
              Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
                ((card_roots' _).trans (hB _).le))
          _ ≤ q ^ 2 * q := Nat.mul_le_mul_right _
              ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hA.le))
          _ = q ^ 3 := by ring

end Parameters

end TauCeti

namespace TauCeti.IsHermitianCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

section ExpChar

variable {p n : ℕ} [ExpChar K p] {x y : F} (h : IsHermitianCoordinates K (p ^ n) x y)
include h

/-- **Rational points lie on the affine curve**: if `x ≡ a` and `y ≡ b` modulo a place `Q` at which
`x` is regular, then `b ^ q + b = a ^ (q + 1)`. -/
theorem pow_add_self_eq_pow_succ {Q : Place K F} {a b : K} (hxQ : 0 ≤ Q.ord x)
    (ha : Q.valuation (x - algebraMap K F a) < 1) (hb : Q.valuation (y - algebraMap K F b) < 1) :
    b ^ p ^ n + b = a ^ (p ^ n + 1) := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  have hn : p ^ n ≠ 0 := (expChar_pow_pos K p n).ne'
  have hx1 : Q.valuation x ≤ 1 := Q.mem_integers_iff.mp (Q.mem_integers_iff_ord_nonneg.mpr hxQ)
  refine Q.eq_of_valuation_sub_lt_one (f := y ^ p ^ n + y) ?_ ?_
  · have e : y ^ p ^ n + y - algebraMap K F (b ^ p ^ n + b) =
        (y - algebraMap K F b) ^ p ^ n + (y - algebraMap K F b) := by
      rw [sub_pow_expChar_pow, map_add, map_pow]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ hb
    rw [map_pow]
    exact pow_lt_one₀ zero_le hb hn
  · have e : y ^ p ^ n + y - algebraMap K F (a ^ (p ^ n + 1)) =
        (x - algebraMap K F a) ^ p ^ n * x +
          algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a) := by
      rw [h.equation, sub_pow_expChar_pow, map_pow, map_pow]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hx1) (pow_lt_one₀ zero_le ha hn)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Q.mem_integers_iff).mp
        (Q.algebraMap_mem_integers _))) ha

omit h in
/-- **The tangent equation**: if `(a, b)` lies on `Y ^ q + Y = X ^ (q + 1)` and so do `x, y`, then
the tangent `T = y - b - a ^ q (x - a)` satisfies `T ^ q + T = (x - a) ^ q (x - a ^ (q ^ 2))`. -/
theorem tangent_pow_add_self {a b : K} (hab : b ^ p ^ n + b = a ^ (p ^ n + 1)) (x y : F)
    (hxy : y ^ p ^ n + y = x ^ (p ^ n + 1)) :
    (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) ^ p ^ n +
        (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
      (x - algebraMap K F a) ^ p ^ n * (x - algebraMap K F (a ^ (p ^ n) ^ 2)) := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  have hab' := congrArg (algebraMap K F) hab
  simp only [map_add, map_pow] at hab' ⊢
  simp only [sub_pow_expChar_pow, mul_pow]
  linear_combination hxy - hab'

end ExpChar

section Canonical

variable {q : ℕ} {x y : F} (h : IsHermitianCoordinates K q x y)
include h

/-- **A canonical divisor supported at infinity**: when `q = 0` in `K`, the divisor
`(q - 2)(q + 1) P_∞ = (2g - 2) P_∞` is canonical. Indeed `2g - 1 = q ^ 2 - q - 1` is the Frobenius
number of the Weierstrass semigroup `⟨q, q + 1⟩` at `P_∞`, hence a gap there. -/
theorem divisorClass_zsmul_ofPoint_eq_canonicalClass (hq : 1 < q) (hchar : (q : K) = 0)
    {P : Place K F} (hP : P.ord x < 0) :
    (Place.orderSystem h.isFunctionField).divisorClass
        ((((q : ℤ) - 2) * (q + 1)) • WeilDivisor.ofPoint P) =
      canonicalClass h.isFunctionField (h.isIntegrallyClosedIn hq) := by
  have hg := h.two_mul_genus_eq hq hchar
  have e1 : q * (q + 1) = q * q + q := by ring
  have e2 : q * (q - 1) = q * q - q := Nat.mul_sub_one q q
  have hqq : q ≤ q * q := Nat.le_mul_self q
  -- `2g - 1 = q (q + 1) - q - (q + 1)` is the Frobenius number of `⟨q, q + 1⟩`, hence a gap.
  have hgap : P.IsGap (2 * genus K F - 1) := by
    rw [Place.isGap_iff_not_isPoleNumber, h.isPoleNumber_iff_mem_closure_of_ord_x_neg hq hchar hP]
    have hfrob := (frobeniusNumber_pair (m := q) (n := q + 1) (by simp) hq (by omega)).1
    have : q * (q + 1) - q - (q + 1) = 2 * genus K F - 1 := by
      generalize q * q = s at e1 e2 hqq
      omega
    rwa [this] at hfrob
  have hpos : 0 < genus K F := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0] at hgap
    exact P.not_isGap_zero hgap
  convert (Place.isGap_two_mul_genus_sub_one_iff h.isFunctionField (h.isIntegrallyClosedIn hq)
    (h.degree_eq_one_of_ord_x_neg hq hP) hpos).mp hgap using 3
  have hg' : (2 * genus K F : ℤ) = q * ((q : ℤ) - 1) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hq.le]
    exact_mod_cast hg
  linear_combination -hg'

end Canonical

section Membership

variable {q : ℕ} {x y : F} (h : IsHermitianCoordinates K q x y)
include h

/-- `x` is not a constant, so `x - c` is nonzero for every constant `c`. -/
private theorem sub_algebraMap_ne_zero (c : K) : x - algebraMap K F c ≠ 0 := fun hc ↦
  h.transcendental_x (sub_eq_zero.mp hc ▸ isAlgebraic_algebraMap c)

/-- `x` is regular at every place other than its pole. -/
private theorem ord_x_nonneg_of_ne (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0)
    {Q : Place K F} (hQP : Q ≠ P) : 0 ≤ Q.ord x :=
  not_lt.mp fun hlt ↦ hQP ((h.existsUnique_ord_x_neg hq).unique hlt hP)

/-- **Lines through a point have their poles at infinity**: every function
`y - b - c (x - a)` lies in `L((q + 1) P_∞)`. -/
theorem sub_sub_mul_sub_mem_riemannRochSpace (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0)
    (a b c : K) :
    y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a) ∈
      riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) := by
  have hxR (R : Place K F) (hR : R ≠ P) : 0 ≤ R.ord x := h.ord_x_nonneg_of_ne hq hP hR
  have hx : x ∈ riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_x.ne_zero).mpr
      ⟨by rw [h.ord_x_eq_of_ord_x_neg hq hP]; omega, hxR⟩
  have hy : y ∈ riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_y.ne_zero).mpr
      ⟨by rw [h.ord_y_eq_of_ord_x_neg hq hP],
        fun R hR ↦ h.ord_y_nonneg_of_ord_x_nonneg hq (hxR R hR)⟩
  have h1 : (1 : F) ∈ riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) :=
    one_mem_riemannRochSpace_iff.mpr (zsmul_nonneg (WeilDivisor.ofPoint_nonneg P) (by omega))
  have hc (d : K) :
      algebraMap K F d ∈ riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ d h1
  rw [← Algebra.smul_def]
  exact sub_mem (sub_mem hy (hc b)) (Submodule.smul_mem _ c (sub_mem hx (hc a)))

/-- A function `y - b - c (x - a)` has at most `q + 1` zeros away from `P_∞`, counted with
degree: it cannot vanish to order `q + 1` at a rational place `Q` and also vanish at a further
rational place `R`, or vanish to order `q + 2` at `Q` (the case `R = Q`). -/
private theorem false_of_coeff_le_ord (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0)
    {a b c : K} (hT0 : y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a) ≠ 0)
    {Q R : Place K F} (hQP : Q ≠ P) (hRP : R ≠ P) (hQ : Q.degree = 1) (hR : R.degree = 1)
    (hle : ∀ S, S ≠ P → (((q : ℤ) + 1) • WeilDivisor.ofPoint Q + WeilDivisor.ofPoint R).coeff S ≤
        S.ord (y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a))) : False := by
  set T := y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a)
  have hTP := ((mem_riemannRochSpace_zsmul_ofPoint_iff hT0).mp
    (h.sub_sub_mul_sub_mem_riemannRochSpace hq hP a b c)).1
  have hmem : T ∈ riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P -
      (((q : ℤ) + 1) • WeilDivisor.ofPoint Q + WeilDivisor.ofPoint R)) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hT0]
    intro S
    rcases eq_or_ne S P with rfl | hSP
    · simpa [WeilDivisor.coeff_ofPoint_of_ne hQP.symm, WeilDivisor.coeff_ofPoint_of_ne hRP.symm]
        using hTP
    · simpa [WeilDivisor.coeff_ofPoint_of_ne hSP] using hle S hSP
  rw [riemannRochSpace_eq_bot_of_degree_neg h.isFunctionField (by
    simp [Divisor.degree_sub, Divisor.degree_add, Divisor.degree_zsmul, Divisor.degree_ofPoint,
      h.degree_eq_one_of_ord_x_neg hq hP, hQ, hR])] at hmem
  exact hT0 ((Submodule.mem_bot K).mp hmem)

/-- **The tangent has at most `q + 1` zeros at a rational place**. -/
private theorem ord_le_of_ne_zero (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0)
    {a b c : K} (hT0 : y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a) ≠ 0)
    {Q : Place K F} (hQP : Q ≠ P) (hQ : Q.degree = 1) :
    Q.ord (y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a)) ≤ (q : ℤ) + 1 := by
  have hTR := ((mem_riemannRochSpace_zsmul_ofPoint_iff hT0).mp
    (h.sub_sub_mul_sub_mem_riemannRochSpace hq hP a b c)).2
  by_contra! hlt
  refine h.false_of_coeff_le_ord hq hP hT0 hQP hQP hQ hQ fun S hSP ↦ ?_
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
  rcases eq_or_ne S Q with rfl | hSQ
  · rw [WeilDivisor.coeff_ofPoint_self]
    omega
  · rw [WeilDivisor.coeff_ofPoint_of_ne hSQ]
    simpa using hTR S hSP

end Membership

section Orbit

variable {p n : ℕ} [ExpChar K p] {x y : F} (h : IsHermitianCoordinates K (p ^ n) x y)
include h

omit h in
private theorem natCast_pow_eq_zero (hq : 1 < p ^ n) : ((p ^ n : ℕ) : K) = 0 := by
  rcases ‹ExpChar K p› with _ | ⟨hp⟩
  · simp at hq
  · have hn : n ≠ 0 := by rintro rfl; simp at hq
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn]

/-- The tangent at a point of the affine curve is nonzero. -/
private theorem tangent_ne_zero {a b : K} (hab : b ^ p ^ n + b = a ^ (p ^ n + 1)) :
    y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a) ≠ 0 := by
  intro hT
  have hTid := tangent_pow_add_self hab x y h.equation
  rw [hT, zero_pow (expChar_pow_pos K p n).ne', zero_add] at hTid
  exact mul_ne_zero (pow_ne_zero _ (h.sub_algebraMap_ne_zero a)) (h.sub_algebraMap_ne_zero _)
    hTid.symm

/-- At a place `Q` with `x(Q) = a` and `y(Q) = b`, the tangent `T` has order
`q · ord_Q (x - a) + ord_Q (x - a ^ (q ^ 2))`, because `T ^ (q - 1) + 1` is a unit at `Q`. -/
private theorem ord_tangent_eq (hq : 1 < p ^ n) {Q : Place K F} {a b : K} (hxQ : 0 ≤ Q.ord x)
    (ha : Q.valuation (x - algebraMap K F a) < 1) (hb : Q.valuation (y - algebraMap K F b) < 1) :
    Q.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
      (p ^ n : ℕ) * Q.ord (x - algebraMap K F a) +
        Q.ord (x - algebraMap K F (a ^ (p ^ n) ^ 2)) := by
  have hab := h.pow_add_self_eq_pow_succ hxQ ha hb
  have hT0 := h.tangent_ne_zero hab
  have hTid := tangent_pow_add_self hab x y h.equation
  set q := p ^ n
  set T := y - algebraMap K F b - algebraMap K F (a ^ q) * (x - algebraMap K F a)
  have hTv : Q.valuation T < 1 := by
    refine Valuation.map_sub_lt _ hb ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Q.mem_integers_iff).mp
      (Q.algebraMap_mem_integers _))) ha
  have hfac : T ^ q + T = T * (T ^ (q - 1) + 1) := by
    rw [mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel hq.le]
  have hRHS : (x - algebraMap K F a) ^ q * (x - algebraMap K F (a ^ q ^ 2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (h.sub_algebraMap_ne_zero a)) (h.sub_algebraMap_ne_zero _)
  have hU0 : T ^ (q - 1) + 1 ≠ 0 := fun hU ↦ hRHS (by rw [← hTid, hfac, hU, mul_zero])
  have hU : Q.ord (T ^ (q - 1) + 1) = 0 :=
    Q.ord_eq_zero_of_valuation_sub_algebraMap_lt_one 1 (by
      simpa using pow_lt_one₀ zero_le hTv (by omega : q - 1 ≠ 0))
  have := congrArg Q.ord hTid
  rwa [hfac, Q.ord_mul hT0 hU0, hU, add_zero,
    Q.ord_mul (pow_ne_zero _ (h.sub_algebraMap_ne_zero a)) (h.sub_algebraMap_ne_zero _),
    Q.ord_pow] at this

/-- **The tangent does not vanish to order exactly `q` on the orbit of `P_∞`**. Otherwise, with
`div z = (q - 2)(q + 1) (Q - P_∞)` the difference of two canonical divisors, `T ^ (q - 2) / z`
would have a pole of order `q - 2` at `Q` and no other pole; but `q - 2` is a gap at `P_∞`, hence at
`Q`. -/
private theorem ord_tangent_ne_of_mem_orbit (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0)
    {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P) (hQP : Q ≠ P) {a b : K}
    (hab : b ^ p ^ n + b = a ^ (p ^ n + 1)) :
    Q.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) ≠
      (p ^ n : ℕ) := by
  obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp hQ
  have hT0 := h.tangent_ne_zero hab
  set q := p ^ n
  have hF := h.isFunctionField
  have hq1 : 1 < q := by omega
  set T := y - algebraMap K F b - algebraMap K F (a ^ q) * (x - algebraMap K F a)
  obtain ⟨hTP, hTR⟩ := (mem_riemannRochSpace_zsmul_ofPoint_iff hT0).mp
    (h.sub_sub_mul_sub_mem_riemannRochSpace hq1 hP a b (a ^ q))
  -- the canonical divisors `(q - 2)(q + 1) P` and `(q - 2)(q + 1) Q` differ by `div z`
  set m : ℤ := ((q : ℤ) - 2) * (q + 1) with hmdef
  have hcanP := h.divisorClass_zsmul_ofPoint_eq_canonicalClass hq1 (natCast_pow_eq_zero hq1) hP
  have hcanQ : (Place.orderSystem hF).divisorClass (m • WeilDivisor.ofPoint (σ • P)) =
      canonicalClass hF (h.isIntegrallyClosedIn hq1) := by
    rw [← WeilDivisor.smul_ofPoint, smul_comm, ← Divisor.smul_divisorClass, hcanP,
      smul_canonicalClass]
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp <|
    (Place.orderSystem hF).divisorClass_eq_iff.mp (hcanQ.trans hcanP.symm)
  have hzord (R : Place K F) : R.ord (z : F) =
      m * (WeilDivisor.ofPoint (σ • P)).coeff R - m * (WeilDivisor.ofPoint P).coeff R := by
    rw [← Divisor.coeff_principal hF, hz]
    simp [hmdef]
  intro hTq
  have hq2 : ((q - 2 : ℕ) : ℤ) = q - 2 := by omega
  have hford (R : Place K F) :
      R.ord (T ^ (q - 2) * (z : F)⁻¹) = ((q : ℤ) - 2) * R.ord T - R.ord (z : F) := by
    rw [R.ord_mul (pow_ne_zero _ hT0) (inv_ne_zero z.ne_zero), R.ord_pow, R.ord_inv, hq2]
    ring
  have hpole : (σ • P).IsPoleNumber (q - 2) := by
    refine ((σ • P).isPoleNumber_iff _).mpr ⟨T ^ (q - 2) * (z : F)⁻¹,
      mul_ne_zero (pow_ne_zero _ hT0) (inv_ne_zero z.ne_zero), ?_, fun R hRQ ↦ ?_⟩
    · rw [hford, hzord, hTq]
      simp [WeilDivisor.coeff_ofPoint_of_ne hQP, hq2, hmdef]
      ring
    rw [hford, hzord]
    rcases eq_or_ne R P with rfl | hRP
    · simp [WeilDivisor.coeff_ofPoint_of_ne hRQ, hmdef]
      nlinarith
    · simp [WeilDivisor.coeff_ofPoint_of_ne hRP, WeilDivisor.coeff_ofPoint_of_ne hRQ]
      nlinarith [hTR R hRP]
  rw [Place.isPoleNumber_smul_iff,
    h.isPoleNumber_iff_mem_closure_of_ord_x_neg hq1 (natCast_pow_eq_zero hq1) hP,
    AddSubmonoid.mem_closure_pair] at hpole
  obtain ⟨i, j, hij⟩ := hpole
  simp only [smul_eq_mul] at hij
  rcases i with _ | i <;> rcases j with _ | j <;> nlinarith

/-- The two conclusions of `pow_pow_sq_eq_self_of_mem_orbit` and
`ord_sub_sub_mul_sub_eq_of_mem_orbit`, proved together. -/
private theorem pow_pow_sq_eq_self_and_ord_eq_of_mem_orbit (hq : 3 ≤ p ^ n) {P : Place K F}
    (hP : P.ord x < 0) {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P) (hQP : Q ≠ P)
    {a b : K} (ha : Q.valuation (x - algebraMap K F a) < 1)
    (hb : Q.valuation (y - algebraMap K F b) < 1) :
    a ^ (p ^ n) ^ 2 = a ∧
      Q.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
        (p ^ n : ℕ) + 1 := by
  have hq1 : 1 < p ^ n := by omega
  have hxQ := h.ord_x_nonneg_of_ne hq1 hP hQP
  have hQdeg : Q.degree = 1 := by
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp hQ
    rw [Place.degree_smul, h.degree_eq_one_of_ord_x_neg hq1 hP]
  have hab := h.pow_add_self_eq_pow_succ hxQ ha hb
  have hord := h.ord_tangent_eq hq1 hxQ ha hb
  have hle := h.ord_le_of_ne_zero hq1 hP (h.tangent_ne_zero hab) hQP hQdeg
  have hne := h.ord_tangent_ne_of_mem_orbit hq hP hQ hQP hab
  have hm : 0 < Q.ord (x - algebraMap K F a) :=
    (Q.valuation_lt_one_iff_ord_pos (h.sub_algebraMap_ne_zero a)).mp ha
  have he : 0 ≤ Q.ord (x - algebraMap K F (a ^ (p ^ n) ^ 2)) :=
    Q.mem_integers_iff_ord_nonneg.mp (sub_mem (Q.mem_integers_iff_ord_nonneg.mpr hxQ)
      (Q.algebraMap_mem_integers _))
  set q := p ^ n
  -- `T` vanishes to order at least `q` and at most `q + 1`, but not exactly `q`
  have hTeq : Q.ord (y - algebraMap K F b - algebraMap K F (a ^ q) * (x - algebraMap K F a)) =
      q + 1 := by
    have : (q : ℤ) ≤ Q.ord (y - algebraMap K F b - algebraMap K F (a ^ q) *
        (x - algebraMap K F a)) := by
      rw [hord]; nlinarith
    omega
  refine ⟨?_, hTeq⟩
  -- so `q · ord_Q (x - a) + ord_Q (x - a ^ (q ^ 2)) = q + 1`, which forces `a ^ (q ^ 2) = a`
  by_contra hc
  have he0 : Q.ord (x - algebraMap K F (a ^ q ^ 2)) = 0 :=
    Q.ord_eq_zero_of_valuation_sub_algebraMap_lt_one (Units.mk0 (a - a ^ q ^ 2)
      (sub_ne_zero.mpr (Ne.symm hc))) (by simpa using ha)
  rw [hTeq, he0, add_zero] at hord
  have : Q.ord (x - algebraMap K F a) = 1 := by nlinarith
  rw [this] at hord
  omega

/-- **The orbit of `P_∞` consists of `𝔽_{q ^ 2}`-rational points**: if `q = p ^ n ≥ 3` and `Q ≠ P_∞`
lies in the automorphism orbit of the pole `P_∞` of `x`, and `x ≡ a` modulo `Q`, then
`a ^ (q ^ 2) = a`. -/
theorem pow_pow_sq_eq_self_of_mem_orbit (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0)
    {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P) (hQP : Q ≠ P) {a b : K}
    (ha : Q.valuation (x - algebraMap K F a) < 1) (hb : Q.valuation (y - algebraMap K F b) < 1) :
    a ^ (p ^ n) ^ 2 = a :=
  (h.pow_pow_sq_eq_self_and_ord_eq_of_mem_orbit hq hP hQ hQP ha hb).1

/-- **Places of the orbit of `P_∞` are flexes**: if `q = p ^ n ≥ 3` and `Q ≠ P_∞` lies in the
automorphism orbit of the pole `P_∞` of `x`, with `x ≡ a` and `y ≡ b` modulo `Q`, then the tangent
`y - b - a ^ q (x - a)` has a zero of order exactly `q + 1` at `Q`. -/
theorem ord_sub_sub_mul_sub_eq_of_mem_orbit (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0)
    {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P) (hQP : Q ≠ P) {a b : K}
    (ha : Q.valuation (x - algebraMap K F a) < 1) (hb : Q.valuation (y - algebraMap K F b) < 1) :
    Q.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
      (p ^ n : ℕ) + 1 :=
  (h.pow_pow_sq_eq_self_and_ord_eq_of_mem_orbit hq hP hQ hQP ha hb).2

/-- Every place `Q ≠ P_∞` of the orbit of `P_∞` is the place at a point `(a, b)` with
`a ^ (q ^ 2) = a` and `b ^ q + b = a ^ (q + 1)`. -/
private theorem exists_of_mem_orbit (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0)
    {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P \ {P}) :
    ∃ u : K × K, (u.1 ^ (p ^ n) ^ 2 = u.1 ∧ u.2 ^ p ^ n + u.2 = u.1 ^ (p ^ n + 1)) ∧
      Q.valuation (x - algebraMap K F u.1) < 1 ∧ Q.valuation (y - algebraMap K F u.2) < 1 := by
  obtain ⟨hQ, hQP⟩ := hQ
  have hq1 : 1 < p ^ n := by omega
  have hdeg : Q.degree = 1 := by
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp hQ
    rw [Place.degree_smul, h.degree_eq_one_of_ord_x_neg hq1 hP]
  have hxQ := h.ord_x_nonneg_of_ne hq1 hP hQP
  obtain ⟨a, ha⟩ := (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one _).mp hdeg x
    (Q.mem_integers_iff_ord_nonneg.mpr hxQ)
  obtain ⟨b, hb⟩ := (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one _).mp hdeg y
    (Q.mem_integers_iff_ord_nonneg.mpr (h.ord_y_nonneg_of_ord_x_nonneg hq1 hxQ))
  exact ⟨(a, b), ⟨h.pow_pow_sq_eq_self_of_mem_orbit hq hP hQ hQP ha hb,
    h.pow_add_self_eq_pow_succ hxQ ha hb⟩, ha, hb⟩

omit [ExpChar K p] in
/-- Two distinct places of the orbit of `P_∞` cannot both be zeros of order `q + 1` of the same
tangent, since the tangent has at most `q + 1` zeros. -/
private theorem eq_of_mem_orbit_of_ord_eq (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0)
    {Q₁ Q₂ : Place K F} (hQ₁ : Q₁ ∈ MulAction.orbit (F ≃ₐ[K] F) P \ {P})
    (hQ₂ : Q₂ ∈ MulAction.orbit (F ≃ₐ[K] F) P \ {P}) {a b : K}
    (h₁ : Q₁.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
      (p ^ n : ℕ) + 1)
    (h₂ : Q₂.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
      (p ^ n : ℕ) + 1) :
    Q₁ = Q₂ := by
  by_contra hne
  have hq1 : 1 < p ^ n := by omega
  have hdeg {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P) : Q.degree = 1 := by
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp hQ
    rw [Place.degree_smul, h.degree_eq_one_of_ord_x_neg hq1 hP]
  set T := y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)
  have hT0 : T ≠ 0 := fun h0 ↦ by
    rw [h0, Place.ord_zero] at h₁
    omega
  have hTR := ((mem_riemannRochSpace_zsmul_ofPoint_iff hT0).mp
    (h.sub_sub_mul_sub_mem_riemannRochSpace hq1 hP a b (a ^ p ^ n))).2
  refine h.false_of_coeff_le_ord hq1 hP hT0 hQ₁.2 hQ₂.2 (hdeg hQ₁.1) (hdeg hQ₂.1) fun S hSP ↦ ?_
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
  rcases eq_or_ne S Q₁ with rfl | hSQ₁
  · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne, h₁]
    omega
  rcases eq_or_ne S Q₂ with rfl | hSQ₂
  · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hSQ₁, h₂]
    omega
  · rw [WeilDivisor.coeff_ofPoint_of_ne hSQ₁, WeilDivisor.coeff_ofPoint_of_ne hSQ₂, mul_zero,
      add_zero]
    exact hTR S hSP

/-- **The orbit of the place at infinity is small**: if `q = p ^ n ≥ 3`, where `p` is the
exponential characteristic of `K`, the orbit of the pole `P_∞` of `x` under the `K`-automorphisms
of the Hermitian function field `y ^ q + y = x ^ (q + 1)` has at most `q ^ 3 + 1` elements. Every
place of the orbit other than `P_∞` lies over a distinct point `(a, b)` of the affine curve with
`a ^ (q ^ 2) = a`. -/
theorem encard_orbit_le (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0) :
    (MulAction.orbit (F ≃ₐ[K] F) P).encard ≤ ((p ^ n) ^ 3 + 1 : ℕ) := by
  choose! φ hφS hφa hφb using fun Q (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P \ {P}) ↦
    h.exists_of_mem_orbit hq hP hQ
  have hinj : Set.InjOn φ (MulAction.orbit (F ≃ₐ[K] F) P \ {P}) := by
    intro Q₁ hQ₁ Q₂ hQ₂ he
    have h₁ := h.ord_sub_sub_mul_sub_eq_of_mem_orbit hq hP hQ₁.1 hQ₁.2 (hφa Q₁ hQ₁) (hφb Q₁ hQ₁)
    have h₂ := h.ord_sub_sub_mul_sub_eq_of_mem_orbit hq hP hQ₂.1 hQ₂.2 (hφa Q₂ hQ₂) (hφb Q₂ hQ₂)
    rw [← he] at h₂
    exact h.eq_of_mem_orbit_of_ord_eq hq hP hQ₁ hQ₂ h₁ h₂
  calc (MulAction.orbit (F ≃ₐ[K] F) P).encard
      = (MulAction.orbit (F ≃ₐ[K] F) P \ {P}).encard + 1 :=
        (Set.encard_sdiff_singleton_add_one (MulAction.mem_orbit_self P)).symm
    _ ≤ ((p ^ n) ^ 3 : ℕ) + 1 := by
        gcongr
        exact (Set.encard_le_encard_of_injOn (fun Q hQ ↦ hφS Q hQ) hinj).trans
          (encard_setOf_pow_eq_self_and_pow_add_self_eq_pow_le (by omega))
    _ = ((p ^ n) ^ 3 + 1 : ℕ) := by push_cast; rfl

end Orbit

end TauCeti.IsHermitianCoordinates
