/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.Automorphism
public import TauCeti.FieldTheory.FunctionField.Hermitian.WeierstrassGaps
public import TauCeti.FieldTheory.FunctionField.Hermitian.Parameters
public import TauCeti.FieldTheory.FunctionField.Hermitian.Tangent
import TauCeti.Algebra.CharP.Lemmas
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

namespace TauCeti.IsHermitianCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {p n : ℕ} [ExpChar K p] {x y : F} (h : IsHermitianCoordinates K (p ^ n) x y)
include h

/-- **The tangent does not vanish to order exactly `q` on the orbit of `P_∞`**. Otherwise, with
`div z = (q - 2)(q + 1) (Q - P_∞)` the difference of two canonical divisors, `T ^ (q - 2) / z`
would have a pole of order `q - 2` at `Q` and no other pole; but `q - 2` is a gap at `P_∞`, hence at
`Q`. -/
private theorem ord_tangent_ne_of_mem_orbit (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0)
    {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P) (hQP : Q ≠ P) (a b : K) :
    Q.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) ≠
      (p ^ n : ℕ) := by
  obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp hQ
  have hT0 := h.sub_sub_mul_sub_ne_zero (by omega) a b (a ^ p ^ n)
  set q := p ^ n
  have hF := h.isFunctionField
  have hq1 : 1 < q := by omega
  set T := y - algebraMap K F b - algebraMap K F (a ^ q) * (x - algebraMap K F a)
  obtain ⟨hTP, hTR⟩ := (mem_riemannRochSpace_zsmul_ofPoint_iff hT0).mp
    (h.sub_sub_mul_sub_mem_riemannRochSpace hq1 hP a b (a ^ q))
  -- the canonical divisors `(q - 2)(q + 1) P` and `(q - 2)(q + 1) Q` differ by `div z`
  set m : ℤ := ((q : ℤ) - 2) * (q + 1) with hmdef
  have hcanP :=
    h.divisorClass_zsmul_ofPoint_eq_canonicalClass hq1 (natCast_pow_expChar_eq_zero hq1) hP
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
    h.isPoleNumber_iff_mem_closure_of_ord_x_neg hq1 (natCast_pow_expChar_eq_zero hq1) hP,
    AddSubmonoid.mem_closure_pair] at hpole
  obtain ⟨i, j, hij⟩ := hpole
  simp only [smul_eq_mul] at hij
  rcases i with _ | i <;> rcases j with _ | j <;> nlinarith

/-- The two conclusions of `pow_pow_sq_eq_self_of_mem_orbit` and
`ord_sub_sub_mul_sub_eq_of_mem_orbit`, proved together. -/
private theorem pow_pow_sq_eq_self_and_ord_eq_of_mem_orbit (hq : 3 ≤ p ^ n) {P : Place K F}
    (hP : P.ord x < 0) {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P)
    {a b : K} (ha : Q.valuation (x - algebraMap K F a) < 1)
    (hb : Q.valuation (y - algebraMap K F b) < 1) :
    a ^ (p ^ n) ^ 2 = a ∧
      Q.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
        (p ^ n : ℕ) + 1 := by
  have hq1 : 1 < p ^ n := by omega
  have hxQ : 0 ≤ Q.ord x := Q.mem_integers_iff_ord_nonneg.mp (by
    simpa only [sub_add_cancel] using
      add_mem (Q.mem_integers_iff.mpr ha.le) (Q.algebraMap_mem_integers a))
  have hQP : Q ≠ P := fun heq ↦ (heq ▸ hxQ).not_gt hP
  have hord := h.ord_tangent_eq hq1 ha hb
  have hle := h.ord_sub_sub_mul_sub_le hq1 hP (a := a) (b := b) (c := a ^ p ^ n) hQP
  have hne := h.ord_tangent_ne_of_mem_orbit hq hP hQ hQP a b
  have hm : 0 < Q.ord (x - algebraMap K F a) :=
    (Q.valuation_lt_one_iff_ord_pos (h.transcendental_x.sub_algebraMap_ne_zero a)).mp ha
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

omit [ExpChar K p] in
/-- An affine orbit place has a residue in `K` for `y`. -/
private theorem exists_valuation_y_sub_lt_one_of_mem_orbit (hq : 3 ≤ p ^ n)
    {P : Place K F} (hP : P.ord x < 0) {Q : Place K F}
    (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P) {a : K}
    (ha : Q.valuation (x - algebraMap K F a) < 1) :
    ∃ b : K, Q.valuation (y - algebraMap K F b) < 1 := by
  have hdeg : Q.degree = 1 := by
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp hQ
    rw [Place.degree_smul, h.degree_eq_one_of_ord_x_neg (by omega) hP]
  have hxQ : 0 ≤ Q.ord x := Q.mem_integers_iff_ord_nonneg.mp (by
    simpa only [sub_add_cancel] using
      add_mem (Q.mem_integers_iff.mpr ha.le) (Q.algebraMap_mem_integers a))
  exact (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one _).mp hdeg y
    (Q.mem_integers_iff_ord_nonneg.mpr (h.ord_y_nonneg_of_ord_x_nonneg (by omega) hxQ))

/-- At an orbit place with `x ≡ a` modulo `Q`, the residue `a` of the `x`-coordinate
satisfies `a ^ (q ^ 2) = a` for `q = p ^ n ≥ 3`. -/
theorem pow_pow_sq_eq_self_of_mem_orbit (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0)
    {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P) {a : K}
    (ha : Q.valuation (x - algebraMap K F a) < 1) : a ^ (p ^ n) ^ 2 = a := by
  obtain ⟨b, hb⟩ := h.exists_valuation_y_sub_lt_one_of_mem_orbit hq hP hQ ha
  exact (h.pow_pow_sq_eq_self_and_ord_eq_of_mem_orbit hq hP hQ ha hb).1

/-- **Places of the orbit of `P_∞` are flexes**: if `q = p ^ n ≥ 3` and `Q ≠ P_∞` lies in the
automorphism orbit of the pole `P_∞` of `x`, with `x ≡ a` and `y ≡ b` modulo `Q`, then the tangent
`y - b - a ^ q (x - a)` has a zero of order exactly `q + 1` at `Q`. -/
theorem ord_sub_sub_mul_sub_eq_of_mem_orbit (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0)
    {Q : Place K F} (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P) {a b : K}
    (ha : Q.valuation (x - algebraMap K F a) < 1) (hb : Q.valuation (y - algebraMap K F b) < 1) :
    Q.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
      (p ^ n : ℕ) + 1 :=
  (h.pow_pow_sq_eq_self_and_ord_eq_of_mem_orbit hq hP hQ ha hb).2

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
  have hxQ : 0 ≤ Q.ord x :=
    not_lt.mp fun hlt ↦ hQP ((h.existsUnique_ord_x_neg hq1).unique hlt hP)
  obtain ⟨a, ha⟩ := (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one _).mp hdeg x
    (Q.mem_integers_iff_ord_nonneg.mpr hxQ)
  obtain ⟨b, hb⟩ := h.exists_valuation_y_sub_lt_one_of_mem_orbit hq hP hQ ha
  exact ⟨(a, b), ⟨h.pow_pow_sq_eq_self_of_mem_orbit hq hP hQ ha,
    pow_add_self_eq_pow_succ h.equation ha hb⟩, ha, hb⟩

/-- **The orbit of the place at infinity is small**: if `q = p ^ n ≥ 3`, where `p` is the
exponential characteristic of `K`, the orbit of the pole `P_∞` of `x` under the `K`-automorphisms
of the Hermitian function field `y ^ q + y = x ^ (q + 1)` has at most `q ^ 3 + 1` elements. The
proof uses `pow_pow_sq_eq_self_of_mem_orbit`, and `ord_sub_sub_mul_sub_eq_of_mem_orbit` together
with `eq_of_ord_sub_sub_mul_sub_eq`, to map the other places of the orbit injectively to points
`(a, b)` of the affine curve with `a ^ (q ^ 2) = a`. -/
theorem encard_orbit_le (hq : 3 ≤ p ^ n) {P : Place K F} (hP : P.ord x < 0) :
    (MulAction.orbit (F ≃ₐ[K] F) P).encard ≤ ((p ^ n) ^ 3 + 1 : ℕ) := by
  choose! φ hφS hφa hφb using fun Q (hQ : Q ∈ MulAction.orbit (F ≃ₐ[K] F) P \ {P}) ↦
    h.exists_of_mem_orbit hq hP hQ
  have hinj : Set.InjOn φ (MulAction.orbit (F ≃ₐ[K] F) P \ {P}) := by
    intro Q₁ hQ₁ Q₂ hQ₂ he
    have h₁ := h.ord_sub_sub_mul_sub_eq_of_mem_orbit hq hP hQ₁.1 (hφa Q₁ hQ₁) (hφb Q₁ hQ₁)
    have h₂ := h.ord_sub_sub_mul_sub_eq_of_mem_orbit hq hP hQ₂.1 (hφa Q₂ hQ₂) (hφb Q₂ hQ₂)
    rw [← he] at h₂
    exact h.eq_of_ord_sub_sub_mul_sub_eq (by omega) hP hQ₁.2 hQ₂.2 h₁ (by rw [h₂]; positivity)
  calc (MulAction.orbit (F ≃ₐ[K] F) P).encard
      = (MulAction.orbit (F ≃ₐ[K] F) P \ {P}).encard + 1 :=
        (Set.encard_sdiff_singleton_add_one (MulAction.mem_orbit_self P)).symm
    _ ≤ ((p ^ n) ^ 3 : ℕ) + 1 := by
        gcongr
        exact (Set.encard_le_encard_of_injOn (fun Q hQ ↦ hφS Q hQ) hinj).trans
          (encard_setOf_pow_eq_self_and_pow_add_self_eq_pow_le (by omega))
    _ = ((p ^ n) ^ 3 + 1 : ℕ) := by push_cast; rfl

end TauCeti.IsHermitianCoordinates
