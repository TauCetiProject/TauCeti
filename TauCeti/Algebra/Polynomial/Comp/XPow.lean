/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Comp.Descent
import TauCeti.Algebra.Polynomial.Comp.Translation

/-!
# The power `X ^ n` in decompositions of polynomials

Over a domain in which `n` is nonzero, a polynomial `B` whose `n`-th power is a polynomial in
`X ^ n` is itself `X ^ r` times a polynomial in `X ^ n`. In the language of decompositions, every
solution of `G ∘ X ^ n = X ^ n ∘ B` has the form `G = X ^ r P ^ n`, `B = X ^ r P(X ^ n)`. This is
the first of the two families in Ritt's second theorem.

The hypothesis on `n` is needed: in characteristic `p` every `p`-th power is a polynomial in
`X ^ p`.

Being a power `X ^ n` up to polynomials of degree one descends along a homomorphism of fields, again
for `n` nonzero in the field.

## Main results

* `Polynomial.exists_eq_expand_of_pow_eq_expand`: the case `B(0) ≠ 0`, where `r = 0`.
* `Polynomial.exists_eq_X_pow_mul_of_comp_X_pow_eq`: the form of every solution of
  `G ∘ X ^ n = X ^ n ∘ B`.
* `Polynomial.natCast_ne_zero_of_derivative_comp_X_pow_comp_ne_zero`: if `u ∘ X ^ n ∘ v` has nonzero
  derivative, then `n` is nonzero in the ring.
* `Polynomial.exists_eq_comp_X_pow_comp_of_sub_C_eq`: over a domain, a polynomial `p` is `X ^ n`
  up to linear maps, with `n = deg p`, if some `p - y` is a constant times an `n`-th power.
* `Polynomial.exists_eq_comp_X_pow_comp_of_map_eq`: a polynomial over a field `F` that is `X ^ n` up
  to linear maps over a larger field is so over `F`, for `n` nonzero in `F`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, Theorem 8, p. 24, and
  Lemma 2, pp. 25–27.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), files
  `POLY/Composition/Descent.lean` and `POLY/Composition/RittSecond.lean`, is a prior formalization
  of the descent of powers up to linear maps, as a step in the descent of the first normal form of
  Ritt's second theorem. It also descends the inner translation first and then the outer linear map.
-/

public section

namespace Polynomial

/-- If `u ∘ X ^ n ∘ v` has nonzero derivative, then `n` is nonzero in the coefficient ring. -/
theorem natCast_ne_zero_of_derivative_comp_X_pow_comp_ne_zero {R : Type*} [CommSemiring R]
    {u v : R[X]} {n : ℕ} (h : derivative (u.comp ((X ^ n).comp v)) ≠ 0) : (n : R) ≠ 0 := by
  intro hn
  simp [derivative_comp, derivative_pow, hn] at h

section IsDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If `B ^ n` is a polynomial in `X ^ n`, with `n` nonzero in the domain `R` and `B(0) ≠ 0`, then
`B` is a polynomial in `X ^ n`. -/
theorem exists_eq_expand_of_pow_eq_expand {n : ℕ} (hn : (n : R) ≠ 0) {B G : R[X]}
    (hB : B.coeff 0 ≠ 0) (h : B ^ n = expand R n G) : ∃ P, B = expand R n P := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  -- `Q` is the part of `B` in degrees divisible by `n`; we show that `B - Q` vanishes
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = expand R n (contract n B) := ⟨_, rfl⟩
  have hQB (i : ℕ) : Q.coeff (n * i) = B.coeff (n * i) := by
    rw [hQ, coeff_expand_mul' hn0, coeff_contract hn0.ne', mul_comm]
  refine ⟨contract n B, hQ ▸ sub_eq_zero.mp ?_⟩
  by_contra hD
  obtain ⟨E, hE, hE0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hD 0
  rw [C_0, sub_zero, X_dvd_iff] at hE0
  rw [C_0, sub_zero] at hE
  set k := (B - Q).rootMultiplicity 0
  have hkn : ¬n ∣ k := fun ⟨i, hi⟩ ↦ hE0 <| by
    have := congrArg (fun p ↦ p.coeff k) hE
    simpa [hi, hQB, coeff_X_pow_mul'] using this.symm
  have hQ0 : Q.coeff 0 = B.coeff 0 := by simpa using hQB 0
  -- compare the coefficients of `X ^ k` in `(B - Q) (∑ B ^ i Q ^ (n - 1 - i)) = B ^ n - Q ^ n`
  set S := ∑ i ∈ Finset.range n, B ^ i * Q ^ (n - 1 - i)
  have hleft : ((B - Q) * S).coeff k = E.coeff 0 * S.coeff 0 := by
    rw [hE, mul_assoc, ← mul_coeff_zero]
    simpa using coeff_X_pow_mul (E * S) k 0
  have hright : (B ^ n - Q ^ n).coeff k = 0 := by
    have : B ^ n - Q ^ n = expand R n (G - contract n B ^ n) := by rw [map_sub, map_pow, h, hQ]
    rw [this, coeff_expand hn0, ite_eq_right hkn]
  rw [(Commute.all B Q).mul_geom_sum₂ n, hright] at hleft
  refine mul_ne_zero hE0 ?_ hleft.symm
  have (i : ℕ) (hi : i ∈ Finset.range n) :
      (B ^ i * Q ^ (n - 1 - i)).coeff 0 = B.coeff 0 ^ (n - 1) := by
    rw [coeff_zero_eq_eval_zero] at hQ0 ⊢
    rw [eval_mul, eval_pow, eval_pow, hQ0, coeff_zero_eq_eval_zero, ← pow_add]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  rw [finsetSum_coeff, Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_ne_zero hn (pow_ne_zero _ hB)

/-- **The equation `G ∘ X ^ n = X ^ n ∘ B`**, for `n` nonzero in the domain `R`: every solution
has the form `G = X ^ r P ^ n`, `B = X ^ r P(X ^ n)`. -/
theorem exists_eq_X_pow_mul_of_comp_X_pow_eq {n : ℕ} (hn : (n : R) ≠ 0) {B G : R[X]}
    (h : G.comp (X ^ n) = (X ^ n).comp B) :
    ∃ (r : ℕ) (P : R[X]), G = X ^ r * P ^ n ∧ B = X ^ r * P.comp (X ^ n) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [X_pow_comp] at h
  -- it suffices to find `B`, by right cancellation
  suffices hB : ∃ (r : ℕ) (P : R[X]), B = X ^ r * P.comp (X ^ n) by
    obtain ⟨r, P, rfl⟩ := hB
    refine ⟨r, P, comp_right_cancel (h := X ^ n) ?_ (by simpa using hn0), rfl⟩
    rw [h, mul_comp, pow_comp, pow_comp, X_comp]
    ring
  rcases eq_or_ne B 0 with rfl | hB
  · exact ⟨0, 0, by simp⟩
  obtain ⟨E, hE, hE0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd B hB 0
  rw [C_0, sub_zero, X_dvd_iff] at hE0
  rw [C_0, sub_zero] at hE
  set r := B.rootMultiplicity 0
  -- `E ^ n` is a polynomial in `X ^ n`, since `X ^ (r n) E ^ n` is
  have hEn : E ^ n = expand R n (contract n (E ^ n)) := by
    ext i
    rw [coeff_expand hn0]
    split_ifs with hi
    · rw [coeff_contract hn0.ne', Nat.div_mul_cancel hi]
    · have := congrArg (fun p ↦ p.coeff (i + r * n)) h
      rw [← expand_eq_comp_X_pow, hE, mul_pow, ← pow_mul, coeff_X_pow_mul, coeff_expand hn0,
        ite_eq_right (by rwa [Nat.dvd_add_left (Nat.dvd_mul_left n r)])] at this
      exact this.symm
  obtain ⟨P, hP⟩ := exists_eq_expand_of_pow_eq_expand hn hE0 hEn
  exact ⟨r, P, by rw [← expand_eq_comp_X_pow, ← hP, ← hE]⟩

/-- Over a domain, if `p - y` is a constant times an `n`-th power, with `n = deg p`, then `p` is
`X ^ n` up to linear maps. -/
theorem exists_eq_comp_X_pow_comp_of_sub_C_eq {p q : R[X]} {y a : R}
    (h : p - C y = C a * q ^ p.natDegree) :
    ∃ u v : R[X], u.natDegree = 1 ∧ v.natDegree = 1 ∧ p = u.comp ((X ^ p.natDegree).comp v) := by
  rcases eq_or_ne p.natDegree 0 with hp | hp
  · refine ⟨X + C (p.coeff 0 - 1), X, natDegree_X_add_C _, natDegree_X, ?_⟩
    rw [hp, pow_zero, one_comp, add_comp, X_comp, C_comp, C_sub, C_1, add_sub_cancel]
    exact eq_C_of_natDegree_eq_zero hp
  have hd := congrArg natDegree h
  rw [natDegree_sub_C] at hd
  have ha : a ≠ 0 := by rintro rfl; simp [hp] at hd
  rw [natDegree_C_mul ha, natDegree_pow] at hd
  refine ⟨C a * X + C y, q, natDegree_linear ha, (left_eq_mul₀ hp).mp hd, ?_⟩
  rw [X_pow_comp, add_comp, mul_comp, C_comp, X_comp, C_comp, ← h, sub_add_cancel]

end IsDomain

section Field

variable {F L : Type*} [Field F] [Field L] {φ : F →+* L}

/-- **Powers up to linear maps descend**: let `φ : F → L` be a homomorphism of fields and `n`
nonzero in `F`. If the image of `p` over `L` is `u ∘ X ^ n ∘ v` with `u` and `v` of degree one, then
`p` has this form over `F`. The hypothesis on `n` is needed: if `F` has odd characteristic `ℓ`, and
`s ^ ℓ` lies in `F` but `s` does not, then
`X ^ (2 ℓ) + s ^ ℓ X ^ ℓ = (X + s / 2) ^ (2 ℓ) - (s / 2) ^ (2 ℓ)` has this form for `n = 2 ℓ` over
`F(s)`, but not over `F`. -/
theorem exists_eq_comp_X_pow_comp_of_map_eq {p : F[X]} {u v : L[X]} {n : ℕ}
    (hu : u.natDegree = 1) (hv : v.natDegree = 1) (hn : (n : F) ≠ 0)
    (h : p.map φ = u.comp ((X ^ n).comp v)) :
    ∃ u' v' : F[X], u'.natDegree = 1 ∧ v'.natDegree = 1 ∧ p = u'.comp ((X ^ n).comp v') := by
  have hdeg : p.natDegree = n := by
    rw [← natDegree_map φ, h]
    simp [natDegree_comp, hu, hv]
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨p, X, hdeg, natDegree_X, by simp⟩
  -- write `v = k (X + β)` and move the scaling by `k` to the left of `X ^ n`
  obtain ⟨k, hk, β, rfl⟩ := exists_eq_C_mul_X_add_C_of_natDegree_eq_one hv
  replace h : p.map φ = (u.comp (C (k ^ n) * X)).comp ((X ^ n).comp (X + C β)) := by
    rw [h, comp_assoc]
    simp [mul_pow]
  have hnext : (X ^ n : L[X]).nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by simp; omega), natDegree_X_pow, coeff_X_pow,
      ite_eq_right (by omega)]
  -- the translation by `β` descends, and then so does the outer linear map
  obtain ⟨b, rfl⟩ := exists_map_eq_of_map_eq_comp_comp_X_add_C (by rwa [hdeg])
    (by rw [natDegree_X_pow]; omega) hnext h
  obtain ⟨u', hu', hp⟩ := exists_eq_comp_of_map_eq_comp_map (φ := φ) (p := p)
    (q := (X ^ n).comp (X + C b)) (u := u.comp (C (k ^ n) * X)) (by simpa) (by rw [h]; simp)
  refine ⟨u', X + C b, ?_, natDegree_X_add_C b, hp⟩
  rw [← natDegree_map φ, hu', natDegree_comp, hu, natDegree_C_mul_X _ (pow_ne_zero n hk)]

end Field

end Polynomial
