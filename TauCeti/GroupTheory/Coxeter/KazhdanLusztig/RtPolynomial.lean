/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.RPolynomial
import TauCeti.Algebra.Polynomial.Laurent.Injective

/-!
# The positive normalization of R-polynomials

For a Coxeter system, `TauCeti.RtConditions` prescribes the Bruhat support and diagonal
of `TauCeti.RConditions` together with a subtraction-free right-descent recursion.
The unique family `CoxeterSystem.rtPolynomial` has natural coefficients. On a Bruhat
interval it is monic of degree the length difference, and every exponent in its support
has the parity of that difference. Its constant coefficient is one precisely on the diagonal
and zero elsewhere.

Writing `Rt` for the tilde-R family and `v` for a fresh Laurent indeterminate, we have
`R(u,w)(v²) = v^(ℓ(w) - ℓ(u)) Rt(u,w)(v - v⁻¹)`. The integer exponent makes sense even
off Bruhat order, where both sides vanish. As in the construction of
`CoxeterSystem.rPolynomial`, descent gives existence and injectivity of substitution
gives consistency for every choice of descent. Here the substitution uses
`LaurentPolynomial.eval₂_C_T_add_C_mul_T_neg_add_C_injective` after extending coefficients
to the integers. The uniqueness and degree arguments adapt `TauCeti.RConditions.eq`
and `TauCeti.RConditions.isMonicOfDegree` to the positive recursion.

## Main results

* `CoxeterSystem.existsUnique_rtConditions` gives existence and uniqueness.
* `CoxeterSystem.rtPolynomial_one` gives the values at upper endpoint one.
  `CoxeterSystem.rtPolynomial_eq_of_isRightDescent` and
  `CoxeterSystem.rtPolynomial_eq_of_not_isRightDescent` give the two recursion rules.
* `CoxeterSystem.toLaurent_expand_rPolynomial_eq` gives the change of variables, under which
  `CoxeterSystem.rtConditions_iff_rConditions` identifies the two characterizations.
* `CoxeterSystem.rPolynomial_eq_sum_coeff_rtPolynomial` reads the ordinary R-polynomial off the
  coefficients of the tilde-R polynomial, without Laurent polynomials.
* `TauCeti.RtConditions.isMonicOfDegree` and `TauCeti.RtConditions.coeff_eq_zero_of_mod_two_ne`
  give degree and parity for every solution.
* `CoxeterSystem.length_add_le_of_coeff_rtPolynomial_ne_zero` and
  `CoxeterSystem.length_add_mod_two_eq_of_coeff_rtPolynomial_ne_zero` bound the support of the
  tilde-R polynomial and fix its parity.
* `CoxeterSystem.rtPolynomial_one_simple_mul_simple_mul_simple` computes the polynomial
  from the identity to a reduced word of the form `s t s`.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
Propositions 5.3.1–5.3.2, pp. 140–141, for the tilde-R normalization.
For the original R-polynomials see D. Kazhdan and G. Lusztig,
*Representations of Coxeter groups and Hecke algebras*, Invent. Math. 53 (1979), 165–184.
-/

public section

open Polynomial LaurentPolynomial

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

namespace TauCeti

/-- Bruhat support, diagonal normalization and right-descent recursion of the
tilde-R polynomials, with `X` standing for `q`. -/
structure RtConditions (Rt : W → W → ℕ[X]) : Prop where
  /-- The family vanishes outside Bruhat order. -/
  zero_of_not_bruhatLE : ∀ u w, ¬cs.BruhatLE u w → Rt u w = 0
  /-- Diagonal entries are one. -/
  diagonal : ∀ w, Rt w w = 1
  /-- A common right descent cancels from both endpoints. -/
  descent : ∀ u w i, cs.IsRightDescent w i → cs.IsRightDescent u i →
    Rt u w = Rt (u * cs.simple i) (w * cs.simple i)
  /-- A right descent of the upper endpoint alone gives the two-term recursion. -/
  ascent : ∀ u w i, cs.IsRightDescent w i → ¬cs.IsRightDescent u i →
    Rt u w = Rt (u * cs.simple i) (w * cs.simple i) + X * Rt u (w * cs.simple i)

variable {cs}

/-- At upper endpoint one, only the diagonal entry survives. -/
theorem RtConditions.apply_one {Rt : W → W → ℕ[X]} (h : RtConditions cs Rt) (u : W)
    [Decidable (u = 1)] : Rt u 1 = if u = 1 then 1 else 0 := by
  grind [cs.bruhatLE_one_iff, h.zero_of_not_bruhatLE u 1, h.diagonal 1]

end TauCeti

namespace CoxeterSystem

open TauCeti

variable {cs}

/-- Rescaling the ordinary R-polynomial at `v²` removes the length factor. -/
private noncomputable def rtLaurent (cs : CoxeterSystem M W) (u w : W) : ℤ[T;T⁻¹] :=
  T ((cs.length u : ℤ) - cs.length w) * toLaurent (expand ℤ 2 (cs.rPolynomial u w))

private theorem IsRightDescent.rtLaurent_descent {u w : W} {i : B} (hw : cs.IsRightDescent w i)
    (hu : cs.IsRightDescent u i) :
    rtLaurent cs u w = rtLaurent cs (u * cs.simple i) (w * cs.simple i) := by
  have hwl := cs.isRightDescent_iff.mp hw
  have hul := cs.isRightDescent_iff.mp hu
  have hd : (cs.length u : ℤ) - cs.length w =
      (cs.length (u * cs.simple i) : ℤ) - cs.length (w * cs.simple i) := by omega
  simp only [rtLaurent, hd, rPolynomial_eq_of_isRightDescent hw hu]

private theorem IsRightDescent.rtLaurent_ascent {u w : W} {i : B} (hw : cs.IsRightDescent w i)
    (hu : ¬cs.IsRightDescent u i) :
    rtLaurent cs u w = rtLaurent cs (u * cs.simple i) (w * cs.simple i) +
      (T 1 - T (-1)) * rtLaurent cs u (w * cs.simple i) := by
  have hwl := cs.isRightDescent_iff.mp hw
  have hul := cs.not_isRightDescent_iff.mp hu
  have h₁ : (cs.length (u * cs.simple i) : ℤ) - cs.length (w * cs.simple i) =
      (cs.length u : ℤ) - cs.length w + 2 := by omega
  have h₂ : (cs.length u : ℤ) - cs.length (w * cs.simple i) =
      (cs.length u : ℤ) - cs.length w + 1 := by omega
  -- The second term gains one power of v, turning v² - 1 into v - v⁻¹ after rescaling.
  have hT : (T 1 - T (-1) : ℤ[T;T⁻¹]) * T 1 = T 2 - 1 := by
    rw [sub_mul, ← T_add, ← T_add]
    norm_num
  simp only [rtLaurent, rPolynomial_eq_of_not_isRightDescent hw hu, map_add, map_mul, map_sub,
    map_one, expand_X, toLaurent_X_pow, h₁, h₂, T_add]
  rw [Nat.cast_ofNat, ← hT]
  ring

private theorem exists_eval₂_eq_rtLaurent (u w : W) :
    ∃ p : ℕ[X], p.eval₂ (Nat.castRingHom ℤ[T;T⁻¹]) (T 1 - T (-1)) = rtLaurent cs u w := by
  induction w using cs.induction_on_rightDescent generalizing u with
  | one =>
    classical
    refine ⟨if u = 1 then 1 else 0, ?_⟩
    by_cases hu : u = 1 <;> simp [rtLaurent, rPolynomial_one, hu]
  | step w i hi ih =>
    by_cases hu : cs.IsRightDescent u i
    · rw [hi.rtLaurent_descent hu]
      exact ih _
    · obtain ⟨p, hp⟩ := ih (u * cs.simple i)
      obtain ⟨q, hq⟩ := ih u
      exact ⟨p + X * q, by rw [eval₂_add, eval₂_mul, eval₂_X, hp, hq, hi.rtLaurent_ascent hu]⟩

variable (cs)

/-- The tilde-R polynomial, characterized by the positive descent recursion
(`CoxeterSystem.rtConditions_rtPolynomial`) or by Laurent substitution
(`CoxeterSystem.rtPolynomial_eq_iff`). -/
noncomputable def rtPolynomial (u w : W) : ℕ[X] :=
  (exists_eval₂_eq_rtLaurent (cs := cs) u w).choose

variable {cs}

private theorem rtPolynomial_eq_iff_eval₂ {u w : W} {p : ℕ[X]} :
    cs.rtPolynomial u w = p ↔
      rtLaurent cs u w = p.eval₂ (Nat.castRingHom ℤ[T;T⁻¹]) (T 1 - T (-1)) := by
  have he : (cs.rtPolynomial u w).eval₂ (Nat.castRingHom ℤ[T;T⁻¹]) (T 1 - T (-1)) =
      rtLaurent cs u w := by
    rw [rtPolynomial]
    exact (exists_eval₂_eq_rtLaurent u w).choose_spec
  rw [← he]
  refine ⟨fun e ↦ by rw [e], fun e ↦ ?_⟩
  -- Pass to integer coefficients to use injectivity of the Laurent substitution.
  apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  apply eval₂_C_T_add_C_mul_T_neg_add_C_injective (-1) 0
  simpa only [eval₂_map, RingHom.eq_natCast', map_neg, map_one, map_zero, neg_one_mul, add_zero,
    sub_eq_add_neg] using e

/-- A natural polynomial is the tilde-R polynomial exactly when the Laurent normalization
recovers the ordinary R-polynomial at `v²`. -/
theorem rtPolynomial_eq_iff {u w : W} {p : ℕ[X]} :
    cs.rtPolynomial u w = p ↔ toLaurent (expand ℤ 2 (cs.rPolynomial u w)) =
      T ((cs.length w : ℤ) - cs.length u) * p.eval₂ (Nat.castRingHom ℤ[T;T⁻¹]) (T 1 - T (-1)) := by
  rw [rtPolynomial_eq_iff_eval₂, rtLaurent, mul_left_eq_iff_eq_invOf_mul, invOf_T, neg_sub]

/-- The Laurent-polynomial identity relating R and tilde-R, with `T 1` the variable `v`. -/
theorem toLaurent_expand_rPolynomial_eq (cs : CoxeterSystem M W) (u w : W) :
    toLaurent (expand ℤ 2 (cs.rPolynomial u w)) = T ((cs.length w : ℤ) - cs.length u) *
      (cs.rtPolynomial u w).eval₂ (Nat.castRingHom ℤ[T;T⁻¹]) (T 1 - T (-1)) :=
  rtPolynomial_eq_iff.mp rfl

/-- The tilde-R polynomial also determines the ordinary R-polynomial uniquely
by the Laurent normalization. -/
theorem rPolynomial_eq_iff_toLaurent_expand {u w : W} {p : ℤ[X]} :
    cs.rPolynomial u w = p ↔ toLaurent (expand ℤ 2 p) = T ((cs.length w : ℤ) - cs.length u) *
      (cs.rtPolynomial u w).eval₂ (Nat.castRingHom ℤ[T;T⁻¹]) (T 1 - T (-1)) := by
  rw [← toLaurent_expand_rPolynomial_eq, toLaurent_inj, expand_inj two_pos, eq_comm]

/-- The tilde-R polynomials satisfy the recursion for every right descent. -/
theorem rtConditions_rtPolynomial (cs : CoxeterSystem M W) : RtConditions cs cs.rtPolynomial := by
  have he (u w : W) := (rtPolynomial_eq_iff_eval₂ (cs := cs) (u := u) (w := w)).mp rfl
  constructor
  · intro u w h
    rw [rtPolynomial_eq_iff_eval₂, rtLaurent, rPolynomial_eq_zero_iff.mpr h]
    simp
  · intro w
    simp [rtPolynomial_eq_iff_eval₂, rtLaurent]
  · intro u w i hw hu
    rw [rtPolynomial_eq_iff_eval₂, hw.rtLaurent_descent hu, he]
  · intro u w i hw hu
    rw [rtPolynomial_eq_iff_eval₂, hw.rtLaurent_ascent hu, eval₂_add, eval₂_mul, eval₂_X, he, he]

/-- At upper endpoint one, the tilde-R polynomial is one on the diagonal and zero elsewhere. -/
theorem rtPolynomial_one (u : W) [Decidable (u = 1)] :
    cs.rtPolynomial u 1 = if u = 1 then 1 else 0 :=
  cs.rtConditions_rtPolynomial.apply_one u

/-- A common right descent cancels from both endpoints of a tilde-R polynomial. -/
theorem rtPolynomial_eq_of_isRightDescent {u w : W} {i : B} (hw : cs.IsRightDescent w i)
    (hu : cs.IsRightDescent u i) :
    cs.rtPolynomial u w = cs.rtPolynomial (u * cs.simple i) (w * cs.simple i) :=
  cs.rtConditions_rtPolynomial.descent u w i hw hu

/-- A right descent of the upper endpoint alone gives the two-term tilde-R recursion. -/
theorem rtPolynomial_eq_of_not_isRightDescent {u w : W} {i : B} (hw : cs.IsRightDescent w i)
    (hu : ¬cs.IsRightDescent u i) :
    cs.rtPolynomial u w = cs.rtPolynomial (u * cs.simple i) (w * cs.simple i) +
      X * cs.rtPolynomial u (w * cs.simple i) :=
  cs.rtConditions_rtPolynomial.ascent u w i hw hu

end CoxeterSystem

namespace TauCeti.RtConditions

variable {cs} {Rt : W → W → ℕ[X]} (h : RtConditions cs Rt)

include h

/-- Any solution of the positive recursion is the tilde-R family. -/
theorem eq_rtPolynomial : Rt = cs.rtPolynomial := by
  funext u w
  induction w using cs.induction_on_rightDescent generalizing u with
  | one =>
    classical
    rw [h.apply_one, cs.rtPolynomial_one]
  | step w i hi ih =>
    by_cases hu : cs.IsRightDescent u i
    · rw [h.descent u w i hi hu, cs.rtPolynomial_eq_of_isRightDescent hi hu, ih]
    · rw [h.ascent u w i hi hu, cs.rtPolynomial_eq_of_not_isRightDescent hi hu, ih, ih]

/-- On an interval, the tilde-R polynomial is monic of degree the length difference. -/
theorem isMonicOfDegree {u w : W} (huw : cs.BruhatLE u w) :
    (Rt u w).IsMonicOfDegree (cs.length w - cs.length u) := by
  induction w using cs.induction_on_rightDescent generalizing u with
  | one =>
    obtain rfl := cs.bruhatLE_one_iff.mp huw
    simp [h.diagonal]
  | step w i hi ih =>
    have hw := cs.isRightDescent_iff.mp hi
    by_cases hu : cs.IsRightDescent u i
    · have := cs.isRightDescent_iff.mp hu
      have hd : cs.length w - cs.length u =
          cs.length (w * cs.simple i) - cs.length (u * cs.simple i) := by omega
      rw [h.descent u w i hi hu, hd]
      exact ih (huw.mul_simple_mul_simple_of_isRightDescent hu)
    · have hsub := huw.bruhatLE_mul_simple hu
      have := hsub.length_le
      have hul := cs.not_isRightDescent_iff.mp hu
      have hd : cs.length w - cs.length u =
          1 + (cs.length (w * cs.simple i) - cs.length u) := by omega
      rw [h.ascent u w i hi hu, hd]
      apply ((isMonicOfDegree_X ℕ).mul (ih hsub)).add_left
      by_cases hus : cs.BruhatLE (u * cs.simple i) (w * cs.simple i)
      · rw [(ih hus).natDegree_eq]
        omega
      · simp [h.zero_of_not_bruhatLE _ _ hus]

/-- Only exponents of the same parity as the interval length can occur.
The additive form also applies off Bruhat order. -/
theorem coeff_eq_zero_of_mod_two_ne {u w : W} {k : ℕ}
    (hk : (cs.length u + k) % 2 ≠ cs.length w % 2) : (Rt u w).coeff k = 0 := by
  induction w using cs.induction_on_rightDescent generalizing u k with
  | one =>
    classical
    rw [h.apply_one]
    split_ifs with hu
    · subst u
      have hk0 : k ≠ 0 := by omega
      simp [Polynomial.coeff_one, hk0]
    · simp
  | step w i hi ih =>
    have hw := cs.isRightDescent_iff.mp hi
    by_cases hu : cs.IsRightDescent u i
    · have := cs.isRightDescent_iff.mp hu
      rw [h.descent u w i hi hu]
      exact ih (by omega)
    · have := cs.not_isRightDescent_iff.mp hu
      rw [h.ascent u w i hi hu, coeff_add, ih (by omega), zero_add]
      cases k with
      | zero => exact coeff_X_mul_zero _
      | succ k =>
        rw [coeff_X_mul]
        exact ih (by omega)

end TauCeti.RtConditions

namespace CoxeterSystem

open TauCeti

/-- Existence and uniqueness of the tilde-R polynomials over the naturals. -/
theorem existsUnique_rtConditions : ∃! Rt : W → W → ℕ[X], RtConditions cs Rt :=
  ⟨cs.rtPolynomial, cs.rtConditions_rtPolynomial, fun _ h ↦ h.eq_rtPolynomial⟩

variable {cs}

/-- Under the Laurent change of variables the two descent characterizations are equivalent. -/
theorem rtConditions_iff_rConditions {Rt : W → W → ℕ[X]} {R : W → W → ℤ[X]}
    (he : ∀ u w, toLaurent (expand ℤ 2 (R u w)) = T ((cs.length w : ℤ) - cs.length u) *
      (Rt u w).eval₂ (Nat.castRingHom ℤ[T;T⁻¹]) (T 1 - T (-1))) :
    RtConditions cs Rt ↔ RConditions cs R := by
  constructor
  · intro ht
    rw [ht.eq_rtPolynomial] at he
    have h : cs.rPolynomial = R := by
      funext u w
      exact rPolynomial_eq_iff_toLaurent_expand.mpr (he u w)
    rw [← h]
    exact cs.rConditions_rPolynomial
  · intro hr
    rw [hr.eq_rPolynomial] at he
    have h : cs.rtPolynomial = Rt := by
      funext u w
      exact rtPolynomial_eq_iff.mpr (he u w)
    rw [← h]
    exact cs.rtConditions_rtPolynomial

/-- Diagonal tilde-R polynomials are one. -/
@[simp] theorem rtPolynomial_self (w : W) : cs.rtPolynomial w w = 1 :=
  cs.rtConditions_rtPolynomial.diagonal w

/-- The support of the tilde-R family is exactly Bruhat order. -/
@[simp] theorem rtPolynomial_eq_zero_iff {u w : W} :
    cs.rtPolynomial u w = 0 ↔ ¬cs.BruhatLE u w := by
  have h := cs.rtConditions_rtPolynomial
  exact ⟨fun hz huw ↦ (h.isMonicOfDegree huw).ne_zero hz, h.zero_of_not_bruhatLE u w⟩

/-- Outside Bruhat order the tilde-R polynomial vanishes. -/
@[simp] theorem rtPolynomial_eq_zero_of_not_bruhatLE {u w : W} (h : ¬cs.BruhatLE u w) :
    cs.rtPolynomial u w = 0 :=
  rtPolynomial_eq_zero_iff.mpr h

/-- An exponent in the support of the tilde-R polynomial of `(u, w)` is at most the length
difference. -/
theorem length_add_le_of_coeff_rtPolynomial_ne_zero {u w : W} {k : ℕ}
    (hk : (cs.rtPolynomial u w).coeff k ≠ 0) : cs.length u + k ≤ cs.length w := by
  have huw : cs.BruhatLE u w := not_not.1 fun h ↦ hk (by simp [h])
  have hkle := le_natDegree_of_ne_zero hk
  rw [(cs.rtConditions_rtPolynomial.isMonicOfDegree huw).natDegree_eq] at hkle
  have := huw.length_le
  omega

/-- An exponent in the support of the tilde-R polynomial of `(u, w)` has the parity of the length
difference. -/
theorem length_add_mod_two_eq_of_coeff_rtPolynomial_ne_zero {u w : W} {k : ℕ}
    (hk : (cs.rtPolynomial u w).coeff k ≠ 0) : (cs.length u + k) % 2 = cs.length w % 2 :=
  not_imp_comm.1 cs.rtConditions_rtPolynomial.coeff_eq_zero_of_mod_two_ne hk

/-- The R-polynomial read off the coefficients of the tilde-R polynomial:
`R(u, w) = ∑ₖ [qᵏ]Rt(u, w) q^((d - k) / 2) (q - 1)ᵏ`, where `d = ℓ(w) - ℓ(u)`. Only exponents
`k ≤ d` of the parity of `d` contribute, so the halves are exact and the sum may run up to any
bound `N ≥ d`. -/
theorem rPolynomial_eq_sum_coeff_rtPolynomial {u w : W} {N : ℕ}
    (hN : cs.length w - cs.length u ≤ N) :
    cs.rPolynomial u w = ∑ k ∈ Finset.range (N + 1),
      ((cs.rtPolynomial u w).coeff k : ℤ[X]) *
        (X ^ ((cs.length w - cs.length u - k) / 2) * (X - 1) ^ k) := by
  by_cases huw : cs.BruhatLE u w
  swap
  · simp [huw, rPolynomial_eq_zero_iff.2 huw]
  have := huw.length_le
  have hdeg := (cs.rtConditions_rtPolynomial.isMonicOfDegree huw).natDegree_eq
  rw [rPolynomial_eq_iff_toLaurent_expand, eval₂_eq_sum_range' _ (n := N + 1) (by omega),
    map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : (cs.rtPolynomial u w).coeff k = 0
  · simp [hk]
  have hkle := length_add_le_of_coeff_rtPolynomial_ne_zero hk
  have hpar := length_add_mod_two_eq_of_coeff_rtPolynomial_ne_zero hk
  have hT : (T 1 : ℤ[T;T⁻¹]) ^ 2 - 1 = T 1 * (T 1 - T (-1)) := by
    rw [mul_sub, ← sq, ← T_add, add_neg_cancel, T_zero]
  have hexp : (T ((cs.length w : ℤ) - cs.length u) : ℤ[T;T⁻¹]) =
      T 1 ^ (2 * ((cs.length w - cs.length u - k) / 2) + k) := by
    rw [T_pow]
    congr 1
    omega
  rw [hexp]
  simp only [map_mul, map_natCast, map_pow, map_sub, map_one, expand_X, toLaurent_X, hT, mul_pow,
    pow_add, pow_mul, eq_natCast]
  ring

/-- The constant term is one on the diagonal and zero elsewhere. -/
@[simp] theorem coeff_zero_rtPolynomial (u w : W) [Decidable (u = w)] :
    (cs.rtPolynomial u w).coeff 0 = if u = w then 1 else 0 := by
  classical
  -- At v = 1 the square substitution gives 1 and the tilde-R variable becomes 0.
  have he : ((cs.rtPolynomial u w).coeff 0 : ℤ) = (cs.rPolynomial u w).eval 1 := by
    simpa [Polynomial.hom_eval₂, Polynomial.eval₂_at_zero, expand_eval] using
      congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1)
        (cs.toLaurent_expand_rPolynomial_eq u w).symm
  rw [cs.rConditions_rPolynomial.eval_one] at he
  exact_mod_cast he

/-- On a Bruhat interval of length one the tilde-R polynomial is `q`. -/
theorem BruhatLE.rtPolynomial_eq_X {u w : W} (h : cs.BruhatLE u w)
    (hlen : cs.length w - cs.length u = 1) : cs.rtPolynomial u w = X := by
  have hmon := cs.rtConditions_rtPolynomial.isMonicOfDegree h
  have hzero := cs.rtConditions_rtPolynomial.coeff_eq_zero_of_mod_two_ne
    (u := u) (w := w) (k := 0) (by omega)
  simpa only [hzero, Polynomial.C_0, add_zero] using
    hmon.monic.eq_X_add_C (hmon.natDegree_eq.trans hlen)

/-- The tilde-R polynomial from the identity to a simple reflection is `q`. -/
@[simp↓] theorem rtPolynomial_one_simple (i : B) : cs.rtPolynomial 1 (cs.simple i) = X :=
  (cs.one_bruhatLE _).rtPolynomial_eq_X (by simp)

/-- A reduced word of the form `s t s` contributes the two terms `q³ + q` from the identity. -/
theorem rtPolynomial_one_simple_mul_simple_mul_simple {i j : B}
    (hlen : cs.length (cs.simple i * cs.simple j * cs.simple i) = 3) :
    cs.rtPolynomial 1 (cs.simple i * cs.simple j * cs.simple i) = X ^ 3 + X := by
  have hred : cs.IsReduced [i, j, i] := by
    simpa [IsReduced, wordProd_cons, mul_assoc] using hlen
  have hst : cs.length (cs.simple i * cs.simple j) = 2 := by
    simpa [wordProd_cons] using (hred.take 2).eq
  have hi : cs.IsRightDescent (cs.simple i * cs.simple j * cs.simple i) i := by
    simpa [wordProd_cons, mul_assoc] using hred.isRightDescent_wordProd_concat (ω := [i, j])
  have hj : cs.IsRightDescent (cs.simple i * cs.simple j) j := by
    simpa [wordProd_cons] using (hred.take 2).isRightDescent_wordProd_concat (ω := [i])
  have hji : ¬cs.BruhatLE (cs.simple j) (cs.simple i) := fun h => by
    simp [cs.simple_bruhatLE_simple_iff.mp h] at hst
  have hs : cs.BruhatLE (cs.simple i) (cs.simple i * cs.simple j) :=
    (cs.bruhatStep_mul_simple j (by simp [hst])).bruhatLE
  have h₁ := hs.rtPolynomial_eq_X (by simp [hst])
  rw [rtPolynomial_eq_of_not_isRightDescent hi (cs.not_isRightDescent_one i), one_mul,
    simple_mul_simple_cancel_right, h₁,
    rtPolynomial_eq_of_not_isRightDescent hj (cs.not_isRightDescent_one j)]
  simp [hji, pow_succ, add_comm, mul_assoc]

/-- The R-polynomial from the identity to a reduced word `s t s`. -/
theorem rPolynomial_one_simple_mul_simple_mul_simple {i j : B}
    (hlen : cs.length (cs.simple i * cs.simple j * cs.simple i) = 3) :
    cs.rPolynomial 1 (cs.simple i * cs.simple j * cs.simple i) =
      X ^ 3 - 2 * X ^ 2 + 2 * X - 1 := by
  rw [rPolynomial_eq_iff_toLaurent_expand, rtPolynomial_one_simple_mul_simple_mul_simple hlen,
    hlen, cs.length_one]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, expand_X, toLaurent_X,
    eval₂_add, eval₂_pow, eval₂_X, Nat.cast_ofNat, Nat.cast_zero, sub_zero]
  have hT : (T 1 : ℤ[T;T⁻¹]) * (T 1 - T (-1)) = T 2 - 1 := by
    rw [mul_sub, ← T_add, ← T_add]
    norm_num [T_zero]
  have h₂ : (T 1 : ℤ[T;T⁻¹]) ^ 2 = T 2 := by rw [T_pow]; norm_num
  have h₃ : (T 1 : ℤ[T;T⁻¹]) ^ 3 = T 3 := by rw [T_pow]; norm_num
  -- Absorb one Laurent power into each factor of the tilde-R variable.
  symm
  calc
    _ = (T 1 * (T 1 - T (-1))) ^ 3 + T 1 ^ 2 * (T 1 * (T 1 - T (-1))) := by
      rw [← h₃]
      ring
    _ = _ := by
      rw [hT, ← h₂]
      ring

end CoxeterSystem
