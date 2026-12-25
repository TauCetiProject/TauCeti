/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.NumberTheory.Padics.LogGauge
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
public import TauCeti.NumberTheory.WeilPolynomial.Basic
public import TauCeti.NumberTheory.WeilPolynomial.Supersingular
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.NumberTheory.WeilPolynomial.Reciprocal
import TauCeti.RingTheory.Valuation.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Newton slopes of Weil polynomials

The Newton slopes of a Weil `q`-polynomial `P` are the finite slopes of the Newton polygon of
`reverse P`. Here `v` is an additive valuation on `ℤ` and `c = v q` is finite; for `q = p ^ r` and
`v` the `p`-adic valuation, `c = r`, and dividing the slopes by `r` gives the usual normalisation
`v q = 1`. These results are for comparing the slopes of Frobenius with `p`-divisibility of the
coefficients of `P`.

## Main results

* `TauCeti.IsWeilPolynomial.addValuation_coeff_zero`: the constant term has valuation
  `natDegree P * c / 2`, the height of the endpoint of the Newton polygon of `reverse P`.
* `TauCeti.IsWeilPolynomial.card_newtonSlopes_reverse`: there are `natDegree P` slopes.
* `TauCeti.IsWeilPolynomial.map_sub_newtonSlopes_reverse`: the slopes are stable under
  `s ↦ c - s`.
* `TauCeti.IsWeilPolynomial.mem_Icc_of_mem_newtonSlopes_reverse`: every slope lies in `[0, c]`.
* `TauCeti.IsWeilPolynomial.sum_newtonSlopes_reverse`: the slopes add up to `natDegree P * c / 2`.
* `TauCeti.IsWeilPolynomial.forall_mem_newtonSlopes_reverse_eq_iff` and
  `TauCeti.IsWeilPolynomial.forall_mem_newtonSlopes_map_reverse_padicRealValuation_eq_iff`:
  all slopes equal `c / 2` exactly when every coefficient is divisible enough; over `ℚ_[p]` with
  `q = p ^ r`, exactly when the polynomial is supersingular.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560.
-/

public section

namespace TauCeti

open Polynomial

/-- **Symmetry of the slopes from the stability of the roots.** Let `P` be a polynomial over `R`
that splits over a field `K` in which `R` embeds, let its roots in `K` be stable under
`α ↦ q / α`, and let `v q = c`
and `v (P.coeff 0)` be finite. Then the Newton slopes of `reverse P` are stable under
`s ↦ c - s`, with multiplicities. -/
theorem map_sub_newtonSlopes_reverse_of_aroots_map_div {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [FaithfulSMul R K] {q : R} {P : R[X]} {v : AddValuation R (WithTop ℝ)} {c : ℝ}
    (hs : (P.map (algebraMap R K)).Splits)
    (hP : (P.aroots K).map (algebraMap R K q / ·) = P.aroots K) (h0 : v (P.coeff 0) ≠ ⊤)
    (hc : v q = c) :
    (P.reverse.newtonSlopes v).map (c - ·) = P.reverse.newtonSlopes v := by
  have hP0 : P.coeff 0 ≠ 0 := by
    intro h
    simp [h] at h0
  -- the top coefficients of the functional equation show that `v lc(P)` is finite
  have hl : v P.leadingCoeff ≠ ⊤ := by
    intro h
    have heq := C_coeff_zero_mul_reverse_of_aroots_map_div hs hP0 hP
    have htop := congrArg (fun f : R[X] => v (f.coeff P.natDegree)) heq
    simp only [coeff_C_mul, comp_C_mul_X_coeff, coeff_reverse, revAt_le (le_refl P.natDegree),
      Nat.sub_self,
      coeff_natDegree, v.map_mul, h, top_add] at htop
    exact WithTop.add_ne_top.2 ⟨h0, h0⟩ htop
  have h : P.reverse.newtonSlopes v = (P.newtonSlopes v).map (· + c) := by
    have h := congrArg (·.newtonSlopes v) (C_coeff_zero_mul_reverse_of_aroots_map_div hs hP0 hP)
    rw [newtonSlopes_C_mul _ v h0, newtonSlopes_C_mul _ v hl,
      newtonSlopes_comp_C_mul_X _ v (by simp [hc])] at h
    simpa [hc] using h
  conv_rhs => rw [h]
  rw [newtonSlopes_reverse, Multiset.map_map]
  exact Multiset.map_congr rfl fun s _ => by simp [add_comm]

/-- **Symmetry of the slopes of a symmetric polynomial.** If `v q = c` is finite, the Newton
slopes of `reverse P`, for `P` a `q`-symmetric polynomial, are stable under `s ↦ c - s`, with
multiplicities. -/
theorem IsWeilSymmetric.map_sub_newtonSlopes_reverse {q g : ℕ} {P : ℤ[X]}
    {v : AddValuation ℤ (WithTop ℝ)} {c : ℝ} (hP : IsWeilSymmetric q g P) (hc : v q = c) :
    (P.reverse.newtonSlopes v).map (c - ·) = P.reverse.newtonSlopes v := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hc
  have hn : (P.comp (C (q : ℤ) * X)).natDegree ≤ 2 * g := by
    rw [natDegree_comp, natDegree_C_mul_X _ (Nat.cast_ne_zero.2 hq), mul_one]
    exact hP.natDegree_eq.le
  have hg : v ((q : ℤ) ^ g) ≠ ⊤ := by
    rw [v.map_pow, hc, ← WithTop.coe_nsmul]
    exact WithTop.coe_ne_top
  have h := congrArg (·.newtonSlopes v) hP.reflect_comp_C_mul_X
  rw [newtonSlopes_reflect _ v hn, newtonSlopes_comp_C_mul_X _ v (by simp [hc]),
    newtonSlopes_C_mul _ v hg, hc, WithTop.untop₀_coe, Multiset.map_map] at h
  have h' := congrArg (Multiset.map Neg.neg) h
  rw [Multiset.map_map] at h'
  rw [newtonSlopes_reverse, Multiset.map_map, ← h']
  exact Multiset.map_congr rfl fun s _ => by simp [add_comm]

namespace IsWeilPolynomial

variable {q : ℕ} {P : ℤ[X]} {v : AddValuation ℤ (WithTop ℝ)} {c : ℝ}

/-- **The endpoint of the Newton polygon.** If `v q = c` is finite, the constant term of a Weil
`q`-polynomial `P` has valuation `natDegree P * c / 2`. -/
theorem addValuation_coeff_zero (hP : IsWeilPolynomial q P) (hc : v q = c) :
    v (P.coeff 0) = ((P.natDegree * c / 2 : ℝ) : WithTop ℝ) := by
  have h := congrArg v hP.coeff_zero_sq
  rw [v.map_pow, v.map_pow, hc, ← WithTop.coe_nsmul] at h
  cases h0 : v (P.coeff 0) with
  | top =>
    rw [h0, two_nsmul, top_add] at h
    exact absurd h WithTop.top_ne_coe
  | coe x =>
    rw [h0, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat] at h
    rw [WithTop.coe_eq_coe]
    linarith

/-- A Weil `q`-polynomial has `natDegree P` Newton slopes for every additive valuation `v` on `ℤ`
with `v q` finite. -/
theorem card_newtonSlopes_reverse (hP : IsWeilPolynomial q P) (hq : v q ≠ ⊤) :
    (P.reverse.newtonSlopes v).card = P.natDegree := by
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hq
  have h0 : P.natTrailingDegree = 0 :=
    hP.natTrailingDegree_eq_zero (by rintro rfl; simp at hq)
  have htr : v P.trailingCoeff ≠ ⊤ := by
    simp [trailingCoeff, h0, hP.addValuation_coeff_zero hc.symm]
  rw [newtonSlopes_reverse, Multiset.card_map, card_newtonSlopes_of_ne_top P v htr
    (by simp [hP.monic.leadingCoeff]), h0, Nat.sub_zero]

/-- **Symmetry of the slopes.** If `v q = c` is finite, the Newton slopes of a Weil
`q`-polynomial are stable under `s ↦ c - s`, with multiplicities. -/
theorem map_sub_newtonSlopes_reverse (hP : IsWeilPolynomial q P) (hc : v q = c) :
    (P.reverse.newtonSlopes v).map (c - ·) = P.reverse.newtonSlopes v :=
  map_sub_newtonSlopes_reverse_of_aroots_map_div (q := (q : ℤ))
    (IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))) (by simpa using hP.aroots_map_div)
    (by simp [hP.addValuation_coeff_zero hc]) hc

/-- If `v q = c` is finite, every Newton slope of a Weil `q`-polynomial lies in `[0, c]`. -/
theorem mem_Icc_of_mem_newtonSlopes_reverse (hP : IsWeilPolynomial q P) (hc : v q = c) {s : ℝ}
    (hs : s ∈ P.reverse.newtonSlopes v) : s ∈ Set.Icc 0 c := by
  have hnonneg (x : ℤ) : 0 ≤ v x := by
    rw [← AddValuation.mem_integer_toValuation_iff, Valuation.mem_integer_iff]
    simpa only [Int.cast_id] using (AddValuation.toValuation v).map_intCast_le_one x
  have h : ∀ t ∈ P.reverse.newtonSlopes v, 0 ≤ t := fun t ht =>
    nonneg_of_mem_newtonSlopes (fun n => by
      rw [reverse_trailingCoeff, hP.monic.leadingCoeff, v.map_one]
      exact hnonneg _) ht
  refine ⟨h s hs, sub_nonneg.mp (h (c - s) ?_)⟩
  rw [← hP.map_sub_newtonSlopes_reverse hc]
  exact Multiset.mem_map_of_mem _ hs

/-- The Newton slopes of a Weil `q`-polynomial add up to `natDegree P * c / 2`, where `c = v q`. -/
theorem sum_newtonSlopes_reverse (hP : IsWeilPolynomial q P) (hc : v q = c) :
    (P.reverse.newtonSlopes v).sum = P.natDegree * c / 2 := by
  have h := congrArg Multiset.sum (hP.map_sub_newtonSlopes_reverse hc)
  rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, Multiset.map_id',
    hP.card_newtonSlopes_reverse (by simp [hc]), nsmul_eq_mul] at h
  linarith

/-- **All slopes equal `c / 2`**, where `c = v q` is finite, exactly when
`(natDegree P - j) * c ≤ 2 * v (P.coeff j)` for every `j ≤ natDegree P`. -/
theorem forall_mem_newtonSlopes_reverse_eq_iff (hP : IsWeilPolynomial q P) (hc : v q = c) :
    (∀ s ∈ P.reverse.newtonSlopes v, s = c / 2) ↔
      ∀ j ≤ P.natDegree,
        ((((P.natDegree - j : ℕ) : ℝ) * c : ℝ) : WithTop ℝ) ≤ 2 • v (P.coeff j) := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hc
  have h0 := hP.natTrailingDegree_eq_zero hq
  have htr : P.reverse.trailingCoeff = 1 := by rw [reverse_trailingCoeff, hP.monic.leadingCoeff]
  have hld : P.reverse.leadingCoeff = P.coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff, h0]
  have hdeg : P.reverse.natDegree = P.natDegree := by
    rw [reverse_natDegree, h0, Nat.sub_zero]
  have hhalf (k : ℕ) (x : WithTop ℝ) :
      ((c / 2 * k : ℝ) : WithTop ℝ) ≤ x ↔ (((k : ℝ) * c : ℝ) : WithTop ℝ) ≤ 2 • x := by
    cases x with
    | top => simp [two_nsmul]
    | coe x =>
      rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, WithTop.coe_le_coe, nsmul_eq_mul,
        Nat.cast_ofNat]
      constructor <;> intro h <;> linarith
  rw [forall_mem_newtonSlopes_eq_iff (f := P.reverse) (v := v) (by simp [htr]) (by
    simp [hld, hP.addValuation_coeff_zero hc]), htr, hld, hdeg,
    natTrailingDegree_reverse, hP.addValuation_coeff_zero hc]
  simp only [v.map_one, WithTop.untop₀_zero, WithTop.untop₀_coe, zero_add, Nat.cast_zero,
    sub_zero, coeff_reverse]
  rw [and_iff_right (by ring)]
  constructor
  · intro h j hj
    have := (hhalf _ _).mp (h (P.natDegree - j))
    rwa [revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj] at this
  · intro h k
    rcases le_or_gt k P.natDegree with hk | hk
    · rw [revAt_le hk, hhalf]
      simpa [Nat.sub_sub_self hk] using h _ (Nat.sub_le P.natDegree k)
    · rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt hk, v.map_zero]
      exact le_top

/-- **All `p`-adic slopes of a Weil `p ^ r`-polynomial equal `r / 2`** exactly when the
polynomial is supersingular (`TauCeti.IsSupersingular`). -/
theorem forall_mem_newtonSlopes_map_reverse_padicRealValuation_eq_iff {p r : ℕ} [Fact p.Prime]
    (hP : IsWeilPolynomial (p ^ r) P) :
    (∀ s ∈ (P.reverse.map (Int.castRingHom ℚ_[p])).newtonSlopes (padicRealValuation p),
        s = r / 2) ↔
      IsSupersingular (p ^ r) P := by
  suffices h : (∀ s ∈ (P.reverse.map (Int.castRingHom ℚ_[p])).newtonSlopes (padicRealValuation p),
      s = r / 2) ↔ ∀ j ≤ P.natDegree, ((p : ℤ) ^ r) ^ (P.natDegree - j) ∣ P.coeff j ^ 2 by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact iff_of_true (h.2 fun j _ ↦ by simp)
        (isSupersingular_iff.2 fun j ↦ Or.inr (by simp))
    rw [isSupersingular_iff_forall_pow_dvd_coeff_sq
      ((Nat.Prime.isPrimePow Fact.out).pow hr.ne'), Nat.cast_pow]
    refine h.trans ⟨fun h j ↦ ?_, fun h j _ ↦ h j⟩
    rcases le_or_gt j P.natDegree with hj | hj
    · exact h j hj
    · simp [coeff_eq_zero_of_natDegree_lt hj]
  have hc : (padicRealValuation p).comap (Int.castRingHom ℚ_[p]) ((p ^ r : ℕ) : ℤ) =
      ((r : ℝ) : WithTop ℝ) := by
    simp [padicRealValuation_p]
  rw [newtonSlopes_map P.reverse ((padicRealValuation p).comap (Int.castRingHom ℚ_[p]))
      (Int.castRingHom ℚ_[p]) fun _ => (AddValuation.comap_apply _ _ _).symm,
    hP.forall_mem_newtonSlopes_reverse_eq_iff hc]
  refine forall₂_congr fun j _ => ?_
  rw [← pow_mul, pow_dvd_iff_le_padicRealValuation_intCast]
  simp [mul_comm]

end IsWeilPolynomial

end TauCeti
