/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.RingTheory.Polynomial.SmallDegreeVieta

/-!
# The roots of the real Weil polynomial with multiplicity

For `0 < q`, a symmetric polynomial `P` is the Weil lift `T ^ g * h(T + q / T)` of its real Weil
polynomial `h`. This file compares the roots of `P` and of `h`, counted with multiplicity. Over a
field in which `q` and the leading coefficient of `P` are nonzero and `P` splits, the roots of `P`,
sent to `α + q / α`, are the roots of `h`, each twice. In a commutative domain, the multiplicity of
a nonzero square root `s` of `q` in `P` is twice the multiplicity of `2 s` in `h`. If `P` is monic
and `h` splits over a domain, then `P = ∏_u (X ^ 2 - u X + q)` over the roots `u` of `h`, so over a
field in which `P` splits the roots of `P` come in pairs `α`, `q / α`, one pair for each root
`u = α + q / α` of `h`. No Weil condition on the absolute values of the roots is needed.

## Main statements

* `TauCeti.X_sq_sub_C_mul_X_add_C_dvd_weilLift`: over a commutative ring, for `deg h ≤ g` and a
  root `u` of `h`, `X ^ 2 - u X + q` divides the Weil lift of `h`.
* `TauCeti.weilLift_eq_C_mul_prod_roots`: over a domain, if `h` splits and `deg h = g`, then the
  Weil lift of `h` is `c ∏_u (X ^ 2 - u X + q)` over the roots `u` of `h`, where `c` is the leading
  coefficient of `h`; `TauCeti.roots_weilLift_eq_bind` is the resulting description of its roots.
* `TauCeti.map_add_div_roots_weilLift`: over a field, for `q ≠ 0` and `deg h = g`, if the Weil lift
  of `h` splits, then its roots, sent to `α + q / α`, are the roots of `h`, each twice.
* `TauCeti.exists_roots_weilLift_eq_add_map_div`: over a field, for `deg h = g`, if the Weil lift
  of `h` splits, then its roots are `S + S.map (q / ·)` and those of `h` are
  `S.map (α ↦ α + q / α)` for some multiset `S`, one root from each reciprocal pair.
* `TauCeti.splits_of_splits_weilLift`: over a field, for `deg h ≤ g`, if the Weil lift splits,
  then `h` splits.
* `TauCeti.rootMultiplicity_weilLift_of_sq_eq`: for a non-zero-divisor `s` with `s ^ 2 = q` and
  `deg h ≤ g`, the multiplicity of `s` in the Weil lift is twice that of `2 s` in `h`.
* `TauCeti.IsWeilSymmetric.map_add_div_aroots`,
  `TauCeti.IsWeilSymmetric.count_aroots_of_sq_eq`: the two statements for a symmetric integer
  polynomial and its real Weil polynomial.
* `TauCeti.IsWeilSymmetric.count_aroots_sqrt`, `TauCeti.IsWeilSymmetric.count_aroots_neg_sqrt`:
  the multiplicities of the real roots `√q` and `-√q`.
* `TauCeti.IsWeilSymmetric.map_eq_prod_aroots_realWeilPolynomial`: for `0 < q` and a monic
  symmetric `P` whose real Weil polynomial `h_P` splits over a domain `K`,
  `P = ∏_{u ∈ h_P.aroots K} (X ^ 2 - u X + q)`; `TauCeti.IsWeilSymmetric.aroots_eq_bind` is the
  resulting description of the roots of `P`, whenever the leading coefficient of `P` is nonzero
  in `K`.
* `TauCeti.IsWeilSymmetric.exists_aroots_eq_add_map_div`: the reciprocal-pair statement for a
  symmetric integer polynomial `P` that splits over a field in which its leading coefficient is
  nonzero: the roots of `P` are `S + S.map (q / ·)` and those of `h_P` are
  `S.map (α ↦ α + q / α)` for some multiset `S`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

open Polynomial

namespace TauCeti

/-- Over a commutative ring, for `deg h ≤ g` and a root `u` of `h`, the quadratic
`X ^ 2 - u X + q` divides the Weil lift of `h` in degree `g`. -/
theorem X_sq_sub_C_mul_X_add_C_dvd_weilLift {R : Type*} [CommRing R] {q u : R} {g : ℕ} {h : R[X]}
    (hg : h.natDegree ≤ g) (hu : h.IsRoot u) : X ^ 2 - C u * X + C q ∣ weilLift q g h := by
  nontriviality R
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  obtain ⟨k, rfl⟩ := dvd_iff_isRoot.2 hu
  have hdeg := (monic_X_sub_C u).natDegree_mul' (right_ne_zero_of_mul h0)
  rw [natDegree_X_sub_C] at hdeg
  obtain ⟨m, rfl⟩ : ∃ m, g = 1 + m := ⟨g - 1, by omega⟩
  rw [weilLift_mul q (natDegree_X_sub_C u).le (by omega), weilLift_X_sub_C]
  exact dvd_mul_right _ _

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] {q : R} {g : ℕ} {h : R[X]}

/-- **The Weil lift of a split polynomial is a product of quadratics**: over a domain, if `h` splits
and `deg h = g`, then the Weil lift of `h` in degree `g` is `c ∏_u (X ^ 2 - u X + q)`, the product
over the roots `u` of `h` with multiplicity, where `c` is the leading coefficient of `h`. -/
theorem weilLift_eq_C_mul_prod_roots (hg : h.natDegree = g) (hs : h.Splits) :
    weilLift q g h = C h.leadingCoeff * (h.roots.map fun u ↦ X ^ 2 - C u * X + C q).prod := by
  have hcard : g = h.roots.card := hg.symm.trans hs.natDegree_eq_card_roots
  rw [← weilLift_multiset_prod_X_sub_C, ← weilLift_C_mul, ← hcard, ← hs.eq_prod_roots]

/-- **The roots of the Weil lift of a split polynomial**: over a domain, if `h` splits and
`deg h = g`, then the roots of the Weil lift of `h` in degree `g` are the roots of the quadratics
`X ^ 2 - u X + q`, for `u` running over the roots of `h` with multiplicity. -/
theorem roots_weilLift_eq_bind (hg : h.natDegree = g) (hs : h.Splits) :
    (weilLift q g h).roots = h.roots.bind fun u ↦ (X ^ 2 - C u * X + C q).roots := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  rw [weilLift_eq_C_mul_prod_roots hg hs, roots_C_mul _ (leadingCoeff_ne_zero.2 h0),
    roots_multiset_prod, Multiset.bind_map]
  rw [Multiset.mem_map]
  exact fun ⟨u, _, hu⟩ ↦ (isMonicOfDegree_sub_add_two u q).ne_zero hu

end Domain

section Field

variable {K : Type*} [Field K] {q : K} {g : ℕ} {h : K[X]}

/-- If `deg h ≤ g` and the Weil lift of `h` in degree `g` splits over a field, then `h`
splits. -/
theorem splits_of_splits_weilLift (hg : h.natDegree ≤ g) (hs : (weilLift q g h).Splits) :
    h.Splits := by
  rcases eq_or_ne h 0 with rfl | h0
  · exact Splits.zero
  have hW : weilLift q g h ≠ 0 := weilLift_ne_zero q hg h0
  rcases eq_or_ne q 0 with rfl | hq
  · exact hs.of_dvd hW (weilLift_zero_left hg ▸ dvd_mul_left _ _)
  let ι := algebraMap K (AlgebraicClosure K)
  have hqι : ι q ≠ 0 := (map_ne_zero ι).2 hq
  refine Splits.of_splits_map ι (IsAlgClosed.splits _) fun u hu ↦ ?_
  have hdeg : (X ^ 2 - C u * X + C (ι q)).natDegree = 2 :=
    (isMonicOfDegree_sub_add_two u (ι q)).natDegree_eq
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 2 - C u * X + C (ι q)) fun H ↦ by
    rw [natDegree_eq_zero_iff_degree_le_zero.2 H.le] at hdeg
    exact two_ne_zero hdeg.symm
  obtain ⟨hα0, hu'⟩ : α ≠ 0 ∧ α + ι q / α = u :=
    ((sq_sub_mul_add_eq_zero_iff hqι).1 (by simpa using hα)).imp_right Eq.symm
  have hroot : α ∈ ((weilLift q g h).map ι).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hW), IsRoot.def, map_weilLift,
      eval_weilLift (natDegree_map_le.trans hg) (y := ι q / α) (mul_div_cancel₀ _ hα0), hu',
      (isRoot_of_mem_roots hu).eq_zero, mul_zero]
  rw [hs.roots_map, Multiset.mem_map] at hroot
  obtain ⟨a, -, rfl⟩ := hroot
  exact ⟨a + q / a, by rw [← hu', map_add, map_div₀]⟩

/-- **The roots of the Weil lift, sent to `α + q / α`, are the roots of `h`, each twice**, counted
with multiplicity: over a field, for `q ≠ 0` and `deg h = g`, when the Weil lift splits. -/
theorem map_add_div_roots_weilLift (hq : q ≠ 0) (hg : h.natDegree = g)
    (hs : (weilLift q g h).Splits) :
    (weilLift q g h).roots.map (fun α ↦ α + q / α) = 2 • h.roots := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have hh := splits_of_splits_weilLift hg.le hs
  rw [roots_weilLift_eq_bind hg hh, Multiset.map_bind,
    Multiset.bind_congr (g := fun u ↦ Multiset.replicate 2 u) fun u hu ↦
      Polynomial.map_add_div_roots_X_sq_sub_C_mul_X_add_C hq <|
        hs.of_dvd (weilLift_ne_zero q hg.le h0)
          (X_sq_sub_C_mul_X_add_C_dvd_weilLift hg.le (isRoot_of_mem_roots hu))]
  simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_zero,
    Multiset.bind_cons, Multiset.map_id', two_nsmul]
  rw [Multiset.bind_singleton, Multiset.map_id']

/-- **The roots of `h` are the `α + q / α`, one per reciprocal pair of roots of the Weil lift.**
Over a field, for `deg h = g`, if the Weil lift of `h` in degree `g` splits, then there is a
multiset `S`, consisting of one root from each pair `α`, `q / α` of roots of the Weil lift, such
that the roots of the Weil lift are `S + S.map (q / ·)` and those of `h` are
`S.map (fun α ↦ α + q / α)`. -/
theorem exists_roots_weilLift_eq_add_map_div (hg : h.natDegree = g)
    (hs : (weilLift q g h).Splits) :
    ∃ S : Multiset K, (weilLift q g h).roots = S + S.map (q / ·) ∧
      h.roots = S.map fun α ↦ α + q / α := by
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨0, by simp⟩
  have hW0 := weilLift_ne_zero q hg.le h0
  have hh := splits_of_splits_weilLift hg.le hs
  have hx (u : K) : ∃ x : K, u ∈ h.roots → x * (u - x) = q ∧ u - x = q / x := by
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ⟨u, fun _ ↦ by simp⟩
    by_cases hu : u ∈ h.roots
    · have hQ := isMonicOfDegree_sub_add_two u q
      have hQs := hs.of_dvd hW0 (X_sq_sub_C_mul_X_add_C_dvd_weilLift hg.le (isRoot_of_mem_roots hu))
      obtain ⟨x, hx⟩ := hQs.exists_eval_eq_zero
        (by rw [degree_eq_natDegree hQ.ne_zero, hQ.natDegree_eq]; decide)
      obtain ⟨hx0, rfl⟩ := (sq_sub_mul_add_eq_zero_iff hq0).1 (by simpa using hx)
      exact ⟨x, fun _ ↦ ⟨by rw [add_sub_cancel_left, mul_div_cancel₀ _ hx0],
        add_sub_cancel_left _ _⟩⟩
    · exact ⟨0, fun hu' ↦ absurd hu' hu⟩
  choose x hx using hx
  have hroots (u : K) (hu : u ∈ h.roots) : (X ^ 2 - C u * X + C q).roots = {x u, u - x u} :=
    roots_X_sq_sub_C_mul_X_add_C_eq_pair_iff.2 ⟨(add_sub_cancel _ _).symm, (hx u hu).1.symm⟩
  refine ⟨h.roots.map x, ?_, ?_⟩
  · rw [roots_weilLift_eq_bind hg hh, Multiset.map_map, Multiset.bind_congr hroots]
    simp_rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.bind_add,
      Multiset.bind_singleton, Function.comp_def]
    exact congrArg _ (Multiset.map_congr rfl fun u hu ↦ (hx u hu).2)
  · rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id h.roots]
    refine Multiset.map_congr rfl fun u hu ↦ ?_
    rw [Function.comp_apply, ← (hx u hu).2, add_sub_cancel, id]

end Field

/-- **The multiplicity of a square root `s` of `q` in the Weil lift is twice the multiplicity of
`2 s` in `h`**, for `deg h ≤ g`, over a commutative ring in which `s` is not a zero divisor. -/
theorem rootMultiplicity_weilLift_of_sq_eq {R : Type*} [CommRing R] {q s : R} {g : ℕ} {h : R[X]}
    (hsq : s ^ 2 = q) (hs : s ∈ nonZeroDivisors R) (hg : h.natDegree ≤ g) :
    (weilLift q g h).rootMultiplicity s = 2 * h.rootMultiplicity (2 * s) := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have : Nontrivial R := Polynomial.nontrivial_iff.1 ⟨h, 0, h0⟩
  obtain ⟨k, hk, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h h0 (2 * s)
  generalize h.rootMultiplicity (2 * s) = m at hk ⊢
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hndvd (dvd_zero _)
  have hdeg : h.natDegree = m + k.natDegree := by
    rw [hk, ((monic_X_sub_C _).pow m).natDegree_mul' hk0,
      (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hmk : k.natDegree ≤ g - m := by omega
  have hlin : weilLift q m ((X - C (2 * s)) ^ m) = (X - C s) ^ (2 * m) := by
    have := weilLift_multiset_prod_X_sub_C q (Multiset.replicate m (2 * s))
    simp only [Multiset.map_replicate, Multiset.prod_replicate, Multiset.card_replicate] at this
    rw [this, pow_mul, ← hsq, map_mul, map_pow, map_ofNat]
    ring
  have hW : weilLift q g h = weilLift q (g - m) k * (X - C s) ^ (2 * m) := by
    have hpow : ((X - C (2 * s)) ^ m).natDegree ≤ m := by
      rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [mul_comm, ← hlin, ← weilLift_mul q hpow hmk, ← hk, Nat.add_sub_cancel' (by omega)]
  have heval : (weilLift q (g - m) k).eval s ≠ 0 := by
    rw [eval_weilLift hmk (y := s) (by rw [← sq, hsq]), ← two_mul]
    intro H
    exact hndvd (dvd_iff_isRoot.2 ((mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hs _)).1 H))
  have hW0 : weilLift q (g - m) k ≠ 0 := fun H ↦ heval (by rw [H, eval_zero])
  rw [hW, rootMultiplicity_mul_X_sub_C_pow hW0, rootMultiplicity_eq_zero heval, zero_add]

namespace IsWeilSymmetric

variable {q g : ℕ} {P : ℤ[X]}

/-- If the leading coefficient of a symmetric `P` is nonzero in `K`, then its real Weil polynomial,
mapped to `K`, has degree `g`. -/
private theorem natDegree_map_realWeilPolynomial (hP : IsWeilSymmetric q g P) {K : Type*}
    [Ring K] (hlc : (P.leadingCoeff : K) ≠ 0) :
    ((realWeilPolynomial q g P).map (algebraMap ℤ K)).natDegree = g := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_map_le.trans (natDegree_realWeilPolynomial_le q g P)) ?_
  rwa [coeff_map, coeff_realWeilPolynomial_self, ← hP.natDegree_eq, coeff_natDegree, eq_intCast]

/-- **The roots of a symmetric `P`, sent to `α + q / α`, are the roots of its real Weil
polynomial, each twice**, counted with multiplicity: in any field in which `q` and the leading
coefficient of `P` are nonzero and `P` splits. -/
theorem map_add_div_aroots (hP : IsWeilSymmetric q g P) {K : Type*} [Field K]
    (hlc : (P.leadingCoeff : K) ≠ 0) (hq : (q : K) ≠ 0) (hs : (P.map (algebraMap ℤ K)).Splits) :
    (P.aroots K).map (fun α : K ↦ α + q / α) = 2 • (realWeilPolynomial q g P).aroots K := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun H ↦ hq (by simp [H])
  have hmap := hP.map_algebraMap_eq_weilLift hq0 K
  rw [aroots_def, aroots_def, hmap]
  exact map_add_div_roots_weilLift hq (hP.natDegree_map_realWeilPolynomial hlc) (hmap ▸ hs)

/-- **The multiplicity of a square root `s ≠ 0` of `q` as a root of a symmetric `P` is twice the
multiplicity of `2 s` as a root of its real Weil polynomial**, in any commutative domain. -/
theorem count_aroots_of_sq_eq (hP : IsWeilSymmetric q g P) {K : Type*} [CommRing K] [IsDomain K]
    [DecidableEq K] {s : K} (hsq : s ^ 2 = q) (hs : s ≠ 0) :
    (P.aroots K).count s = 2 * ((realWeilPolynomial q g P).aroots K).count (2 * s) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun H ↦ hs (by simpa [H] using hsq)
  have hmap := hP.map_algebraMap_eq_weilLift hq0 K
  rw [aroots_def, aroots_def, count_roots, count_roots, hmap]
  exact rootMultiplicity_weilLift_of_sq_eq hsq (mem_nonZeroDivisors_of_ne_zero hs)
    (natDegree_map_le.trans (natDegree_realWeilPolynomial_le q g P))

/-- For `0 < q` and symmetric `P`, the multiplicity of the real root `√q` of `P` is twice the
multiplicity of `2 √q` as a root of the real Weil polynomial. -/
theorem count_aroots_sqrt (hP : IsWeilSymmetric q g P) (hq : 0 < q) :
    (P.aroots ℝ).count √q = 2 * ((realWeilPolynomial q g P).aroots ℝ).count (2 * √q) :=
  hP.count_aroots_of_sq_eq (Real.sq_sqrt q.cast_nonneg)
    (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hq))

/-- For `0 < q` and symmetric `P`, the multiplicity of the real root `-√q` of `P` is twice the
multiplicity of `-(2 √q)` as a root of the real Weil polynomial. -/
theorem count_aroots_neg_sqrt (hP : IsWeilSymmetric q g P) (hq : 0 < q) :
    (P.aroots ℝ).count (-√q) =
      2 * ((realWeilPolynomial q g P).aroots ℝ).count (-(2 * √q)) := by
  rw [← mul_neg]
  exact hP.count_aroots_of_sq_eq (by rw [neg_sq, Real.sq_sqrt q.cast_nonneg])
    (neg_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hq)))

/-- **The factorization through the real Weil polynomial.** For `0 < q` and a monic symmetric
polynomial `P` whose real Weil polynomial `h_P` splits over a domain `K`,
`P = ∏_u (X ^ 2 - u X + q)`, the product over the roots `u` of `h_P` in `K` with multiplicity. Over
an algebraically closed field, `h_P` splits by `IsAlgClosed.splits`. -/
theorem map_eq_prod_aroots_realWeilPolynomial (hP : IsWeilSymmetric q g P) (hq : 0 < q)
    (hm : P.Monic) {K : Type*} [CommRing K] [IsDomain K]
    (hs : ((realWeilPolynomial q g P).map (algebraMap ℤ K)).Splits) :
    P.map (algebraMap ℤ K) =
      (((realWeilPolynomial q g P).aroots K).map fun u ↦ X ^ 2 - C u * X + C (q : K)).prod := by
  have hh : (realWeilPolynomial q g P).Monic :=
    monic_realWeilPolynomial (hP.natDegree_eq ▸ hm.coeff_natDegree)
  rw [hP.map_algebraMap_eq_weilLift hq K,
    weilLift_eq_C_mul_prod_roots (hP.natDegree_map_realWeilPolynomial (by simp [hm])) hs,
    (hh.map _).leadingCoeff, C_1, one_mul, aroots_def]

/-- **The roots of a symmetric polynomial through its real Weil polynomial.** For `0 < q` and a
symmetric polynomial `P` whose leading coefficient is nonzero in a domain `K` and whose real Weil
polynomial `h_P` splits over `K`, the roots of `P` in `K` are the roots of the quadratics
`X ^ 2 - u X + q`, for `u` running over the roots of `h_P` with multiplicity. -/
theorem aroots_eq_bind (hP : IsWeilSymmetric q g P) (hq : 0 < q) {K : Type*} [CommRing K]
    [IsDomain K] (hlc : (P.leadingCoeff : K) ≠ 0)
    (hs : ((realWeilPolynomial q g P).map (algebraMap ℤ K)).Splits) :
    P.aroots K = ((realWeilPolynomial q g P).aroots K).bind
      fun u ↦ (X ^ 2 - C u * X + C (q : K)).roots := by
  rw [aroots_def, hP.map_algebraMap_eq_weilLift hq K, aroots_def]
  exact roots_weilLift_eq_bind (hP.natDegree_map_realWeilPolynomial hlc) hs

/-- **The roots of the real Weil polynomial are the `α + q / α`, one per reciprocal pair.** For
`0 < q` and a symmetric polynomial `P` that splits over a field `K` in which its leading
coefficient is nonzero, there is a multiset `S`, consisting of one root from each pair `α`, `q / α`
of roots of `P`, such that `P.aroots K = S + S.map (q / ·)` and
`h_P.aroots K = S.map (fun α ↦ α + q / α)`. Over an algebraically closed field, `P` splits by
`IsAlgClosed.splits`. -/
theorem exists_aroots_eq_add_map_div (hP : IsWeilSymmetric q g P) (hq : 0 < q) {K : Type*}
    [Field K] (hlc : (P.leadingCoeff : K) ≠ 0) (hs : (P.map (algebraMap ℤ K)).Splits) :
    ∃ S : Multiset K, P.aroots K = S + S.map (fun α ↦ (q : K) / α) ∧
      (realWeilPolynomial q g P).aroots K = S.map fun α ↦ α + (q : K) / α := by
  rw [hP.map_algebraMap_eq_weilLift hq K] at hs
  rw [aroots_def, aroots_def, hP.map_algebraMap_eq_weilLift hq K]
  exact exists_roots_weilLift_eq_add_map_div (hP.natDegree_map_realWeilPolynomial hlc) hs

end IsWeilSymmetric

end TauCeti
