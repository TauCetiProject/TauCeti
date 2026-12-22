/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The roots of the real Weil polynomial with multiplicity

A symmetric polynomial `P` is the Weil lift `T ^ g * h(T + q / T)` of its real Weil polynomial `h`.
This file compares the roots of `P` and of `h`, counted with multiplicity: the roots of `P`, sent
to `α + q / α`, are the roots of `h`, each twice, and the multiplicity of a square root `s` of `q`
in `P` is twice the multiplicity of `2 s` in `h`. No Weil condition on the absolute values of the
roots is needed.

## Main statements

* `TauCeti.map_add_div_roots_weilLift`: over a field, for `q ≠ 0` and `deg h = g`, if the Weil lift
  of `h` splits, then its roots, sent to `α + q / α`, are the roots of `h`, each twice.
* `TauCeti.splits_of_splits_weilLift`: over a field, for `deg h ≤ g`, if the Weil lift splits,
  then `h` splits.
* `TauCeti.rootMultiplicity_weilLift_of_sq_eq`: for a non-zero-divisor `s` with `s ^ 2 = q` and
  `deg h ≤ g`, the multiplicity of `s` in the Weil lift is twice that of `2 s` in `h`.
* `TauCeti.IsWeilSymmetric.map_algebraMap_eq_weilLift`: over any commutative ring, a symmetric
  integer polynomial is the Weil lift of its real Weil polynomial.
* `TauCeti.IsWeilSymmetric.map_add_div_aroots`,
  `TauCeti.IsWeilSymmetric.count_aroots_of_sq_eq`: the two statements for a symmetric integer
  polynomial and its real Weil polynomial.
* `TauCeti.IsWeilSymmetric.count_aroots_sqrt`, `TauCeti.IsWeilSymmetric.count_aroots_neg_sqrt`:
  the multiplicities of the real roots `√q` and `-√q`.

## References

* W. C. Waterhouse, *Abelian varieties over finite fields*, Ann. Sci. ÉNS (4) 2 (1969), 521–560,
  Chapter 2, pp. 527–528.
-/

public section

open Polynomial

namespace TauCeti

section Field

variable {K : Type*} [Field K] {q : K} {g : ℕ} {h : K[X]}

/-- If `deg h ≤ g` and the Weil lift of `h` in degree `g` splits over a field, then `h`
splits. -/
theorem splits_of_splits_weilLift (hg : h.natDegree ≤ g) (hs : (weilLift q g h).Splits) :
    h.Splits := by
  rcases eq_or_ne h 0 with rfl | h0
  · exact Splits.zero
  have hW : weilLift q g h ≠ 0 := fun H ↦ by
    have htop := coeff_weilLift_add_natDegree q hg
    rw [H, coeff_zero] at htop
    exact h0 (leadingCoeff_eq_zero.1 htop.symm)
  rcases eq_or_ne q 0 with rfl | hq
  · exact hs.of_dvd hW (weilLift_zero_left hg ▸ dvd_mul_left _ _)
  let ι := algebraMap K (AlgebraicClosure K)
  have hqι : ι q ≠ 0 := (map_ne_zero ι).2 hq
  refine Splits.of_splits_map ι (IsAlgClosed.splits _) fun u hu ↦ ?_
  have hdeg : (X ^ 2 - C u * X + C (ι q)).natDegree = 2 := by compute_degree!
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 2 - C u * X + C (ι q)) fun H ↦ by
    rw [natDegree_eq_zero_iff_degree_le_zero.2 H.le] at hdeg
    exact two_ne_zero hdeg.symm
  replace hα : α ^ 2 - u * α + ι q = 0 := by simpa using hα
  have hα0 : α ≠ 0 := fun H ↦ hqι (by simpa [H] using hα)
  have hu' : α + ι q / α = u := by
    field_simp
    linear_combination hα
  have hroot : α ∈ ((weilLift q g h).map ι).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hW), IsRoot.def, map_weilLift, ← coe_aeval_eq_eval,
      aeval_weilLift (R := AlgebraicClosure K) (q := ι q) (h := h.map ι)
        (natDegree_map_le.trans hg) (y := ι q / α) (mul_div_cancel₀ _ hα0), hu',
      coe_aeval_eq_eval, (isRoot_of_mem_roots hu).eq_zero, mul_zero]
  rw [hs.roots_map, Multiset.mem_map] at hroot
  obtain ⟨a, -, rfl⟩ := hroot
  exact ⟨a + q / a, by rw [← hu', map_add, map_div₀]⟩

/-- For `q ≠ 0`, if `X ^ 2 - u X + q` splits, then its two roots `α` satisfy `α + q / α = u`. -/
theorem map_add_div_roots_X_sq_sub_C_mul_X_add_C (hq : q ≠ 0) {u : K}
    (hs : (X ^ 2 - C u * X + C q).Splits) :
    (X ^ 2 - C u * X + C q).roots.map (fun α ↦ α + q / α) = Multiset.replicate 2 u := by
  have hdeg : (X ^ 2 - C u * X + C q).natDegree = 2 := by compute_degree!
  rw [Multiset.eq_replicate, Multiset.card_map, ← hs.natDegree_eq_card_roots]
  refine ⟨hdeg, fun v hv ↦ ?_⟩
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hv
  replace hα : α ^ 2 - u * α + q = 0 := by simpa using isRoot_of_mem_roots hα
  have hα0 : α ≠ 0 := fun H ↦ hq (by simpa [H] using hα)
  field_simp
  linear_combination hα

/-- **The roots of the Weil lift, sent to `α + q / α`, are the roots of `h`, each twice**, counted
with multiplicity: over a field, for `q ≠ 0` and `deg h = g`, when the Weil lift splits. -/
theorem map_add_div_roots_weilLift (hq : q ≠ 0) (hg : h.natDegree = g)
    (hs : (weilLift q g h).Splits) :
    (weilLift q g h).roots.map (fun α ↦ α + q / α) = 2 • h.roots := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have hh := splits_of_splits_weilLift hg.le hs
  have hc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  have hW : weilLift q g h =
      C h.leadingCoeff * (h.roots.map fun u ↦ X ^ 2 - C u * X + C q).prod := by
    have hcard : g = h.roots.card := hg.symm.trans hh.natDegree_eq_card_roots
    rw [← weilLift_multiset_prod_X_sub_C, ← weilLift_C_mul, ← hcard, ← hh.eq_prod_roots]
  have hmonic (u : K) : (X ^ 2 - C u * X + C q).Monic := by
    rw [← weilLift_X_sub_C]
    exact monic_weilLift (by simp [coeff_X])
  have hne : (0 : K[X]) ∉ h.roots.map fun u ↦ X ^ 2 - C u * X + C q := fun H ↦ by
    obtain ⟨u, -, hu⟩ := Multiset.mem_map.1 H
    exact (hmonic u).ne_zero hu
  have hprod := Multiset.prod_ne_zero hne
  rw [hW] at hs ⊢
  rw [roots_C_mul _ hc, roots_multiset_prod _ hne, Multiset.bind_map, Multiset.map_bind,
    Multiset.bind_congr (g := fun u ↦ Multiset.replicate 2 u) fun u hu ↦
      map_add_div_roots_X_sq_sub_C_mul_X_add_C hq <| hs.of_dvd (mul_ne_zero (C_ne_zero.2 hc) hprod)
        (dvd_mul_of_dvd_right (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hu)) _)]
  simp only [Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_zero,
    Multiset.bind_cons, Multiset.map_id', two_nsmul]
  rw [Multiset.bind_singleton, Multiset.map_id']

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
    rw [← coe_aeval_eq_eval, aeval_weilLift hmk (y := s) (by rw [← sq, hsq, Algebra.algebraMap_self,
      RingHom.id_apply]), ← two_mul, coe_aeval_eq_eval]
    intro H
    exact hndvd (dvd_iff_isRoot.2 ((mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hs _)).1 H))
  have hW0 : weilLift q (g - m) k ≠ 0 := fun H ↦ heval (by rw [H, eval_zero])
  rw [hW, rootMultiplicity_mul_X_sub_C_pow hW0, rootMultiplicity_eq_zero heval, zero_add]

namespace IsWeilSymmetric

variable {q g : ℕ} {P : ℤ[X]}

/-- Over any commutative ring `R`, the image of a symmetric `P` is the Weil lift of the image of its
real Weil polynomial. -/
theorem map_algebraMap_eq_weilLift (hP : IsWeilSymmetric q g P) (hq : 0 < q) (R : Type*)
    [CommRing R] : P.map (algebraMap ℤ R) =
      weilLift (q : R) g ((realWeilPolynomial q g P).map (algebraMap ℤ R)) := by
  conv_lhs => rw [realWeilPolynomial_spec hq hP]
  rw [map_weilLift, map_natCast]

/-- **The roots of a symmetric `P`, sent to `α + q / α`, are the roots of its real Weil
polynomial, each twice**, counted with multiplicity: in any field in which `q` and the leading
coefficient of `P` are nonzero and `P` splits. -/
theorem map_add_div_aroots (hP : IsWeilSymmetric q g P) {K : Type*} [Field K]
    (hlc : (P.leadingCoeff : K) ≠ 0) (hq : (q : K) ≠ 0) (hs : (P.map (algebraMap ℤ K)).Splits) :
    (P.aroots K).map (fun α : K ↦ α + q / α) = 2 • (realWeilPolynomial q g P).aroots K := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun H ↦ hq (by simp [H])
  have hmap := hP.map_algebraMap_eq_weilLift hq0 K
  rw [aroots_def, aroots_def, hmap]
  refine map_add_div_roots_weilLift hq ?_ (hmap ▸ hs)
  refine le_antisymm (natDegree_map_le.trans (natDegree_realWeilPolynomial_le q g P))
    (le_natDegree_of_ne_zero ?_)
  rwa [coeff_map, coeff_realWeilPolynomial_self, ← hP.natDegree_eq, coeff_natDegree,
    eq_intCast]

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

end IsWeilSymmetric

end TauCeti
