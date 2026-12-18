/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

/-!
# Linear relations between polynomials over a field

A relation `A * q + B * p = 0` between polynomials over a field says that `p` divides `A * q`;
by the Bézout identity for the gcd, `p` then divides `A * gcd p q`.  So a nonzero `A` in such a
relation has degree at least `deg p - deg (gcd p q)`: this is the degree bound behind the
nonvanishing of the principal subresultant coefficient at the degree of the gcd.

Two polynomials over a field that are not coprime have a monic irreducible common factor
(`Polynomial.exists_monic_irreducible_dvd_of_not_isCoprime`). Conversely, for coprime `p` and `q`
whose larger degree is `d`, Bézout's identity holds with degree bounds: every polynomial of degree
at most `2 d` is `a q - p b` with `deg a ≤ d` and `deg b ≤ d`
(`Polynomial.exists_mul_sub_mul_eq_of_isCoprime`). In other words the linear map
`(a, b) ↦ a q - p b` from pairs of polynomials of degree at most `d` onto the polynomials of degree
at most `2 d` is surjective.

A divisor of a nonzero constant times a product of monic irreducible polynomials is its leading
coefficient times the product of a subset of the factors
(`Polynomial.exists_subset_eq_C_mul_prod_of_dvd`).

The file also records the degree of a Euclidean quotient: `natDegree (p / q) = deg p - deg q` for
`q ≠ 0` (`Polynomial.natDegree_div`), and how the remainder `p % q` changes when `p` or `q` is
multiplied by a constant (`Polynomial.C_mul_mod`, `Polynomial.mod_C_mul`): it scales with `p`, and
it does not see a nonzero scalar on `q`, so it only depends on `q` up to associates
(`Polynomial.mod_eq_of_associated`).
-/

public section

namespace Polynomial

section

variable {K : Type*} [Field K]

/-- Two polynomials over a field that are not coprime have a monic irreducible common
factor.

Adapted from B. Braams, `lean-COMB`,
`COMB/Hypergeometric/Gosper.lean` (https://github.com/bjbraams/lean-COMB). -/
theorem exists_monic_irreducible_dvd_of_not_isCoprime {x y : K[X]} (hxy : ¬IsCoprime x y) :
    ∃ u : K[X], Irreducible u ∧ u.Monic ∧ u ∣ x ∧ u ∣ y := by
  by_contra hcon
  refine hxy (isCoprime_of_irreducible_dvd (fun h ↦ hcon ⟨X, irreducible_X, monic_X,
    h.1 ▸ dvd_zero X, h.2 ▸ dvd_zero X⟩) fun z hz hzx hzy ↦ ?_)
  obtain ⟨u, hum, hu, huz⟩ := exists_monic_irreducible_factor z hz.not_isUnit
  exact hcon ⟨u, hu, hum, huz.trans hzx, huz.trans hzy⟩

/-- A divisor `G` of `a ∏_{i ∈ T} vᵢ` over a field, with `a ≠ 0` and the `vᵢ` monic and
irreducible, is `lc(G) ∏_{i ∈ S} vᵢ` for a subset `S` of `T`. The `vᵢ` may repeat.

Adapted from B. Braams, `lean-POLY`, `POLY/FactorizationAlgorithms/Recombination.lean`
(https://github.com/bjbraams/lean-POLY). -/
theorem exists_subset_eq_C_mul_prod_of_dvd {ι : Type*} {T : Finset ι} {G : K[X]} {a : K}
    (ha : a ≠ 0) {v : ι → K[X]} (hmon : ∀ i ∈ T, (v i).Monic)
    (hirr : ∀ i ∈ T, Irreducible (v i)) (hG : G ∣ C a * ∏ i ∈ T, v i) :
    ∃ S ⊆ T, G = C G.leadingCoeff * ∏ i ∈ S, v i := by
  classical
  induction T using Finset.induction_on generalizing G with
  | empty =>
    refine ⟨∅, subset_rfl, ?_⟩
    rw [Finset.prod_empty, mul_one] at hG ⊢
    have h0 : G.natDegree = 0 :=
      Nat.le_zero.mp ((natDegree_le_of_dvd hG (C_ne_zero.mpr ha)).trans (natDegree_C a).le)
    rw [← coeff_natDegree, h0]
    exact eq_C_of_natDegree_eq_zero h0
  | insert j T hj ih =>
    have hmonT : ∀ i ∈ T, (v i).Monic := fun i hi ↦ hmon i (Finset.mem_insert_of_mem hi)
    have hirrT : ∀ i ∈ T, Irreducible (v i) := fun i hi ↦ hirr i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, mul_left_comm] at hG
    by_cases hjG : v j ∣ G
    · obtain ⟨G', rfl⟩ := hjG
      have hj' := hmon j (Finset.mem_insert_self j T)
      obtain ⟨S, hS, hG'⟩ := ih hmonT hirrT ((mul_dvd_mul_iff_left hj'.ne_zero).mp hG)
      refine ⟨insert j S, Finset.insert_subset_insert j hS, ?_⟩
      rw [Finset.prod_insert (fun h ↦ hj (hS h)), leadingCoeff_mul, hj'.leadingCoeff, one_mul]
      conv_lhs => rw [hG']
      ring
    · have hcop : IsCoprime G (v j) :=
        ((hirr j (Finset.mem_insert_self j T)).coprime_iff_not_dvd.mpr hjG).symm
      obtain ⟨S, hS, hG'⟩ := ih hmonT hirrT (hcop.dvd_of_dvd_mul_left hG)
      exact ⟨S, hS.trans (Finset.subset_insert j T), hG'⟩

end

variable {K : Type*} [Field K] [DecidableEq K]

/-- In a relation `A * q + B * p = 0`, if `A` has degree below `deg p - deg (gcd p q)`, then
`A = 0`. -/
theorem eq_zero_of_mul_add_mul_eq_zero_of_degree_lt {p q A B : K[X]}
    (hAB : A * q + B * p = 0)
    (hA : A.degree < ((p.natDegree - (EuclideanDomain.gcd p q).natDegree : ℕ) : WithBot ℕ)) :
    A = 0 := by
  by_contra hA0
  have hlt := (natDegree_lt_iff_degree_lt hA0).mpr hA
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hlt
  have hg : EuclideanDomain.gcd p q ≠ 0 := fun h => hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  -- Bézout: `A * gcd p q = A * (p * gcdA p q + q * gcdB p q)` is a multiple of `p`.
  have hdvd : p ∣ A * EuclideanDomain.gcd p q :=
    ⟨A * EuclideanDomain.gcdA p q - B * EuclideanDomain.gcdB p q, by
      rw [EuclideanDomain.gcd_eq_gcd_ab]
      linear_combination EuclideanDomain.gcdB p q * hAB⟩
  have := (natDegree_le_of_dvd hdvd (mul_ne_zero hA0 hg)).trans natDegree_mul_le
  omega

omit [DecidableEq K] in
/-- For `q ≠ 0`, the Euclidean quotient `p / q` has degree `deg p - deg q` (truncated
subtraction; both sides are `0` when `deg p < deg q`). -/
theorem natDegree_div (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    (p / q).natDegree = p.natDegree - q.natDegree := by
  rw [div_def, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq)),
    natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hq),
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hq))]

omit [DecidableEq K] in
/-- Scaling the dividend by a field element scales the Euclidean remainder by the same element:
`(a p) % q = a (p % q)`. -/
theorem C_mul_mod (a : K) (p q : K[X]) : C a * p % q = C a * (p % q) := by
  simpa only [mod_def, smul_eq_C_mul] using smul_modByMonic (q := q * C q.leadingCoeff⁻¹) a p

omit [DecidableEq K] in
/-- Multiplying the divisor by a nonzero constant does not change the Euclidean remainder:
`p % (a q) = p % q` for `a ≠ 0`. -/
@[simp]
theorem mod_C_mul {a : K} (ha : a ≠ 0) (p q : K[X]) : p % (C a * q) = p % q := by
  refine mul_left_cancel₀ (C_ne_zero.mpr ha) ?_
  rw [← C_mul_mod, mul_mod_mul_left]

omit [DecidableEq K] in
/-- The Euclidean remainder only depends on the divisor up to associates: `p % q = p % q'` when
`q` and `q'` differ by a unit, for instance when `q'` is the normalization of `q`. -/
theorem mod_eq_of_associated (p : K[X]) {q q' : K[X]} (h : Associated q q') :
    p % q = p % q' := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨a, ha, hu⟩ := isUnit_iff.mp u.isUnit
  rw [← hu, mul_comm, mod_C_mul ha.ne_zero]

omit [DecidableEq K] in
/-- The core of `Polynomial.exists_mul_sub_mul_eq_of_isCoprime`, when `p ≠ 0` has the larger
degree `d`. -/
private theorem exists_mul_sub_mul_eq_of_isCoprime_of_natDegree_eq {p q N : K[X]}
    (hpq : IsCoprime p q) (hp : p ≠ 0) {d : ℕ} (hpd : p.natDegree = d) (hqd : q.natDegree ≤ d)
    (hN : N.natDegree ≤ 2 * d) :
    ∃ a b : K[X], a.natDegree ≤ d ∧ b.natDegree ≤ d ∧ a * q - p * b = N := by
  obtain ⟨u, v, huv⟩ := hpq
  -- Divide `N v` by `p`; with `u p + v q = 1`, the remainder `a` and `b = -(N u + (N v / p) q)`
  -- satisfy `a q - p b = N`.
  have hdiv := EuclideanDomain.div_add_mod (N * v) p
  set a := N * v % p
  set b := -(N * u + N * v / p * q)
  have hab : a * q - p * b = N := by linear_combination q * hdiv + N * huv
  have ha : a.natDegree ≤ d :=
    natDegree_le_of_degree_le ((degree_mod_lt _ hp).le.trans (hpd ▸ degree_le_natDegree))
  refine ⟨a, b, ha, ?_, hab⟩
  rcases eq_or_ne b 0 with hb | hb
  · simp [hb]
  have hpb : (p * b).natDegree ≤ 2 * d := by
    rw [show p * b = a * q - N by linear_combination -hab]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) hN)
  rw [natDegree_mul hp hb] at hpb
  omega

omit [DecidableEq K] in
/-- **Bézout's identity with degree bounds.** If `p` and `q` are coprime and `d` is the larger of
their degrees, every polynomial of degree at most `2 d` is `a q - p b` for polynomials `a` and `b`
of degree at most `d`. -/
theorem exists_mul_sub_mul_eq_of_isCoprime {p q N : K[X]} (hpq : IsCoprime p q)
    (hN : N.natDegree ≤ 2 * max p.natDegree q.natDegree) :
    ∃ a b : K[X], a.natDegree ≤ max p.natDegree q.natDegree ∧
      b.natDegree ≤ max p.natDegree q.natDegree ∧ a * q - p * b = N := by
  -- One of `p` and `q` is nonzero of degree `d`: if `p = 0`, then `q` is a unit.
  have key : (p ≠ 0 ∧ p.natDegree = max p.natDegree q.natDegree) ∨
      (q ≠ 0 ∧ q.natDegree = max p.natDegree q.natDegree) := by
    rcases eq_or_ne p 0 with rfl | hp
    · have hq := isCoprime_zero_left.1 hpq
      exact .inr ⟨hq.ne_zero, by simp [natDegree_eq_zero_of_isUnit hq]⟩
    · rcases le_total q.natDegree p.natDegree with h | h
      · exact .inl ⟨hp, (max_eq_left h).symm⟩
      · rcases eq_or_ne q 0 with rfl | hq
        · exact .inl ⟨hp, by simp⟩
        · exact .inr ⟨hq, (max_eq_right h).symm⟩
  rcases key with ⟨hp, hpd⟩ | ⟨hq, hqd⟩
  · exact exists_mul_sub_mul_eq_of_isCoprime_of_natDegree_eq hpq hp hpd (le_max_right _ _) hN
  · -- Exchange the roles of `p` and `q`, and replace `N` by `-N`.
    obtain ⟨a, b, ha, hb, hab⟩ := exists_mul_sub_mul_eq_of_isCoprime_of_natDegree_eq hpq.symm hq
      hqd (le_max_left _ _) (by rwa [natDegree_neg])
    exact ⟨b, a, hb, ha, by linear_combination -hab⟩

end Polynomial
