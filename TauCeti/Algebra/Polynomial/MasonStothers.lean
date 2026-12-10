/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.NumberTheory.FLT.Polynomial

/-!
# The Mason–Stothers theorem with distinct roots, and Davenport's inequality

Let `F` be a field and `K` an algebraically closed field containing `F`. For `p ∈ F[X]` write
`n₀(p)` for the number of distinct roots of `p` in `K`, the cardinality
`(p.rootSet K).ncard` of its root set.

* **Mason–Stothers** (`Polynomial.mason_stothers`): if `a + b + c = 0`, `a` and `b` are coprime
  and `a', b', c'` are not all `0`, then `max(deg a, deg b, deg c) + 1 ≤ n₀(abc)`.
* **Fermat's equation for polynomials** (`Polynomial.fermat_le_two`): if `n` is nonzero in `F`,
  `u` and `v` are coprime and `u, v, w` are not all constant, then `uⁿ + vⁿ = wⁿ` forces `n ≤ 2`.
* **Davenport's inequality** (`Polynomial.davenport`): if `2` and `3` are nonzero in `F` and
  `f, g` are coprime and not both constant, then `deg f + 2 ≤ 2 deg(f³ - g²)`.

Mathlib's `Polynomial.abc` is the bound with the degree of the radical in place of `n₀(abc)`;
over an algebraically closed field the two agree
(`Polynomial.natDegree_radical_eq_card_roots_toFinset`), and over an imperfect field the degree
of the radical can exceed `n₀`, so the statement here is the sharper form. Mathlib's
`Polynomial.flt` is Fermat's equation for nonzero entries. In Davenport's inequality the case
`f' = g' = 0` of positive characteristic `p` is reduced to smaller degree by writing `f` and `g`
as polynomials in `X^p`.

The file is adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>, file
`POLY/Squarefree/MasonStothers.lean`.

## Main statements

* `Polynomial.mason_stothers`: the Mason–Stothers theorem with `n₀(abc)`.
* `Polynomial.fermat_le_two`: Fermat's equation for polynomials.
* `Polynomial.davenport`: Davenport's inequality.

## References

* S. Lang, *Algebra*, revised 3rd ed., Springer, 2002, Chapter IV, §7, Theorem 7.1, p. 194, and
  p. 195.
* V. V. Prasolov, *Polynomials*, Springer, 2004, Theorem 4.3.1, p. 154, Theorem 4.3.2, p. 155,
  and Theorem 4.3.3, p. 156.
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

variable {F : Type*} [Field F]

/-- Over an algebraically closed field, the degree of the radical of `q` is the number of
distinct roots of `q`. -/
theorem natDegree_radical_eq_card_roots_toFinset {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] (q : K[X]) : (radical q).natDegree = q.roots.toFinset.card := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hmem : ∀ p, p ∈ primeFactors q ↔ Irreducible p ∧ p.Monic ∧ p ∣ q := fun p ↦ by
    rw [mem_primeFactors, Polynomial.mem_normalizedFactors_iff hq]
  have hdeg : ∀ p ∈ primeFactors q, p.natDegree = 1 := fun p hp ↦
    natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible K ((hmem p).mp hp).1)
  rw [radical, natDegree_prod_of_monic _ id fun p hp ↦ ((hmem p).mp hp).2.1,
    Finset.sum_congr rfl fun p hp ↦ (by rw [id, hdeg p hp] : (id p).natDegree = 1),
    Finset.sum_const, smul_eq_mul, mul_one]
  symm
  refine Finset.card_nbij' (fun r ↦ X - C r) (fun p ↦ -p.coeff 0) (fun r hr ↦ ?_) (fun p hp ↦ ?_)
    (fun r _ ↦ by simp) (fun p hp ↦ ?_)
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq] at hr
    exact (hmem _).mpr ⟨irreducible_X_sub_C r, monic_X_sub_C r, dvd_iff_isRoot.mpr hr⟩
  · obtain ⟨-, hm, hdvd⟩ := (hmem p).mp hp
    rw [hm.eq_X_add_C (hdeg p hp), ← sub_neg_eq_add, ← map_neg C] at hdvd
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq]
    exact dvd_iff_isRoot.mp hdvd
  · have := ((hmem p).mp hp).2.1.eq_X_add_C (hdeg p hp)
    simp only [map_neg, sub_neg_eq_add]
    exact this.symm

/-- **Mason–Stothers theorem.** Let `a, b, c` be polynomials over a field `F` with
`a + b + c = 0`, `a` and `b` coprime, and `a', b', c'` not all zero. Then
`max(deg a, deg b, deg c) ≤ n₀(abc) - 1`, where `n₀(abc)` is the number of distinct roots of
`abc` in an algebraically closed field `K ⊇ F`. (Lang, §IV.7, Theorem 7.1, p. 194, over an
algebraically closed field of characteristic `0`; Prasolov, Theorem 4.3.1, p. 154.) -/
theorem mason_stothers (K : Type*) [Field K] [IsAlgClosed K] [Algebra F K] {a b c : F[X]}
    (hab : IsCoprime a b) (habc : a + b + c = 0)
    (hder : derivative a ≠ 0 ∨ derivative b ≠ 0 ∨ derivative c ≠ 0) :
    max a.natDegree (max b.natDegree c.natDegree) + 1 ≤ ((a * b * c).rootSet K).ncard := by
  classical
  have ha : a ≠ 0 := fun h ↦ by
    subst h
    have hb := isCoprime_zero_left.mp hab
    obtain ⟨x, rfl⟩ := Polynomial.isUnit_iff.mp hb |>.imp fun x hx ↦ hx.2.symm
    rw [zero_add, add_eq_zero_iff_eq_neg'] at habc
    simp [habc] at hder
  have hb : b ≠ 0 := fun h ↦ by
    subst h
    obtain ⟨x, rfl⟩ := Polynomial.isUnit_iff.mp (isCoprime_zero_right.mp hab) |>.imp
      fun x hx ↦ hx.2.symm
    rw [add_zero, add_eq_zero_iff_eq_neg'] at habc
    simp [habc] at hder
  have hc : c ≠ 0 := fun h ↦ by
    subst h
    rw [add_zero, add_eq_zero_iff_eq_neg] at habc
    subst habc
    obtain ⟨x, rfl⟩ := Polynomial.isUnit_iff.mp (hab.isUnit_of_dvd' (dvd_neg.mpr dvd_rfl)
      dvd_rfl) |>.imp fun x hx ↦ hx.2.symm
    simp at hder
  have hinj := (algebraMap F K).injective
  have hsum : a.map (algebraMap F K) + b.map (algebraMap F K) + c.map (algebraMap F K) = 0 := by
    rw [← Polynomial.map_add, ← Polynomial.map_add, habc, Polynomial.map_zero]
  have key := Polynomial.abc ((Polynomial.map_ne_zero_iff hinj).mpr ha)
    ((Polynomial.map_ne_zero_iff hinj).mpr hb) ((Polynomial.map_ne_zero_iff hinj).mpr hc)
    (hab.map (mapRingHom (algebraMap F K))) hsum
  simp only [derivative_map, Polynomial.map_eq_zero_iff hinj, natDegree_map] at key
  rw [rootSet_def, Set.ncard_coe_finset, aroots_def, ← natDegree_radical_eq_card_roots_toFinset,
    Polynomial.map_mul, Polynomial.map_mul]
  rcases key with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · omega
  · tauto

/-- **Fermat's equation for polynomials.** If `n` is nonzero in `F` (for instance in
characteristic `0`), `u` and `v` are coprime, `u, v, w` are not all constant and
`uⁿ + vⁿ = wⁿ`, then `n ≤ 2`. The hypothesis on `n` cannot be dropped: in characteristic
`ℓ > 0`, `Xⁿ + 1 = (X + 1)ⁿ` for `n = ℓ` if `ℓ ≥ 3` and for `n = 4` if `ℓ = 2`. (Lang, p. 195;
Prasolov, Theorem 4.3.3, p. 156.) -/
theorem fermat_le_two {u v w : F[X]} {n : ℕ} (chn : (n : F) ≠ 0) (huv : IsCoprime u v)
    (hconst : 0 < u.natDegree ∨ 0 < v.natDegree ∨ 0 < w.natDegree)
    (h : u ^ n + v ^ n = w ^ n) : n ≤ 2 := by
  classical
  by_contra! hn
  have hn0 : n ≠ 0 := by omega
  have hunit : ∀ {p : F[X]}, IsUnit p → p.natDegree = 0 := natDegree_eq_zero_of_isUnit
  rcases eq_or_ne u 0 with rfl | hu
  · have hv := isCoprime_zero_left.mp huv
    rw [zero_pow hn0, zero_add] at h
    have hw : IsUnit w := (isUnit_pow_iff hn0).mp (h ▸ hv.pow n)
    simp [hunit hv, hunit hw] at hconst
  rcases eq_or_ne v 0 with rfl | hv
  · have hu' := isCoprime_zero_right.mp huv
    rw [zero_pow hn0, add_zero] at h
    have hw : IsUnit w := (isUnit_pow_iff hn0).mp (h ▸ hu'.pow n)
    simp [hunit hu', hunit hw] at hconst
  rcases eq_or_ne w 0 with rfl | hw
  · rw [zero_pow hn0, add_eq_zero_iff_eq_neg] at h
    have hcop := huv.pow (m := n) (n := n)
    have hu' : IsUnit u := (isUnit_pow_iff hn0).mp
      (hcop.isUnit_of_dvd' dvd_rfl ⟨-1, by rw [h]; ring⟩)
    have hv' : IsUnit v := (isUnit_pow_iff hn0).mp
      (hcop.isUnit_of_dvd' ⟨-1, by rw [h]; ring⟩ dvd_rfl)
    simp [hunit hu', hunit hv'] at hconst
  obtain ⟨h1, h2, h3⟩ := Polynomial.flt hn chn hu hv hw huv h
  omega

/-- Davenport's inequality for coprime `f, g` holds unless `f' = g' = 0`, if `2` and `3` are
nonzero in `F`: when `3 deg f = 2 deg g`, the bound of Mason–Stothers for
`f³ - g² - (f³ - g²) = 0` gives `3 deg f + 1 ≤ deg f + deg g + deg (f³ - g²)`. -/
theorem davenport_or_derivative_eq_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {f g : F[X]} (hfg : IsCoprime f g) :
    f.natDegree + 2 ≤ 2 * (f ^ 3 - g ^ 2).natDegree ∨
      (derivative f = 0 ∧ derivative g = 0) := by
  classical
  have hf3 : (f ^ 3).natDegree = 3 * f.natDegree := by rw [natDegree_pow]
  have hg2 : (g ^ 2).natDegree = 2 * g.natDegree := by rw [natDegree_pow]
  rcases Nat.eq_zero_or_pos f.natDegree with hf | hf
  · rcases Nat.eq_zero_or_pos g.natDegree with hg | hg
    · exact Or.inr ⟨derivative_of_natDegree_zero hf, derivative_of_natDegree_zero hg⟩
    · left
      rw [natDegree_sub_eq_right_of_natDegree_lt (by omega)]
      omega
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  rcases lt_trichotomy (3 * f.natDegree) (2 * g.natDegree) with hlt | heq | hlt
  · left
    rw [natDegree_sub_eq_right_of_natDegree_lt (by omega)]
    omega
  swap
  · left
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
    omega
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at heq; omega
  set h := f ^ 3 - g ^ 2 with hh
  have hh0 : h ≠ 0 := fun h0 ↦ by
    rw [h0, eq_comm, sub_eq_zero] at hh
    have hu := (hfg.pow (m := 3) (n := 2)).isUnit_of_dvd' (dvd_pow_self f three_ne_zero)
      (hh ▸ dvd_pow_self f three_ne_zero)
    have := natDegree_eq_zero_of_isUnit hu
    omega
  refine (Polynomial.abc (pow_ne_zero 3 hf0) (neg_ne_zero.mpr (pow_ne_zero 2 hg0))
    (neg_ne_zero.mpr hh0) (hfg.pow.neg_right) (by rw [hh]; ring)).imp (fun ⟨_, _, _⟩ ↦ ?_)
    fun ⟨h1, h2', _⟩ ↦ ?_
  · have hdvd : radical (f ^ 3 * -g ^ 2 * -h) ∣ f * g * h := by
      refine radical_mul_dvd.trans (mul_dvd_mul (radical_mul_dvd.trans (mul_dvd_mul ?_ ?_))
        (by rw [UniqueFactorizationDomain.radical_neg]; exact radical_dvd_self))
      · rw [radical_pow _ three_ne_zero]
        exact radical_dvd_self
      · rw [UniqueFactorizationDomain.radical_neg, radical_pow _ two_ne_zero]
        exact radical_dvd_self
    have hle := natDegree_le_of_dvd hdvd (mul_ne_zero (mul_ne_zero hf0 hg0) hh0)
    rw [natDegree_mul (mul_ne_zero hf0 hg0) hh0, natDegree_mul hf0 hg0] at hle
    omega
  · rw [derivative_neg, neg_eq_zero] at h2'
    exact ⟨(derivative_pow_eq_zero (n := 3) (by exact_mod_cast h3)).mp h1,
      (derivative_pow_eq_zero (n := 2) (by exact_mod_cast h2)).mp h2'⟩

/-- **Davenport's inequality.** If `2` and `3` are nonzero in `F` (for instance in
characteristic `0`) and `f` and `g` are coprime and not both constant, then
`deg f + 2 ≤ 2 deg(f³ - g²)`. Both hypotheses on `F` are needed: in characteristic `2`,
`(X²)³ - (X³ + 1)² = 1`, and in characteristic `3`, `(X² + 1)³ - (X³)² = 1`. In positive
characteristic the case `f' = g' = 0` is reduced to smaller degree by writing `f` and `g` as
polynomials in `X^p` (Lang, p. 195; Prasolov, Theorem 4.3.2, p. 155). -/
theorem davenport (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {f g : F[X]} (hfg : IsCoprime f g)
    (hdeg : 0 < f.natDegree ∨ 0 < g.natDegree) :
    f.natDegree + 2 ≤ 2 * (f ^ 3 - g ^ 2).natDegree := by
  rcases eq_or_ne (ringChar F) 0 with h0 | hp
  · have : CharZero F := charZero_of_inj_zero fun n ↦ by
      rw [ringChar.spec, h0]
      exact zero_dvd_iff.mp
    refine (davenport_or_derivative_eq_zero h2 h3 hfg).resolve_right fun h ↦ ?_
    have := derivative_eq_zero.mp h.1
    have := derivative_eq_zero.mp h.2
    omega
  obtain ⟨d, hd⟩ : ∃ d, f.natDegree + g.natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing f g with
  | _ d ih =>
    rcases davenport_or_derivative_eq_zero h2 h3 hfg with h | ⟨hf', hg'⟩
    · exact h
    have hp2 : 2 ≤ ringChar F := by
      have : ringChar F ≠ 1 := CharP.ringChar_ne_one
      omega
    have hfe := expand_contract (ringChar F) hf' hp
    have hge := expand_contract (ringChar F) hg' hp
    set f₁ := contract (ringChar F) f
    set g₁ := contract (ringChar F) g
    have hdf : f.natDegree = f₁.natDegree * ringChar F := by rw [← natDegree_expand, hfe]
    have hdg : g.natDegree = g₁.natDegree * ringChar F := by rw [← natDegree_expand, hge]
    have hdh : (f ^ 3 - g ^ 2).natDegree = (f₁ ^ 3 - g₁ ^ 2).natDegree * ringChar F := by
      rw [← natDegree_expand, map_sub, map_pow, map_pow, hfe, hge]
    have hdeg₁ : 0 < f₁.natDegree ∨ 0 < g₁.natDegree := hdeg.imp
      (fun h ↦ Nat.pos_of_mul_pos_right (hdf ▸ h)) fun h ↦ Nat.pos_of_mul_pos_right (hdg ▸ h)
    have hlt : f₁.natDegree + g₁.natDegree < d := by
      rw [← hd, hdf, hdg]
      rcases hdeg₁ with h | h <;> nlinarith
    have key := ih (f₁.natDegree + g₁.natDegree) hlt
      ((isCoprime_expand hp).mp (by rwa [hfe, hge])) hdeg₁ rfl
    rw [hdf, hdh]
    nlinarith

end Polynomial
