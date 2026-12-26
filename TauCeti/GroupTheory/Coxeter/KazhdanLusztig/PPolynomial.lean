/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.PConditions
public import TauCeti.Algebra.Polynomial.Reverse.Truncation

/-!
# Construction of Kazhdan–Lusztig polynomials

The reciprocal identities on shorter Bruhat intervals force the triangular sum on a
strict interval to be anti-reciprocal. The inversion formula for R-polynomials supplies
the cancellation in this assertion. Negative truncation below half the length difference
then solves the full reciprocal equation, including its upper coefficients.

`CoxeterSystem.pPolynomial` is the resulting family on arbitrary Coxeter groups.
`CoxeterSystem.existsUnique_pConditions` establishes existence and uniqueness of the
reciprocal characterization. The established Eulerian identity gives constant coefficient
one on comparable pairs, so the polynomial vanishes exactly outside Bruhat order.

The Kazhdan–Lusztig coefficient `μ(u, w)` (`CoxeterSystem.kazhdanLusztigMu`) is the coefficient of
`q ^ ((ℓ(w) - ℓ(u) - 1) / 2)` in `P(u, w)` when `ℓ(w) - ℓ(u)` is odd, and zero otherwise. For
comparable `u ≤ w` with `ℓ(w) - ℓ(u)` odd, the degree bound `2 deg P(u, w) < ℓ(w) - ℓ(u)` makes it
the coefficient of the largest power of `q` that `P(u, w)` may contain.

## References

A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
Theorem 5.1.4, and the definition of `μ` preceding Theorem 5.1.7.
-/

public section

open Polynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Reflecting one triangular summand expands it using the reciprocal equation on its tail. -/
private theorem reflect_triangular_term {u v a : W} (P : W → ℤ[X])
    (hua : cs.BruhatLE u a) (hav : cs.BruhatLE a v)
    (hdeg : (P a).natDegree ≤ cs.length v - cs.length a)
    (hrec : reflect (cs.length v - cs.length a) (P a) =
      ∑ b ∈ (cs.interval_finite a v).toFinset, cs.rPolynomial a b * P b) :
    reflect (cs.length v - cs.length u) (cs.rPolynomial u a * P a) =
      ∑ b ∈ (cs.interval_finite a v).toFinset,
        (-1 : ℤ[X]) ^ (cs.length a - cs.length u) *
          cs.rPolynomial u a * cs.rPolynomial a b * P b := by
  have hlu := hua.length_le
  have hlv := hav.length_le
  have hd : cs.length v - cs.length u =
      (cs.length a - cs.length u) + (cs.length v - cs.length a) := by omega
  rw [hd, reflect_mul _ _ (cs.rConditions_rPolynomial.natDegree hua).le hdeg,
    cs.reflect_rPolynomial, hrec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

variable [DecidableEq W] in
/-- The triangular sum defining a new KL entry is anti-reciprocal whenever the entries
above its lower endpoint satisfy the degree bounds and reciprocal equations. -/
theorem reflect_sum_rPolynomial_mul_eq_neg {u v : W} (P : W → ℤ[X])
    (hdeg : ∀ a ∈ (cs.interval_finite u v).toFinset.erase u,
      (P a).natDegree ≤ cs.length v - cs.length a)
    (hrec : ∀ a ∈ (cs.interval_finite u v).toFinset.erase u,
      reflect (cs.length v - cs.length a) (P a) =
        ∑ b ∈ (cs.interval_finite a v).toFinset, cs.rPolynomial a b * P b) :
    reflect (cs.length v - cs.length u)
        (∑ a ∈ (cs.interval_finite u v).toFinset.erase u, cs.rPolynomial u a * P a) =
      -(∑ a ∈ (cs.interval_finite u v).toFinset.erase u, cs.rPolynomial u a * P a) := by
  classical
  calc
    _ = ∑ a ∈ (cs.interval_finite u v).toFinset.erase u,
        reflect (cs.length v - cs.length u) (cs.rPolynomial u a * P a) := by
      ext k
      simp only [coeff_reflect, finsetSum_coeff]
    _ = ∑ a ∈ (cs.interval_finite u v).toFinset.erase u,
        ∑ b ∈ (cs.interval_finite a v).toFinset,
          (-1 : ℤ[X]) ^ (cs.length a - cs.length u) *
            cs.rPolynomial u a * cs.rPolynomial a b * P b :=
      Finset.sum_congr rfl fun a ha => by
        obtain ⟨hua, hav, -⟩ := cs.bruhatLE_and_length_sub_lt_of_mem_interval_erase ha
        exact cs.reflect_triangular_term P hua hav (hdeg a ha) (hrec a ha)
    _ = ∑ b ∈ (cs.interval_finite u v).toFinset.erase u,
        ∑ a ∈ (cs.interval_finite u b).toFinset.erase u,
          (-1 : ℤ[X]) ^ (cs.length a - cs.length u) *
            cs.rPolynomial u a * cs.rPolynomial a b * P b := by
      apply Finset.sum_comm'
      intro a b
      simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hau, hua, -⟩, hab, hbv⟩
        exact ⟨⟨hau, hua, hab⟩,
          by rintro rfl; exact hau (hab.antisymm hua), hua.trans hab, hbv⟩
      · rintro ⟨⟨hau, hua, hab⟩, -, -, hbv⟩
        exact ⟨⟨hau, hua, hab.trans hbv⟩, hab, hbv⟩
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hub, -, -⟩ := cs.bruhatLE_and_length_sub_lt_of_mem_interval_erase hb
      have hbu := (Finset.mem_erase.mp hb).1
      rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (cs.left_mem_interval_toFinset hub),
        cs.sum_rPolynomial_mul_rPolynomial, ite_eq_right (Ne.symm hbu),
        Nat.sub_self, pow_zero, cs.rConditions_rPolynomial.diagonal]
      simp

/-- The Kazhdan–Lusztig polynomials, constructed by negative truncation of the triangular
R-polynomial sum. Recursion is on the length difference of the endpoints. -/
noncomputable def pPolynomial (u v : W) : ℤ[X] := by
  classical
  exact if u = v then 1 else if cs.BruhatLE u v then
    -((∑ a ∈ ((cs.interval_finite u v).toFinset.erase u).attach,
      cs.rPolynomial u a * pPolynomial a v) %ₘ
        X ^ ((cs.length v - cs.length u + 1) / 2)) else 0
termination_by cs.length v - cs.length u
decreasing_by
  classical
  exact (cs.bruhatLE_and_length_sub_lt_of_mem_interval_erase a.property).2.2

/-- Every diagonal Kazhdan–Lusztig polynomial is one. -/
@[simp]
theorem pPolynomial_self (w : W) : cs.pPolynomial w w = 1 := by
  rw [pPolynomial]
  simp

/-- Kazhdan–Lusztig polynomials vanish outside Bruhat order. -/
theorem pPolynomial_eq_zero_of_not_bruhatLE {u v : W} (h : ¬cs.BruhatLE u v) :
    cs.pPolynomial u v = 0 := by
  have hne : u ≠ v := by rintro rfl; exact h (cs.bruhatLE_refl _)
  rw [pPolynomial]
  simp [hne, h]

variable [DecidableEq W] in
/-- On a strict Bruhat interval the KL polynomial is the negative lower-half truncation
of the triangular sum of previously constructed entries. -/
theorem pPolynomial_eq_neg_modByMonic {u v : W} (huv : cs.BruhatLE u v) (hne : u ≠ v) :
    cs.pPolynomial u v =
      -((∑ a ∈ (cs.interval_finite u v).toFinset.erase u,
        cs.rPolynomial u a * cs.pPolynomial a v) %ₘ
          X ^ ((cs.length v - cs.length u + 1) / 2)) := by
  -- Align the equality decisions in the attached recursive sum and the stated interval sum.
  cases Subsingleton.elim (inferInstance : DecidableEq W) (Classical.decEq W)
  rw [pPolynomial]
  simp only [hne, huv, ↓reduceIte]
  rw [Finset.sum_attach _ (fun a : W => cs.rPolynomial u a * cs.pPolynomial a v)]

/-- On a strict Bruhat interval, the KL polynomial has degree less than half its
length difference. -/
theorem two_mul_natDegree_pPolynomial_lt {u v : W} (huv : cs.BruhatLE u v) (hne : u ≠ v) :
    2 * (cs.pPolynomial u v).natDegree < cs.length v - cs.length u := by
  classical
  rw [cs.pPolynomial_eq_neg_modByMonic huv hne, natDegree_neg]
  exact two_mul_natDegree_modByMonic_X_pow_half_lt _ (by
    have h := huv.length_lt_of_ne hne
    omega)

/-- The constructed KL polynomials satisfy the full bounded reciprocal identity. -/
theorem reflect_pPolynomial {u v : W} (huv : cs.BruhatLE u v) :
    reflect (cs.length v - cs.length u) (cs.pPolynomial u v) =
      ∑ a ∈ (cs.interval_finite u v).toFinset, cs.rPolynomial u a * cs.pPolynomial a v := by
  classical
  induction hd : cs.length v - cs.length u using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases hne : u = v
    · subst v
      have hs : (cs.interval_finite u u).toFinset = {u} := by
        ext a
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
        exact ⟨fun h => h.2.antisymm h.1, fun h => by subst a; exact ⟨huv, huv⟩⟩
      have hn : n = 0 := by omega
      simp [hs, hn, Polynomial.reflect_one]
    · have hanti := cs.reflect_sum_rPolynomial_mul_eq_neg (u := u) (v := v)
        (fun a => cs.pPolynomial a v)
        (fun a ha => ?_) (fun a ha => ?_)
      · have hsolve := reflect_neg_modByMonic_X_pow_half_sub_of_isAddTorsionFree hanti
        rw [← cs.pPolynomial_eq_neg_modByMonic huv hne] at hsolve
        rw [Finset.sum_erase_eq_sub (cs.left_mem_interval_toFinset huv),
          cs.rConditions_rPolynomial.diagonal, one_mul] at hsolve
        exact sub_left_injective (by simpa only [hd] using hsolve)
      · obtain ⟨-, hav, -⟩ := cs.bruhatLE_and_length_sub_lt_of_mem_interval_erase ha
        by_cases hav' : a = v
        · subst a
          simp
        · have hb := cs.two_mul_natDegree_pPolynomial_lt hav hav'
          omega
      · obtain ⟨-, hav, hlt⟩ := cs.bruhatLE_and_length_sub_lt_of_mem_interval_erase ha
        exact ih _ (by omega) hav rfl

/-- **Existence of Kazhdan–Lusztig polynomials.** The recursively constructed family satisfies
support, diagonal one, the strict half-degree bound and the reciprocal identity. -/
theorem pConditions_pPolynomial : TauCeti.PConditions cs cs.pPolynomial := by
  classical
  exact ⟨fun _ _ h => cs.pPolynomial_eq_zero_of_not_bruhatLE h,
    cs.pPolynomial_self, fun _ _ h hne => cs.two_mul_natDegree_pPolynomial_lt h hne,
    fun _ _ h => cs.reflect_pPolynomial h⟩

/-- **Existence and uniqueness of Kazhdan–Lusztig polynomials** for any Coxeter system. -/
theorem existsUnique_pConditions : ∃! P : W → W → ℤ[X], TauCeti.PConditions cs P :=
  ⟨cs.pPolynomial, cs.pConditions_pPolynomial,
    fun _ hP => hP.eq cs.pConditions_pPolynomial⟩

/-- Every KL polynomial on a comparable pair has constant coefficient one. -/
theorem pPolynomial_coeff_zero {u v : W} (huv : cs.BruhatLE u v) :
    (cs.pPolynomial u v).coeff 0 = 1 :=
  cs.pConditions_pPolynomial.coeff_zero huv

variable {cs} in
/-- On a Bruhat interval of length difference at most two, the KL polynomial is one. -/
theorem BruhatLE.pPolynomial_eq_one_of_length_sub_le_two {u v : W} (huv : cs.BruhatLE u v)
    (hlen : cs.length v - cs.length u ≤ 2) : cs.pPolynomial u v = 1 := by
  by_cases h : u = v
  · subst v
    exact cs.pPolynomial_self u
  have hdeg := cs.two_mul_natDegree_pPolynomial_lt huv h
  rw [eq_C_of_natDegree_le_zero (p := cs.pPolynomial u v) (by omega),
    cs.pPolynomial_coeff_zero huv, C_1]

/-- A KL polynomial vanishes exactly outside Bruhat order. -/
@[simp]
theorem pPolynomial_eq_zero_iff {u v : W} :
    cs.pPolynomial u v = 0 ↔ ¬cs.BruhatLE u v := by
  constructor
  · intro hz huv
    have hc := cs.pPolynomial_coeff_zero huv
    simp [hz] at hc
  · exact cs.pPolynomial_eq_zero_of_not_bruhatLE

/-! ### The coefficients `μ` -/

/-- The Kazhdan–Lusztig coefficient `μ(u, w)`: the coefficient of `q ^ ((ℓ(w) - ℓ(u) - 1) / 2)` in
the Kazhdan–Lusztig polynomial `P(u, w)` when `ℓ(w) - ℓ(u)` is odd, and zero otherwise. -/
noncomputable def kazhdanLusztigMu (u w : W) : ℤ :=
  if Odd (cs.length w - cs.length u) then
    (cs.pPolynomial u w).coeff ((cs.length w - cs.length u) / 2)
  else 0

variable {cs}

/-- The defining equation of `μ(u, w)`. -/
theorem kazhdanLusztigMu_def (u w : W) :
    cs.kazhdanLusztigMu u w = if Odd (cs.length w - cs.length u) then
      (cs.pPolynomial u w).coeff ((cs.length w - cs.length u) / 2) else 0 := by
  rw [kazhdanLusztigMu]

/-- When `ℓ(w) - ℓ(u)` is odd, `μ(u, w)` is the coefficient of `q ^ ((ℓ(w) - ℓ(u) - 1) / 2)`
in `P(u, w)`. -/
theorem kazhdanLusztigMu_of_odd {u w : W} (h : Odd (cs.length w - cs.length u)) :
    cs.kazhdanLusztigMu u w = (cs.pPolynomial u w).coeff ((cs.length w - cs.length u) / 2) :=
  ite_eq_left h

/-- When `ℓ(w) - ℓ(u)` is even, `μ(u, w)` vanishes. -/
theorem kazhdanLusztigMu_of_even {u w : W} (h : Even (cs.length w - cs.length u)) :
    cs.kazhdanLusztigMu u w = 0 :=
  ite_eq_right (Nat.not_odd_iff_even.mpr h)

/-- `μ(w, w) = 0`. -/
@[simp]
theorem kazhdanLusztigMu_self (w : W) : cs.kazhdanLusztigMu w w = 0 :=
  kazhdanLusztigMu_of_even (by simp)

/-- `μ(u, w)` vanishes unless `u ≤ w` in Bruhat order. -/
theorem kazhdanLusztigMu_eq_zero_of_not_bruhatLE {u w : W} (h : ¬cs.BruhatLE u w) :
    cs.kazhdanLusztigMu u w = 0 := by
  simp [kazhdanLusztigMu, cs.pPolynomial_eq_zero_of_not_bruhatLE h]

/-- A nonzero `μ(u, w)` forces `u ≤ w` in Bruhat order. -/
theorem bruhatLE_of_kazhdanLusztigMu_ne_zero {u w : W} (h : cs.kazhdanLusztigMu u w ≠ 0) :
    cs.BruhatLE u w := by
  by_contra h'
  exact h (kazhdanLusztigMu_eq_zero_of_not_bruhatLE h')

/-- A nonzero `μ(u, w)` forces `ℓ(w) - ℓ(u)` to be odd. -/
theorem odd_length_sub_of_kazhdanLusztigMu_ne_zero {u w : W}
    (h : cs.kazhdanLusztigMu u w ≠ 0) : Odd (cs.length w - cs.length u) := by
  by_contra h'
  exact h (ite_eq_right h')

/-- On a Bruhat cover, that is `u ≤ w` with `ℓ(w) = ℓ(u) + 1`, `μ(u, w) = 1`: it is the constant
coefficient of `P(u, w)`. -/
theorem kazhdanLusztigMu_eq_one {u w : W} (h : cs.BruhatLE u w)
    (hlen : cs.length w = cs.length u + 1) : cs.kazhdanLusztigMu u w = 1 := by
  rw [kazhdanLusztigMu_of_odd (by rw [hlen, Nat.add_sub_cancel_left]; exact odd_one),
    show (cs.length w - cs.length u) / 2 = 0 by omega, cs.pPolynomial_coeff_zero h]

end CoxeterSystem

namespace TauCeti

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Any family satisfying the reciprocal characterization is the constructed KL family. -/
theorem PConditions.eq_pPolynomial {P : W → W → ℤ[X]} (hP : PConditions cs P) :
    P = cs.pPolynomial :=
  hP.eq cs.pConditions_pPolynomial

end TauCeti
