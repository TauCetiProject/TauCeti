/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.BigOperators.Fin.StrictMono
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.RingTheory.MvPolynomial.Vandermonde

/-!
# Polynomial restrictions on sumsets

For a family of finite sets, `MvPolynomial.polySumset` collects the sums of tuples
on which a given polynomial does not vanish. The theorem of Alon, Nathanson and Ruzsa
(`MvPolynomial.le_card_polySumset`) gives a lower bound on its size from a single
coefficient. We use the Combinatorial Nullstellensatz to find a sum and remove it
by adding one linear factor to the restriction.

For distinct representatives, the Vandermonde product converts the restriction
into injectivity. Combining `MvPolynomial.coeff_sum_X_pow_mul_vandermonde_mul_prod_factorial`
with this criterion gives `TauCeti.le_card_restrictedSumset_of_injective` for sets of
distinct sizes modulo a prime. Choosing subsets of a single set then yields the
Dias da Silva–Hamidoune theorem (`Finset.min_le_card_restrictedSumset_const`).

## References

* Noga Alon, *Combinatorial Nullstellensatz*, Theorems 4.1 and 4.6 and Proposition 4.2.
* N. Alon, M. B. Nathanson and I. Ruzsa, *The polynomial method and restricted sums
  of congruence classes*, J. Number Theory 56 (1996), 404–417.
* J. A. Dias da Silva and Y. O. Hamidoune, *Cyclic spaces for Grassmann derivatives
  and additive theory*, Bull. London Math. Soc. 26 (1994), 140–146.
-/

public section

open Finset MvPolynomial

namespace MvPolynomial

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq R]

section CommSemiring

variable [CommSemiring R]

/-- Sums of representatives of the sets `A i` on which `h` does not vanish. -/
noncomputable def polySumset (h : MvPolynomial σ R) (A : σ → Finset R) : Finset R :=
  ((Fintype.piFinset A).filter fun x ↦ eval x h ≠ 0).image fun x ↦ ∑ i, x i

theorem polySumset_def (h : MvPolynomial σ R) (A : σ → Finset R) :
    h.polySumset A =
      ((Fintype.piFinset A).filter fun x ↦ eval x h ≠ 0).image fun x ↦ ∑ i, x i := (rfl)

@[simp]
theorem mem_polySumset {h : MvPolynomial σ R} {A : σ → Finset R} {a : R} :
    a ∈ h.polySumset A ↔
      ∃ x : σ → R, (∀ i, x i ∈ A i) ∧ eval x h ≠ 0 ∧ ∑ i, x i = a := by
  simp only [polySumset_def, mem_image, mem_filter, Fintype.mem_piFinset, and_assoc]

end CommSemiring

variable [CommRing R] [NoZeroDivisors R]

/-- A linear factor excluding a single sum erases that value from the restricted sumset. -/
@[simp]
theorem polySumset_sum_X_sub_C_mul (h : MvPolynomial σ R) (A : σ → Finset R) (a : R) :
    (((∑ i, X i) - C a) * h).polySumset A = (h.polySumset A).erase a := by
  ext b
  simp only [mem_polySumset, mem_erase, map_mul, map_sub, map_sum, eval_X, eval_C,
    mul_ne_zero_iff, sub_ne_zero]
  exact ⟨fun ⟨x, hx, ⟨hne, hh⟩, he⟩ ↦ ⟨he ▸ hne, x, hx, hh, he⟩,
    fun ⟨hne, x, hx, hh, he⟩ ↦ ⟨x, hx, ⟨he.symm ▸ hne, hh⟩, he⟩⟩

/-- **Alon–Nathanson–Ruzsa restricted-sum theorem** over an integral domain.
A nonzero coefficient of the full expected degree in `(∑ i, X i) ^ m * h` gives
at least `m + 1` distinct sums, provided each exponent is smaller than the
corresponding set size. In particular one can take `t i = #(A i) - 1` for nonempty sets. -/
theorem le_card_polySumset (h : MvPolynomial σ R) (A : σ → Finset R) (m : ℕ)
    {t : σ →₀ ℕ} (ht : ∀ i, t i < #(A i)) (hm : m + h.totalDegree ≤ t.degree)
    (hc : ((∑ i, X i) ^ m * h).coeff t ≠ 0) :
    m + 1 ≤ #(h.polySumset A) := by
  have := nontrivial_of_ne _ _ hc
  have := NoZeroDivisors.to_isDomain R
  let L : MvPolynomial σ R := ∑ i, X i
  have hL : L.totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X i).le
  have hpow (n : ℕ) : (L ^ n * h).totalDegree ≤ n + h.totalDegree := by
    refine (totalDegree_mul ..).trans (Nat.add_le_add_right ?_ _)
    exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left n hL).trans_eq (mul_one n))
  have hdeg : (L ^ m * h).totalDegree = t.degree :=
    le_antisymm ((hpow m).trans hm) (le_totalDegree (mem_support_iff.mpr hc))
  obtain ⟨x, hx, hne⟩ :=
    combinatorial_nullstellensatz_exists_eval_ne_zero _ _ hc hdeg A ht
  have ha : ∑ i, x i ∈ h.polySumset A := by
    rw [map_mul] at hne
    exact mem_polySumset.mpr ⟨x, hx, right_ne_zero_of_mul hne, rfl⟩
  cases m with
  | zero => exact card_pos.mpr ⟨_, ha⟩
  | succ n =>
    let a := ∑ i, x i
    -- The term with the constant factor has degree too small to affect the coefficient.
    have hz : (L ^ n * h).coeff t = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      rw [← Finsupp.degree_apply]
      exact (hpow n).trans_lt (by omega)
    have hc' : (L ^ n * ((L - C a) * h)).coeff t ≠ 0 := by
      rw [sub_mul, mul_sub, ← mul_assoc, ← pow_succ, mul_left_comm _ (C a)]
      simpa only [AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul, hz, mul_zero, sub_zero] using hc
    have hm' : n + ((L - C a) * h).totalDegree ≤ t.degree := by
      have := (totalDegree_mul (L - C a) h).trans
        (Nat.add_le_add_right ((totalDegree_sub_C_le L a).trans hL) _)
      omega
    have ih := le_card_polySumset ((L - C a) * h) A n ht hm' hc'
    rw [polySumset_sum_X_sub_C_mul] at ih
    rw [← card_erase_add_one ha]
    exact Nat.succ_le_succ ih

end MvPolynomial

namespace TauCeti

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq R]

section AddCommMonoid

variable [AddCommMonoid R]

/-- Sums of pairwise distinct representatives of a family of finite sets. -/
def restrictedSumset (A : σ → Finset R) : Finset R :=
  ((Fintype.piFinset A).filter fun x ↦ Function.Injective x).image fun x ↦ ∑ i, x i

theorem restrictedSumset_def (A : σ → Finset R) :
    restrictedSumset A =
      ((Fintype.piFinset A).filter fun x ↦ Function.Injective x).image fun x ↦ ∑ i, x i := (rfl)

@[simp]
theorem mem_restrictedSumset {A : σ → Finset R} {a : R} :
    a ∈ restrictedSumset A ↔
      ∃ x : σ → R, (∀ i, x i ∈ A i) ∧ Function.Injective x ∧ ∑ i, x i = a := by
  simp only [restrictedSumset_def, mem_image, mem_filter, Fintype.mem_piFinset, and_assoc]

/-- Enlarging the sets preserves all sums of distinct representatives. -/
theorem restrictedSumset_mono {A B : σ → Finset R} (h : ∀ i, A i ⊆ B i) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro a ha
  obtain ⟨x, hx, hi, he⟩ := mem_restrictedSumset.mp ha
  exact mem_restrictedSumset.mpr ⟨x, fun i ↦ h i (hx i), hi, he⟩

/-- Reindexing the family does not change the sums of distinct representatives. -/
@[simp]
theorem restrictedSumset_comp_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : σ → Finset R) (e : ι ≃ σ) :
    restrictedSumset (A ∘ e) = restrictedSumset A := by
  ext a
  rw [mem_restrictedSumset, mem_restrictedSumset]
  constructor
  · rintro ⟨x, hx, hi, he⟩
    refine ⟨x ∘ e.symm, ?_, hi.comp e.symm.injective, (e.symm.sum_comp x).trans he⟩
    intro i
    simpa using hx (e.symm i)
  · rintro ⟨x, hx, hi, he⟩
    exact ⟨x ∘ e, fun i ↦ hx (e i), hi.comp e.injective, (e.sum_comp x).trans he⟩

end AddCommMonoid

section Domain

variable [CommRing R]

/-- The Vandermonde product imposes exactly the distinctness restriction. -/
@[simp]
theorem polySumset_vandermonde [IsDomain R] {r : ℕ} (A : Fin r → Finset R) :
    (∏ i, ∏ j ∈ Ioi i, (X j - X i) : MvPolynomial (Fin r) R).polySumset A =
      restrictedSumset A := by
  ext a
  rw [mem_polySumset, mem_restrictedSumset]
  refine exists_congr fun x ↦ ?_
  simp only [map_prod, map_sub, eval_X]
  rw [← Matrix.det_vandermonde x, Matrix.det_vandermonde_ne_zero_iff]

/-- A lower bound for sums of distinct representatives over a domain. The exponents
`c i` must be distinct after casting to the domain, and their sum must exceed the
Vandermonde degree by `m`, with `m!` nonzero in the domain. -/
theorem le_card_restrictedSumset [NoZeroDivisors R] (A : σ → Finset R) (c : σ → ℕ)
    (hc : ∀ i, c i < #(A i)) (hi : Function.Injective fun i ↦ (c i : R))
    {m : ℕ} (hm : ∑ i, c i = m + (Fintype.card σ).choose 2) (hf : (m.factorial : R) ≠ 0) :
    m + 1 ≤ #(restrictedSumset A) := by
  have := nontrivial_of_ne _ _ hf
  have := NoZeroDivisors.to_isDomain R
  let r := Fintype.card σ
  let e := (Fintype.equivFin σ).symm
  have hsum : ∑ i, c (e i) = m + r.choose 2 := (e.sum_comp c).trans hm
  rw [← restrictedSumset_comp_equiv A e, ← polySumset_vandermonde]
  apply le_card_polySumset _ _ m (t := Finsupp.equivFunOnFinite.symm (c ∘ e))
  · exact fun i ↦ by simpa using hc (e i)
  · rw [Finsupp.degree_eq_sum, Finsupp.coe_equivFunOnFinite_symm, Function.comp_def,
      hsum, ← alternant_fin_val_eq_vandermonde]
    refine Nat.add_le_add_left ?_ _
    rw [← Fin.sum_val_eq_choose_two]
    exact (isHomogeneous_alternant _).totalDegree_le
  · have hdet : (∏ i, ∏ j ∈ Ioi i, ((c (e j) : R) - c (e i))) ≠ 0 := by
      rw [← Matrix.det_vandermonde (fun i ↦ (c (e i) : R))]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr (hi.comp e.injective)
    apply left_ne_zero_of_mul (b := ∏ i, (((c ∘ e) i).factorial : R))
    rw [coeff_sum_X_pow_mul_vandermonde_mul_prod_factorial (c ∘ e) hsum]
    exact mul_ne_zero hf hdet

end Domain

/-- **Alon–Nathanson–Ruzsa**, for nonempty subsets of the prime field with pairwise
distinct sizes (Alon, Proposition 4.2). For `r` sets the lower bound is the sum of
their sizes minus `(r + 1).choose 2` plus one, provided this does not exceed `p`. -/
theorem le_card_restrictedSumset_of_injective {p : ℕ} [Fact p.Prime]
    (A : σ → Finset (ZMod p)) (hA : ∀ i, (A i).Nonempty)
    (hinj : Function.Injective fun i ↦ #(A i))
    (hsum : ∑ i, #(A i) + 1 ≤ p + (Fintype.card σ + 1).choose 2) :
    ∑ i, #(A i) + 1 ≤ #(restrictedSumset A) + (Fintype.card σ + 1).choose 2 := by
  set r := Fintype.card σ
  let c := fun i ↦ #(A i) - 1
  have hpos (i : σ) := card_pos.mpr (hA i)
  have hc (i : σ) : c i < #(A i) := Nat.sub_lt (hpos i) Nat.one_pos
  have hlt (i : σ) : c i < p := (hc i).trans_le (by simpa using card_le_univ (A i))
  have he (i : σ) : #(A i) = c i + 1 := (Nat.sub_add_cancel (hpos i)).symm
  have hi : Function.Injective fun i ↦ (c i : ZMod p) := by
    intro i j hij
    apply hinj
    simp only [he, Nat.add_right_cancel_iff]
    exact CharP.natCast_injOn_Iio (ZMod p) p (hlt i) (hlt j) hij
  have hcard : ∑ i, #(A i) = ∑ i, c i + r := by
    simpa only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] using
      sum_congr (s₁ := univ) rfl (fun i _ ↦ he i)
  rw [Nat.succ_choose_two] at hsum ⊢
  by_cases h : ∑ i, c i < r.choose 2
  · omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  have hf : IsUnit (m.factorial : ZMod p) :=
    (IsUnit.natCast_factorial_iff_of_charP p).mpr (by omega)
  have := le_card_restrictedSumset A c hc hi (m := m) (hm.trans (add_comm _ _)) hf.ne_zero
  omega

end TauCeti

open TauCeti

/-- **Dias da Silva–Hamidoune theorem** (Alon, Theorem 4.6). The sums of `s` distinct
elements of `A` occupy at least `min p (s * #A + 1 - s ^ 2)` residue classes.
For `s = 2` this gives the Erdős–Heilbronn bound. -/
theorem Finset.min_le_card_restrictedSumset_const {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (s : ℕ) :
    min p (s * #A + 1 - s ^ 2) ≤ #(restrictedSumset fun _ : Fin s ↦ A) := by
  rcases lt_or_ge #A s with hs | hs
  · have := Nat.mul_lt_mul_of_pos_left hs (Nat.zero_lt_of_lt hs)
    rw [sq]
    omega
  -- Choose distinct subset sizes whose excess over 1 + ⋯ + s is capped at p - 1.
  let m := min (p - 1) (s * (#A - s))
  have hcap : m ≤ s * (#A - s) := min_le_right _ _
  obtain ⟨c, hmono, hlt, hsum⟩ := Fin.exists_strictMono_sum_eq_add_choose_two hcap
  rw [Nat.add_sub_of_le hs] at hlt
  choose B hB hcard using fun i ↦ exists_subset_card_eq (s := A) (n := c i + 1) (hlt i)
  have hne : ∀ i, (B i).Nonempty := fun i ↦ card_pos.mp (by simp [hcard])
  have hinj : Function.Injective fun i ↦ #(B i) := by
    intro i j hij
    exact hmono.injective (by simpa only [hcard, Nat.add_right_cancel_iff] using hij)
  have htotal : ∑ i, #(B i) = m + (s + 1).choose 2 := by
    simp only [hcard, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hsum, Nat.succ_choose_two, add_assoc]
  have hp : p.Prime := Fact.out
  have hm : m < p := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hp.pos Nat.one_pos)
  have hbound := le_card_restrictedSumset_of_injective B hne hinj (by
    rw [Fintype.card_fin, htotal]
    omega)
  rw [Fintype.card_fin, htotal] at hbound
  refine le_trans ?_ (card_le_card (restrictedSumset_mono hB))
  have he : m = min (p - 1) (s * #A - s * s) := by rw [← Nat.mul_sub]
  rw [sq]
  omega
