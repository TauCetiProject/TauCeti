/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Kernel
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Group.Coprime
import TauCeti.FieldTheory.Finite.Nonsquare
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.IntLocalization
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.RowClass
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Transition
import TauCeti.NumberTheory.LSeries.PrimesInAP
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.RingTheory.Localization.Int
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# The congruence subgroup property of `SL₂` over localizations of `ℤ`

Let `A` be a localization of `ℤ` with a unit of infinite order, for example `ℤ[1/p]`. Every
finite-index subgroup of `SL₂(A)` contains the principal congruence subgroup `Γ₂(I)` of some nonzero
level `I`; in other words, the congruence kernel of `SL₂(A)` is trivial. For `A = ℤ`, whose units
have finite order, this fails.

Every finite-index subgroup contains Serre's relative elementary subgroup `Eˢ(A, I)` for some
nonzero ideal `I`, so the property follows from the equality `Γ₂(I) = Eˢ(A, I)`, which holds for
every ideal `I` of `A`.

Serre determines the quotients `Γ₂(I) / Eˢ(A, I)` for rings of `S`-integers of global fields, where
they need not vanish, by a comparison with Moore's work on central extensions. Over a localization
of `ℤ` the following argument avoids that comparison. It uses the centrality of `Γ₂(I) / Eˢ(A, I)`
and Dirichlet's theorem on primes in arithmetic progressions. It suffices to find, for every prime
number `ℓ` and every `x ∈ Γ₂(I)`, an exponent `k` prime to `ℓ` with `x ^ k ∈ Eˢ(A, I)`. Modulo
`Eˢ(A, I)`, the matrix `x` can be moved into the level `j = 4 ℓ i`, for a nonzero `i ∈ I`. Let
`(a, j r)` be its first row, so that `a ≡ 1` modulo `4 ℓ`. By Dirichlet's theorem, `a` may be
replaced by `-q` for a prime number `q ≡ -1` modulo `4 ℓ`. As `q ≡ 3` modulo `4`, the element `r` is
congruent to `n²` or `-n²` modulo `q` for an integer `n`, and then `x ^ ((q - 1) / 2)` lies in
`Eˢ(A, (j))` by `Ideal.MennickePair.serreClass_pow_eq_one`. Finally `(q - 1) / 2` is prime to `ℓ`,
because `(q + 1) / 2` is divisible by `ℓ`.

## Main results

* `Ideal.ker_map_quotientMk_eq_serreElementarySubgroup_of_isLocalization_int`,
  `Ideal.ker_map_quotientMk_eq_serreElementarySubgroup_of_isLocalization_away`:
  `Γ₂(I) = Eˢ(A, I)`.
* `Ideal.ker_map_quotientMk_span_mul_le_commutator_of_isLocalization_int`: the commutator subgroup
  of `Γ₂(I)` contains `Γ₂((v² - 1) I)` for every unit `v ≡ 1` modulo `I`.
* `Subgroup.exists_ker_map_quotientMk_le_of_isLocalization_int`: the congruence subgroup property.
* `Subgroup.exists_ker_map_quotientMk_le_of_isLocalization_away`: every finite-index subgroup of
  `SL₂(ℤ[1/m])`, for `m ≠ 1, -1`, contains the principal congruence subgroup of level `k` for some
  positive integer `k` prime to `m`.
* `TauCeti.SpecialLinearGroup.congruenceKernel_fin_two_eq_bot_of_isLocalization_int`: the
  congruence kernel is trivial.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527, §2.6, Theorem 2 and Corollary 3.
* J. Mennicke, *On Ihara's modular group*, Invent. Math. 4 (1967), 202–228, for `ℤ[1/p]`.
* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for
  `SLₙ (n ≥ 3)` and `Sp₂ₙ (n ≥ 2)`*, Publ. Math. IHÉS 33 (1967), 59–137, §3, for the use of primes
  in arithmetic progressions to show that Mennicke symbols vanish.
-/

public section

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup
open scoped commutatorElement

/-- Let `q` be a prime with `q ≡ 3` modulo `4`. An integer `z` prime to `q` is, up to sign, a square
`n ^ 2` modulo `q`, and then `(n ^ 2) ^ ((q - 1) / 2) ≡ 1`. -/
private theorem exists_dvd_sub_sq_or_dvd_add_sq {q : ℕ} (hq : q.Prime) (h4 : q % 4 = 3) {z : ℤ}
    (hz : ¬ (q : ℤ) ∣ z) :
    ∃ n : ℤ, ((q : ℤ) ∣ z - n ^ 2 ∨ (q : ℤ) ∣ z + n ^ 2) ∧
      (q : ℤ) ∣ (n ^ 2) ^ ((q - 1) / 2) - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz ⊢
  have h₁ : ¬ IsSquare (-1 : ZMod q) := by simpa [ZMod.exists_sq_eq_neg_one_iff] using h4
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (z : ZMod q) = n ^ 2 ∨ -(z : ZMod q) = n ^ 2 := by
    simpa only [isSquare_iff_exists_sq, ZMod.intCast_surjective.exists, exists_or] using
      TauCeti.FiniteField.isSquare_or_isSquare_neg h₁ (z : ZMod q)
  have hn₀ : (n : ZMod q) ≠ 0 := by
    rintro h
    simp [h, hz] at hn
  refine ⟨n, hn.imp (fun h ↦ by simp [h]) (fun h ↦ by simp [← h]), ?_⟩
  rw [← pow_mul, Nat.mul_div_cancel' (by omega)]
  simp [ZMod.pow_card_sub_one_eq_one hn₀]

namespace Ideal

section IsLocalization

variable {A : Type*} [CommRing A] (M : Submonoid ℤ) [IsLocalization M A]
include M

/-- Let `(a, b)` be a Mennicke pair with `b ≠ 0` whose level is divisible by `4 ℓ`, for a prime `ℓ`.
Then `a` can be replaced by `-q` for a prime `q ≡ -1` modulo `4 ℓ`. -/
private theorem exists_prime_and_shiftFst_fst_eq {ℓ : ℕ} (hℓ : ℓ.Prime) {j : A}
    (hℓj : ((4 * ℓ : ℕ) : A) ∣ j) (p : MennickePair (span {j})) (hp : p.snd ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ ¬ ℓ ∣ (q - 1) / 2 ∧
      ∃ t : A, (p.shiftFst t).fst = -((q : ℤ) : A) := by
  have ha : IsUnit (Ideal.Quotient.mk (span {p.snd}) (-p.fst)) :=
    Ideal.Quotient.isUnit_mk_span_singleton_iff.2 p.isCoprime.symm.neg_right
  have hak : ((4 * ℓ : ℕ) : A) ∣ -p.fst - ((-1 : ℤ) : A) := by
    rw [← dvd_neg, show -(-p.fst - ((-1 : ℤ) : A)) = p.fst - 1 by push_cast; ring]
    exact hℓj.trans (Ideal.mem_span_singleton.1 p.fst_sub_one_mem)
  obtain ⟨q, -, hq, hqℓ, hqa⟩ := exists_prime_gt_and_zmodEq_and_sub_mem M (by simpa using hp) ha
    (mul_ne_zero four_ne_zero hℓ.ne_zero) isCoprime_one_left.neg_left
    (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 hak)) 0
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hqa
  obtain ⟨c, hc⟩ := hqℓ.dvd
  push_cast at hc
  have h4 : q % 4 = 3 := by lia
  refine ⟨q, hq, h4, ?_, -t, ?_⟩
  · -- `(q + 1) / 2` is divisible by `ℓ`
    rintro ⟨d, hd⟩
    have hd' : (q : ℤ) = 2 * (ℓ * d) + 1 := by
      norm_cast
      lia
    refine hℓ.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 ⟨-d - 2 * c, ?_⟩))
    push_cast
    linarith
  · rw [MennickePair.shiftFst_fst]
    push_cast
    linear_combination ht

/-- Let `q ≡ 3` modulo `4` be a prime. Then the `(q - 1) / 2`-th power of the class of a Mennicke
pair `(-q, b)` of principal level is trivial. -/
private theorem serreClass_pow_half_eq_one [CharZero A] {u : Aˣ} (hu : ¬ IsOfFinOrder u) {q : ℕ}
    (hq : q.Prime) (h4 : q % 4 = 3) {j : A} {p : MennickePair (span {j})}
    (hfst : p.fst = -((q : ℤ) : A)) : p.serreClass ^ ((q - 1) / 2) = 1 := by
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  have hc := commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_int M hu
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 p.snd_mem
  by_cases hqu : IsUnit ((q : ℤ) : A)
  · exact MennickePair.serreClass_pow_eq_one hu hc (n := 1) hr (.inl (hfst ▸ hqu.neg.dvd))
      (hfst ▸ hqu.neg.dvd)
  -- modulo `q`, the cofactor `r` of `b = j r` is an integer `z`, and a square up to sign
  obtain ⟨z, hz⟩ := TauCeti.exists_intCast_sub_mem_of_isLocalization_int M
    (B := span {((q : ℤ) : A)}) (by simpa using hq.ne_zero) r
  rw [Ideal.mem_span_singleton] at hz
  have hqz : ¬ (q : ℤ) ∣ z := fun h ↦ hqu (by
    have hqr : ((q : ℤ) : A) ∣ r := (dvd_sub_right (Int.cast_dvd_cast _ _ h)).1 hz
    have hcop := p.isCoprime
    rw [hfst, hr, IsCoprime.neg_left_iff] at hcop
    exact hcop.isUnit_of_dvd' dvd_rfl (hqr.mul_left j))
  obtain ⟨n, hn, hn'⟩ := exists_dvd_sub_sq_or_dvd_add_sq hq h4 hqz
  refine MennickePair.serreClass_pow_eq_one hu hc (n := n) hr ?_ ?_
  · rw [hfst, neg_dvd, neg_dvd]
    refine hn.imp (fun h ↦ ?_) (fun h ↦ ?_) <;>
    · convert dvd_sub (Int.cast_dvd_cast (α := A) _ _ h) hz using 1
      push_cast
      ring
  · rw [hfst, neg_dvd]
    simpa using Int.cast_dvd_cast (α := A) _ _ hn'

/-- For every prime `ℓ`, the class of a Mennicke pair of level `(j)` with `4 ℓ ∣ j` has finite order
prime to `ℓ`. -/
private theorem exists_not_dvd_and_serreClass_pow_eq_one {u : Aˣ}
    (hu : ¬ IsOfFinOrder u) {ℓ : ℕ} (hℓ : ℓ.Prime) {j : A} (hj : j ≠ 0)
    (hℓj : ((4 * ℓ : ℕ) : A) ∣ j) (p : MennickePair (span {j})) :
    ∃ k, ¬ ℓ ∣ k ∧ p.serreClass ^ k = 1 := by
  have : Nontrivial A := ⟨_, _, hj⟩
  have := TauCeti.charZero_of_isLocalization_int A M
  -- if `b = 0`, then `a` is a unit, and `(a, 0)` can be replaced by `(a, j a)`
  wlog hp : p.snd ≠ 0 generalizing p
  · rw [not_not] at hp
    have ha : IsUnit p.fst := isCoprime_zero_right.1 (hp ▸ p.isCoprime)
    simpa using this (p.shiftSnd j (Ideal.mem_span_singleton_self j))
      (by simpa [hp, ha.mul_left_eq_zero] using hj)
  obtain ⟨q, hq, h4, hℓq, t, hqt⟩ := exists_prime_and_shiftFst_fst_eq M hℓ hℓj p hp
  refine ⟨_, hℓq, ?_⟩
  rw [← MennickePair.serreClass_shiftFst_of_commutator_le
    (commutator_top_ker_map_quotientMk_le_serreElementarySubgroup_of_isLocalization_int M hu _) p t]
  exact serreClass_pow_half_eq_one M hu hq h4 hqt

/-- **Principal congruence subgroups of `SL₂` over a localization of `ℤ`** (Mennicke, Serre). Let
`A` be a localization of `ℤ` with a unit of infinite order, for example `ℤ[1/p]`. For every ideal
`I`, the principal congruence subgroup of level `I` in `SL₂(A)` is Serre's relative elementary
subgroup of level `I`. -/
theorem ker_map_quotientMk_eq_serreElementarySubgroup_of_isLocalization_int {u : Aˣ}
    (hu : ¬ IsOfFinOrder u) (I : Ideal A) :
    (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker =
      I.serreElementarySubgroup := by
  refine le_antisymm (fun x hx ↦ ?_) serreElementarySubgroup_le_ker_map
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [ker_map_quotientMk_bot, Subgroup.mem_bot] at hx
    exact hx ▸ one_mem _
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  have : Infinite A := not_finite_iff_infinite.1 fun _ ↦ hu (isOfFinOrder_of_finite u)
  have := Ring.HasFiniteQuotients.isDomain_of_infinite A
  have := TauCeti.charZero_of_isLocalization_int A M
  obtain ⟨i, hi, hi₀⟩ := I.ne_bot_iff.1 hI
  refine TauCeti.mem_of_forall_prime_exists_pow_mem fun ℓ hℓ ↦ ?_
  -- modulo `Eˢ(A, I)`, replace `x` by an element `y` of level `j = 4 ℓ i`
  set j := ((4 * ℓ : ℕ) : A) * i with hj
  have hj₀ : j ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (mul_ne_zero four_ne_zero hℓ.ne_zero)) hi₀
  have hjI : span {j} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 (I.mul_mem_left _ hi)
  rw [← serreElementarySubgroup_sup_ker_map_quotientMk (J := span {j}) (by simpa using hj₀) hjI,
    Subgroup.mem_sup_of_normal_left] at hx
  obtain ⟨e, he, y, hy, rfl⟩ := hx
  obtain ⟨k, hk, hyk⟩ := exists_not_dvd_and_serreClass_pow_eq_one M hu hℓ hj₀ (dvd_mul_right _ _)
    (.ofSL ⟨y, hy⟩)
  refine ⟨k, hk, ?_⟩
  rw [MennickePair.serreClass_ofSL, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hyk
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff e).2 he, one_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact serreElementarySubgroup_mono hjI hyk

end IsLocalization

/-- **Principal congruence subgroups of `SL₂(ℤ[1/m])`** (Mennicke, Serre). Let `m` be an integer
other than `1` and `-1`. For every ideal `I` of `ℤ[1/m]`, the principal congruence subgroup of level
`I` in `SL₂(ℤ[1/m])` is Serre's relative elementary subgroup of level `I`. For `m = 0` the ring
`ℤ[1/m]` is trivial. -/
theorem ker_map_quotientMk_eq_serreElementarySubgroup_of_isLocalization_away
    {A : Type*} [CommRing A] (m : ℤ) [IsLocalization.Away m A] (hm : ¬ IsUnit m) (I : Ideal A) :
    (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker =
      I.serreElementarySubgroup := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton (SpecialLinearGroup (Fin 2) A) := Subtype.val_injective.subsingleton
    exact Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := TauCeti.exists_not_isOfFinOrder_of_isLocalization_away (A := A) m hm
  exact ker_map_quotientMk_eq_serreElementarySubgroup_of_isLocalization_int (.powers m) hu I

/-- **Commutators in principal congruence subgroups.** Let `A` be a localization of `ℤ`, `I` an
ideal of `A`, and `v` a unit congruent to `1` modulo `I`. The commutator subgroup of the principal
congruence subgroup of level `I` in `SL₂(A)` contains the principal congruence subgroup of level
`(v² - 1) I`. This level is zero if `v` has finite order. -/
theorem ker_map_quotientMk_span_mul_le_commutator_of_isLocalization_int {A : Type*} [CommRing A]
    (M : Submonoid ℤ) [IsLocalization M A] {I : Ideal A} {v : Aˣ} (hv : (v : A) - 1 ∈ I) :
    (SpecialLinearGroup.map (n := Fin 2)
        (Ideal.Quotient.mk (span {(v : A) ^ 2 - 1} * I))).ker ≤
      ⁅(SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker,
        (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker⁆ := by
  by_cases hfin : IsOfFinOrder v
  · have h : (v : A) ^ 2 = 1 := by
      simpa using congrArg Units.val
        (TauCeti.sq_eq_one_of_isOfFinOrder_of_isLocalization_int M hfin)
    rw [h, sub_self, Ideal.span_singleton_zero, Ideal.bot_mul,
      SpecialLinearGroup.ker_map_quotientMk_bot]
    exact bot_le
  have hmem : diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) v ∈
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker := by
    have h : Units.map (Ideal.Quotient.mk I : A →* A ⧸ I) v = 1 :=
      Units.ext (by simpa using Ideal.Quotient.eq.2 hv)
    rw [MonoidHom.mem_ker, map_diag2nUnit, h, diag2nUnit_one]
  have hA := ker_map_quotientMk_eq_serreElementarySubgroup_of_isLocalization_int M hfin
  rw [hA (_ * _)]
  nth_rw 2 [hA I]
  exact serreElementarySubgroup_span_mul_le_commutator hmem I

end Ideal

namespace Subgroup

/-- **The congruence subgroup property of `SL₂` over a localization of `ℤ`** (Mennicke, Serre). Let
`A` be a localization of `ℤ` with a unit of infinite order. Every finite-index subgroup of `SL₂(A)`
contains the principal congruence subgroup of some nonzero level. -/
theorem exists_ker_map_quotientMk_le_of_isLocalization_int {A : Type*} [CommRing A]
    (M : Submonoid ℤ) [IsLocalization M A] {u : Aˣ} (hu : ¬ IsOfFinOrder u)
    (H : Subgroup (SpecialLinearGroup (Fin 2) A)) [H.FiniteIndex] :
    ∃ I : Ideal A, I ≠ ⊥ ∧ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker ≤ H := by
  have := Ring.HasFiniteQuotients.of_isLocalization A M
  obtain ⟨I, hI, hIH⟩ := exists_serreElementarySubgroup_le_of_not_isOfFinOrder H hu
  exact ⟨I, hI, (Ideal.ker_map_quotientMk_eq_serreElementarySubgroup_of_isLocalization_int M hu
    I).trans_le hIH⟩

/-- **The congruence subgroup property of `SL₂(ℤ[1/m])`** (Mennicke, Serre). Let `m` be an integer
other than `1` and `-1`, for example a prime number. Every finite-index subgroup of `SL₂(ℤ[1/m])`
contains the principal congruence subgroup of level `k` for some positive integer `k` prime
to `m`. -/
theorem exists_ker_map_quotientMk_le_of_isLocalization_away {A : Type*} [CommRing A]
    (m : ℤ) [IsLocalization.Away m A] (hm : ¬ IsUnit m)
    (H : Subgroup (SpecialLinearGroup (Fin 2) A)) [H.FiniteIndex] :
    ∃ k : ℕ, 0 < k ∧ IsCoprime (k : ℤ) m ∧
      (SpecialLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(k : A)}))).ker ≤ H := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton (SpecialLinearGroup (Fin 2) A) := Subtype.val_injective.subsingleton
    exact ⟨1, one_pos, by simpa using isCoprime_one_left, (Subsingleton.elim _ _).le⟩
  obtain ⟨u, hu⟩ := TauCeti.exists_not_isOfFinOrder_of_isLocalization_away (A := A) m hm
  obtain ⟨I, hI, hIH⟩ := exists_ker_map_quotientMk_le_of_isLocalization_int (.powers m) hu H
  obtain ⟨k, hk, hkm, rfl⟩ := TauCeti.exists_eq_span_natCast_of_isLocalization_away m hI
  exact ⟨k, hk, hkm, hIH⟩

end Subgroup

/-- **The congruence kernel of `SL₂` over a localization of `ℤ` is trivial**, if the localization
has a unit of infinite order (Serre). The instance `Ring.HasFiniteQuotients A` is an argument of
`TauCeti.SpecialLinearGroup.congruenceKernel`, so that the statement needs it; for a localization
of `ℤ` it is provided by `Ring.HasFiniteQuotients.of_isLocalization`. -/
theorem TauCeti.SpecialLinearGroup.congruenceKernel_fin_two_eq_bot_of_isLocalization_int
    {A : Type*} [CommRing A] [Ring.HasFiniteQuotients A] (M : Submonoid ℤ) [IsLocalization M A]
    {u : Aˣ} (hu : ¬ IsOfFinOrder u) : congruenceKernel (Fin 2) A = ⊥ := by
  have : Infinite A := not_finite_iff_infinite.1 fun _ ↦ hu (isOfFinOrder_of_finite u)
  have := Ring.HasFiniteQuotients.isDomain_of_infinite A
  exact congruenceKernel_eq_bot_iff.2 fun H _ ↦
    H.exists_ker_map_quotientMk_le_of_isLocalization_int M hu
