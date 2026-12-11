/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Division
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Set.Finite.Lattice

/-!
# Principal ideal property of skew Laurent operators over a division ring

For a skew Laurent operator `P` over a semiring without zero divisors, the horizontal width of
its support in `ℤ` is additive under multiplication. Over a division ring, the units are
precisely the nonzero monomials, every nonzero operator can be scaled on the left by a unit to a
monic skew polynomial with nonzero constant term, and left division reduces arbitrary operators
into `[0, supportWidth P)`. Hence `SkewMonoidAlgebra L (Multiplicative ℤ)` has no zero divisors
and is a left principal ideal ring.
-/

public noncomputable section

open Multiplicative

namespace SkewMonoidAlgebra

section AddCommMonoid

variable {R : Type*} [AddCommMonoid R]

/-- The horizontal span `max supp - min supp` of the support of a skew Laurent operator in `ℤ`.
For zero or a nonzero monomial, this width is zero. -/
def supportWidth (P : SkewMonoidAlgebra R (Multiplicative ℤ)) : ℕ :=
  (sSup (toAdd '' (P.support : Set (Multiplicative ℤ))) -
    sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))).toNat

/-- The support width is the difference between the supremum and infimum of the support
exponents, converted to a natural number. -/
theorem supportWidth_def (P : SkewMonoidAlgebra R (Multiplicative ℤ)) :
    P.supportWidth = (sSup (toAdd '' (P.support : Set (Multiplicative ℤ))) -
      sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))).toNat := (rfl)

/-- The zero operator has support width zero. -/
@[simp]
theorem supportWidth_zero : (0 : SkewMonoidAlgebra R (Multiplicative ℤ)).supportWidth = 0 := by
  simp [supportWidth, Int.csInf_empty, Int.csSup_empty]

/-- A Laurent monomial has support width zero. -/
@[simp]
theorem supportWidth_single (a : Multiplicative ℤ) (c : R) :
    (single a c : SkewMonoidAlgebra R (Multiplicative ℤ)).supportWidth = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [supportWidth, support, Finsupp.support_single _ hc]

/-- The identity operator has support width zero. -/
@[simp]
theorem supportWidth_one {S : Type*} [Semiring S] :
    (1 : SkewMonoidAlgebra S (Multiplicative ℤ)).supportWidth = 0 := by
  rw [one_def, supportWidth_single]

/-- For a nonzero operator, the infimum and supremum of its support exponents are its least and
greatest exponents. -/
theorem isLeast_csInf_and_isGreatest_csSup_support
    {P : SkewMonoidAlgebra R (Multiplicative ℤ)} (hP : P ≠ 0) :
    IsLeast (toAdd '' (P.support : Set (Multiplicative ℤ)))
        (sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))) ∧
      IsGreatest (toAdd '' (P.support : Set (Multiplicative ℤ)))
        (sSup (toAdd '' (P.support : Set (Multiplicative ℤ)))) := by
  have hs : (toAdd '' (P.support : Set (Multiplicative ℤ))).Nonempty := by
    rw [Set.image_nonempty]
    by_contra! h
    exact hP (support_eq_empty.mp (Finset.coe_eq_empty.mp h))
  have hf := (P.support.finite_toSet.image toAdd)
  exact ⟨hs.isLeast_csInf hf, hs.isGreatest_csSup hf⟩

/-- The support width is computed by the least and greatest exponents of the support. -/
theorem supportWidth_eq_of_isLeast_of_isGreatest
    {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {l u : ℤ}
    (hl : IsLeast (toAdd '' (P.support : Set (Multiplicative ℤ))) l)
    (hu : IsGreatest (toAdd '' (P.support : Set (Multiplicative ℤ))) u) :
    P.supportWidth = (u - l).toNat := by
  rw [supportWidth, hu.csSup_eq, hl.csInf_eq]

/-- An operator supported in `[l, u]` has support width at most `(u - l).toNat`. -/
theorem supportWidth_le_of_window {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {l u : ℤ}
    (hP : ∀ i : ℤ, i < l ∨ u < i → P.coeff (ofAdd i) = 0) :
    P.supportWidth ≤ (u - l).toNat := by
  by_cases h0 : P = 0
  · simp [h0]
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_support h0
  rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu]
  have hmem {k : ℤ} (hk : k ∈ toAdd '' (P.support : Set (Multiplicative ℤ))) :
      l ≤ k ∧ k ≤ u := by
    obtain ⟨a, ha, rfl⟩ := hk
    by_contra! hnot
    exact (mem_support_iff.mp ha) (by simpa using hP a.toAdd (by omega))
  have hl' := hmem hl.1
  have hu' := hmem hu.1
  omega

/-- A nonzero operator supported in `[0, n)` has support width strictly less than `n`. -/
theorem supportWidth_lt_of_window_zero {P : SkewMonoidAlgebra R (Multiplicative ℤ)} {n : ℕ}
    (hn : 0 < n) (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → P.coeff (ofAdd i) = 0) :
    P.supportWidth < n := by
  have hle := supportWidth_le_of_window (P := P) (l := 0) (u := n - 1)
    (fun i hi ↦ hP i (by omega))
  omega

/-- A nonzero operator has support width zero exactly when it is a nonzero monomial. -/
theorem supportWidth_eq_zero_iff_exists_single {P : SkewMonoidAlgebra R (Multiplicative ℤ)}
    (hP : P ≠ 0) : P.supportWidth = 0 ↔ ∃ a c, c ≠ 0 ∧ P = single a c := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
    have hle : sInf (toAdd '' (P.support : Set (Multiplicative ℤ))) ≤
        sSup (toAdd '' (P.support : Set (Multiplicative ℤ))) := hl.2 hu.1
    rw [supportWidth] at hw
    have heq : sSup (toAdd '' (P.support : Set (Multiplicative ℤ))) =
        sInf (toAdd '' (P.support : Set (Multiplicative ℤ))) := by omega
    refine ⟨ofAdd (sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))),
      P.coeff (ofAdd (sInf (toAdd '' (P.support : Set (Multiplicative ℤ))))), ?_, ?_⟩
    · obtain ⟨a, ha, hae⟩ := hl.1
      rw [← hae, ofAdd_toAdd]
      exact mem_support_iff.mp ha
    · ext a
      rw [coeff_single_apply]
      split_ifs with h
      · rw [h]
      · by_contra hc
        have hm : a.toAdd ∈ toAdd '' (P.support : Set (Multiplicative ℤ)) :=
          ⟨a, mem_support_iff.mpr hc, rfl⟩
        have h₁ := hl.2 hm
        have h₂ := hu.2 hm
        rw [heq] at h₂
        exact h (toAdd.injective (by simp; omega))
  · rintro ⟨a, c, _, rfl⟩
    exact supportWidth_single a c

end AddCommMonoid

section NoZeroDivisors

variable {R : Type*} [Semiring R] [NoZeroDivisors R] [MulSemiringAction (Multiplicative ℤ) R]

omit [NoZeroDivisors R] in
private theorem smul_ne_zero_iff (a : Multiplicative ℤ) {r : R} : a • r ≠ 0 ↔ r ≠ 0 := by
  refine ⟨fun h hr ↦ h (by rw [hr, smul_zero]), fun h hr ↦ h ?_⟩
  have := congrArg (a⁻¹ • ·) hr
  simpa using this

private theorem coeff_mul_extreme {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)}
    {lP lQ : ℤ} (hlP : P.coeff (ofAdd lP) ≠ 0) (hlQ : Q.coeff (ofAdd lQ) ≠ 0)
    (huniq : ∀ a ∈ P.support, a ≠ ofAdd lP → Q.coeff (a⁻¹ * ofAdd (lP + lQ)) = 0) :
    (P * Q).coeff (ofAdd (lP + lQ)) ≠ 0 := by
  classical
  rw [coeff_mul_left, Finsupp.sum]
  have hp : ofAdd lP ∈ P.coeff.support := mem_support_iff.mpr hlP
  rw [Finset.sum_eq_single (ofAdd lP)]
  · have hidx : (ofAdd lP)⁻¹ * ofAdd (lP + lQ) = ofAdd lQ := by
      rw [← ofAdd_neg, ← ofAdd_add, neg_add_cancel_left]
    rw [hidx]
    exact mul_ne_zero hlP ((smul_ne_zero_iff _).mpr hlQ)
  · intro a ha hne
    rw [huniq a ha hne, smul_zero, mul_zero]
  · intro hnot
    exact absurd hp hnot

/-- The least and greatest exponents of a product of nonzero skew Laurent operators over a
semiring without zero divisors are the sums of those of the factors. -/
theorem isLeast_add_and_isGreatest_add_support_mul
    {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)} {lP uP lQ uQ : ℤ}
    (hlP : IsLeast (toAdd '' (P.support : Set (Multiplicative ℤ))) lP)
    (huP : IsGreatest (toAdd '' (P.support : Set (Multiplicative ℤ))) uP)
    (hlQ : IsLeast (toAdd '' (Q.support : Set (Multiplicative ℤ))) lQ)
    (huQ : IsGreatest (toAdd '' (Q.support : Set (Multiplicative ℤ))) uQ) :
    IsLeast (toAdd '' ((P * Q).support : Set (Multiplicative ℤ))) (lP + lQ) ∧
      IsGreatest (toAdd '' ((P * Q).support : Set (Multiplicative ℤ))) (uP + uQ) := by
  have hmem_coeff {F : SkewMonoidAlgebra R (Multiplicative ℤ)} {k : ℤ}
      (hk : k ∈ toAdd '' (F.support : Set (Multiplicative ℤ))) : F.coeff (ofAdd k) ≠ 0 := by
    obtain ⟨a, ha, rfl⟩ := hk
    simpa using mem_support_iff.mp ha
  have hl_ne := coeff_mul_extreme (hmem_coeff hlP.1) (hmem_coeff hlQ.1) fun a ha hne ↦ by
    by_contra hq
    have h₁ : lP ≤ a.toAdd := hlP.2 ⟨a, ha, rfl⟩
    have h₂ : lQ ≤ (a⁻¹ * ofAdd (lP + lQ)).toAdd :=
      hlQ.2 ⟨_, mem_support_iff.mpr hq, rfl⟩
    rw [toAdd_mul, toAdd_inv, toAdd_ofAdd] at h₂
    exact hne (toAdd.injective (by simp; omega))
  have hu_ne := coeff_mul_extreme (hmem_coeff huP.1) (hmem_coeff huQ.1) fun a ha hne ↦ by
    by_contra hq
    have h₁ : a.toAdd ≤ uP := huP.2 ⟨a, ha, rfl⟩
    have h₂ : (a⁻¹ * ofAdd (uP + uQ)).toAdd ≤ uQ :=
      huQ.2 ⟨_, mem_support_iff.mpr hq, rfl⟩
    rw [toAdd_mul, toAdd_inv, toAdd_ofAdd] at h₂
    exact hne (toAdd.injective (by simp; omega))
  have hbound : ∀ k ∈ toAdd '' ((P * Q).support : Set (Multiplicative ℤ)),
      lP + lQ ≤ k ∧ k ≤ uP + uQ := by
    rintro k ⟨c, hc, rfl⟩
    by_contra! hnot
    refine (mem_support_iff.mp hc) ?_
    rw [coeff_mul_left, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have ha' := And.intro (hlP.2 ⟨a, ha, rfl⟩) (huP.2 ⟨a, ha, rfl⟩)
    have hq : Q.coeff (a⁻¹ * c) = 0 := by
      by_contra hqn
      have hb' := And.intro (hlQ.2 ⟨_, mem_support_iff.mpr hqn, rfl⟩)
        (huQ.2 ⟨_, mem_support_iff.mpr hqn, rfl⟩)
      rw [toAdd_mul, toAdd_inv] at hb'
      by_cases hlt : toAdd c < lP + lQ
      · omega
      · have := hnot (not_lt.mp hlt); omega
    rw [hq, smul_zero, mul_zero]
  exact ⟨⟨⟨ofAdd (lP + lQ), mem_support_iff.mpr hl_ne, toAdd_ofAdd _⟩, fun k hk ↦ (hbound k hk).1⟩,
    ⟨⟨ofAdd (uP + uQ), mem_support_iff.mpr hu_ne, toAdd_ofAdd _⟩, fun k hk ↦ (hbound k hk).2⟩⟩

instance instNoZeroDivisorsLaurent :
    NoZeroDivisors (SkewMonoidAlgebra R (Multiplicative ℤ)) where
  eq_zero_or_eq_zero_of_mul_eq_zero {P Q} hPQ := by
    by_contra! h
    obtain ⟨hlP, huP⟩ := isLeast_csInf_and_isGreatest_csSup_support h.1
    obtain ⟨hlQ, huQ⟩ := isLeast_csInf_and_isGreatest_csSup_support h.2
    obtain ⟨hl, _⟩ := isLeast_add_and_isGreatest_add_support_mul hlP huP hlQ huQ
    have hmem := hl.1
    rw [hPQ] at hmem
    simp at hmem

/-- Support width is additive under multiplication of nonzero skew Laurent operators. -/
theorem supportWidth_mul {P Q : SkewMonoidAlgebra R (Multiplicative ℤ)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).supportWidth = P.supportWidth + Q.supportWidth := by
  obtain ⟨hlP, huP⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
  obtain ⟨hlQ, huQ⟩ := isLeast_csInf_and_isGreatest_csSup_support hQ
  obtain ⟨hl, hu⟩ := isLeast_add_and_isGreatest_add_support_mul hlP huP hlQ huQ
  rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu,
    supportWidth_eq_of_isLeast_of_isGreatest hlP huP,
    supportWidth_eq_of_isLeast_of_isGreatest hlQ huQ]
  have := hlP.2 huP.1
  have := hlQ.2 huQ.1
  omega

end NoZeroDivisors

section DivisionRing

variable {L : Type*} [DivisionRing L] [MulSemiringAction (Multiplicative ℤ) L]

local notation "D" => SkewMonoidAlgebra L (Multiplicative ℤ)

/-- Every nonzero Laurent monomial over a division ring is a unit. -/
theorem isUnit_single (a : Multiplicative ℤ) {c : L} (hc : c ≠ 0) :
    IsUnit (single a c : D) :=
  ⟨⟨single a c, single a⁻¹ (a⁻¹ • c⁻¹),
    by simp [single_mul_single, smul_smul, hc],
    by simp [single_mul_single, (smul_ne_zero_iff _).mpr hc]⟩, rfl⟩

/-- An operator over a division ring is a unit exactly when it is nonzero of support width zero. -/
theorem isUnit_iff_ne_zero_and_supportWidth_eq_zero {P : D} :
    IsUnit P ↔ P ≠ 0 ∧ P.supportWidth = 0 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hP, hw⟩ ↦ ?_⟩
  · subst P
    have hmul := supportWidth_mul u.ne_zero (u⁻¹).ne_zero
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, supportWidth_one] at hmul
    exact ⟨u.ne_zero, Nat.eq_zero_of_add_eq_zero_right hmul.symm⟩
  · obtain ⟨a, c, hc, rfl⟩ := (supportWidth_eq_zero_iff_exists_single hP).mp hw
    exact isUnit_single a hc

attribute [local instance] TauCeti.skewLaurentNatAction

/-- Every nonzero skew Laurent operator over a division ring is left-associate to a monic
skew polynomial of degree `P.supportWidth` with nonzero constant term. -/
theorem exists_unit_mul_eq_toLaurent_monic {P : D} (hP : P ≠ 0) :
    ∃ (u : Dˣ) (p : SkewPolynomial L), (u : D) * P = SkewPolynomial.toLaurent L p ∧
      p.coeff P.supportWidth = 1 ∧ (∀ j, P.supportWidth < j → p.coeff j = 0) ∧
      p.coeff 0 ≠ 0 := by
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
  set l := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
  set u₀ := sSup (toAdd '' (P.support : Set (Multiplicative ℤ)))
  have hlu : l ≤ u₀ := hl.2 hu.1
  have hl_ne : P.coeff (ofAdd l) ≠ 0 := by
    obtain ⟨a, ha, hae⟩ := hl.1
    rw [← hae, ofAdd_toAdd]
    exact mem_support_iff.mp ha
  have hu_ne : P.coeff (ofAdd u₀) ≠ 0 := by
    obtain ⟨a, ha, hae⟩ := hu.1
    rw [← hae, ofAdd_toAdd]
    exact mem_support_iff.mp ha
  set c : L := (ofAdd (-l) • P.coeff (ofAdd u₀))⁻¹
  have hc : c ≠ 0 := inv_ne_zero ((smul_ne_zero_iff _).mpr hu_ne)
  obtain ⟨u, huc⟩ := isUnit_single (ofAdd (-l)) hc
  have hneg : ∀ n : ℤ, n < 0 → ((u : D) * P).coeff (ofAdd n) = 0 := by
    intro n hn
    rw [huc, coeff_single_mul, ← ofAdd_neg, ← ofAdd_add, neg_neg]
    have hcoeff : P.coeff (ofAdd (l + n)) = 0 := by
      by_contra hpn
      have := hl.2 ⟨ofAdd (l + n), mem_support_iff.mpr hpn, toAdd_ofAdd _⟩
      omega
    rw [hcoeff, smul_zero, mul_zero]
  obtain ⟨p, hp⟩ := (SkewPolynomial.mem_range_toLaurent_iff ((u : D) * P)).mpr hneg
  have hcoeff_p (j : ℕ) : p.coeff j = c * ofAdd (-l) • P.coeff (ofAdd (l + j)) := by
    rw [← SkewPolynomial.coeff_toLaurent_natCast, hp, huc, coeff_single_mul,
      ← ofAdd_neg, ← ofAdd_add, neg_neg]
  refine ⟨u, p, hp.symm, ?_, ?_, ?_⟩
  · rw [hcoeff_p, supportWidth_eq_of_isLeast_of_isGreatest hl hu,
      Int.toNat_of_nonneg (sub_nonneg.mpr hlu), add_sub_cancel, inv_mul_cancel₀]
    exact (smul_ne_zero_iff _).mpr hu_ne
  · intro j hj
    rw [hcoeff_p]
    have hgt : u₀ < l + j := by
      rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu] at hj
      omega
    have hpz : P.coeff (ofAdd (l + j)) = 0 := by
      by_contra hpn
      have := hu.2 ⟨ofAdd (l + j), mem_support_iff.mpr hpn, toAdd_ofAdd _⟩
      omega
    rw [hpz, smul_zero, mul_zero]
  · rw [hcoeff_p, Nat.cast_zero, add_zero]
    exact mul_ne_zero hc ((smul_ne_zero_iff _).mpr hl_ne)

private theorem exists_eq_mul_add_nonneg_of_coeff_zero_ne_zero {P : D}
    (hP_neg : ∀ i : ℤ, i < 0 → P.coeff (ofAdd i) = 0) (hP₀ : P.coeff (ofAdd 0) ≠ 0) :
    ∀ (m : ℕ) (f : D), (∀ i : ℤ, i < -(m : ℤ) → f.coeff (ofAdd i) = 0) →
      ∃ q r : D, f = q * P + r ∧ ∀ i : ℤ, i < 0 → r.coeff (ofAdd i) = 0 := by
  intro m
  induction m with
  | zero => exact fun f hf ↦ ⟨0, f, by simp, fun i hi ↦ hf i (by simpa using hi)⟩
  | succ m ih =>
    intro f hf
    let k : ℤ := -((m + 1 : ℕ) : ℤ)
    let c : L := f.coeff (ofAdd k) * (ofAdd k • P.coeff (ofAdd 0))⁻¹
    let t : D := single (ofAdd k) c
    have hsub (i : ℤ) (hi : i < -(m : ℤ)) : (f - t * P).coeff (ofAdd i) = 0 := by
      rw [coeff_sub, Finsupp.sub_apply, coeff_single_mul, ← ofAdd_neg, ← ofAdd_add]
      by_cases hik : i = k
      · subst i
        have hk0 : -k + k = (0 : ℤ) := by omega
        rw [hk0, mul_assoc, inv_mul_cancel₀ ((smul_ne_zero_iff _).mpr hP₀), mul_one, sub_self]
      · have hlt : -k + i < 0 := by dsimp [k] at hik ⊢; omega
        rw [hf i (by dsimp [k] at hik ⊢; omega), hP_neg _ hlt, smul_zero, mul_zero, sub_zero]
    obtain ⟨q, r, hqr, hr⟩ := ih (f - t * P) hsub
    exact ⟨q + t, r, by rw [add_mul, add_right_comm, ← hqr, sub_add_cancel], hr⟩

/-- Two-sided left division by a monic skew polynomial with nonzero constant term reduces any
skew Laurent operator to a unique remainder supported in `[0, n)`. -/
theorem exists_eq_mul_add_of_monic_coeff_zero_ne_zero {P : D} {n : ℕ}
    (hmonic : P.coeff (ofAdd (n : ℤ)) = 1)
    (hP : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → P.coeff (ofAdd i) = 0)
    (hP₀ : P.coeff (ofAdd 0) ≠ 0) (f : D) :
    ∃ q r : D, f = q * P + r ∧ ∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → r.coeff (ofAdd i) = 0 := by
  obtain ⟨b, hb⟩ := (f.support.finite_toSet.image toAdd).bddBelow
  let m : ℕ := (-b).toNat
  have hfm (i : ℤ) (hi : i < -(m : ℤ)) : f.coeff (ofAdd i) = 0 := by
    by_contra hfn
    have := hb ⟨ofAdd i, mem_support_iff.mpr hfn, rfl⟩
    rw [toAdd_ofAdd] at this
    dsimp [m] at hi
    omega
  obtain ⟨q₁, r₁, h₁, hr₁⟩ := exists_eq_mul_add_nonneg_of_coeff_zero_ne_zero
    (fun i hi ↦ hP i (.inl hi)) hP₀ m f hfm
  obtain ⟨q₂, r₂, h₂, hr₂⟩ := exists_eq_mul_add_of_monic hmonic hP (b := 0) hr₁
  refine ⟨q₁ + q₂, r₂, ?_, fun i hi ↦ hr₂ i (by simpa using hi)⟩
  rw [add_mul, add_assoc, ← h₂, ← h₁]

/-- Over a division ring with an action of `ℤ`, the skew Laurent operator ring is a left
principal ideal ring. -/
instance instIsPrincipalIdealRingLaurent : IsPrincipalIdealRing D where
  principal I := by
    classical
    by_cases hbot : ∃ Q : D, Q ∈ I ∧ Q ≠ 0
    · let n := Nat.find (p := fun k ↦ ∃ Q ∈ I, Q ≠ 0 ∧ Q.supportWidth = k)
        (let ⟨Q, hQI, hQ0⟩ := hbot; ⟨Q.supportWidth, Q, hQI, hQ0, rfl⟩)
      obtain ⟨Q, hQI, hQ0, hQn⟩ := Nat.find_spec (p := fun k ↦ ∃ Q ∈ I, Q ≠ 0 ∧ Q.supportWidth = k)
        (let ⟨Q, hQI, hQ0⟩ := hbot; ⟨Q.supportWidth, Q, hQI, hQ0, rfl⟩)
      obtain ⟨u, p, hp, hmonic, hdeg, hp₀⟩ := exists_unit_mul_eq_toLaurent_monic hQ0
      have hP_mem : SkewPolynomial.toLaurent L p ∈ I := hp ▸ I.smul_mem (u : D) hQI
      have hP_monic : (SkewPolynomial.toLaurent L p).coeff (ofAdd (n : ℤ)) = 1 := by
        simpa [hQn] using hmonic
      have hP_win : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i →
          (SkewPolynomial.toLaurent L p).coeff (ofAdd i) = 0 := by
        rintro i (hi | hi)
        · exact SkewPolynomial.coeff_toLaurent_eq_zero_of_neg p hi
        · rw [SkewPolynomial.coeff_toLaurent_of_nonneg p (by omega)]
          exact hdeg _ (by omega)
      have hP₀ : (SkewPolynomial.toLaurent L p).coeff (ofAdd 0) ≠ 0 := by
        rw [← Nat.cast_zero (R := ℤ), SkewPolynomial.coeff_toLaurent_natCast]
        exact hp₀
      refine ⟨⟨Q, SetLike.ext fun f ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩⟩⟩
      · obtain ⟨q, r, hqr, hr⟩ := exists_eq_mul_add_of_monic_coeff_zero_ne_zero
          hP_monic hP_win hP₀ f
        have hrI : r ∈ I := by
          have := I.sub_mem hf (I.smul_mem q hP_mem)
          have hsub : f - q • SkewPolynomial.toLaurent L p = r := by
            rw [smul_eq_mul, hqr, add_sub_cancel_left]
          rwa [hsub] at this
        have hr0 : r = 0 := by
          by_contra hr_ne
          rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
          · exact hr_ne (ext fun a ↦ by
              simpa using hr a.toAdd (by rw [hn0, Nat.cast_zero]; exact lt_or_ge _ 0))
          · exact Nat.find_min _ (supportWidth_lt_of_window_zero hn_pos hr) ⟨r, hrI, hr_ne, rfl⟩
        rw [hr0, add_zero] at hqr
        rw [Submodule.mem_span_singleton]
        refine ⟨q * (u : D), ?_⟩
        rw [smul_eq_mul, mul_assoc, hp, hqr]
      · rw [Submodule.mem_span_singleton] at hf
        obtain ⟨q, rfl⟩ := hf
        exact I.smul_mem q hQI
    · push Not at hbot
      refine ⟨⟨0, SetLike.ext fun f ↦ ?_⟩⟩
      simp only [Submodule.mem_span_singleton, smul_zero, exists_const]
      exact ⟨fun hf ↦ (hbot f hf).symm, fun hf ↦ hf ▸ I.zero_mem⟩

end DivisionRing

end SkewMonoidAlgebra
