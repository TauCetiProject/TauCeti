/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.CyclicQuotient
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
import TauCeti.Analysis.Convex.Sequence.Rationality

/-!
# Newton slope multisets of skew Laurent operators

Over an arbitrary valued ring, shifting an operator so its first nonzero exponent is zero
produces a polynomial. Its multiset of geometric slopes defines `SkewMonoidAlgebra.newtonSlopes`.

* `SkewMonoidAlgebra.count_newtonSlopes` identifies the count of each slope with its Newton face
  multiplicity.
* `SkewMonoidAlgebra.exists_rat_eq_and_den_dvd_of_mem_newtonSlopes` gives rational slopes when
  all finite coefficient valuations are integers.
* `SkewMonoidAlgebra.card_newtonSlopes` gives the support width when only zero has infinite
  valuation. Under the same hypothesis, `SkewMonoidAlgebra.sum_newtonSlopes` gives the difference
  of the extreme coefficient valuations.
* `SkewMonoidAlgebra.newtonSlopes_eq_map_mul_of_valuation_coeff_eq` scales the slopes when all
  coefficient valuations are scaled by a positive factor.
* `SkewMonoidAlgebra.newtonSlopes_invReverse` negates the slopes under exponent reversal with the
  inverse coefficient action.
* `SkewMonoidAlgebra.newtonSlopes_eq_zero_of_isUnit` gives an empty slope multiset for units over
  a ring without zero divisors.
* `SkewMonoidAlgebra.newtonSlopes_mul_of_exists_ne_top` adds the slope multisets when each factor
  has a coefficient of finite valuation and the coefficient action preserves the valuation.
* `SkewMonoidAlgebra.newtonSlopes_mul_left_of_isUnit` and
  `SkewMonoidAlgebra.newtonSlopes_mul_right_of_isUnit` show that multiplying by a unit preserves
  the slope multiset when the coefficient action preserves the valuation.
* `SkewMonoidAlgebra.newtonSlopes_eq_of_quotient_equiv` gives equal slope multisets for isomorphic
  cyclic left modules over the skew Laurent algebra of a division ring with a
  valuation-preserving coefficient action.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1.
-/

public section

open Multiplicative TauCeti

namespace SkewMonoidAlgebra

variable {K : Type*} [Ring K]

private noncomputable def shiftToPolynomialAt (b : ℤ)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) : Polynomial K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain
    (fun i : ℕ ↦ ofAdd (b + i)) P.coeff
    (Function.Injective.injOn fun _ _ h ↦ by simpa using h))

private theorem coeff_shiftToPolynomialAt (b : ℤ)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℕ) :
    (shiftToPolynomialAt b P).coeff n = P.coeff (ofAdd (b + n)) := by
  rw [shiftToPolynomialAt, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.comapDomain_apply]

private noncomputable def shiftToPolynomial (P : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    Polynomial K :=
  shiftToPolynomialAt (sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))) P

private theorem coeff_shiftToPolynomial (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (n : ℕ) :
    (shiftToPolynomial P).coeff n =
      P.coeff (ofAdd (sInf (toAdd '' (P.support : Set (Multiplicative ℤ))) + n)) :=
  coeff_shiftToPolynomialAt _ P n

private theorem newtonPolygon_shiftToPolynomial_eq_top_iff
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)} :
    (shiftToPolynomial P).newtonPolygon v = ⊤ ↔ ∀ i, v (P.coeff i) = ⊤ := by
  rw [Polynomial.newtonPolygon_eq_top_iff]
  refine ⟨fun h i ↦ ?_, fun h m ↦ by rw [coeff_shiftToPolynomial]; exact h _⟩
  obtain ⟨i, rfl⟩ := ofAdd.surjective i
  by_cases hi : i < sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
  · rw [coeff_eq_zero_of_lt_csInf_or_csSup_lt (.inl hi), v.map_zero]
  · have hm := h (i - sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))).toNat
    rwa [coeff_shiftToPolynomial, Int.toNat_of_nonneg (by omega), add_sub_cancel] at hm

private theorem intSupportingValue_shiftToPolynomial (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ +
        ((σ * sInf (toAdd '' (P.support : Set (Multiplicative ℤ))) : ℝ) : EReal) =
      supportingValue (fun m : ℕ ↦ v ((shiftToPolynomial P).coeff m)) σ := by
  set l := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
  have hql : ∀ n : ℤ, v (P.coeff (ofAdd (n + l))) =
      Function.extend ((↑) : ℕ → ℤ) (fun m : ℕ ↦ v ((shiftToPolynomial P).coeff m)) ⊤ n := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · rw [Function.extend_natCast_of_neg _ _ hn, Pi.top_apply,
        coeff_eq_zero_of_lt_csInf_or_csSup_lt (.inl (by omega)), v.map_zero]
    · lift n to ℕ using hn
      rw [Nat.cast_injective.extend_apply, coeff_shiftToPolynomial, add_comm]
  rw [← intSupportingValue_comp_add_right _ l σ, funext hql, intSupportingValue_extend]

private theorem mem_newtonFace_iff_exists_mem_supportingFace
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)} {σ c : ℝ}
    (hP : P ≠ 0) (hc : IsSupportingLine (fun m ↦ v ((shiftToPolynomial P).coeff m)) σ c)
    {m₀ : ℕ} (hm₀ : m₀ ∈ supportingFace (fun m ↦ v ((shiftToPolynomial P).coeff m)) σ c)
    {n : ℤ} :
    n ∈ P.newtonFace v σ ↔
      ∃ m : ℕ, m ∈ supportingFace (fun k ↦ v ((shiftToPolynomial P).coeff k)) σ c ∧
        n = sInf (toAdd '' (P.support : Set (Multiplicative ℤ))) + m := by
  set l := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
  have hP_sup : intSupportingValue (fun k ↦ v (P.coeff (ofAdd k))) σ =
      ((c - σ * l : ℝ) : EReal) := by
    have hc_sup : supportingValue (fun m : ℕ ↦ v ((shiftToPolynomial P).coeff m)) σ = c :=
      supportingValue_eq_coe_of_mem_supportingFace hc hm₀
    rw [EReal.coe_sub, ← hc_sup, ← intSupportingValue_shiftToPolynomial P v σ,
      EReal.add_sub_cancel_right]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · have hn_ge : l ≤ n := (isLeast_csInf_and_isGreatest_csSup_support hP).1.2
      (mem_toAdd_image_support_iff.mpr (coeff_ne_zero_of_mem_newtonFace hn))
    rw [mem_newtonFace_iff_of_intSupportingValue_eq hP_sup] at hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = l + m := ⟨(n - l).toNat, by omega⟩
    refine ⟨m, mem_supportingFace.mpr ?_, rfl⟩
    rw [coeff_shiftToPolynomial, hn, WithTop.coe_eq_coe]
    push_cast
    ring
  · rintro ⟨m, hm, rfl⟩
    have hline : c - σ * l + σ * ((l + m : ℤ) : ℝ) = c + σ * m := by push_cast; ring
    rw [mem_newtonFace_iff_of_intSupportingValue_eq hP_sup, hline, ← coeff_shiftToPolynomial]
    exact mem_supportingFace.mp hm

private theorem shiftToPolynomial_zero :
    shiftToPolynomial (0 : SkewMonoidAlgebra K (Multiplicative ℤ)) = 0 := by
  ext n
  simp [coeff_shiftToPolynomial]

private theorem coeff_zero_shiftToPolynomial_ne_zero {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hP : P ≠ 0) : (shiftToPolynomial P).coeff 0 ≠ 0 := by
  rw [coeff_shiftToPolynomial, Nat.cast_zero, add_zero]
  exact mem_toAdd_image_support_iff.mp (isLeast_csInf_and_isGreatest_csSup_support hP).1.1

private theorem natTrailingDegree_shiftToPolynomial {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hP : P ≠ 0) : (shiftToPolynomial P).natTrailingDegree = 0 :=
  Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    (by rw [Polynomial.constantCoeff_apply]; exact coeff_zero_shiftToPolynomial_ne_zero hP)

private theorem natDegree_shiftToPolynomial {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hP : P ≠ 0) : (shiftToPolynomial P).natDegree = P.supportWidth := by
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
  have hle := hl.2 hu.1
  rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu]
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) ?_
  · rw [coeff_shiftToPolynomial]
    exact coeff_eq_zero_of_lt_csInf_or_csSup_lt (.inr (by omega))
  · rw [coeff_shiftToPolynomial, Int.toNat_of_nonneg (sub_nonneg.mpr hle), add_sub_cancel]
    exact mem_toAdd_image_support_iff.mp hu.1

/-- The multiset of geometric Newton slopes of a skew Laurent operator, counted with multiplicity.
For the module slope convention, negate this multiset. -/
noncomputable def newtonSlopes (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) : Multiset ℝ :=
  (shiftToPolynomial P).newtonSlopes v

/-- The Newton slope multiset is empty if all coefficients have infinite valuation. -/
theorem newtonSlopes_eq_zero_of_forall_eq_top
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    (h : ∀ i, v (P.coeff i) = ⊤) : P.newtonSlopes v = 0 := by
  rw [newtonSlopes, Polynomial.newtonSlopes_congr
    ((newtonPolygon_shiftToPolynomial_eq_top_iff.mpr h).trans
      (Polynomial.newtonPolygon_zero (R := K) (v := v)).symm),
    Polynomial.newtonSlopes_zero]

/-- If the coefficients of a polynomial `p` are those of `P` shifted from an index `l` below
the support of `P` to zero, then `P` and `p` have the same Newton slopes. -/
theorem newtonSlopes_eq_polynomial_newtonSlopes
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {p : Polynomial K} {l : ℤ}
    (hl : ∀ i : ℤ, i < l → P.coeff (ofAdd i) = 0)
    (hp : ∀ m : ℕ, p.coeff m = P.coeff (ofAdd (l + m))) (v : AddValuation K (WithTop ℝ)) :
    P.newtonSlopes v = p.newtonSlopes v := by
  by_cases hP : P = 0
  · subst hP
    have hp0 : p = 0 := by ext m; simp [hp]
    simp [hp0, newtonSlopes, shiftToPolynomial_zero]
  have hl₀ := (isLeast_csInf_and_isGreatest_csSup_support hP).1
  set l₀ := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
  have hll₀ : l ≤ l₀ := by
    by_contra! hlt
    exact mem_toAdd_image_support_iff.mp hl₀.1 (hl l₀ hlt)
  have hpoly : p = Polynomial.X ^ (l₀ - l).toNat * shiftToPolynomial P := by
    ext n
    rw [hp, Polynomial.coeff_X_pow_mul']
    split_ifs with hn
    · rw [coeff_shiftToPolynomial]
      congr 2
      omega
    · exact coeff_eq_zero_of_lt_csInf_or_csSup_lt (.inl (by omega))
  rw [hpoly, Polynomial.newtonSlopes_X_pow_mul, newtonSlopes]

/-- The zero operator has no Newton slopes. -/
@[simp]
theorem newtonSlopes_zero (v : AddValuation K (WithTop ℝ)) :
    (0 : SkewMonoidAlgebra K (Multiplicative ℤ)).newtonSlopes v = 0 := by
  simp [newtonSlopes, shiftToPolynomial_zero]

/-- The multiplicity of each slope in `newtonSlopes` equals `newtonSlopeMultiplicity`. -/
@[simp]
theorem count_newtonSlopes (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (P.newtonSlopes v).count σ = P.newtonSlopeMultiplicity v σ := by
  set q := shiftToPolynomial P
  by_cases hq : q.newtonPolygon v = ⊤
  · have htop := newtonPolygon_shiftToPolynomial_eq_top_iff.mp hq
    rw [newtonSlopes_eq_zero_of_forall_eq_top htop,
      newtonSlopeMultiplicity_eq_zero_of_forall_eq_top htop, Multiset.count_zero]
  · have hP : P ≠ 0 := by
      rintro rfl
      exact hq (by simp [q, shiftToPolynomial_zero, Polynomial.newtonPolygon_zero])
    obtain ⟨lq, uq, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hq σ
    obtain ⟨c, hc, hlq, huq⟩ :=
      IsLowerConvexEnvelope.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace
        (q.isLowerConvexEnvelope_newtonPolygon v) hf
    have hmem {n : ℤ} := mem_newtonFace_iff_exists_mem_supportingFace hP hc hlq.1 (n := n)
    rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest
        ⟨hmem.mpr ⟨lq, hlq.1, rfl⟩,
          fun n hn ↦ by obtain ⟨m, hm, rfl⟩ := hmem.mp hn; have := hlq.2 hm; omega⟩
        ⟨hmem.mpr ⟨uq, huq.1, rfl⟩,
          fun n hn ↦ by obtain ⟨m, hm, rfl⟩ := hmem.mp hn; have := huq.2 hm; omega⟩,
      newtonSlopes, Polynomial.count_newtonSlopes_of_isFiniteFace hf]
    have := hf.left_le_right
    omega

/-- A real number is a Newton slope exactly when its multiplicity is positive. -/
@[simp]
theorem mem_newtonSlopes {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {σ : ℝ} :
    σ ∈ P.newtonSlopes v ↔ 0 < P.newtonSlopeMultiplicity v σ := by
  rw [← count_newtonSlopes, Multiset.count_pos]

/-- A Laurent monomial has no Newton slopes. -/
@[simp]
theorem newtonSlopes_single (v : AddValuation K (WithTop ℝ)) (a : Multiplicative ℤ) (x : K) :
    (single a x).newtonSlopes v = 0 :=
  Multiset.ext.mpr fun σ ↦ by simp

/-- The identity operator has no Newton slopes. -/
@[simp]
theorem newtonSlopes_one (v : AddValuation K (WithTop ℝ)) :
    (1 : SkewMonoidAlgebra K (Multiplicative ℤ)).newtonSlopes v = 0 := by
  rw [one_def, newtonSlopes_single]

/-- A unit has no Newton slopes. -/
@[simp]
theorem newtonSlopes_eq_zero_of_isUnit [NoZeroDivisors K]
    [MulSemiringAction (Multiplicative ℤ) K] {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} (hP : IsUnit P) : P.newtonSlopes v = 0 :=
  Multiset.ext.mpr fun σ ↦ by simp [newtonSlopeMultiplicity_eq_zero_of_isUnit_of_noZeroDivisors hP]

/-- If every finite coefficient valuation of a skew Laurent operator is an integer, every Newton
slope is rational with denominator dividing its multiplicity. -/
theorem exists_rat_eq_and_den_dvd_of_mem_newtonSlopes {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)}
    (hint : ∀ i : ℤ, v (P.coeff (ofAdd i)) ≠ ⊤ →
      ∃ z : ℤ, v (P.coeff (ofAdd i)) = ((z : ℝ) : WithTop ℝ))
    {σ : ℝ} (hσ : σ ∈ P.newtonSlopes v) :
    ∃ q : ℚ, (q : ℝ) = σ ∧ q.den ∣ P.newtonSlopeMultiplicity v σ := by
  set q := shiftToPolynomial P
  have hq_ne : q.newtonPolygon v ≠ ⊤ := by
    intro htop
    rw [newtonSlopes_eq_zero_of_forall_eq_top
      (newtonPolygon_shiftToPolynomial_eq_top_iff.mp htop)] at hσ
    simp at hσ
  obtain ⟨lq, uq, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hq_ne σ
  have hpos : 0 < (P.newtonSlopes v).count σ := Multiset.count_pos.mpr hσ
  rw [newtonSlopes, Polynomial.count_newtonSlopes_of_isFiniteFace hf] at hpos
  have hrat := (q.isLowerConvexEnvelope_newtonPolygon v).exists_rat_eq_and_den_dvd_of_isFiniteFace
    (fun n hn ↦ by
      rw [coeff_shiftToPolynomial] at hn ⊢
      exact hint _ hn) hf (by omega)
  rwa [← count_newtonSlopes, newtonSlopes, Polynomial.count_newtonSlopes_of_isFiniteFace hf]

/-- If the coefficient heights of `P'` are those of `P` multiplied by a positive real factor
`r`, every Newton slope of `P'` is the corresponding slope of `P` multiplied by `r`. -/
theorem newtonSlopes_eq_map_mul_of_valuation_coeff_eq {K' : Type*} [Ring K']
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {P' : SkewMonoidAlgebra K' (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {w : AddValuation K' (WithTop ℝ)} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, w (P'.coeff i) = (v (P.coeff i)).map (r * ·)) :
    P'.newtonSlopes w = (P.newtonSlopes v).map (r * ·) := by
  set b := min (sInf (toAdd '' (P.support : Set (Multiplicative ℤ))))
    (sInf (toAdd '' (P'.support : Set (Multiplicative ℤ))))
  rw [newtonSlopes_eq_polynomial_newtonSlopes (p := shiftToPolynomialAt b P)
      (fun i hi ↦ coeff_eq_zero_of_lt_csInf_or_csSup_lt
        (.inl (lt_of_lt_of_le hi (min_le_left _ _))))
      (coeff_shiftToPolynomialAt b P) v,
    newtonSlopes_eq_polynomial_newtonSlopes (p := shiftToPolynomialAt b P')
      (fun i hi ↦ coeff_eq_zero_of_lt_csInf_or_csSup_lt
        (.inl (lt_of_lt_of_le hi (min_le_right _ _))))
      (coeff_shiftToPolynomialAt b P') w]
  exact Polynomial.newtonSlopes_eq_map_mul_of_valuation_coeff_eq _ v hr fun n ↦ by
    rw [coeff_shiftToPolynomialAt, coeff_shiftToPolynomialAt, h]

/-- Reversing exponents, under the inverse coefficient action, negates the Newton slope multiset
of a skew Laurent operator. -/
theorem newtonSlopes_invReverse [MulSemiringAction (Multiplicative ℤ) K]
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (v : AddValuation K (WithTop ℝ)) :
    (invReverse K P).newtonSlopes v = (P.newtonSlopes v).map Neg.neg := by
  refine Multiset.ext.mpr fun σ ↦ ?_
  rw [count_newtonSlopes, newtonSlopeMultiplicity_invReverse]
  simpa only [neg_neg, count_newtonSlopes] using
    (Multiset.count_map_eq_count' Neg.neg (P.newtonSlopes v) neg_injective (-σ)).symm

section RingMul

variable [MulSemiringAction (Multiplicative ℤ) K]
  {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
  {v : AddValuation K (WithTop ℝ)}
  (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)

include hv in
/-- The Newton slopes of a product of skew Laurent operators whose coefficients do not all have
infinite valuation are the multiset sum of their Newton slopes when the coefficient action
preserves the valuation. -/
theorem newtonSlopes_mul_of_exists_ne_top (hP : ∃ i, v (P.coeff i) ≠ ⊤)
    (hQ : ∃ i, v (Q.coeff i) ≠ ⊤) :
    (P * Q).newtonSlopes v = P.newtonSlopes v + Q.newtonSlopes v :=
  Multiset.ext.mpr fun σ ↦ by
    simp only [count_newtonSlopes, Multiset.count_add,
      newtonSlopeMultiplicity_mul_of_exists_ne_top hv hP hQ]

include hv in
/-- Left multiplication by a unit preserves the Newton slope multiset when the coefficient action
preserves the valuation. -/
theorem newtonSlopes_mul_left_of_isUnit (hP : IsUnit P) :
    (P * Q).newtonSlopes v = Q.newtonSlopes v :=
  Multiset.ext.mpr fun σ ↦ by
    simp only [count_newtonSlopes, newtonSlopeMultiplicity_mul_left_of_isUnit hv hP]

include hv in
/-- Right multiplication by a unit preserves the Newton slope multiset when the coefficient
action preserves the valuation. -/
theorem newtonSlopes_mul_right_of_isUnit (hQ : IsUnit Q) :
    (P * Q).newtonSlopes v = P.newtonSlopes v :=
  Multiset.ext.mpr fun σ ↦ by
    simp only [count_newtonSlopes, newtonSlopeMultiplicity_mul_right_of_isUnit hv hQ]

end RingMul

/-- If only zero has infinite valuation, the number of Newton slopes of a skew Laurent operator
equals its support width. -/
theorem card_newtonSlopes (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (hv : ∀ x, v x = ⊤ → x = 0) :
    (P.newtonSlopes v).card = P.supportWidth := by
  by_cases hP : P = 0
  · simp [hP]
  rw [newtonSlopes, Polynomial.card_newtonSlopes _ v hv,
    natDegree_shiftToPolynomial hP, natTrailingDegree_shiftToPolynomial hP, Nat.sub_zero]

/-- If only zero has infinite valuation, the sum of the Newton slopes of a skew Laurent operator
is the valuation difference between its highest and lowest nonzero coefficients (zero for the
zero operator). -/
theorem sum_newtonSlopes (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (hv : ∀ x, v x = ⊤ → x = 0) :
    (P.newtonSlopes v).sum =
      (v (P.coeff (ofAdd (sSup (toAdd '' (P.support : Set (Multiplicative ℤ))))))).untop₀ -
        (v (P.coeff (ofAdd (sInf (toAdd '' (P.support : Set (Multiplicative ℤ))))))).untop₀ := by
  by_cases hP : P = 0
  · simp [hP]
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
  have hadd : sInf (toAdd '' (P.support : Set (Multiplicative ℤ))) + P.supportWidth =
      sSup (toAdd '' (P.support : Set (Multiplicative ℤ))) := by
    have := hl.2 hu.1
    rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu]
    omega
  rw [newtonSlopes, Polynomial.sum_newtonSlopes _ v hv]
  simp [Polynomial.leadingCoeff, Polynomial.trailingCoeff, natDegree_shiftToPolynomial hP,
    natTrailingDegree_shiftToPolynomial hP, coeff_shiftToPolynomial, hadd]

section DivisionRingSlopes

variable {L : Type*} [DivisionRing L]

section MulAndQuotient

variable [MulSemiringAction (Multiplicative ℤ) L]
  {P Q : SkewMonoidAlgebra L (Multiplicative ℤ)}
  {v : AddValuation L (WithTop ℝ)}
  (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x)

include hv in
/-- The Newton slopes of a product of nonzero skew Laurent operators are the multiset sum of
their Newton slopes when the coefficient action preserves the valuation. -/
theorem newtonSlopes_mul (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).newtonSlopes v = P.newtonSlopes v + Q.newtonSlopes v :=
  Multiset.ext.mpr fun σ ↦ by
    simp only [count_newtonSlopes, Multiset.count_add, newtonSlopeMultiplicity_mul hv hP hQ]

local notation "D" => SkewMonoidAlgebra L (Multiplicative ℤ)

include hv in
private theorem newtonSlopes_eq_of_quotient_equiv_aux :
    ∀ n : ℕ, ∀ {P Q : D}, P ≠ 0 → Q ≠ 0 → Q.supportWidth = n →
      ((D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) →
      P.newtonSlopes v = Q.newtonSlopes v := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Q hP hQ hQn e
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hQu := isUnit_iff_ne_zero_and_supportWidth_eq_zero.mpr ⟨hQ, hQn⟩
      have := Submodule.subsingleton_quotient_span_singleton_of_isUnit hQu
      have hPu := Submodule.subsingleton_quotient_span_singleton_iff.mp e.toEquiv.subsingleton
      simp [hQu, hPu]
    · obtain ⟨u, A, B, hA0, hB0, hAn, hPQ, ⟨heBA⟩⟩ :=
        exists_mul_eq_and_supportWidth_lt (hQn ▸ hn) e
      have hBA := ih A.supportWidth (hQn ▸ hAn) hB0 hA0 rfl heBA
      have hmul : P.newtonSlopes v + A.newtonSlopes v = A.newtonSlopes v + Q.newtonSlopes v := by
        calc P.newtonSlopes v + A.newtonSlopes v
            = (P * A).newtonSlopes v := (newtonSlopes_mul hv hP hA0).symm
          _ = (B * ((u : D) * Q)).newtonSlopes v := congrArg (·.newtonSlopes v) hPQ
          _ = B.newtonSlopes v + ((u : D) * Q).newtonSlopes v :=
            newtonSlopes_mul hv hB0 (mul_ne_zero u.ne_zero hQ)
          _ = A.newtonSlopes v + Q.newtonSlopes v := by
            rw [hBA, newtonSlopes_mul_left_of_isUnit hv u.isUnit]
      exact add_right_cancel (hmul.trans (add_comm _ _))

include hv in
/-- Isomorphic cyclic skew Laurent modules `D ⧸ D P` and `D ⧸ D Q` have the same Newton slopes
when the coefficient action preserves the valuation. -/
theorem newtonSlopes_eq_of_quotient_equiv {P Q : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) :
    P.newtonSlopes v = Q.newtonSlopes v := by
  by_cases hP : P = 0
  · subst hP
    rw [Submodule.eq_zero_of_quotient_span_zero_equiv e]
  by_cases hQ : Q = 0
  · subst hQ
    exact absurd (Submodule.eq_zero_of_quotient_span_zero_equiv e.symm) hP
  exact newtonSlopes_eq_of_quotient_equiv_aux hv Q.supportWidth hP hQ rfl e

include hv in
/-- Isomorphic cyclic skew Laurent modules `D ⧸ D P` and `D ⧸ D Q` have the same Newton slope
multiplicities when the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_eq_of_quotient_equiv {P Q : D}
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  rw [← count_newtonSlopes, ← count_newtonSlopes, newtonSlopes_eq_of_quotient_equiv hv e]

end MulAndQuotient

end DivisionRingSlopes

end SkewMonoidAlgebra
