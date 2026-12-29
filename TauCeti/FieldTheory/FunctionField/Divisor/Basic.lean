/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Order
public import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Divisors of an algebraic function field

A divisor of `F / k` is a finite integer combination of its normalized places.  The underlying
free abelian group, its coefficientwise order, effectivity, and its positive/negative part
decomposition are supplied by `TauCeti.AlgebraicGeometry.WeilDivisor`; this file specializes that
API rather than constructing a second formal-divisor theory.

The degree of a function-field divisor is the weighted degree

`\sum_P D(P) [F_P : k]`.

The residue degrees are finite and positive when `F / k` is an algebraic function field.  Thus
degree is nonnegative on effective divisors, and is positive on every nonzero effective divisor.
The weights cannot be omitted over a general constant field: this file identifies the weighted
degree with the unweighted coefficient sum only when every place is rational, in particular over
an algebraically closed constant field.

This is the divisor carrier and degree portion of Stichtenoth, *Algebraic Function Fields and
Codes*, 2nd ed., Definition 1.4.1.  Principal divisors and the product formula follow after the
finiteness of zeros and poles.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- A divisor of `F / k` is a finite formal integer combination of its normalized places. -/
abbrev Divisor :=
  WeilDivisor (Place k F)

namespace Divisor

variable {k F}

/-- The degree of a function-field divisor, weighted by the degrees of its residue fields. -/
noncomputable def degree : Divisor k F →+ ℤ :=
  WeilDivisor.weightedDegree fun P => P.degree

/-- The degree is the finite sum of each coefficient times the corresponding residue degree. -/
lemma degree_apply (D : Divisor k F) :
    degree D = D.sum fun P n => n * P.degree := by
  simpa only [degree] using
    WeilDivisor.weightedDegree_apply (fun P : Place k F => (P.degree : ℤ)) D

/-- The degree of a function-field divisor is the formal weighted degree against the residue
degrees; this is the bridge to the weight-generic `TauCeti.AlgebraicGeometry.WeilDivisor` API. -/
lemma degree_eq_weightedDegree (D : Divisor k F) :
    degree D = WeilDivisor.weightedDegree (fun P : Place k F => (P.degree : ℤ)) D := by
  simp only [degree]

/-- The degree-zero divisors are the weighted-degree-zero divisors for the residue-degree
weights.  This is the bridge from the degree kernel to the weight-generic `WeilDivisor` API,
and in particular to `Pic⁰`. -/
theorem ker_degree_eq_weightedDegreeZeroSubgroup :
    (degree (k := k) (F := F)).ker =
      WeilDivisor.weightedDegreeZeroSubgroup (fun P : Place k F => (P.degree : ℤ)) := by
  ext D
  rw [AddMonoidHom.mem_ker, WeilDivisor.mem_weightedDegreeZeroSubgroup, ← degree_eq_weightedDegree]

/-- The support-indexed form of the degree sum. -/
lemma degree_eq_sum_support (D : Divisor k F) :
    degree D = ∑ P ∈ D.support, D P * P.degree := by
  rw [degree_apply, Finsupp.sum]

/-- The degree is `Σ_P D(P) deg(P)`, the sum over all places, of which only the finitely many in
the support of `D` contribute. -/
lemma degree_eq_finsum (D : Divisor k F) :
    degree D = ∑ᶠ P : Place k F, D.coeff P * P.degree := by
  rw [degree_eq_sum_support, finsum_eq_sum_of_support_subset (s := D.support) _
    fun P hP ↦ Finset.mem_coe.2 (Finsupp.mem_support_iff.2 ?_)]
  · simp only [WeilDivisor.coeff_eq_apply]
  · simpa only [WeilDivisor.coeff_eq_apply] using left_ne_zero_of_mul (Function.mem_support.1 hP)

/-- **A divisor of rational places with coefficients one has degree the size of its support**: if
every place in the support of `D` has coefficient `1` and degree `1`, each contributes `1` to the
degree sum. -/
lemma degree_eq_card_support {D : Divisor k F}
    (h : ∀ P ∈ D.support, D.coeff P = 1 ∧ P.degree = 1) : degree D = D.support.card := by
  rw [degree_eq_sum_support, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  obtain ⟨h1, h2⟩ := h P hP
  rw [← WeilDivisor.coeff_eq_apply, h1, h2]
  simp

@[simp]
lemma degree_zero : degree (0 : Divisor k F) = 0 :=
  map_zero degree

@[simp]
lemma degree_add (D E : Divisor k F) : degree (D + E) = degree D + degree E :=
  map_add degree D E

@[simp]
lemma degree_neg (D : Divisor k F) : degree (-D) = -degree D :=
  map_neg degree D

@[simp]
lemma degree_sub (D E : Divisor k F) : degree (D - E) = degree D - degree E :=
  map_sub degree D E

@[simp]
lemma degree_zsmul (n : ℤ) (D : Divisor k F) : degree (n • D) = n * degree D := by
  simpa only [smul_eq_mul] using map_zsmul degree n D

/-- A place viewed as a prime divisor has degree equal to its residue degree. -/
@[simp]
lemma degree_ofPoint (P : Place k F) : degree (WeilDivisor.ofPoint P) = P.degree := by
  simpa only [degree] using
    WeilDivisor.weightedDegree_ofPoint (fun Q : Place k F => (Q.degree : ℤ)) P

/-- The degree of a divisor supported at one place. -/
@[simp]
lemma degree_single (P : Place k F) (n : ℤ) :
    degree (Finsupp.single P n) = n * P.degree := by
  rw [WeilDivisor.single_eq_zsmul_ofPoint, degree_zsmul, degree_ofPoint]

/-- The image of the degree map is the subgroup of `ℤ` generated by all residue degrees. -/
lemma degree_range :
    (degree : Divisor k F →+ ℤ).range =
      AddSubgroup.closure (Set.range fun P : Place k F => (P.degree : ℤ)) := by
  simpa only [degree] using
    WeilDivisor.weightedDegree_range (fun P : Place k F => (P.degree : ℤ))

/-- A rational place makes the divisor degree map surjective. -/
lemma degree_surjective_of_degree_eq_one (P : Place k F) (hP : P.degree = 1) :
    Function.Surjective (degree : Divisor k F →+ ℤ) := by
  intro n
  refine ⟨n • WeilDivisor.ofPoint P, ?_⟩
  simp [hP]

/-- A rational place makes the image of the divisor degree map all of `ℤ`. -/
lemma degree_range_eq_top_of_degree_eq_one (P : Place k F) (hP : P.degree = 1) :
    (degree : Divisor k F →+ ℤ).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr
    (degree_surjective_of_degree_eq_one (k := k) (F := F) P hP)

/-- The degree of an effective divisor is nonnegative.  This does not need a function-field
hypothesis, since `finrank` is always a natural number even before its finiteness is known. -/
lemma degree_nonneg {D : Divisor k F} (hD : 0 ≤ D) : 0 ≤ degree D := by
  simpa only [degree] using
    WeilDivisor.weightedDegree_nonneg (fun P _ => Int.natCast_nonneg P.degree) hD

/-- Residue-degree weighting is monotone for the coefficientwise order on divisors. -/
lemma degree_le_of_le {D E : Divisor k F} (hDE : D ≤ E) : degree D ≤ degree E := by
  simpa only [degree] using WeilDivisor.weightedDegree_le_of_le
    (fun P : Place k F => Int.natCast_nonneg P.degree) hDE

/-- Bundled monotonicity of the function-field divisor degree. -/
lemma monotone_degree : Monotone (degree : Divisor k F → ℤ) :=
  fun _ _ => degree_le_of_le (k := k) (F := F)

private lemma degree_pos_of_isFunctionField (hF : IsFunctionField k F) (P : Place k F) :
    0 < (P.degree : ℤ) := by
  exact_mod_cast P.one_le_degree_of_isFunctionField hF

/-- A nonzero effective divisor of a function field has positive degree. -/
lemma degree_pos (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D) (hD0 : D ≠ 0) :
    0 < degree D := by
  simpa only [degree] using
    WeilDivisor.weightedDegree_pos_of_pos (fun P _ => degree_pos_of_isFunctionField hF P) hD hD0

/-- An effective divisor of a function field has degree zero exactly when it is zero. -/
lemma degree_eq_zero_iff (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D) :
    degree D = 0 ↔ D = 0 := by
  simpa only [degree] using
    WeilDivisor.weightedDegree_eq_zero_iff_of_pos (degree_pos_of_isFunctionField hF) hD

/-- The contribution of one place to the degree of an effective divisor is at most the whole
degree, every other contribution being nonnegative. -/
private lemma coeff_mul_degree_le_degree {D : Divisor k F} (hD : 0 ≤ D) (P : Place k F) :
    D.coeff P * P.degree ≤ degree D := by
  rcases eq_or_ne (D.coeff P) 0 with h | h
  · rw [h, zero_mul]
    exact degree_nonneg hD
  rw [degree_eq_sum_support]
  exact Finset.single_le_sum
    (fun Q _ ↦ mul_nonneg (WeilDivisor.coeff_le_coeff hD Q) (Int.natCast_nonneg _))
    (WeilDivisor.mem_support_iff.mpr h)

/-- A place carrying a nonzero coefficient in an effective divisor has degree at most the degree
of that divisor. -/
lemma degree_le_degree_of_coeff_ne_zero {D : Divisor k F} (hD : 0 ≤ D) {P : Place k F}
    (hP : D.coeff P ≠ 0) : (P.degree : ℤ) ≤ degree D := by
  have hone : 1 ≤ D.coeff P := lt_of_le_of_ne (WeilDivisor.coeff_le_coeff hD P) (Ne.symm hP)
  calc (P.degree : ℤ) = 1 * P.degree := (one_mul _).symm
    _ ≤ D.coeff P * P.degree := mul_le_mul_of_nonneg_right hone (Int.natCast_nonneg _)
    _ ≤ degree D := coeff_mul_degree_le_degree hD P

/-- An effective divisor of a function field is supported at no more places than its degree,
each place of its support contributing at least one to the degree. -/
lemma card_support_le_degree (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D) :
    (D.support.card : ℤ) ≤ degree D := by
  rw [degree_eq_sum_support, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun P hP ↦ ?_
  have hcoeff : 1 ≤ D.coeff P := lt_of_le_of_ne (WeilDivisor.coeff_le_coeff hD P)
    (Ne.symm (WeilDivisor.mem_support_iff.mp hP))
  have hdegree : 1 ≤ (P.degree : ℤ) := by
    exact_mod_cast P.one_le_degree_of_isFunctionField hF
  exact_mod_cast one_le_mul_of_one_le_of_one_le hcoeff hdegree

/-- An effective divisor of degree one on an algebraic function field contains a rational place.

Indeed, a place whose contribution to the total degree is nonzero contributes at least its
residue degree, so that residue degree and its coefficient must equal one. -/
theorem exists_place_degree_eq_one_of_nonneg_of_degree_eq_one
    {D : Divisor k F} (hD : 0 ≤ D) (hdeg : degree D = 1) :
    ∃ P : Place k F, P ∈ D.support ∧ P.degree = 1 := by
  have hsum : degree D ≠ 0 := by
    rw [hdeg]
    exact one_ne_zero
  rw [degree_eq_sum_support] at hsum
  obtain ⟨P, hP, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨P, hP, ?_⟩
  have hle : (P.degree : ℤ) ≤ 1 := by
    rw [← hdeg]
    exact degree_le_degree_of_coeff_ne_zero hD (WeilDivisor.mem_support_iff.mp hP)
  have hpos : P.degree ≠ 0 := fun h ↦ hne (by simp [h])
  omega

/-- The coefficients of an effective divisor of a function field are bounded by its degree. -/
lemma coeff_le_degree (hF : IsFunctionField k F) {D : Divisor k F} (hD : 0 ≤ D)
    (P : Place k F) : D.coeff P ≤ degree D := by
  have hone : 1 ≤ (P.degree : ℤ) := mod_cast P.one_le_degree_of_isFunctionField hF
  calc D.coeff P = D.coeff P * 1 := (mul_one _).symm
    _ ≤ D.coeff P * P.degree :=
        mul_le_mul_of_nonneg_left hone (WeilDivisor.coeff_le_coeff hD P)
    _ ≤ degree D := coeff_mul_degree_le_degree hD P

/-- Equality of degrees under a coefficientwise inequality forces equality of divisors. -/
lemma eq_of_le_of_degree_eq (hF : IsFunctionField k F) {D E : Divisor k F} (hDE : D ≤ E)
    (hdeg : degree D = degree E) : D = E := by
  apply WeilDivisor.eq_of_le_of_weightedDegree_eq_of_pos
    (degree_pos_of_isFunctionField hF) hDE
  simpa only [degree] using hdeg

/-- **An effective divisor of degree one is a place of degree one**: since every place of an
algebraic function field has degree at least one, an effective divisor of degree one is the
prime divisor of a single place, and that place has degree one. -/
lemma exists_eq_ofPoint_of_degree_eq_one (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : 0 ≤ D) (hdeg : degree D = 1) :
    ∃ P : Place k F, P.degree = 1 ∧ D = WeilDivisor.ofPoint P := by
  obtain ⟨P, hP, hDP⟩ := WeilDivisor.exists_eq_ofPoint_of_weightedDegree_eq_one hD
    (fun P _ ↦ degree_pos_of_isFunctionField hF P) (by simpa only [degree] using hdeg)
  exact ⟨P, by exact_mod_cast hP, hDP⟩

/-- **An effective divisor supported on rational places contains two of them**: if every place in
the support of an effective divisor `D` of degree at least two has degree one, then `P + Q ≤ D` for
some places `P` and `Q` of its support, possibly equal. -/
lemma exists_ofPoint_add_ofPoint_le {D : Divisor k F} (hD : 0 ≤ D) (hdeg : 2 ≤ degree D)
    (hrat : ∀ P ∈ D.support, P.degree = 1) :
    ∃ P ∈ D.support, ∃ Q ∈ D.support, WeilDivisor.ofPoint P + WeilDivisor.ofPoint Q ≤ D := by
  obtain ⟨P, hP⟩ := WeilDivisor.exists_pos_coeff_of_ne_zero hD (by rintro rfl; simp at hdeg)
  have hPmem : P ∈ D.support := WeilDivisor.mem_support_iff.mpr hP.ne'
  have hsub : 0 ≤ D - WeilDivisor.ofPoint P := WeilDivisor.sub_ofPoint_nonneg hD hP
  obtain ⟨Q, hQ⟩ := WeilDivisor.exists_pos_coeff_of_ne_zero hsub fun h ↦ by
    have := congrArg degree h
    rw [degree_sub, degree_ofPoint, hrat P hPmem, degree_zero] at this
    omega
  rw [WeilDivisor.coeff_sub, sub_pos] at hQ
  exact ⟨P, hPmem, Q, WeilDivisor.mem_support_iff.mpr
    ((WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg P) Q).trans_lt hQ).ne',
    WeilDivisor.add_ofPoint_le_of_coeff_lt (sub_nonneg.mp hsub) hQ⟩

/-- Degree is strictly monotone on divisors of an algebraic function field. -/
lemma strictMono_degree (hF : IsFunctionField k F) :
    StrictMono (degree : Divisor k F → ℤ) := by
  simpa only [degree] using
    WeilDivisor.strictMono_weightedDegree (degree_pos_of_isFunctionField hF)

/-- **Degrees grow without bound along a single place**: since every place of an algebraic
function field has degree at least one, adding enough copies of a fixed place `P` to `D` carries
the degree past any prescribed bound `c`.  This is how a divisor is made to satisfy a
large-degree hypothesis while its coefficients away from `P` are left untouched. -/
lemma exists_le_degree_add_nsmul_ofPoint (hF : IsFunctionField k F) (D : Divisor k F)
    (P : Place k F) (c : ℤ) : ∃ n : ℕ, c ≤ degree (D + n • WeilDivisor.ofPoint P) := by
  refine ⟨(c - degree D).toNat, ?_⟩
  have hP : (1 : ℤ) ≤ P.degree := by
    have := degree_pos_of_isFunctionField hF P
    omega
  have hmul : ((c - degree D).toNat : ℤ) ≤ ((c - degree D).toNat : ℤ) * P.degree :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) hP
  rw [degree_add, map_nsmul, degree_ofPoint, nsmul_eq_mul]
  omega

/-- Degree splits over the positive and negative parts of a divisor. -/
lemma degree_posPart_sub_degree_negPart (D : Divisor k F) :
    degree D⁺ - degree D⁻ = degree D := by
  simpa only [degree] using WeilDivisor.weightedDegree_posPart_sub_weightedDegree_negPart
    (fun P : Place k F => (P.degree : ℤ)) D

/-- Degree satisfies inclusion-exclusion for the coefficientwise infimum and supremum. -/
lemma degree_inf_add_degree_sup (D E : Divisor k F) :
    degree (D ⊓ E) + degree (D ⊔ E) = degree D + degree E := by
  simpa only [degree] using WeilDivisor.weightedDegree_inf_add_weightedDegree_sup
    (fun P : Place k F => (P.degree : ℤ)) D E

/-- If every place is rational, weighted degree is the ordinary sum of coefficients. -/
lemma degree_eq_weilDivisorDegree (h : ∀ P : Place k F, P.degree = 1) :
    (degree : Divisor k F →+ ℤ) =
      (WeilDivisor.degree : WeilDivisor (Place k F) →+ ℤ) := by
  apply DFunLike.ext _ _
  intro D
  rw [degree_eq_sum_support, WeilDivisor.degree_apply]
  apply Finset.sum_congr rfl
  intro P _
  simp [h P]

/-- Over an algebraically closed constant field, divisor degree is the ordinary coefficient
sum. -/
lemma degree_eq_weilDivisorDegree_of_isAlgClosed [IsAlgClosed k] (hF : IsFunctionField k F) :
    (degree : Divisor k F →+ ℤ) =
      (WeilDivisor.degree : WeilDivisor (Place k F) →+ ℤ) :=
  degree_eq_weilDivisorDegree (k := k) (F := F) fun P =>
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF

/-- Over an algebraically closed constant field, the degree is the sum of the coefficients. -/
lemma degree_apply_of_isAlgClosed [IsAlgClosed k] (hF : IsFunctionField k F) (D : Divisor k F) :
    degree D = ∑ P ∈ D.support, D P := by
  rw [degree_eq_weilDivisorDegree_of_isAlgClosed (k := k) (F := F) hF,
    WeilDivisor.degree_apply]

end Divisor

end TauCeti
