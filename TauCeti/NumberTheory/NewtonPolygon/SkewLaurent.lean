/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Analysis.Convex.Sequence.Int.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Ring

/-!
# Newton faces of skew Laurent operators

For a skew Laurent operator, plot the integer exponents against the valuations of their
coefficients. At a geometric slope `σ`, the face of the lower Newton polygon touches the
coefficient points that minimize the tilted height `v(aᵢ) - σ * i`. Its horizontal length
is the difference between the last and first contact indices. The face is empty for the
zero operator and has zero length when it consists of one point.

When the coefficient action preserves the valuation, the supporting values and the two
contact endpoints add under multiplication. At each extreme contact index of the product
there is a unique summand of least valuation. The face lengths therefore add, including
when both factors have a face of positive length at the same slope. Multiplying by an
invertible Laurent operator preserves these lengths.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1.
* The commutative coefficient argument is formalized in
  `PowerSeries.addValuation_coeff_mul_eq_add_of_lt`.
-/

public section

open Multiplicative TauCeti

namespace SkewMonoidAlgebra

variable {K : Type*} [Ring K]

/-- The exponents of the coefficient points on the lower supporting line of geometric slope
`σ`. This is the contact set of the Newton face. -/
def newtonFace (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) : Set ℤ :=
  {i | ∃ c : ℝ, intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = c ∧
    v (P.coeff (ofAdd i)) = ((c + σ * i : ℝ) : WithTop ℝ)}

/-- A face member is a coefficient point on a lower supporting line with a real intercept. -/
theorem mem_newtonFace {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {σ : ℝ} {i : ℤ} :
    i ∈ P.newtonFace v σ ↔ ∃ c : ℝ,
      intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = c ∧
      v (P.coeff (ofAdd i)) = ((c + σ * i : ℝ) : WithTop ℝ) := Iff.rfl

/-- With a given real intercept, contact is equality of the coefficient height and the
supporting line at that exponent. -/
theorem mem_newtonFace_iff_of_intSupportingValue_eq {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {σ c : ℝ} {i : ℤ}
    (hc : intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = c) :
    i ∈ P.newtonFace v σ ↔ v (P.coeff (ofAdd i)) = ((c + σ * i : ℝ) : WithTop ℝ) := by
  rw [mem_newtonFace]
  constructor
  · rintro ⟨d, hd, hi⟩
    rwa [EReal.coe_injective (hd.symm.trans hc)] at hi
  · exact fun hi ↦ ⟨c, hc, hi⟩

/-- A contact index has a nonzero coefficient. -/
theorem coeff_ne_zero_of_mem_newtonFace {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {σ : ℝ} {i : ℤ} (hi : i ∈ P.newtonFace v σ) :
    P.coeff (ofAdd i) ≠ 0 := by
  obtain ⟨c, _, hc⟩ := mem_newtonFace.mp hi
  intro he
  rw [he, v.map_zero] at hc
  exact WithTop.top_ne_coe hc

/-- The zero operator has no contact indices. -/
@[simp]
theorem newtonFace_zero (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (0 : SkewMonoidAlgebra K (Multiplicative ℤ)).newtonFace v σ = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hi ↦ coeff_ne_zero_of_mem_newtonFace hi (by simp)

/-- The contact set is finite since every contact index has a nonzero coefficient. -/
theorem newtonFace_finite (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) : (P.newtonFace v σ).Finite :=
  (P.support.finite_toSet.image toAdd).subset fun i hi ↦
    ⟨ofAdd i, mem_support_iff.mpr (coeff_ne_zero_of_mem_newtonFace hi), rfl⟩

private theorem newtonFace_single_subset {v : AddValuation K (WithTop ℝ)} {σ : ℝ}
    (a : Multiplicative ℤ) (x : K) : (single a x).newtonFace v σ ⊆ {a.toAdd} := by
  refine Set.subset_singleton_iff.mpr fun i hi ↦ ?_
  have hcoeff := coeff_ne_zero_of_mem_newtonFace hi
  by_contra hia
  have ha : a ≠ ofAdd i := fun h ↦ hia (by simpa using (congrArg toAdd h).symm)
  exact hcoeff (by rw [coeff_single_apply, ite_eq_right ha])

variable {L : Type*} [DivisionRing L]

/-- A nonzero operator has a coefficient point on its lower supporting line at every
geometric slope. -/
theorem newtonFace_nonempty {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (hP : P ≠ 0)
    (v : AddValuation L (WithTop ℝ)) (σ : ℝ) : (P.newtonFace v σ).Nonempty := by
  classical
  let height (a : Multiplicative ℤ) : ℝ := (v (P.coeff a)).untop₀ - σ * a.toAdd
  have hs : P.support.Nonempty := by
    by_contra! h
    exact hP (support_eq_empty.mp h)
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image P.support height hs
  have hheight {b : Multiplicative ℤ} (hb : b ∈ P.support) :
      ((height b + σ * b.toAdd : ℝ) : WithTop ℝ) = v (P.coeff b) := by
    simp [height, WithTop.coe_untop₀_of_ne_top, v.ne_top_iff.mpr (mem_support_iff.mp hb)]
  have hle (n : ℤ) : ((height a + σ * n : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd n)) := by
    by_cases hn : ofAdd n ∈ P.support
    · rw [← hheight hn, toAdd_ofAdd, WithTop.coe_le_coe]
      exact add_le_add_left (hmin _ hn) _
    · simp [notMem_support_iff.mp hn]
  have ha' : v (P.coeff (ofAdd a.toAdd)) = ((height a + σ * a.toAdd : ℝ) : WithTop ℝ) := by
    simpa using (hheight ha).symm
  exact ⟨a.toAdd, mem_newtonFace.mpr ⟨_, intSupportingValue_eq_of_forall_le_of_eq hle ha', ha'⟩⟩

/-- For a nonzero operator, the infimum and supremum of its face are its contact endpoints. -/
theorem isLeast_csInf_and_isGreatest_csSup_newtonFace {P : SkewMonoidAlgebra L (Multiplicative ℤ)}
    (hP : P ≠ 0) (v : AddValuation L (WithTop ℝ)) (σ : ℝ) :
    IsLeast (P.newtonFace v σ) (sInf (P.newtonFace v σ)) ∧
      IsGreatest (P.newtonFace v σ) (sSup (P.newtonFace v σ)) := by
  have hn := newtonFace_nonempty hP v σ
  have hf := P.newtonFace_finite v σ
  exact ⟨hn.isLeast_csInf hf, hn.isGreatest_csSup hf⟩

/-- The multiplicity of a geometric slope is the horizontal length of its lower Newton face.
A singleton or empty contact set contributes zero. The module slope convention for
`q`-difference operators uses this function at the negative of the module slope. -/
noncomputable def newtonSlopeMultiplicity (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) : ℕ :=
  (sSup (P.newtonFace v σ) - sInf (P.newtonFace v σ)).toNat

/-- The horizontal length is the supremum of the contact indices minus their infimum,
converted to a natural number. The formula also applies to the empty face. -/
theorem newtonSlopeMultiplicity_def (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = (sSup (P.newtonFace v σ) - sInf (P.newtonFace v σ)).toNat :=
  (rfl)

/-- The horizontal length of a Newton face is computed by its first and last contacts. -/
theorem newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {σ : ℝ} {l u : ℤ}
    (hl : IsLeast (P.newtonFace v σ) l) (hu : IsGreatest (P.newtonFace v σ) u) :
    P.newtonSlopeMultiplicity v σ = (u - l).toNat := by
  rw [newtonSlopeMultiplicity, hu.csSup_eq, hl.csInf_eq]

/-- The zero operator has no Newton slopes. -/
@[simp]
theorem newtonSlopeMultiplicity_zero (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (0 : SkewMonoidAlgebra K (Multiplicative ℤ)).newtonSlopeMultiplicity v σ = 0 := by
  simp [newtonSlopeMultiplicity, Int.csInf_empty, Int.csSup_empty]

/-- A Laurent monomial has multiplicity zero at every geometric slope. -/
@[simp]
theorem newtonSlopeMultiplicity_single {v : AddValuation K (WithTop ℝ)} {σ : ℝ}
    (a : Multiplicative ℤ) (x : K) : (single a x).newtonSlopeMultiplicity v σ = 0 := by
  rcases Set.subset_singleton_iff_eq.mp (newtonFace_single_subset (v := v) (σ := σ) a x)
    with h | h <;> simp [newtonSlopeMultiplicity, h, Int.csInf_empty, Int.csSup_empty]

/-- The identity operator has no Newton slopes. -/
@[simp]
theorem newtonSlopeMultiplicity_one (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (1 : SkewMonoidAlgebra K (Multiplicative ℤ)).newtonSlopeMultiplicity v σ = 0 := by
  rw [one_def, newtonSlopeMultiplicity_single]

section Mul

variable [MulSemiringAction (Multiplicative ℤ) K]
  {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
  {v : AddValuation K (WithTop ℝ)} {σ c d : ℝ}
  (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
  (hc : intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = c)
  (hd : intSupportingValue (fun n ↦ v (Q.coeff (ofAdd n))) σ = d)

include hv hc hd

/-- A twisted convolution summand reaches the sum of the two lower bounds exactly
when both input coefficients are contact points. -/
private theorem valuation_coeff_mul_summand (n : ℤ) (a : Multiplicative ℤ) :
    let b := ((c + d + σ * n : ℝ) : WithTop ℝ)
    let w := v (P.coeff a * a • Q.coeff (a⁻¹ * ofAdd n))
    b ≤ w ∧ (b = w ↔ a.toAdd ∈ P.newtonFace v σ ∧ n - a.toAdd ∈ Q.newtonFace v σ) := by
  have hp := coe_le_intSupportingValue_iff.mp hc.ge a.toAdd
  have hq := coe_le_intSupportingValue_iff.mp hd.ge (n - a.toAdd)
  have he : ofAdd (n - a.toAdd) = a⁻¹ * ofAdd n := by
    rw [ofAdd_sub, ofAdd_toAdd, div_eq_mul_inv, mul_comm]
  have hline : c + d + σ * n = (c + σ * a.toAdd) + (d + σ * (n - a.toAdd : ℤ)) := by
    push_cast
    ring
  dsimp only
  rw [hline, WithTop.coe_add, v.map_mul, hv, ← he,
    mem_newtonFace_iff_of_intSupportingValue_eq hc, mem_newtonFace_iff_of_intSupportingValue_eq hd]
  simp only [ofAdd_toAdd] at hp ⊢
  refine ⟨add_le_add hp hq, ⟨fun h ↦ ?_, fun ⟨hp', hq'⟩ ↦ by rw [hp', hq']⟩⟩
  constructor
  · exact (eq_of_le_of_not_lt hp fun hlt ↦
      (WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hlt hq).ne h).symm
  · exact (eq_of_le_of_not_lt hq fun hlt ↦
      (WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hp hlt).ne h).symm

/-- At the exponent of a unique contact pair, the corresponding convolution summand
gives the valuation of the coefficient of the product. -/
private theorem valuation_coeff_mul_eq_of_unique {i j : ℤ}
    (hi : i ∈ P.newtonFace v σ) (hj : j ∈ Q.newtonFace v σ)
    (hunique : ∀ a : ℤ, a ≠ i →
      ¬ (a ∈ P.newtonFace v σ ∧ i + j - a ∈ Q.newtonFace v σ)) :
    v ((P * Q).coeff (ofAdd (i + j))) = ((c + d + σ * (i + j : ℤ) : ℝ) : WithTop ℝ) := by
  classical
  have him : ofAdd i ∈ P.coeff.support :=
    Finsupp.mem_support_iff.mpr (coeff_ne_zero_of_mem_newtonFace hi)
  have hfirst := (valuation_coeff_mul_summand hv hc hd (i + j) (ofAdd i)).2.mpr
    ⟨hi, by simpa using hj⟩
  rw [coeff_mul_left, Finsupp.sum]
  refine Eq.trans ?_ hfirst.symm
  -- In the multiplicative, order-dual valuation a unique minimum becomes a unique maximum.
  refine v.toValuation.map_sum_eq_of_lt him fun a ha ↦ ?_
  have ha' : a.toAdd ≠ i := fun h ↦
    (Finset.mem_sdiff.mp ha).2 (Finset.mem_singleton.mpr (toAdd.injective h))
  have ht := valuation_coeff_mul_summand hv hc hd (i + j) a
  simp only [AddValuation.toValuation_apply, ofAdd_lt, OrderDual.toDual_lt_toDual]
  rw [← hfirst]
  exact lt_of_le_of_ne ht.1 (fun h ↦ hunique _ ha' (ht.2.mp h))

/-- Every contact index of a product is the sum of two contact indices, provided that
the product's supporting intercept is the sum of the two intercepts. -/
private theorem exists_add_of_mem_newtonFace_mul
    (hmul : intSupportingValue (fun n ↦ v ((P * Q).coeff (ofAdd n))) σ = ((c + d : ℝ) : EReal))
    {n : ℤ} (hn : n ∈ (P * Q).newtonFace v σ) :
    ∃ i ∈ P.newtonFace v σ, ∃ j ∈ Q.newtonFace v σ, i + j = n := by
  classical
  by_contra! h
  have hcoeff := (mem_newtonFace_iff_of_intSupportingValue_eq hmul).mp hn
  rw [coeff_mul_left, Finsupp.sum] at hcoeff
  refine (v.map_lt_sum WithTop.coe_ne_top fun a _ ↦ ?_).ne hcoeff.symm
  have ht := valuation_coeff_mul_summand hv hc hd n a
  refine lt_of_le_of_ne ht.1 fun he ↦ ?_
  obtain ⟨ha, hb⟩ := ht.2.mp he
  exact h a.toAdd ha (n - a.toAdd) hb (by omega)

/-- The supporting intercept and both endpoints of a finite Newton face add under
multiplication. -/
private theorem newtonFace_mul_aux {lP uP lQ uQ : ℤ}
    (hlP : IsLeast (P.newtonFace v σ) lP) (huP : IsGreatest (P.newtonFace v σ) uP)
    (hlQ : IsLeast (Q.newtonFace v σ) lQ) (huQ : IsGreatest (Q.newtonFace v σ) uQ) :
    intSupportingValue (fun n ↦ v ((P * Q).coeff (ofAdd n))) σ = ((c + d : ℝ) : EReal) ∧
      IsLeast ((P * Q).newtonFace v σ) (lP + lQ) ∧
      IsGreatest ((P * Q).newtonFace v σ) (uP + uQ) := by
  have hline (n : ℤ) : ((c + d + σ * n : ℝ) : WithTop ℝ) ≤
      v ((P * Q).coeff (ofAdd n)) := by
    rw [coeff_mul_left, Finsupp.sum]
    exact v.map_le_sum fun a _ ↦ (valuation_coeff_mul_summand hv hc hd n a).1
  have hl := valuation_coeff_mul_eq_of_unique hv hc hd hlP.1 hlQ.1 (by
    rintro a hne ⟨ha, hb⟩
    have hpa := hlP.2 ha
    have hqb := hlQ.2 hb
    omega)
  have hu := valuation_coeff_mul_eq_of_unique hv hc hd huP.1 huQ.1 (by
    rintro a hne ⟨ha, hb⟩
    have hpa := huP.2 ha
    have hqb := huQ.2 hb
    omega)
  have hmul := intSupportingValue_eq_of_forall_le_of_eq hline hl
  have hbound {n : ℤ} (hn : n ∈ (P * Q).newtonFace v σ) :
      lP + lQ ≤ n ∧ n ≤ uP + uQ := by
    obtain ⟨i, hi, j, hj, rfl⟩ := exists_add_of_mem_newtonFace_mul hv hc hd hmul hn
    exact ⟨add_le_add (hlP.2 hi) (hlQ.2 hj), add_le_add (huP.2 hi) (huQ.2 hj)⟩
  exact ⟨hmul,
    ⟨(mem_newtonFace_iff_of_intSupportingValue_eq hmul).mpr hl, fun _ hn ↦ (hbound hn).1⟩,
    ⟨(mem_newtonFace_iff_of_intSupportingValue_eq hmul).mpr hu, fun _ hn ↦ (hbound hn).2⟩⟩

omit hc hd in
/-- At a common geometric slope, both endpoints of the lower supporting face of a product
are obtained by adding the corresponding endpoints of the factors when the coefficient action
preserves the valuation. -/
theorem isLeast_add_and_isGreatest_add_newtonFace_mul {lP uP lQ uQ : ℤ}
    (hlP : IsLeast (P.newtonFace v σ) lP) (huP : IsGreatest (P.newtonFace v σ) uP)
    (hlQ : IsLeast (Q.newtonFace v σ) lQ) (huQ : IsGreatest (Q.newtonFace v σ) uQ) :
    IsLeast ((P * Q).newtonFace v σ) (lP + lQ) ∧
      IsGreatest ((P * Q).newtonFace v σ) (uP + uQ) := by
  obtain ⟨_, hc, _⟩ := mem_newtonFace.mp hlP.1
  obtain ⟨_, hd, _⟩ := mem_newtonFace.mp hlQ.1
  exact (newtonFace_mul_aux hv hc hd hlP huP hlQ huQ).2

end Mul

section DivisionRing

variable [MulSemiringAction (Multiplicative ℤ) L]
  {P Q : SkewMonoidAlgebra L (Multiplicative ℤ)}
  {v : AddValuation L (WithTop ℝ)} {σ : ℝ}
  (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x)

omit [MulSemiringAction (Multiplicative ℤ) L] in
/-- A nonzero Laurent monomial has a single contact index at every geometric slope. -/
@[simp]
theorem newtonFace_single (a : Multiplicative ℤ) {x : L} (hx : x ≠ 0) :
    (single a x).newtonFace v σ = {a.toAdd} := by
  have hn := newtonFace_nonempty (P := single a x) (mt single_eq_zero.mp hx) v σ
  exact hn.subset_singleton_iff.mp (newtonFace_single_subset a x)

include hv in
/-- The lower supporting intercept of the product of two nonzero skew Laurent operators
is the sum of their intercepts when the coefficient action preserves the valuation. -/
theorem intSupportingValue_coeff_mul (hP : P ≠ 0) (hQ : Q ≠ 0) :
    intSupportingValue (fun n ↦ v ((P * Q).coeff (ofAdd n))) σ =
      intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ +
        intSupportingValue (fun n ↦ v (Q.coeff (ofAdd n))) σ := by
  obtain ⟨hlP, huP⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hP v σ
  obtain ⟨hlQ, huQ⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hQ v σ
  obtain ⟨c, hc, _⟩ := mem_newtonFace.mp hlP.1
  obtain ⟨d, hd, _⟩ := mem_newtonFace.mp hlQ.1
  rw [hc, hd, ← EReal.coe_add]
  exact (newtonFace_mul_aux hv hc hd hlP huP hlQ huQ).1

include hv in
/-- The multiplicities of any geometric slope add under multiplication of nonzero skew
Laurent operators when the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_mul (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).newtonSlopeMultiplicity v σ =
      P.newtonSlopeMultiplicity v σ + Q.newtonSlopeMultiplicity v σ := by
  obtain ⟨hlP, huP⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hP v σ
  obtain ⟨hlQ, huQ⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hQ v σ
  obtain ⟨hl, hu⟩ := isLeast_add_and_isGreatest_add_newtonFace_mul hv hlP huP hlQ huQ
  rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl hu,
    newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hlP huP,
    newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hlQ huQ]
  have := hlP.2 huP.1
  have := hlQ.2 huQ.1
  omega

include hv in
/-- A unit has multiplicity zero at every geometric slope when the coefficient action
preserves the valuation. -/
theorem newtonSlopeMultiplicity_eq_zero_of_isUnit (hP : IsUnit P) :
    P.newtonSlopeMultiplicity v σ = 0 := by
  obtain ⟨u, rfl⟩ := hP
  have h := newtonSlopeMultiplicity_mul (v := v) (σ := σ) hv u.ne_zero (u⁻¹).ne_zero
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, newtonSlopeMultiplicity_one] at h
  exact Nat.eq_zero_of_add_eq_zero_right h.symm

include hv in
/-- Right multiplication by a unit preserves the multiplicity at every geometric slope when
the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_mul_right_of_isUnit (hQ : IsUnit Q) :
    (P * Q).newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ := by
  by_cases hP : P = 0
  · simp [hP]
  rw [newtonSlopeMultiplicity_mul hv hP hQ.ne_zero,
    newtonSlopeMultiplicity_eq_zero_of_isUnit hv hQ, add_zero]

include hv in
/-- Left multiplication by a unit preserves the multiplicity at every geometric slope when
the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_mul_left_of_isUnit (hP : IsUnit P) :
    (P * Q).newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  by_cases hQ : Q = 0
  · simp [hQ]
  rw [newtonSlopeMultiplicity_mul hv hP.ne_zero hQ,
    newtonSlopeMultiplicity_eq_zero_of_isUnit hv hP, zero_add]

end DivisionRing

end SkewMonoidAlgebra
