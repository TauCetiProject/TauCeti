/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.CyclicQuotient
public import TauCeti.Algebra.SkewMonoidAlgebra.Reversal
public import TauCeti.Analysis.Convex.Sequence.Int.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
import TauCeti.Analysis.Convex.Sequence.Rationality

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

Over an arbitrary valued ring, shifting an operator so its first nonzero exponent is zero
produces a polynomial whose `Polynomial.newtonSlopes` collects all geometric slopes into a
multiset `newtonSlopes` with multiplicities matching `newtonSlopeMultiplicity`, whose elements are
rational when the finite coefficient valuations are integers, which scales with the valuation and
is negated by exponent reversal under the inverse coefficient action; the faces at negated slopes
are the upper edges of van der Put and Reversat (2007, §1.3), and under a valuation-preserving
coefficient action the multisets add for operators with finite-height coefficients and are
preserved by unit multiplication. Over a division ring, the cardinality is the support width, the
slope sum is the valuation difference of the extreme coefficients, units have no slopes without a
valuation hypothesis, and isomorphic cyclic left modules `D ⧸ D P ≃ₗ[D] D ⧸ D Q` have the same
multiset.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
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

private theorem newtonFace_nonempty_of_exists_ne_top {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} (hP : ∃ i, v (P.coeff i) ≠ ⊤) (σ : ℝ) :
    (P.newtonFace v σ).Nonempty := by
  classical
  let S := P.support.filter fun a ↦ v (P.coeff a) ≠ ⊤
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := hP
    refine ⟨i, Finset.mem_filter.mpr ⟨mem_support_iff.mpr fun hc ↦ hi ?_, hi⟩⟩
    rw [hc, v.map_zero]
  let height (a : Multiplicative ℤ) : ℝ := (v (P.coeff a)).untop₀ - σ * a.toAdd
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S height hs
  have hheight {b : Multiplicative ℤ} (hb : b ∈ S) :
      ((height b + σ * b.toAdd : ℝ) : WithTop ℝ) = v (P.coeff b) := by
    simp [height, WithTop.coe_untop₀_of_ne_top, (Finset.mem_filter.mp hb).2]
  have hle (n : ℤ) : ((height a + σ * n : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd n)) := by
    by_cases hn : ofAdd n ∈ S
    · rw [← hheight hn, toAdd_ofAdd, WithTop.coe_le_coe]
      exact add_le_add_left (hmin _ hn) _
    · have htop : v (P.coeff (ofAdd n)) = ⊤ := by
        by_contra hne
        exact hn (Finset.mem_filter.mpr ⟨mem_support_iff.mpr fun hc ↦ hne (by rw [hc, v.map_zero]),
          hne⟩)
      simp [htop]
  have ha' : v (P.coeff (ofAdd a.toAdd)) = ((height a + σ * a.toAdd : ℝ) : WithTop ℝ) := by
    simpa using (hheight ha).symm
  exact ⟨a.toAdd, mem_newtonFace.mpr ⟨_, intSupportingValue_eq_of_forall_le_of_eq hle ha', ha'⟩⟩

variable {L : Type*} [DivisionRing L]

/-- A nonzero operator has a coefficient point on its lower supporting line at every
geometric slope. -/
theorem newtonFace_nonempty {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (hP : P ≠ 0)
    (v : AddValuation L (WithTop ℝ)) (σ : ℝ) : (P.newtonFace v σ).Nonempty :=
  let ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hP)
  newtonFace_nonempty_of_exists_ne_top ⟨a, v.ne_top_iff.mpr (mem_support_iff.mp ha)⟩ σ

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

omit hc hd in
private theorem newtonSlopeMultiplicity_mul_of_exists_ne_top
    (hP : ∃ i, v (P.coeff i) ≠ ⊤) (hQ : ∃ i, v (Q.coeff i) ≠ ⊤) :
    (P * Q).newtonSlopeMultiplicity v σ =
      P.newtonSlopeMultiplicity v σ + Q.newtonSlopeMultiplicity v σ := by
  have hnP := newtonFace_nonempty_of_exists_ne_top hP σ
  have hnQ := newtonFace_nonempty_of_exists_ne_top hQ σ
  have hlP := hnP.isLeast_csInf (P.newtonFace_finite v σ)
  have huP := hnP.isGreatest_csSup (P.newtonFace_finite v σ)
  have hlQ := hnQ.isLeast_csInf (Q.newtonFace_finite v σ)
  have huQ := hnQ.isGreatest_csSup (Q.newtonFace_finite v σ)
  obtain ⟨hl, hu⟩ := isLeast_add_and_isGreatest_add_newtonFace_mul hv hlP huP hlQ huQ
  rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl hu,
    newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hlP huP,
    newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hlQ huQ]
  have := hlP.2 huP.1
  have := hlQ.2 huQ.1
  omega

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
      P.newtonSlopeMultiplicity v σ + Q.newtonSlopeMultiplicity v σ :=
  let ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hP)
  let ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hQ)
  newtonSlopeMultiplicity_mul_of_exists_ne_top hv
    ⟨a, v.ne_top_iff.mpr (mem_support_iff.mp ha)⟩
    ⟨b, v.ne_top_iff.mpr (mem_support_iff.mp hb)⟩

/-- A unit has multiplicity zero at every geometric slope. -/
theorem newtonSlopeMultiplicity_eq_zero_of_isUnit (hP : IsUnit P) :
    P.newtonSlopeMultiplicity v σ = 0 := by
  obtain ⟨a, c, -, rfl⟩ := (supportWidth_eq_zero_iff_exists_single hP.ne_zero).mp
    (isUnit_iff_ne_zero_and_supportWidth_eq_zero.mp hP).2
  exact newtonSlopeMultiplicity_single a c

include hv in
/-- Right multiplication by a unit preserves the multiplicity at every geometric slope when
the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_mul_right_of_isUnit (hQ : IsUnit Q) :
    (P * Q).newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ := by
  by_cases hP : P = 0
  · simp [hP]
  rw [newtonSlopeMultiplicity_mul hv hP hQ.ne_zero,
    newtonSlopeMultiplicity_eq_zero_of_isUnit hQ, add_zero]

include hv in
/-- Left multiplication by a unit preserves the multiplicity at every geometric slope when
the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_mul_left_of_isUnit (hP : IsUnit P) :
    (P * Q).newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  by_cases hQ : Q = 0
  · simp [hQ]
  rw [newtonSlopeMultiplicity_mul hv hP.ne_zero hQ,
    newtonSlopeMultiplicity_eq_zero_of_isUnit hP, zero_add]

end DivisionRing

section Slopes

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

private theorem shiftToPolynomial_zero :
    shiftToPolynomial (0 : SkewMonoidAlgebra K (Multiplicative ℤ)) = 0 := by
  ext n
  simp [coeff_shiftToPolynomial]

private theorem coeff_zero_shiftToPolynomial_ne_zero {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hP : P ≠ 0) : (shiftToPolynomial P).coeff 0 ≠ 0 := by
  rw [coeff_shiftToPolynomial, Nat.cast_zero, add_zero]
  exact mem_toAdd_image_support_iff.mp (isLeast_csInf_and_isGreatest_csSup_support hP).1.1

private theorem shiftToPolynomial_ne_zero {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hP : P ≠ 0) : shiftToPolynomial P ≠ 0 := fun h ↦
  coeff_zero_shiftToPolynomial_ne_zero hP (by rw [h, Polynomial.coeff_zero])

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

/-- The multiset of geometric Newton slopes of a skew Laurent operator, counted with multiplicity.
For the module slope convention, negate this multiset. -/
noncomputable def newtonSlopes (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) : Multiset ℝ :=
  (shiftToPolynomial P).newtonSlopes v

private theorem newtonSlopes_eq_zero_of_forall_eq_top
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    (h : ∀ i, v (P.coeff i) = ⊤) : P.newtonSlopes v = 0 := by
  rw [newtonSlopes, Polynomial.newtonSlopes_congr
    ((newtonPolygon_shiftToPolynomial_eq_top_iff.mpr h).trans
      (Polynomial.newtonPolygon_zero (R := K) (v := v)).symm),
    Polynomial.newtonSlopes_zero]

/-- If the coefficients of a polynomial `p` are those of `P` shifted so that the least support
exponent `l` of `P` moves to zero, then `P` and `p` have the same Newton slopes. -/
theorem newtonSlopes_eq_polynomial_newtonSlopes_of_isLeast
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {p : Polynomial K} {l : ℤ}
    (hl : IsLeast (toAdd '' (P.support : Set (Multiplicative ℤ))) l)
    (hp : ∀ m : ℕ, p.coeff m = P.coeff (ofAdd (l + m))) (v : AddValuation K (WithTop ℝ)) :
    P.newtonSlopes v = p.newtonSlopes v := by
  rw [newtonSlopes]
  congr 1
  ext m
  rw [coeff_shiftToPolynomial, hl.csInf_eq, hp]

/-- The zero operator has no Newton slopes. -/
@[simp]
theorem newtonSlopes_zero (v : AddValuation K (WithTop ℝ)) :
    (0 : SkewMonoidAlgebra K (Multiplicative ℤ)).newtonSlopes v = 0 := by
  simp [newtonSlopes, shiftToPolynomial_zero]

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
        coeff_eq_zero_of_lt_csInf_or_csSup_lt (.inl (by dsimp only [l]; omega)), v.map_zero]
    · lift n to ℕ using hn
      rw [Nat.cast_injective.extend_apply, coeff_shiftToPolynomial, add_comm]
  rw [← intSupportingValue_comp_add_right _ l σ, funext hql, intSupportingValue_extend]

/-- The multiplicity of each slope in `newtonSlopes` equals `newtonSlopeMultiplicity`. -/
@[simp]
theorem count_newtonSlopes (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (P.newtonSlopes v).count σ = P.newtonSlopeMultiplicity v σ := by
  set q := shiftToPolynomial P
  by_cases hq : q.newtonPolygon v = ⊤
  · have htop := newtonPolygon_shiftToPolynomial_eq_top_iff.mp hq
    have hface : P.newtonFace v σ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      obtain ⟨c, _, hci⟩ := mem_newtonFace.mp hi
      rw [htop] at hci
      exact WithTop.top_ne_coe hci
    rw [newtonSlopes_eq_zero_of_forall_eq_top htop, newtonSlopeMultiplicity, hface,
      Int.csInf_empty, Int.csSup_empty]
    simp
  · have hP : P ≠ 0 := by
      rintro rfl
      exact hq (by simp [q, shiftToPolynomial_zero, Polynomial.newtonPolygon_zero])
    set l := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
    obtain ⟨lq, uq, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hq σ
    obtain ⟨c, hc, hlq, huq⟩ :=
      IsLowerConvexEnvelope.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace
        (q.isLowerConvexEnvelope_newtonPolygon v) hf
    have hP_sup : intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ =
        ((c - σ * l : ℝ) : EReal) := by
      have hc_sup : supportingValue (fun m : ℕ ↦ v (q.coeff m)) σ = c :=
        supportingValue_eq_coe_of_mem_supportingFace hc hlq.1
      rw [EReal.coe_sub, ← hc_sup, ← intSupportingValue_shiftToPolynomial P v σ,
        EReal.add_sub_cancel_right]
    have hmem {n : ℤ} : n ∈ P.newtonFace v σ ↔
        ∃ m : ℕ, m ∈ supportingFace (fun k ↦ v (q.coeff k)) σ c ∧ n = l + m := by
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

private theorem newtonSlopes_shiftToPolynomialAt {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {b : ℤ} (hb : ∀ i : ℤ, i < b → P.coeff (ofAdd i) = 0) (v : AddValuation K (WithTop ℝ)) :
    (shiftToPolynomialAt b P).newtonSlopes v = P.newtonSlopes v := by
  by_cases hP : P = 0
  · subst hP
    have h0 : shiftToPolynomialAt b (0 : SkewMonoidAlgebra K (Multiplicative ℤ)) = 0 := by
      ext n; simp [coeff_shiftToPolynomialAt]
    simp [h0]
  have hl := (isLeast_csInf_and_isGreatest_csSup_support hP).1
  set l := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
  have hbl : b ≤ l := by
    by_contra! hlt
    exact mem_toAdd_image_support_iff.mp hl.1 (hb l hlt)
  have hpoly : shiftToPolynomialAt b P = Polynomial.X ^ (l - b).toNat * shiftToPolynomial P := by
    ext n
    rw [coeff_shiftToPolynomialAt, Polynomial.coeff_X_pow_mul']
    split_ifs with hn
    · rw [coeff_shiftToPolynomial]
      congr 2
      omega
    · exact coeff_eq_zero_of_lt_csInf_or_csSup_lt (.inl (by dsimp [l] at hbl ⊢; omega))
  rw [hpoly, Polynomial.newtonSlopes_X_pow_mul, newtonSlopes]

/-- If the coefficient heights of `P'` are those of `P` multiplied by a positive real factor
`r`, every Newton slope of `P'` is the corresponding slope of `P` multiplied by `r`. -/
theorem newtonSlopes_eq_map_mul_of_valuation_coeff_eq {K' : Type*} [Ring K']
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {P' : SkewMonoidAlgebra K' (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {w : AddValuation K' (WithTop ℝ)} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, w (P'.coeff i) = (v (P.coeff i)).map (r * ·)) :
    P'.newtonSlopes w = (P.newtonSlopes v).map (r * ·) := by
  set b := min (sInf (toAdd '' (P.support : Set (Multiplicative ℤ))))
    (sInf (toAdd '' (P'.support : Set (Multiplicative ℤ))))
  rw [← newtonSlopes_shiftToPolynomialAt (b := b)
      (fun i hi ↦ coeff_eq_zero_of_lt_csInf_or_csSup_lt
        (.inl (lt_of_lt_of_le hi (min_le_left _ _)))) v,
    ← newtonSlopes_shiftToPolynomialAt (b := b)
      (fun i hi ↦ coeff_eq_zero_of_lt_csInf_or_csSup_lt
        (.inl (lt_of_lt_of_le hi (min_le_right _ _)))) w]
  exact Polynomial.newtonSlopes_eq_map_mul_of_valuation_coeff_eq _ v hr fun n ↦ by
    rw [coeff_shiftToPolynomialAt, coeff_shiftToPolynomialAt, h]

/-- The face at geometric slope `-μ` consists of the indices of finite coefficient valuation that
minimize `v(aᵢ) + μ i`, equivalently maximize `-v(aᵢ) - μ i` (the upper-edge convention). -/
theorem mem_newtonFace_neg_iff_upper (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (μ : ℝ) (i : ℤ) :
    i ∈ P.newtonFace v (-μ) ↔ v (P.coeff (ofAdd i)) ≠ ⊤ ∧
      ∀ n : ℤ, v (P.coeff (ofAdd n)) ≠ ⊤ →
        -(v (P.coeff (ofAdd n))).untop₀ - μ * n ≤ -(v (P.coeff (ofAdd i))).untop₀ - μ * i := by
  refine ⟨fun hi ↦ ?_, fun ⟨hi₀, hmax⟩ ↦ ?_⟩
  · obtain ⟨c, hc, hci⟩ := mem_newtonFace.mp hi
    have hle := coe_le_intSupportingValue_iff.mp hc.ge
    have hi₀ : v (P.coeff (ofAdd i)) ≠ ⊤ := by rw [hci]; exact WithTop.coe_ne_top
    refine ⟨hi₀, fun n hn ↦ ?_⟩
    have hln := hle n
    rw [← WithTop.coe_untop₀_of_ne_top hn, WithTop.coe_le_coe] at hln
    rw [hci, WithTop.untop₀_coe]
    linarith
  · set c : ℝ := (v (P.coeff (ofAdd i))).untop₀ + μ * i
    have hle (n : ℤ) : ((c + -μ * n : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd n)) := by
      by_cases hn : v (P.coeff (ofAdd n)) = ⊤
      · simp [hn]
      · rw [← WithTop.coe_untop₀_of_ne_top hn, WithTop.coe_le_coe]
        have := hmax n hn
        dsimp only [c]
        linarith
    have hi_eq : v (P.coeff (ofAdd i)) = ((c + -μ * i : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_untop₀_of_ne_top hi₀, WithTop.coe_eq_coe]
      dsimp only [c]
      ring
    exact mem_newtonFace.mpr ⟨c, intSupportingValue_eq_of_forall_le_of_eq hle hi_eq, hi_eq⟩

section Reversal

variable [MulSemiringAction (Multiplicative ℤ) K]

private theorem shiftToPolynomial_invReverse (P : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    shiftToPolynomial (invReverse K P) = (shiftToPolynomial P).reverse := by
  by_cases hP : P = 0
  · rw [hP, map_zero, shiftToPolynomial_zero, Polynomial.reverse_zero]
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
  set l := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
  set u := sSup (toAdd '' (P.support : Set (Multiplicative ℤ)))
  have hlu := hl.2 hu.1
  have hlr : IsLeast (toAdd '' ((invReverse K P).support : Set (Multiplicative ℤ))) (-u) := by
    refine ⟨mem_toAdd_image_support_iff.mpr ?_, fun k hk ↦ ?_⟩
    · rw [coeff_invReverse, ← ofAdd_neg, neg_neg]
      exact mem_toAdd_image_support_iff.mp hu.1
    · rw [mem_toAdd_image_support_iff, coeff_invReverse, ← ofAdd_neg] at hk
      have := hu.2 (mem_toAdd_image_support_iff.mpr hk)
      omega
  ext m
  rw [coeff_shiftToPolynomial, hlr.csInf_eq, coeff_invReverse, ← ofAdd_neg,
    Polynomial.coeff_reverse, natDegree_shiftToPolynomial hP,
    supportWidth_eq_of_isLeast_of_isGreatest hl hu, coeff_shiftToPolynomial]
  rcases le_or_gt m (u - l).toNat with hm | hm
  · rw [Polynomial.revAt_le hm]
    congr 2
    omega
  · rw [Polynomial.revAt_eq_self_of_lt hm,
      coeff_eq_zero_of_lt_csInf_or_csSup_lt (.inl (by dsimp only [l, u] at *; omega)),
      coeff_eq_zero_of_lt_csInf_or_csSup_lt (.inr (by dsimp only [l, u] at *; omega))]

/-- Reversing exponents, under the inverse coefficient action, negates the Newton slope multiset
of a skew Laurent operator. -/
theorem newtonSlopes_invReverse (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) :
    (invReverse K P).newtonSlopes v = (P.newtonSlopes v).map Neg.neg := by
  rw [newtonSlopes, shiftToPolynomial_invReverse, Polynomial.newtonSlopes_reverse, newtonSlopes]

/-- Exponent inversion negates the geometric slopes of a skew Laurent operator. -/
theorem newtonSlopeMultiplicity_invReverse (P : SkewMonoidAlgebra K (Multiplicative ℤ))
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (invReverse K P).newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v (-σ) := by
  rw [← count_newtonSlopes, ← count_newtonSlopes, newtonSlopes_invReverse,
    ← Multiset.count_map_eq_count' Neg.neg _ neg_injective (-σ), neg_neg]

end Reversal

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

private theorem exists_valuation_coeff_ne_top_of_isUnit
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} (hP : IsUnit P) : ∃ i, v (P.coeff i) ≠ ⊤ := by
  obtain ⟨u, rfl⟩ := hP
  by_contra! hall
  have h1 : (⊤ : WithTop ℝ) ≤ v ((u.val * (u⁻¹).val).coeff 1) := by
    rw [coeff_mul_left, Finsupp.sum]
    exact v.map_le_sum fun a _ ↦ by rw [v.map_mul, hall a, WithTop.top_add]
  have hone : (u.val * (u⁻¹).val).coeff 1 = (1 : K) := by
    simp [← Units.val_mul]
  rw [hone, v.map_one, top_le_iff] at h1
  exact WithTop.zero_ne_top h1

include hv in
private theorem newtonSlopes_eq_zero_of_isUnit_of_smul
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} (hP : IsUnit P) : P.newtonSlopes v = 0 := by
  obtain ⟨u, rfl⟩ := hP
  have hmul := newtonSlopes_mul_of_exists_ne_top hv
    (exists_valuation_coeff_ne_top_of_isUnit u.isUnit)
    (exists_valuation_coeff_ne_top_of_isUnit u⁻¹.isUnit)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, newtonSlopes_one] at hmul
  exact (add_eq_zero.mp hmul.symm).1

include hv in
private theorem forall_valuation_coeff_eq_top_mul_left
    {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)} (hQ : ∀ i, v (Q.coeff i) = ⊤) (i) :
    v ((P * Q).coeff i) = ⊤ := by
  rw [← top_le_iff, coeff_mul_left, Finsupp.sum]
  exact v.map_le_sum fun a _ ↦ by rw [v.map_mul, hv, hQ, WithTop.add_top]

private theorem forall_valuation_coeff_eq_top_mul_right
    {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)} (hP : ∀ i, v (P.coeff i) = ⊤) (i) :
    v ((P * Q).coeff i) = ⊤ := by
  rw [← top_le_iff, coeff_mul_left, Finsupp.sum]
  exact v.map_le_sum fun a _ ↦ by rw [v.map_mul, hP, WithTop.top_add]

include hv in
/-- Left multiplication by a unit preserves the Newton slope multiset when the coefficient action
preserves the valuation. -/
theorem newtonSlopes_mul_left_of_isUnit (hP : IsUnit P) :
    (P * Q).newtonSlopes v = Q.newtonSlopes v := by
  by_cases hQ : ∃ i, v (Q.coeff i) ≠ ⊤
  · rw [newtonSlopes_mul_of_exists_ne_top hv (exists_valuation_coeff_ne_top_of_isUnit hP) hQ,
      newtonSlopes_eq_zero_of_isUnit_of_smul hv hP, zero_add]
  · push Not at hQ
    rw [newtonSlopes_eq_zero_of_forall_eq_top (forall_valuation_coeff_eq_top_mul_left hv hQ),
      newtonSlopes_eq_zero_of_forall_eq_top hQ]

include hv in
/-- Right multiplication by a unit preserves the Newton slope multiset when the coefficient
action preserves the valuation. -/
theorem newtonSlopes_mul_right_of_isUnit (hQ : IsUnit Q) :
    (P * Q).newtonSlopes v = P.newtonSlopes v := by
  by_cases hP : ∃ i, v (P.coeff i) ≠ ⊤
  · rw [newtonSlopes_mul_of_exists_ne_top hv hP (exists_valuation_coeff_ne_top_of_isUnit hQ),
      newtonSlopes_eq_zero_of_isUnit_of_smul hv hQ, add_zero]
  · push Not at hP
    rw [newtonSlopes_eq_zero_of_forall_eq_top (forall_valuation_coeff_eq_top_mul_right hP),
      newtonSlopes_eq_zero_of_forall_eq_top hP]

end RingMul

section DivisionRingSlopes

variable {L : Type*} [DivisionRing L]

/-- The number of Newton slopes of a skew Laurent operator equals its support width. -/
theorem card_newtonSlopes (P : SkewMonoidAlgebra L (Multiplicative ℤ))
    (v : AddValuation L (WithTop ℝ)) : (P.newtonSlopes v).card = P.supportWidth := by
  by_cases hP : P = 0
  · simp [hP]
  rw [newtonSlopes, Polynomial.card_newtonSlopes _ v (fun _ hx ↦ v.top_iff.mp hx),
    natDegree_shiftToPolynomial hP, natTrailingDegree_shiftToPolynomial hP, Nat.sub_zero]

/-- The sum of the Newton slopes of a skew Laurent operator is the valuation difference
between its highest and lowest nonzero coefficients (zero for the zero operator). -/
theorem sum_newtonSlopes (P : SkewMonoidAlgebra L (Multiplicative ℤ))
    (v : AddValuation L (WithTop ℝ)) :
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
  rw [newtonSlopes, Polynomial.sum_newtonSlopes _ v (fun _ hx ↦ v.top_iff.mp hx)]
  simp [Polynomial.leadingCoeff, Polynomial.trailingCoeff, natDegree_shiftToPolynomial hP,
    natTrailingDegree_shiftToPolynomial hP, coeff_shiftToPolynomial, hadd]

section MulAndQuotient

variable [MulSemiringAction (Multiplicative ℤ) L]
  {P Q : SkewMonoidAlgebra L (Multiplicative ℤ)}
  {v : AddValuation L (WithTop ℝ)}
  (hv : ∀ (a : Multiplicative ℤ) (x : L), v (a • x) = v x)

/-- A unit has no Newton slopes. -/
@[simp]
theorem newtonSlopes_eq_zero_of_isUnit (hP : IsUnit P) : P.newtonSlopes v = 0 :=
  Multiset.card_eq_zero.mp (by
    rw [card_newtonSlopes, (isUnit_iff_ne_zero_and_supportWidth_eq_zero.mp hP).2])

include hv in
/-- The Newton slopes of a product of nonzero skew Laurent operators are the multiset sum of
their Newton slopes when the coefficient action preserves the valuation. -/
theorem newtonSlopes_mul (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).newtonSlopes v = P.newtonSlopes v + Q.newtonSlopes v :=
  let ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hP)
  let ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hQ)
  newtonSlopes_mul_of_exists_ne_top hv
    ⟨a, v.ne_top_iff.mpr (mem_support_iff.mp ha)⟩
    ⟨b, v.ne_top_iff.mpr (mem_support_iff.mp hb)⟩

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
        exists_mul_eq_and_supportWidth_lt hn hP hQ hQn e
      have hBA := ih A.supportWidth hAn hB0 hA0 rfl heBA
      have hmul : P.newtonSlopes v + A.newtonSlopes v = A.newtonSlopes v + Q.newtonSlopes v := by
        simpa [newtonSlopes_mul hv hP hA0, newtonSlopes_mul hv hB0 (mul_ne_zero u.ne_zero hQ),
          hBA, newtonSlopes_mul_left_of_isUnit hv u.isUnit] using congrArg (·.newtonSlopes v) hPQ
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

end Slopes

end SkewMonoidAlgebra
