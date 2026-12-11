/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.PrincipalIdeal
public import TauCeti.Algebra.SkewMonoidAlgebra.Reversal
public import TauCeti.Analysis.Convex.Sequence.Int.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Ring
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

Shifting a nonzero operator so its first nonzero exponent is zero produces a polynomial whose
`Polynomial.newtonSlopes` collects all geometric slopes into a multiset `newtonSlopes` with
multiplicities matching `newtonSlopeMultiplicity`. This satisfies the cardinality, valuation-sum,
integer-valuation rationality, positive valuation-scaling, exponent-reversal, upper-edge
(`[VPR07]`), and multiplicativity properties, and is invariant under isomorphisms of cyclic
left modules `D ⧸ D P ≃ₗ[D] D ⧸ D Q`.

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

section Slopes

variable {L : Type*} [DivisionRing L]

private theorem eq_zero_of_valuation_eq_top (v : AddValuation L (WithTop ℝ)) (x : L)
    (hx : v x = ⊤) : x = 0 :=
  not_not.mp fun h ↦ v.ne_top_iff.mpr h hx

private noncomputable def shiftToPolynomial (P : SkewMonoidAlgebra L (Multiplicative ℤ)) :
    Polynomial L := by
  classical
  exact if P = 0 then 0 else
    let l := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
    ∑ i ∈ Finset.range (P.supportWidth + 1), Polynomial.monomial i (P.coeff (ofAdd (l + i)))

private theorem shiftToPolynomial_zero :
    shiftToPolynomial (0 : SkewMonoidAlgebra L (Multiplicative ℤ)) = 0 := by
  simp [shiftToPolynomial]

private theorem coeff_shiftToPolynomial {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (hP : P ≠ 0)
    (n : ℕ) : (shiftToPolynomial P).coeff n =
      P.coeff (ofAdd (sInf (toAdd '' (P.support : Set (Multiplicative ℤ))) + n)) := by
  classical
  rw [shiftToPolynomial, ite_eq_right hP]
  dsimp only
  rw [← Polynomial.lcoeff_apply, _root_.map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hn
  · rfl
  · obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
    rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu] at hn
    have hle := hl.2 hu.1
    by_contra hne
    have := hu.2 ⟨ofAdd _, mem_support_iff.mpr (Ne.symm hne), toAdd_ofAdd _⟩
    omega

private theorem shiftToPolynomial_ne_zero {P : SkewMonoidAlgebra L (Multiplicative ℤ)}
    (hP : P ≠ 0) : shiftToPolynomial P ≠ 0 := by
  obtain ⟨hl, _⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
  obtain ⟨a, ha, hae⟩ := hl.1
  intro h0
  have hc := congrArg (fun p : Polynomial L ↦ p.coeff 0) h0
  rw [coeff_shiftToPolynomial hP 0, Nat.cast_zero, add_zero, ← hae, ofAdd_toAdd] at hc
  exact mem_support_iff.mp ha (by simpa using hc)

private theorem natTrailingDegree_shiftToPolynomial {P : SkewMonoidAlgebra L (Multiplicative ℤ)}
    (hP : P ≠ 0) : (shiftToPolynomial P).natTrailingDegree = 0 := by
  apply Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
  obtain ⟨hl, _⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
  obtain ⟨a, ha, hae⟩ := hl.1
  rw [Polynomial.constantCoeff_apply, coeff_shiftToPolynomial hP 0, Nat.cast_zero, add_zero, ← hae,
    ofAdd_toAdd]
  exact mem_support_iff.mp ha

private theorem natDegree_shiftToPolynomial {P : SkewMonoidAlgebra L (Multiplicative ℤ)}
    (hP : P ≠ 0) : (shiftToPolynomial P).natDegree = P.supportWidth := by
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
  have hle := hl.2 hu.1
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_) ?_
  · rw [coeff_shiftToPolynomial hP n]
    by_contra hne
    have := hu.2 ⟨ofAdd _, mem_support_iff.mpr hne, toAdd_ofAdd _⟩
    rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu] at hn
    omega
  · rw [coeff_shiftToPolynomial hP P.supportWidth, supportWidth_eq_of_isLeast_of_isGreatest hl hu,
      Int.toNat_of_nonneg (sub_nonneg.mpr hle), add_sub_cancel]
    obtain ⟨a, ha, hae⟩ := hu.1
    rw [← hae, ofAdd_toAdd]
    exact mem_support_iff.mp ha

/-- The multiset of geometric Newton slopes of a skew Laurent operator, counted with multiplicity.
For the module slope convention, negate this multiset. -/
noncomputable def newtonSlopes (P : SkewMonoidAlgebra L (Multiplicative ℤ))
    (v : AddValuation L (WithTop ℝ)) : Multiset ℝ :=
  (shiftToPolynomial P).newtonSlopes v

/-- The zero operator has no Newton slopes. -/
@[simp]
theorem newtonSlopes_zero (v : AddValuation L (WithTop ℝ)) :
    (0 : SkewMonoidAlgebra L (Multiplicative ℤ)).newtonSlopes v = 0 := by
  simp [newtonSlopes, shiftToPolynomial_zero]

private theorem intSupportingValue_shiftToPolynomial {P : SkewMonoidAlgebra L (Multiplicative ℤ)}
    (hP : P ≠ 0) (v : AddValuation L (WithTop ℝ)) (σ : ℝ) :
    intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ +
        ((σ * sInf (toAdd '' (P.support : Set (Multiplicative ℤ))) : ℝ) : EReal) =
      supportingValue (fun m : ℕ ↦ v ((shiftToPolynomial P).coeff m)) σ := by
  set q := shiftToPolynomial P
  set l := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
  have hql : ∀ n : ℤ, v (P.coeff (ofAdd (n + l))) =
      Function.extend ((↑) : ℕ → ℤ) (fun m : ℕ ↦ v (q.coeff m)) ⊤ n := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · rw [Function.extend_natCast_of_neg _ _ hn, Pi.top_apply]
      obtain ⟨hl, _⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
      have hc : P.coeff (ofAdd (n + l)) = 0 := by
        by_contra hne
        have := hl.2 ⟨ofAdd (n + l), mem_support_iff.mpr hne, toAdd_ofAdd _⟩
        omega
      rw [hc, v.map_zero]
    · lift n to ℕ using hn
      rw [Nat.cast_injective.extend_apply, coeff_shiftToPolynomial hP n, add_comm]
  rw [← intSupportingValue_comp_add_right _ l σ, funext hql, intSupportingValue_extend]

private theorem intSupportingValue_eq_of_isFiniteFace
    {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (hP : P ≠ 0)
    (v : AddValuation L (WithTop ℝ)) {σ c : ℝ} {lq uq : ℕ}
    (hf : IsFiniteFace ((shiftToPolynomial P).newtonPolygon v) σ lq uq)
    (hc : IsSupportingLine ((shiftToPolynomial P).newtonPolygon v) σ c)
    (hface : supportingFace ((shiftToPolynomial P).newtonPolygon v) σ c = Set.Icc lq uq) :
    intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ =
      ((c - σ * sInf (toAdd '' (P.support : Set (Multiplicative ℤ))) : ℝ) : EReal) := by
  have hc_sup : supportingValue (fun m : ℕ ↦ v ((shiftToPolynomial P).coeff m)) σ = c := by
    rw [← Polynomial.supportingValue_newtonPolygon]
    exact supportingValue_eq_coe_of_mem_supportingFace hc
      (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)
  have hsup' := (intSupportingValue_shiftToPolynomial hP v σ).trans hc_sup
  generalize intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = S at hsup' ⊢
  induction S using EReal.rec with
  | bot => rw [EReal.bot_add] at hsup'; cases hsup'
  | top => rw [EReal.top_add_coe] at hsup'; cases hsup'
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at hsup'
    rw [EReal.coe_eq_coe_iff]
    linarith

/-- The multiplicity of each slope in `newtonSlopes` equals `newtonSlopeMultiplicity`. -/
@[simp]
theorem count_newtonSlopes (P : SkewMonoidAlgebra L (Multiplicative ℤ))
    (v : AddValuation L (WithTop ℝ)) (σ : ℝ) :
    (P.newtonSlopes v).count σ = P.newtonSlopeMultiplicity v σ := by
  by_cases hP : P = 0
  · simp [hP]
  set q := shiftToPolynomial P
  set l := sInf (toAdd '' (P.support : Set (Multiplicative ℤ)))
  have hq_ne : q.newtonPolygon v ≠ ⊤ :=
    q.newtonPolygon_ne_top_of_ne_zero (v := v) (eq_zero_of_valuation_eq_top v)
      (shiftToPolynomial_ne_zero hP)
  obtain ⟨lq, uq, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hq_ne σ
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hP_sup := intSupportingValue_eq_of_isFiniteFace hP v hf hc hface
  have hmem_sub {n : ℤ} (hn : n ∈ P.newtonFace v σ) : ∃ m ∈ Set.Icc lq uq, n = l + m := by
    rw [mem_newtonFace_iff_of_intSupportingValue_eq hP_sup] at hn
    obtain ⟨hl, _⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
    have hn_ge : l ≤ n := by
      by_contra! hlt
      have hc0 : P.coeff (ofAdd n) = 0 := by
        by_contra hne
        exact hlt.not_ge (hl.2 ⟨ofAdd n, mem_support_iff.mpr hne, toAdd_ofAdd _⟩)
      rw [hc0, v.map_zero] at hn
      exact WithTop.top_ne_coe hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = l + m := ⟨(n - l).toNat, by omega⟩
    refine ⟨m, hface.subset (mem_supportingFace.mpr (le_antisymm
      ((q.newtonPolygon_le v m).trans_eq (by
        rw [coeff_shiftToPolynomial hP m, hn, WithTop.coe_eq_coe]; push_cast; ring))
      (isSupportingLine_iff_forall.mp hc m))), rfl⟩
  have hpt {m : ℕ} (hm : q.newtonPolygon v m = v (q.coeff m)) (hmf : m ∈ Set.Icc lq uq) :
      (l + m : ℤ) ∈ P.newtonFace v σ := by
    have hline : c - σ * l + σ * ((l + m : ℤ) : ℝ) = c + σ * m := by push_cast; ring
    rw [mem_newtonFace_iff_of_intSupportingValue_eq hP_sup, hline,
      ← coeff_shiftToPolynomial hP m, ← hm]
    exact mem_supportingFace.mp (hface.symm.subset hmf)
  rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest
      ⟨hpt ((q.isLowerConvexEnvelope_newtonPolygon v).eq_left_of_isFiniteFace hf)
          ⟨le_rfl, hf.left_le_right⟩,
        fun n hn ↦ by obtain ⟨m, hm, rfl⟩ := hmem_sub hn; have := hm.1; omega⟩
      ⟨hpt ((q.isLowerConvexEnvelope_newtonPolygon v).eq_right_of_isFiniteFace hf)
          ⟨hf.left_le_right, le_rfl⟩,
        fun n hn ↦ by obtain ⟨m, hm, rfl⟩ := hmem_sub hn; have := hm.2; omega⟩,
    newtonSlopes, Polynomial.count_newtonSlopes_of_isFiniteFace hf]
  have := hf.left_le_right
  omega

/-- A Laurent monomial has no Newton slopes. -/
@[simp]
theorem newtonSlopes_single (v : AddValuation L (WithTop ℝ)) (a : Multiplicative ℤ) (x : L) :
    (single a x).newtonSlopes v = 0 :=
  Multiset.ext.mpr fun σ ↦ by simp

/-- The identity operator has no Newton slopes. -/
@[simp]
theorem newtonSlopes_one (v : AddValuation L (WithTop ℝ)) :
    (1 : SkewMonoidAlgebra L (Multiplicative ℤ)).newtonSlopes v = 0 := by
  rw [one_def, newtonSlopes_single]

/-- The number of Newton slopes of a skew Laurent operator equals its support width. -/
theorem card_newtonSlopes (P : SkewMonoidAlgebra L (Multiplicative ℤ))
    (v : AddValuation L (WithTop ℝ)) : (P.newtonSlopes v).card = P.supportWidth := by
  by_cases hP : P = 0
  · simp [hP]
  rw [newtonSlopes, Polynomial.card_newtonSlopes _ v (eq_zero_of_valuation_eq_top v),
    natDegree_shiftToPolynomial hP, natTrailingDegree_shiftToPolynomial hP, Nat.sub_zero]

/-- The sum of the Newton slopes of a nonzero skew Laurent operator is the valuation difference
between its highest and lowest nonzero coefficients. -/
theorem sum_newtonSlopes {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (hP : P ≠ 0)
    (v : AddValuation L (WithTop ℝ)) :
    (P.newtonSlopes v).sum =
      (v (P.coeff (ofAdd (sSup (toAdd '' (P.support : Set (Multiplicative ℤ))))))).untop₀ -
        (v (P.coeff (ofAdd (sInf (toAdd '' (P.support : Set (Multiplicative ℤ))))))).untop₀ := by
  rw [newtonSlopes, Polynomial.sum_newtonSlopes _ v (eq_zero_of_valuation_eq_top v),
    Polynomial.leadingCoeff, Polynomial.trailingCoeff, natDegree_shiftToPolynomial hP,
    natTrailingDegree_shiftToPolynomial hP, coeff_shiftToPolynomial hP,
    coeff_shiftToPolynomial hP, Nat.cast_zero, add_zero]
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_support hP
  have hle := hl.2 hu.1
  rw [supportWidth_eq_of_isLeast_of_isGreatest hl hu,
    Int.toNat_of_nonneg (sub_nonneg.mpr hle), add_sub_cancel]

/-- For integer-valued valuations, every Newton slope is rational with denominator dividing its
multiplicity. -/
theorem exists_rat_and_den_dvd_of_mem_newtonSlopes {P : SkewMonoidAlgebra L (Multiplicative ℤ)}
    {v : AddValuation L (WithTop ℝ)}
    (hint : ∀ x : L, x ≠ 0 → ∃ z : ℤ, v x = ((z : ℝ) : WithTop ℝ))
    {σ : ℝ} (hσ : σ ∈ P.newtonSlopes v) :
    ∃ q : ℚ, (q : ℝ) = σ ∧ q.den ∣ P.newtonSlopeMultiplicity v σ := by
  have hP : P ≠ 0 := by rintro rfl; simp at hσ
  set q := shiftToPolynomial P
  have hq_ne : q.newtonPolygon v ≠ ⊤ :=
    q.newtonPolygon_ne_top_of_ne_zero (v := v) (eq_zero_of_valuation_eq_top v)
      (shiftToPolynomial_ne_zero hP)
  obtain ⟨lq, uq, hf⟩ := Polynomial.exists_isFiniteFace_newtonPolygon hq_ne σ
  have hpos : 0 < (P.newtonSlopes v).count σ := Multiset.count_pos.mpr hσ
  rw [newtonSlopes, Polynomial.count_newtonSlopes_of_isFiniteFace hf] at hpos
  have hrat := (q.isLowerConvexEnvelope_newtonPolygon v).exists_rat_eq_and_den_dvd_of_isFiniteFace
    (fun n hn ↦ hint _ fun hc ↦ hn (by simp [hc])) hf (by omega)
  rwa [← count_newtonSlopes, newtonSlopes, Polynomial.count_newtonSlopes_of_isFiniteFace hf]

/-- Scaling the valuation by a positive real factor scales every Newton slope by that factor. -/
theorem newtonSlopes_mapRange_eq_map_mul {L' : Type*} [DivisionRing L']
    {P : SkewMonoidAlgebra L (Multiplicative ℤ)} {P' : SkewMonoidAlgebra L' (Multiplicative ℤ)}
    (f : L →+* L') {v : AddValuation L (WithTop ℝ)} {w : AddValuation L' (WithTop ℝ)}
    {r : ℝ} (hr : 0 < r) (hvw : ∀ x, w (f x) = (v x).map (r * ·))
    (hcoeff : ∀ i, P'.coeff i = f (P.coeff i)) :
    P'.newtonSlopes w = (P.newtonSlopes v).map (r * ·) := by
  by_cases hP : P = 0
  · have hP' : P' = 0 := ext fun i ↦ by simp [hcoeff, hP]
    simp [hP, hP']
  have hsupp : P'.support = P.support := by
    ext i
    simp only [mem_support_iff, hcoeff]
    refine ⟨fun h h0 ↦ h (by rw [h0, map_zero]), fun h hf ↦ h ?_⟩
    exact eq_zero_of_valuation_eq_top v _ (by
      have := hvw (P.coeff i)
      rw [hf, w.map_zero] at this
      cases hv : v (P.coeff i) <;> simp_all)
  have hP' : P' ≠ 0 := fun h0 ↦ hP (by rw [← support_eq_empty, ← hsupp, h0, support_zero])
  have hmap : shiftToPolynomial P' = (shiftToPolynomial P).map f := by
    ext n
    rw [Polynomial.coeff_map, coeff_shiftToPolynomial hP' n, coeff_shiftToPolynomial hP n,
      hcoeff, hsupp]
  rw [newtonSlopes, hmap, Polynomial.newtonSlopes_map_eq_map_mul _ v f hr hvw, ← newtonSlopes]

/-- On a nonzero skew Laurent operator, the face at geometric slope `-μ` minimizes
`v(aᵢ) + μ i`, equivalently maximizes `-v(aᵢ) - μ i` (the upper-edge convention). -/
theorem mem_newtonFace_neg_iff_upper {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (hP : P ≠ 0)
    (v : AddValuation L (WithTop ℝ)) (μ : ℝ) (i : ℤ) :
    i ∈ P.newtonFace v (-μ) ↔ P.coeff (ofAdd i) ≠ 0 ∧
      ∀ n : ℤ, P.coeff (ofAdd n) ≠ 0 →
        -(v (P.coeff (ofAdd n))).untop₀ - μ * n ≤ -(v (P.coeff (ofAdd i))).untop₀ - μ * i := by
  obtain ⟨hl, _⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hP v (-μ)
  obtain ⟨c, hc, hci⟩ := mem_newtonFace.mp hl.1
  rw [mem_newtonFace_iff_of_intSupportingValue_eq hc]
  have hle := coe_le_intSupportingValue_iff.mp hc.ge
  refine ⟨fun hi ↦ ?_, fun ⟨hi₀, hmax⟩ ↦ ?_⟩
  · have hi₀ := coeff_ne_zero_of_mem_newtonFace
      ((mem_newtonFace_iff_of_intSupportingValue_eq hc).mpr hi)
    refine ⟨hi₀, fun n hn ↦ ?_⟩
    have hln := hle n
    rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hn), WithTop.coe_le_coe] at hln
    rw [hi, WithTop.untop₀_coe]
    linarith
  · rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hi₀), WithTop.coe_eq_coe]
    have hli := hle i
    rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hi₀), WithTop.coe_le_coe] at hli
    have hmax' := hmax _ (coeff_ne_zero_of_mem_newtonFace hl.1)
    rw [hci, WithTop.untop₀_coe] at hmax'
    linarith

section Reversal

/-- Exponent inversion negates the geometric slopes of a skew Laurent operator. -/
theorem newtonSlopeMultiplicity_invReverse [MulSemiringAction (Multiplicative ℤ) L]
    (P : SkewMonoidAlgebra L (Multiplicative ℤ)) (v : AddValuation L (WithTop ℝ)) (σ : ℝ) :
    (invReverse L P).newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v (-σ) := by
  by_cases hP : P = 0
  · simp [hP]
  have hPr : invReverse L P ≠ 0 := fun h ↦ hP (ext fun a ↦ by
    have := congrArg (fun q : SkewMonoidAlgebra L (Multiplicative ℤ) ↦ q.coeff a⁻¹) h
    simpa [coeff_invReverse] using this)
  have hsup : intSupportingValue (fun n ↦ v ((invReverse L P).coeff (ofAdd n))) σ =
      intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) (-σ) := by
    rw [intSupportingValue_def, intSupportingValue_def]
    refine (iInf_congr fun n ↦ ?_).trans ((Equiv.neg ℤ).iInf_comp)
    rw [Equiv.neg_apply, coeff_invReverse, ← ofAdd_neg]
    simp [Int.cast_neg, mul_neg]
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hP v (-σ)
  obtain ⟨c, hc, _⟩ := mem_newtonFace.mp hl.1
  have hiff (n : ℤ) : n ∈ (invReverse L P).newtonFace v σ ↔ -n ∈ P.newtonFace v (-σ) := by
    rw [mem_newtonFace_iff_of_intSupportingValue_eq (hsup.trans hc),
      mem_newtonFace_iff_of_intSupportingValue_eq hc, coeff_invReverse, ← ofAdd_neg]
    simp [mul_neg, neg_mul]
  obtain ⟨hlr, hur⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace hPr v σ
  have hl_eq : sInf (P.newtonFace v (-σ)) = -sSup ((invReverse L P).newtonFace v σ) :=
    hl.unique ⟨(hiff _).mp hur.1, fun m hm ↦ by have := hur.2 ((hiff (-m)).mpr (by simpa)); omega⟩
  have hu_eq : sSup (P.newtonFace v (-σ)) = -sInf ((invReverse L P).newtonFace v σ) :=
    hu.unique ⟨(hiff _).mp hlr.1, fun m hm ↦ by have := hlr.2 ((hiff (-m)).mpr (by simpa)); omega⟩
  rw [newtonSlopeMultiplicity_def, newtonSlopeMultiplicity_def, hl_eq, hu_eq]
  congr 1
  omega

/-- Reversing exponents negates the Newton slope multiset of a skew Laurent operator. -/
theorem newtonSlopes_invReverse [MulSemiringAction (Multiplicative ℤ) L]
    (P : SkewMonoidAlgebra L (Multiplicative ℤ)) (v : AddValuation L (WithTop ℝ)) :
    (invReverse L P).newtonSlopes v = (P.newtonSlopes v).map Neg.neg := by
  refine Multiset.ext.mpr fun σ ↦ ?_
  rw [count_newtonSlopes, newtonSlopeMultiplicity_invReverse,
    ← count_newtonSlopes, ← Multiset.count_map_eq_count' Neg.neg _ neg_injective (-σ), neg_neg]

end Reversal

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

include hv in
/-- A unit has no Newton slopes when the coefficient action preserves the valuation. -/
theorem newtonSlopes_eq_zero_of_isUnit (hP : IsUnit P) : P.newtonSlopes v = 0 :=
  Multiset.ext.mpr fun σ ↦ by simp [newtonSlopeMultiplicity_eq_zero_of_isUnit hv hP]

include hv in
/-- Left multiplication by a unit preserves the Newton slope multiset. -/
theorem newtonSlopes_mul_left_of_isUnit (hP : IsUnit P) :
    (P * Q).newtonSlopes v = Q.newtonSlopes v :=
  Multiset.ext.mpr fun σ ↦ by simp [newtonSlopeMultiplicity_mul_left_of_isUnit hv hP]

include hv in
/-- Right multiplication by a unit preserves the Newton slope multiset. -/
theorem newtonSlopes_mul_right_of_isUnit (hQ : IsUnit Q) :
    (P * Q).newtonSlopes v = P.newtonSlopes v :=
  Multiset.ext.mpr fun σ ↦ by simp [newtonSlopeMultiplicity_mul_right_of_isUnit hv hQ]

local notation "D" => SkewMonoidAlgebra L (Multiplicative ℤ)

private theorem ideal_span_unit_mul (u : Dˣ) (R : D) :
    Ideal.span {(u : D) * R} = Ideal.span {R} :=
  le_antisymm
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_singleton R)))))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      simpa [mul_assoc] using Ideal.mul_mem_left (Ideal.span {(u : D) * R}) ↑u⁻¹
        (Ideal.subset_span (Set.mem_singleton _)))))

private theorem subsingleton_quotient_iff_isUnit {R : D} (hR : R ≠ 0) :
    Subsingleton (D ⧸ Ideal.span {R}) ↔ IsUnit R := by
  refine ⟨fun _ ↦ ?_, fun ⟨u, hu⟩ ↦ (subsingleton_iff_forall_eq 0).mpr fun x ↦ ?_⟩
  · have h1 : (1 : D) ∈ Ideal.span {R} :=
      (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ 0)
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h1
    have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq
    have hw := supportWidth_mul hq0 hR
    rw [(smul_eq_mul q R).symm.trans hq, supportWidth_one] at hw
    exact isUnit_iff_ne_zero_and_supportWidth_eq_zero.mpr ⟨hR, by omega⟩
  · obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (p := (Ideal.span {R} : Submodule D D)) x
    have htop : Ideal.span {R} = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_singleton _)) (hu ▸ u.isUnit)
    exact (Submodule.Quotient.mk_eq_zero _).mpr (htop.symm ▸ Submodule.mem_top)

private noncomputable def quotientEquivOfMulEq {P₁ Q₁ A B : D} (hQ₁ : Q₁ ≠ 0)
    (hPQ : P₁ * A = B * Q₁) (e : (D ⧸ Ideal.span {P₁}) ≃ₗ[D] (D ⧸ Ideal.span {Q₁}))
    (he1 : e (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A) :
    (D ⧸ Ideal.span {B}) ≃ₗ[D] (D ⧸ Ideal.span {A}) :=
  let ψ : D →ₗ[D] (D ⧸ Ideal.span {A}) :=
    { toFun := fun x ↦ Submodule.Quotient.mk (x * Q₁)
      map_add' := fun x y ↦ by simp [add_mul]
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, smul_eq_mul, mul_assoc, ← smul_eq_mul, Submodule.Quotient.mk_smul] }
  have hsurj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (p := (Ideal.span {A} : Submodule D D)) y
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (p := (Ideal.span {P₁} : Submodule D D))
      (e.symm (Submodule.Quotient.mk y))
    have hzy : Submodule.Quotient.mk (p := (Ideal.span {Q₁} : Submodule D D)) (z * A) =
        Submodule.Quotient.mk y := by
      have := congrArg e hz
      rw [e.apply_symm_apply, ← mul_one z, ← smul_eq_mul, Submodule.Quotient.mk_smul, map_smul,
        he1] at this
      rw [← smul_eq_mul, Submodule.Quotient.mk_smul]
      exact this
    have hmem : y - z * A ∈ Ideal.span {Q₁} :=
      (Submodule.Quotient.mk_eq_zero (Ideal.span {Q₁} : Submodule D D)).mp
        (by rw [Submodule.Quotient.mk_sub, sub_eq_zero, hzy.symm])
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hmem
    refine ⟨x, ?_⟩
    rw [← sub_eq_zero]
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton]
    exact ⟨-z, by rw [smul_eq_mul, neg_mul, ← smul_eq_mul x Q₁, hx, sub_sub_cancel_left]⟩
  have hker : LinearMap.ker ψ = Ideal.span {B} := by
    ext x
    rw [LinearMap.mem_ker]
    dsimp [ψ]
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨c * P₁, by
      simp only [← hc, smul_eq_mul, mul_assoc, hPQ]⟩⟩
    have hy0 : e (Submodule.Quotient.mk y) = 0 := by
      rw [← mul_one y, ← smul_eq_mul, Submodule.Quotient.mk_smul, map_smul, he1,
        ← Submodule.Quotient.mk_smul, hy, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp
      (e.injective (hy0.trans (map_zero e).symm)))
    refine ⟨c, mul_right_cancel₀ hQ₁ ?_⟩
    simp only [smul_eq_mul, ← hy, ← hc, mul_assoc, hPQ]
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj)

private theorem exists_window_rep_of_equiv_monic {n : ℕ} {P₁ Q₁ : D} (hQ₁ : Q₁ ≠ 0)
    (hQ₁_monic : Q₁.coeff (ofAdd (n : ℤ)) = 1)
    (hQ₁_win : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → Q₁.coeff (ofAdd i) = 0)
    (hQ₁₀ : Q₁.coeff (ofAdd 0) ≠ 0) (hQw_pos : 0 < Q₁.supportWidth)
    (e₁ : (D ⧸ Ideal.span {P₁}) ≃ₗ[D] (D ⧸ Ideal.span {Q₁})) :
    ∃ A : D, A ≠ 0 ∧ (∀ i : ℤ, i < 0 ∨ (n : ℤ) ≤ i → A.coeff (ofAdd i) = 0) ∧
      e₁ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
  obtain ⟨a₀, ha₀⟩ := Submodule.Quotient.mk_surjective (p := (Ideal.span {Q₁} : Submodule D D))
    (e₁ (Submodule.Quotient.mk 1))
  obtain ⟨q, A, hqA, hA⟩ := exists_eq_mul_add_of_monic_coeff_zero_ne_zero
    hQ₁_monic hQ₁_win hQ₁₀ a₀
  have he1 : e₁ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
    rw [← ha₀, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton]
    exact ⟨q, by rw [smul_eq_mul, hqA, add_sub_cancel_right]⟩
  have hA0 : A ≠ 0 := fun hAz ↦ by
    rw [hAz, Submodule.Quotient.mk_zero] at he1
    have hsubP : Subsingleton (D ⧸ Ideal.span {P₁}) :=
      (subsingleton_iff_forall_eq 0).mpr fun x ↦ by
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective
          (p := (Ideal.span {P₁} : Submodule D D)) x
        exact e₁.injective (by
          rw [← mul_one r, ← smul_eq_mul, Submodule.Quotient.mk_smul, map_smul, he1,
            smul_zero, map_zero])
    have hQw := (isUnit_iff_ne_zero_and_supportWidth_eq_zero.mp
      ((subsingleton_quotient_iff_isUnit hQ₁).mp e₁.symm.toEquiv.subsingleton)).2
    omega
  exact ⟨A, hA0, hA, he1⟩

private theorem exists_mul_eq_and_supportWidth_lt {n : ℕ} (hn : 0 < n) {P Q : D}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hQn : Q.supportWidth = n)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) :
    ∃ (uP uQ : Dˣ) (A B : D), A ≠ 0 ∧ B ≠ 0 ∧ A.supportWidth < n ∧
      ((uP : D) * P) * A = B * ((uQ : D) * Q) ∧
      Nonempty ((D ⧸ Ideal.span {B}) ≃ₗ[D] (D ⧸ Ideal.span {A})) := by
  obtain ⟨uP, -, -, -, -, -⟩ := exists_unit_mul_eq_toLaurent_monic hP
  obtain ⟨uQ, pQ, hpQ, hmonicQ, hdegQ, hpQ₀⟩ := exists_unit_mul_eq_toLaurent_monic hQ
  set P₁ : D := (uP : D) * P
  set Q₁ : D := (uQ : D) * Q
  have hQ₁ : Q₁ ≠ 0 := mul_ne_zero uQ.ne_zero hQ
  have hQ₁_monic : Q₁.coeff (ofAdd (n : ℤ)) = 1 := by
    rw [hpQ, ← hQn, SkewPolynomial.coeff_toLaurent_natCast, hmonicQ]
  have hQ₁_win : ∀ i : ℤ, i < 0 ∨ (n : ℤ) < i → Q₁.coeff (ofAdd i) = 0 := by
    rw [hpQ]
    rintro i (hi | hi)
    · exact SkewPolynomial.coeff_toLaurent_eq_zero_of_neg pQ hi
    · rw [SkewPolynomial.coeff_toLaurent_of_nonneg pQ (by omega)]; exact hdegQ _ (by omega)
  have hQ₁₀ : Q₁.coeff (ofAdd 0) ≠ 0 := by
    rw [hpQ, ← Nat.cast_zero (R := ℤ), SkewPolynomial.coeff_toLaurent_natCast]
    exact hpQ₀
  have hQw_pos : 0 < Q₁.supportWidth := by
    have := supportWidth_mul uQ.ne_zero hQ
    rw [hQn, (isUnit_iff_ne_zero_and_supportWidth_eq_zero.mp uQ.isUnit).2, zero_add] at this
    exact this.symm ▸ hn
  let e₁ : (D ⧸ Ideal.span {P₁}) ≃ₗ[D] (D ⧸ Ideal.span {Q₁}) :=
    (Submodule.quotEquivOfEq _ _ (ideal_span_unit_mul uP P)).trans
      (e.trans (Submodule.quotEquivOfEq _ _ (ideal_span_unit_mul uQ Q).symm))
  obtain ⟨A, hA0, hA, he1⟩ := exists_window_rep_of_equiv_monic
    hQ₁ hQ₁_monic hQ₁_win hQ₁₀ hQw_pos e₁
  have hPA_mem : P₁ * A ∈ Ideal.span {Q₁} := by
    rw [← Submodule.Quotient.mk_eq_zero, ← smul_eq_mul, Submodule.Quotient.mk_smul, ← he1,
      ← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  obtain ⟨B, hPQ⟩ := Submodule.mem_span_singleton.mp hPA_mem
  have hB0 : B ≠ 0 := fun hBz ↦
    mul_ne_zero (mul_ne_zero uP.ne_zero hP) hA0
      (by rw [← (smul_eq_mul B Q₁).symm.trans hPQ, hBz, zero_mul])
  exact ⟨uP, uQ, A, B, hA0, hB0, supportWidth_lt_of_window_zero hn hA,
    ((smul_eq_mul B Q₁).symm.trans hPQ).symm,
    ⟨quotientEquivOfMulEq hQ₁ ((smul_eq_mul B Q₁).symm.trans hPQ).symm e₁ he1⟩⟩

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
      have hPu := (subsingleton_quotient_iff_isUnit hP).mp
        (letI := (subsingleton_quotient_iff_isUnit hQ).mpr hQu; e.toEquiv.subsingleton)
      rw [newtonSlopes_eq_zero_of_isUnit hv hPu, newtonSlopes_eq_zero_of_isUnit hv hQu]
    · obtain ⟨uP, uQ, A, B, hA0, hB0, hAn, hPQ, ⟨heBA⟩⟩ :=
        exists_mul_eq_and_supportWidth_lt hn hP hQ hQn e
      have hBA := ih A.supportWidth hAn hB0 hA0 rfl heBA
      have hmul := congrArg (·.newtonSlopes v) hPQ
      rw [newtonSlopes_mul hv (mul_ne_zero uP.ne_zero hP) hA0,
        newtonSlopes_mul hv hB0 (mul_ne_zero uQ.ne_zero hQ), hBA,
        add_comm (A.newtonSlopes v)] at hmul
      rw [← newtonSlopes_mul_left_of_isUnit hv uP.isUnit (Q := P),
        ← newtonSlopes_mul_left_of_isUnit hv uQ.isUnit (Q := Q)]
      exact add_right_cancel hmul

include hv in
/-- Isomorphic cyclic skew Laurent modules have the same Newton slopes. -/
theorem newtonSlopes_eq_of_quotient_equiv {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) :
    P.newtonSlopes v = Q.newtonSlopes v :=
  newtonSlopes_eq_of_quotient_equiv_aux hv Q.supportWidth hP hQ rfl e

include hv in
/-- Isomorphic cyclic skew Laurent modules have the same Newton slope multiplicities. -/
theorem newtonSlopeMultiplicity_eq_of_quotient_equiv {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  rw [← count_newtonSlopes, ← count_newtonSlopes, newtonSlopes_eq_of_quotient_equiv hv hP hQ e]

end MulAndQuotient

end Slopes

end SkewMonoidAlgebra
