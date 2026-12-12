/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.SkewMonoidAlgebra.Reversal
public import TauCeti.Analysis.Convex.Sequence.Int.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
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

/-- Shifting all coefficient valuations by a constant `c` and exponents by `k` translates the
Newton face by `k`. -/
theorem newtonFace_eq_image_add_of_val_shift
    {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)} {γ : ℝ}
    (c : ℝ) {k : ℤ}
    (hshift : ∀ i : ℤ, v (Q.coeff (ofAdd i)) = (c : WithTop ℝ) + v (P.coeff (ofAdd (i - k)))) :
    Q.newtonFace v γ = (· + k) '' P.newtonFace v γ := by
  ext i
  constructor
  · intro hi
    obtain ⟨d, hd, hdi⟩ := mem_newtonFace.mp hi
    let a : ℝ := d - c + γ * k
    have hline (n : ℤ) : d + γ * (n + k : ℤ) = c + (a + γ * n) := by
      dsimp [a]; push_cast; ring
    have hle (n : ℤ) : ((a + γ * n : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd n)) := by
      have h1 := coe_le_intSupportingValue_iff.mp hd.ge (n + k)
      rw [hshift (n + k), add_sub_cancel_right, hline, WithTop.coe_add] at h1
      exact WithTop.add_le_add_iff_left WithTop.coe_ne_top |>.mp h1
    have hline' : d + γ * i = c + (a + γ * (i - k : ℤ)) := by
      dsimp [a]; push_cast; ring
    have heq : v (P.coeff (ofAdd (i - k))) = ((a + γ * (i - k : ℤ) : ℝ) : WithTop ℝ) := by
      rw [hshift i, hline', WithTop.coe_add] at hdi
      exact WithTop.add_left_cancel WithTop.coe_ne_top hdi
    have ha := intSupportingValue_eq_of_forall_le_of_eq hle heq
    exact ⟨i - k, (mem_newtonFace_iff_of_intSupportingValue_eq ha).mpr heq, by ring⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨a, ha, haj⟩ := mem_newtonFace.mp hj
    let d : ℝ := a + c - γ * k
    have hline (n : ℤ) : d + γ * n = c + (a + γ * (n - k : ℤ)) := by
      dsimp [d]; push_cast; ring
    have hle (n : ℤ) : ((d + γ * n : ℝ) : WithTop ℝ) ≤ v (Q.coeff (ofAdd n)) := by
      rw [hshift, hline, WithTop.coe_add]
      exact add_le_add_right (coe_le_intSupportingValue_iff.mp ha.ge (n - k)) _
    have heq : v (Q.coeff (ofAdd (j + k))) = ((d + γ * (j + k : ℤ) : ℝ) : WithTop ℝ) := by
      rw [hshift, add_sub_cancel_right, haj, hline, add_sub_cancel_right, ← WithTop.coe_add]
    have hd := intSupportingValue_eq_of_forall_le_of_eq hle heq
    exact (mem_newtonFace_iff_of_intSupportingValue_eq hd).mpr heq

/-- Left multiplication by a monomial of finite valuation translates the Newton face by the
monomial's exponent when the coefficient action preserves the valuation. -/
theorem newtonFace_single_mul [MulSemiringAction (Multiplicative ℤ) K]
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (a : Multiplicative ℤ) {c : K}
    (hc : v c ≠ ⊤) :
    (single a c * P).newtonFace v γ = (· + a.toAdd) '' P.newtonFace v γ := by
  refine newtonFace_eq_image_add_of_val_shift (v c).untop₀ fun i ↦ ?_
  rw [coeff_single_mul, v.map_mul, hv, WithTop.coe_untop₀_of_ne_top hc, ← ofAdd_toAdd a,
    ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub, toAdd_ofAdd]

/-- Right multiplication by a monomial of finite valuation translates the Newton face by the
monomial's exponent when the coefficient action preserves the valuation. -/
theorem newtonFace_mul_single [MulSemiringAction (Multiplicative ℤ) K]
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (a : Multiplicative ℤ) {c : K}
    (hc : v c ≠ ⊤) :
    (P * single a c).newtonFace v γ = (· + a.toAdd) '' P.newtonFace v γ := by
  refine newtonFace_eq_image_add_of_val_shift (v c).untop₀ fun i ↦ ?_
  rw [coeff_mul_single, v.map_mul, hv, WithTop.coe_untop₀_of_ne_top hc, ← ofAdd_toAdd a,
    ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, add_comm, toAdd_ofAdd]

/-- Reversing exponents negates both the geometric slope and the contact indices of the
Newton face. -/
theorem newtonFace_invReverse [MulSemiringAction (Multiplicative ℤ) K]
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (v : AddValuation K (WithTop ℝ)) (γ : ℝ) :
    (invReverse K P).newtonFace v (-γ) = Neg.neg '' P.newtonFace v γ := by
  have hsupp : intSupportingValue (fun n ↦ v ((invReverse K P).coeff (ofAdd n))) (-γ) =
      intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) γ := by
    rw [intSupportingValue_def, intSupportingValue_def]
    have hterm (n : ℤ) : (v ((invReverse K P).coeff (ofAdd n))).toEReal - ((-γ * n : ℝ) : EReal) =
        (v (P.coeff (ofAdd (-n)))).toEReal - ((γ * (-n : ℤ) : ℝ) : EReal) := by
      rw [coeff_invReverse, ← ofAdd_neg]; congr 2; push_cast; ring
    simp_rw [hterm]
    exact neg_surjective.iInf_comp fun m ↦ (v (P.coeff (ofAdd m))).toEReal - ((γ * m : ℝ) : EReal)
  ext i
  simp only [mem_newtonFace, Set.mem_image]
  constructor
  · rintro ⟨c, hc, hi⟩
    refine ⟨-i, ⟨c, hsupp ▸ hc, ?_⟩, neg_neg i⟩
    rw [coeff_invReverse, ← ofAdd_neg] at hi
    rw [hi]; congr 1; push_cast; ring
  · rintro ⟨j, ⟨c, hc, hj⟩, rfl⟩
    refine ⟨c, hsupp.symm ▸ hc, ?_⟩
    rw [coeff_invReverse, ← ofAdd_neg, neg_neg, hj]; congr 1; push_cast; ring

/-- If `Q` has no negative-exponent terms and its Newton face at `γ` is `{0}`, then its Newton face
at every geometric slope `σ ≤ γ` is `{0}`. -/
theorem newtonFace_eq_singleton_zero_of_le {Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {γ σ : ℝ}
    (hsupp : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0)
    (hface : Q.newtonFace v γ = {0}) (hσ : σ ≤ γ) : Q.newtonFace v σ = {0} := by
  obtain ⟨c, hc, hc0⟩ := mem_newtonFace.mp (hface ▸ Set.mem_singleton 0)
  rw [Int.cast_zero, mul_zero, add_zero, ofAdd_zero] at hc0
  have hle (i : ℤ) : ((c + σ * i : ℝ) : WithTop ℝ) ≤ v (Q.coeff (ofAdd i)) := by
    by_cases hi : i < 0; · simp [hsupp i hi]
    have : (0 : ℝ) ≤ i := Int.cast_nonneg_iff.mpr (not_lt.mp hi)
    exact le_trans (WithTop.coe_le_coe.mpr (by nlinarith))
      (coe_le_intSupportingValue_iff.mp hc.ge i)
  have hcσ := intSupportingValue_eq_of_forall_le_of_eq hle (i := 0) (by simpa using hc0)
  ext i; rw [mem_newtonFace_iff_of_intSupportingValue_eq hcσ, Set.mem_singleton_iff]
  refine ⟨fun hi ↦ by_contra fun hne ↦ ?_,
    fun hi ↦ by rw [hi, Int.cast_zero, mul_zero, add_zero, ofAdd_zero]; exact hc0⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hsupp i hlt, v.map_zero] at hi; exact WithTop.coe_ne_top hi.symm
  · have hlt_v := lt_of_le_of_ne (coe_le_intSupportingValue_iff.mp hc.ge i) fun h ↦ by
      have : i ∈ Q.newtonFace v γ := (mem_newtonFace_iff_of_intSupportingValue_eq hc).mpr h.symm
      simp [hface, hgt.ne'] at this
    have : (0 : ℝ) ≤ i := Int.cast_nonneg_iff.mpr hgt.le
    rw [hi, WithTop.coe_lt_coe] at hlt_v; nlinarith

/-- If `R` has no terms of exponent greater than `d` and its Newton face at `γ` is `{d}`, then
its Newton face at every geometric slope `γ ≤ σ` is `{d}`. -/
theorem newtonFace_eq_singleton_of_ge {R : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {γ σ : ℝ} {d : ℤ}
    (hsupp : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0)
    (hface : R.newtonFace v γ = {d}) (hσ : γ ≤ σ) : R.newtonFace v σ = {d} := by
  obtain ⟨c, hc, hcd⟩ := mem_newtonFace.mp (hface ▸ Set.mem_singleton d)
  let c' : ℝ := c + (γ - σ) * d
  have hcd' : v (R.coeff (ofAdd d)) = ((c' + σ * d : ℝ) : WithTop ℝ) := by
    rw [hcd]; congr 1; dsimp [c']; ring
  have hle (i : ℤ) : ((c' + σ * i : ℝ) : WithTop ℝ) ≤ v (R.coeff (ofAdd i)) := by
    by_cases hi : d < i; · simp [hsupp i hi]
    have : (i : ℝ) - d ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr (not_lt.mp hi))
    exact le_trans (WithTop.coe_le_coe.mpr (by dsimp [c']; nlinarith))
      (coe_le_intSupportingValue_iff.mp hc.ge i)
  have hcσ := intSupportingValue_eq_of_forall_le_of_eq hle hcd'
  ext i; rw [mem_newtonFace_iff_of_intSupportingValue_eq hcσ, Set.mem_singleton_iff]
  refine ⟨fun hi ↦ by_contra fun hne ↦ ?_, fun hi ↦ hi ▸ hcd'⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_v := lt_of_le_of_ne (coe_le_intSupportingValue_iff.mp hc.ge i) fun h ↦ by
      have : i ∈ R.newtonFace v γ := (mem_newtonFace_iff_of_intSupportingValue_eq hc).mpr h.symm
      simp [hface, hlt.ne] at this
    have : (i : ℝ) - d ≤ 0 := sub_nonpos.mpr (Int.cast_le.mpr hlt.le)
    rw [hi, WithTop.coe_lt_coe] at hlt_v; dsimp [c'] at hlt_v; nlinarith
  · rw [hsupp i hgt, v.map_zero] at hi; exact WithTop.coe_ne_top hi.symm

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

/-- If `Q` has no negative-exponent terms and its Newton face at `γ` is `{0}`, then it has
multiplicity zero at every geometric slope `σ ≤ γ`. -/
theorem newtonSlopeMultiplicity_eq_zero_of_le {Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {γ σ : ℝ}
    (hsupp : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0)
    (hface : Q.newtonFace v γ = {0}) (hσ : σ ≤ γ) : Q.newtonSlopeMultiplicity v σ = 0 := by
  rw [newtonSlopeMultiplicity_def, newtonFace_eq_singleton_zero_of_le hsupp hface hσ]; simp

/-- If `R` has no terms of exponent greater than `d` and its Newton face at `γ` is `{d}`, then
it has multiplicity zero at every geometric slope `γ ≤ σ`. -/
theorem newtonSlopeMultiplicity_eq_zero_of_ge {R : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {γ σ : ℝ} {d : ℤ}
    (hsupp : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0)
    (hface : R.newtonFace v γ = {d}) (hσ : γ ≤ σ) : R.newtonSlopeMultiplicity v σ = 0 := by
  rw [newtonSlopeMultiplicity_def, newtonFace_eq_singleton_of_ge hsupp hface hσ]; simp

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
