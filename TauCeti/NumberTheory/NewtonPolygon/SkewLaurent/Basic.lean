/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Support
public import TauCeti.Algebra.SkewMonoidAlgebra.Reversal
public import TauCeti.Algebra.SkewMonoidAlgebra.Valuation
public import TauCeti.Analysis.Convex.Sequence.Int.Basic
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Ring

import TauCeti.Algebra.Order.WithTop.Untop0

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

The file also exports the tilted valuation bound calculus (`SkewMonoidAlgebra.IsTiltedBound`),
the reversal formula (`SkewMonoidAlgebra.newtonFace_invReverse`), and the singleton-face gap
estimate.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3, for the upper-edge convention.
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

/-- An operator with a singleton Newton face is nonzero. -/
theorem ne_zero_of_newtonFace_eq_singleton {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {σ : ℝ} {d : ℤ} (hface : P.newtonFace v σ = {d}) :
    P ≠ 0 := by
  rintro rfl
  exact (Set.singleton_nonempty d).ne_empty (by simpa using hface.symm)

/-- The coefficient at the only contact index of a singleton Newton face is nonzero. -/
theorem coeff_ne_zero_of_newtonFace_eq_singleton {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {σ : ℝ} {d : ℤ} (hface : P.newtonFace v σ = {d}) :
    P.coeff (ofAdd d) ≠ 0 :=
  coeff_ne_zero_of_mem_newtonFace (by rw [hface]; exact Set.mem_singleton d)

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
  exact hcoeff (by rw [coeff_single_apply, ite_eq_right (Ne.symm ha)])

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
  rw [coeff_single_mul_ofAdd, v.map_mul, hv, WithTop.coe_untop₀_of_ne_top hc]

/-- Right multiplication by a monomial of finite valuation translates the Newton face by the
monomial's exponent when the coefficient action preserves the valuation. -/
theorem newtonFace_mul_single [MulSemiringAction (Multiplicative ℤ) K]
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (γ : ℝ) (a : Multiplicative ℤ) {c : K}
    (hc : v c ≠ ⊤) :
    (P * single a c).newtonFace v γ = (· + a.toAdd) '' P.newtonFace v γ := by
  refine newtonFace_eq_image_add_of_val_shift (v c).untop₀ fun i ↦ ?_
  rw [coeff_mul_single_ofAdd, v.map_mul, hv, WithTop.coe_untop₀_of_ne_top hc, add_comm]

/-- Reversing exponents negates both the geometric slope and the contact indices of the
Newton face. -/
@[simp]
theorem newtonFace_invReverse [MulSemiringAction (Multiplicative ℤ) K]
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (invReverse K P).newtonFace v σ = Neg.neg '' P.newtonFace v (-σ) := by
  have hsupp : intSupportingValue (fun n ↦ v ((invReverse K P).coeff (ofAdd n))) σ =
      intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) (-σ) := by
    rw [intSupportingValue_def, intSupportingValue_def]
    have hterm (n : ℤ) : (v ((invReverse K P).coeff (ofAdd n))).toEReal - ((σ * n : ℝ) : EReal) =
        (v (P.coeff (ofAdd (-n)))).toEReal - ((-σ * (-n : ℤ) : ℝ) : EReal) := by
      rw [coeff_invReverse, ← ofAdd_neg]; congr 2; push_cast; ring
    simp_rw [hterm]
    exact neg_surjective.iInf_comp fun m ↦
      (v (P.coeff (ofAdd m))).toEReal - ((-σ * m : ℝ) : EReal)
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

private theorem newtonFace_eq_singleton_of_mul_sub_nonpos
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    {γ σ : ℝ} {d : ℤ} (hface : P.newtonFace v γ = {d})
    (hrot : ∀ i : ℤ, P.coeff (ofAdd i) ≠ 0 → (σ - γ) * ((i : ℝ) - d) ≤ 0) :
    P.newtonFace v σ = {d} := by
  obtain ⟨c, hc, hcd⟩ := mem_newtonFace.mp (hface ▸ Set.mem_singleton d)
  let c' : ℝ := c + (γ - σ) * d
  have hline (i : ℤ) : c' + σ * i = c + γ * i + (σ - γ) * ((i : ℝ) - d) := by
    dsimp [c']; ring
  have hcd' : v (P.coeff (ofAdd d)) = ((c' + σ * d : ℝ) : WithTop ℝ) := by
    rw [hcd]; congr 1; simp [hline d]
  have hle (i : ℤ) : ((c' + σ * i : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd i)) := by
    by_cases hi : P.coeff (ofAdd i) = 0
    · simp [hi]
    have hrot_i := hrot i hi
    exact le_trans (WithTop.coe_le_coe.mpr (by rw [hline i]; linarith))
      (coe_le_intSupportingValue_iff.mp hc.ge i)
  have hcσ := intSupportingValue_eq_of_forall_le_of_eq hle hcd'
  ext i
  rw [mem_newtonFace_iff_of_intSupportingValue_eq hcσ, Set.mem_singleton_iff]
  refine ⟨fun hi ↦ by_contra fun hid ↦ ?_, fun hi ↦ hi ▸ hcd'⟩
  have hne : P.coeff (ofAdd i) ≠ 0 :=
    coeff_ne_zero_of_mem_newtonFace ((mem_newtonFace_iff_of_intSupportingValue_eq hcσ).mpr hi)
  have hlt_v := lt_of_le_of_ne (coe_le_intSupportingValue_iff.mp hc.ge i) fun h ↦ by
    have : i ∈ P.newtonFace v γ := (mem_newtonFace_iff_of_intSupportingValue_eq hc).mpr h.symm
    simp [hface, hid] at this
  have hrot_i := hrot i hne
  rw [hi, WithTop.coe_lt_coe, hline i] at hlt_v
  linarith

/-- If `Q` has no negative-exponent terms and its Newton face at `γ` is `{0}`, then its Newton face
at every geometric slope `σ ≤ γ` is `{0}`. -/
theorem newtonFace_eq_singleton_zero_of_le {Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {γ σ : ℝ}
    (hsupp : ∀ i : ℤ, i < 0 → Q.coeff (ofAdd i) = 0)
    (hface : Q.newtonFace v γ = {0}) (hσ : σ ≤ γ) : Q.newtonFace v σ = {0} := by
  refine newtonFace_eq_singleton_of_mul_sub_nonpos hface fun i hi ↦ ?_
  have h0 : (0 : ℝ) ≤ i := Int.cast_nonneg_iff.mpr (not_lt.mp fun hlt ↦ hi (hsupp i hlt))
  simpa using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hσ) h0

/-- If `R` has no terms of exponent greater than `d` and its Newton face at `γ` is `{d}`, then
its Newton face at every geometric slope `γ ≤ σ` is `{d}`. -/
theorem newtonFace_eq_singleton_of_ge {R : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {γ σ : ℝ} {d : ℤ}
    (hsupp : ∀ i : ℤ, d < i → R.coeff (ofAdd i) = 0)
    (hface : R.newtonFace v γ = {d}) (hσ : γ ≤ σ) : R.newtonFace v σ = {d} := by
  refine newtonFace_eq_singleton_of_mul_sub_nonpos hface fun i hi ↦ ?_
  have hid : (i : ℝ) - d ≤ 0 :=
    sub_nonpos.mpr (Int.cast_le.mpr (not_lt.mp fun hlt ↦ hi (hsupp i hlt)))
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hσ) hid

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

/-- If an operator has a coefficient of finite valuation, its Newton face is nonempty at every
geometric slope. -/
theorem newtonFace_nonempty_of_exists_ne_top {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} (hP : ∃ i, v (P.coeff i) ≠ ⊤) (σ : ℝ) :
    (P.newtonFace v σ).Nonempty := by
  classical
  let finiteHeight := P.support.filter fun a ↦ v (P.coeff a) ≠ ⊤
  have hmem {a : Multiplicative ℤ} (ha : v (P.coeff a) ≠ ⊤) : a ∈ finiteHeight :=
    Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by rintro h; exact ha (by simp [h])), ha⟩
  have hs : finiteHeight.Nonempty := by
    obtain ⟨a, ha⟩ := hP
    exact ⟨a, hmem ha⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image finiteHeight
    (fun a ↦ -(v (P.coeff a)).untop₀ - (-σ) * a.toAdd) hs
  refine ⟨a.toAdd, ?_⟩
  rw [← neg_neg σ, mem_newtonFace_neg_iff_upper]
  refine ⟨by simpa using (Finset.mem_filter.mp ha).2, fun n hn ↦ ?_⟩
  simpa using hmax (ofAdd n) (hmem hn)

/-- The Newton face is nonempty exactly when a coefficient has finite valuation. -/
@[simp] theorem newtonFace_nonempty_iff {P : SkewMonoidAlgebra K (Multiplicative ℤ)}
    {v : AddValuation K (WithTop ℝ)} {σ : ℝ} :
    (P.newtonFace v σ).Nonempty ↔ ∃ i, v (P.coeff i) ≠ ⊤ := by
  refine ⟨?_, fun h ↦ newtonFace_nonempty_of_exists_ne_top h σ⟩
  rintro ⟨i, hi⟩
  obtain ⟨c, _, hci⟩ := mem_newtonFace.mp hi
  exact ⟨ofAdd i, hci.symm ▸ WithTop.coe_ne_top⟩

/-- Finite-height coefficients give both endpoints of the contact set. -/
theorem isLeast_csInf_and_isGreatest_csSup_newtonFace_of_exists_ne_top
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    (hP : ∃ i, v (P.coeff i) ≠ ⊤) (σ : ℝ) :
    IsLeast (P.newtonFace v σ) (sInf (P.newtonFace v σ)) ∧
      IsGreatest (P.newtonFace v σ) (sSup (P.newtonFace v σ)) := by
  have hn := newtonFace_nonempty_of_exists_ne_top hP σ
  have hf := P.newtonFace_finite v σ
  exact ⟨hn.isLeast_csInf hf, hn.isGreatest_csSup hf⟩

variable {L : Type*} [DivisionRing L]

/-- A nonzero operator has a coefficient point on its lower supporting line at every
geometric slope. -/
theorem newtonFace_nonempty {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (hP : P ≠ 0)
    (v : AddValuation L (WithTop ℝ)) (σ : ℝ) : (P.newtonFace v σ).Nonempty :=
  newtonFace_nonempty_of_exists_ne_top (exists_valuation_coeff_ne_top hP v) σ

/-- For a nonzero operator, the infimum and supremum of its face are its contact endpoints. -/
theorem isLeast_csInf_and_isGreatest_csSup_newtonFace {P : SkewMonoidAlgebra L (Multiplicative ℤ)}
    (hP : P ≠ 0) (v : AddValuation L (WithTop ℝ)) (σ : ℝ) :
    IsLeast (P.newtonFace v σ) (sInf (P.newtonFace v σ)) ∧
      IsGreatest (P.newtonFace v σ) (sSup (P.newtonFace v σ)) := by
  exact isLeast_csInf_and_isGreatest_csSup_newtonFace_of_exists_ne_top
    (exists_valuation_coeff_ne_top hP v) σ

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

/-- Full width is equivalent to contact at both extremal exponents. -/
theorem newtonSlopeMultiplicity_eq_degWidth_iff_of_exists_ne_top
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    (hP : ∃ i, v (P.coeff i) ≠ ⊤) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = P.degWidth ↔
      P.laurentInfDegree ∈ P.newtonFace v σ ∧ P.laurentSupDegree ∈ P.newtonFace v σ := by
  obtain ⟨hl, hu⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace_of_exists_ne_top hP σ
  have hb (j : ℤ) (hj : j ∈ P.newtonFace v σ) :=
    laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero
      (coeff_ne_zero_of_mem_newtonFace hj)
  constructor
  · intro hm
    rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl hu, degWidth_eq_toNat_sub] at hm
    have ha := hb _ hl.1
    have hz := hb _ hu.1
    rw [show P.laurentInfDegree = sInf (P.newtonFace v σ) by omega,
      show P.laurentSupDegree = sSup (P.newtonFace v σ) by omega]
    exact ⟨hl.1, hu.1⟩
  · rintro ⟨ha, hz⟩
    rw [degWidth_eq_toNat_sub]
    exact newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest
      ⟨ha, fun j hj ↦ (hb j hj).1⟩ ⟨hz, fun j hj ↦ (hb j hj).2⟩

/-- Over a division ring a nonzero operator has full slope multiplicity exactly when
both extremal exponents lie on the face. -/
theorem newtonSlopeMultiplicity_eq_degWidth_iff
    {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (hP : P ≠ 0)
    (v : AddValuation L (WithTop ℝ)) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = P.degWidth ↔
      P.laurentInfDegree ∈ P.newtonFace v σ ∧ P.laurentSupDegree ∈ P.newtonFace v σ :=
  newtonSlopeMultiplicity_eq_degWidth_iff_of_exists_ne_top (exists_valuation_coeff_ne_top hP v) σ

/-- A face has full width iff a lower bound of slope `σ` is sharp at both ends. -/
theorem newtonSlopeMultiplicity_eq_degWidth_iff_exists_forall_le_of_exists_ne_top
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    (hP : ∃ i, v (P.coeff i) ≠ ⊤) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = P.degWidth ↔ ∃ c : ℝ,
      v (P.coeff (ofAdd P.laurentInfDegree)) = ↑(c + σ * P.laurentInfDegree) ∧
      v (P.coeff (ofAdd P.laurentSupDegree)) = ↑(c + σ * P.laurentSupDegree) ∧
      ∀ j : ℤ, ↑(c + σ * j) ≤ v (P.coeff (ofAdd j)) := by
  rw [newtonSlopeMultiplicity_eq_degWidth_iff_of_exists_ne_top hP]
  constructor
  · rintro ⟨hl, hu⟩
    obtain ⟨c, hc, he⟩ := mem_newtonFace.mp hl
    exact ⟨c, he, (mem_newtonFace_iff_of_intSupportingValue_eq hc).mp hu,
      coe_le_intSupportingValue_iff.mp hc.ge⟩
  · rintro ⟨c, hl, hu, hb⟩
    have hc := intSupportingValue_eq_of_forall_le_of_eq hb hl
    exact ⟨mem_newtonFace.mpr ⟨c, hc, hl⟩, mem_newtonFace.mpr ⟨c, hc, hu⟩⟩

/-- The zero operator has no Newton slopes. -/
@[simp]
theorem newtonSlopeMultiplicity_zero (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (0 : SkewMonoidAlgebra K (Multiplicative ℤ)).newtonSlopeMultiplicity v σ = 0 := by
  simp [newtonSlopeMultiplicity, Int.csInf_empty, Int.csSup_empty]

/-- Exponent inversion negates the geometric slopes of a skew Laurent operator. -/
@[simp]
theorem newtonSlopeMultiplicity_invReverse [MulSemiringAction (Multiplicative ℤ) K]
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    (invReverse K P).newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v (-σ) := by
  rw [newtonSlopeMultiplicity_def, newtonSlopeMultiplicity_def, newtonFace_invReverse]
  let s := P.newtonFace v (-σ)
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [s] at hs
    simp [hs]
  · have hf : s.Finite := P.newtonFace_finite v (-σ)
    rw [Set.image_neg_eq_neg, csSup_neg hs hf.bddBelow, csInf_neg hs hf.bddAbove, neg_sub_neg]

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

/-- The tilted valuation bound predicate: every coefficient height lies on or above the line
`i ↦ r + γ * i`. -/
def IsTiltedBound (v : AddValuation K (WithTop ℝ)) (γ r : ℝ)
    (f : SkewMonoidAlgebra K (Multiplicative ℤ)) : Prop :=
  ∀ i : ℤ, ((r + γ * i : ℝ) : WithTop ℝ) ≤ v (f.coeff (ofAdd i))

/-- Unfolded characterization of `SkewMonoidAlgebra.IsTiltedBound`. -/
theorem isTiltedBound_iff {v : AddValuation K (WithTop ℝ)} {γ r : ℝ}
    {f : SkewMonoidAlgebra K (Multiplicative ℤ)} :
    IsTiltedBound v γ r f ↔ ∀ i : ℤ, ((r + γ * i : ℝ) : WithTop ℝ) ≤ v (f.coeff (ofAdd i)) :=
  Iff.rfl

/-- Extract the coefficient bound at exponent `i` from a tilted valuation bound. -/
theorem IsTiltedBound.le {v : AddValuation K (WithTop ℝ)} {γ r : ℝ}
    {f : SkewMonoidAlgebra K (Multiplicative ℤ)} (hf : IsTiltedBound v γ r f) (i : ℤ) :
    ((r + γ * i : ℝ) : WithTop ℝ) ≤ v (f.coeff (ofAdd i)) :=
  hf i

/-- A tilted valuation bound is a real lower bound on the supporting intercept. -/
theorem isTiltedBound_iff_coe_le_intSupportingValue {v : AddValuation K (WithTop ℝ)} {γ r : ℝ}
    {f : SkewMonoidAlgebra K (Multiplicative ℤ)} :
    IsTiltedBound v γ r f ↔ (r : EReal) ≤ intSupportingValue (fun n ↦ v (f.coeff (ofAdd n))) γ :=
  coe_le_intSupportingValue_iff.symm

/-- The zero operator satisfies every tilted valuation bound. -/
@[simp]
theorem isTiltedBound_zero (v : AddValuation K (WithTop ℝ)) (γ r : ℝ) :
    IsTiltedBound v γ r (0 : SkewMonoidAlgebra K (Multiplicative ℤ)) := fun _ ↦ by simp

/-- The identity operator satisfies the tilted valuation bound with intercept `0`. -/
@[simp]
theorem isTiltedBound_one (v : AddValuation K (WithTop ℝ)) (γ : ℝ) :
    IsTiltedBound v γ 0 (1 : SkewMonoidAlgebra K (Multiplicative ℤ)) := fun i ↦ by
  by_cases h : i = 0
  · subst h; simp
  · rw [one_def, coeff_single_apply, ite_eq_right fun h0 ↦ h (by
      simpa using congrArg toAdd h0), v.map_zero]
    exact le_top

/-- Sums preserve tilted valuation bounds. -/
theorem isTiltedBound_add {v : AddValuation K (WithTop ℝ)} {γ r : ℝ}
    {f g : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hf : IsTiltedBound v γ r f) (hg : IsTiltedBound v γ r g) :
    IsTiltedBound v γ r (f + g) := fun i ↦ by simpa using v.map_le_add (hf i) (hg i)

/-- Negation preserves tilted valuation bounds. -/
theorem isTiltedBound_neg {v : AddValuation K (WithTop ℝ)} {γ r : ℝ}
    {f : SkewMonoidAlgebra K (Multiplicative ℤ)} (hf : IsTiltedBound v γ r f) :
    IsTiltedBound v γ r (-f) := fun i ↦ by
  simpa using hf i

/-- Differences preserve tilted valuation bounds. -/
theorem isTiltedBound_sub {v : AddValuation K (WithTop ℝ)} {γ r : ℝ}
    {f g : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hf : IsTiltedBound v γ r f) (hg : IsTiltedBound v γ r g) :
    IsTiltedBound v γ r (f - g) := fun i ↦ by
  simpa only [coeff_sub, sub_apply] using v.map_le_sub (hf i) (hg i)

/-- Tilted valuation bounds are antitone in the intercept. -/
theorem isTiltedBound_mono {v : AddValuation K (WithTop ℝ)} {γ r₁ r₂ : ℝ}
    {f : SkewMonoidAlgebra K (Multiplicative ℤ)} (hr : r₁ ≤ r₂) (hf : IsTiltedBound v γ r₂ f) :
    IsTiltedBound v γ r₁ f := fun i ↦
  le_trans (WithTop.coe_le_coe.mpr (by gcongr)) (hf i)

/-- Filtering coefficients preserves tilted valuation bounds. -/
theorem isTiltedBound_filter {v : AddValuation K (WithTop ℝ)} {γ r : ℝ}
    (p : Multiplicative ℤ → Prop) [DecidablePred p]
    {f : SkewMonoidAlgebra K (Multiplicative ℤ)} (hf : IsTiltedBound v γ r f) :
    IsTiltedBound v γ r (f.filter p) := fun i ↦ by
  rw [coeff_filter]
  split_ifs
  exacts [hf i, by simp]

/-- Right multiplication by a unit monomial `single a 1` shifts the intercept of a tilted
valuation bound by `-γ * a.toAdd`. -/
theorem isTiltedBound_mul_single_one [MulSemiringAction (Multiplicative ℤ) K]
    {v : AddValuation K (WithTop ℝ)} {γ r : ℝ} (a : Multiplicative ℤ)
    {f : SkewMonoidAlgebra K (Multiplicative ℤ)} (hf : IsTiltedBound v γ r f) :
    IsTiltedBound v γ (r - γ * a.toAdd) (f * single a 1) := fun i ↦ by
  rw [coeff_mul_single_ofAdd, smul_one, mul_one]
  convert hf (i - a.toAdd) using 2
  push_cast
  ring

/-- Every skew Laurent operator admits a tilted valuation bound. -/
theorem exists_isTiltedBound {v : AddValuation K (WithTop ℝ)} {γ : ℝ}
    (f : SkewMonoidAlgebra K (Multiplicative ℤ)) :
    ∃ r : ℝ, IsTiltedBound v γ r f := by
  rcases f.support.eq_empty_or_nonempty with h | hs
  · exact ⟨0, by rw [support_eq_empty.mp h]; exact isTiltedBound_zero v γ 0⟩
  obtain ⟨a, _, hmin⟩ :=
    Finset.exists_min_image f.support (fun b ↦ (v (f.coeff b)).untop₀ - γ * b.toAdd) hs
  refine ⟨(v (f.coeff a)).untop₀ - γ * a.toAdd, fun i ↦ ?_⟩
  by_cases hi : v (f.coeff (ofAdd i)) = ⊤
  · simp [hi]
  have hmem : ofAdd i ∈ f.support := mem_support_iff.mpr fun h0 ↦ hi (by simp [h0])
  rw [← WithTop.coe_untop₀_of_ne_top hi, WithTop.coe_le_coe]
  exact le_sub_iff_add_le.mp (by simpa only [toAdd_ofAdd] using hmin (ofAdd i) hmem)

/-- Products add the intercepts of tilted valuation bounds when the coefficient action preserves
the valuation. -/
theorem isTiltedBound_mul [MulSemiringAction (Multiplicative ℤ) K]
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {γ r₁ r₂ : ℝ} {f g : SkewMonoidAlgebra K (Multiplicative ℤ)}
    (hf : IsTiltedBound v γ r₁ f) (hg : IsTiltedBound v γ r₂ g) :
    IsTiltedBound v γ (r₁ + r₂) (f * g) := by
  intro i
  rw [coeff_mul_left, Finsupp.sum]
  refine v.map_le_sum fun a _ ↦ ?_
  have hline : r₁ + r₂ + γ * i = (r₁ + γ * a.toAdd) + (r₂ + γ * (i - a.toAdd : ℤ)) := by
    push_cast
    ring
  rw [hline, WithTop.coe_add, v.map_mul, hv, inv_mul_eq_div]
  exact add_le_add (by simpa [ofAdd_toAdd] using hf a.toAdd)
    (by simpa [ofAdd_sub, ofAdd_toAdd] using hg (i - a.toAdd))

/-- If a coefficient at `d` has valuation `0` and all other coefficients lie strictly above the
line of slope `γ` through `(d, 0)`, then the Newton face at `γ` is `{d}`. -/
theorem newtonFace_eq_singleton_of_isTiltedBound_val_zero
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    {γ ε : ℝ} {d : ℤ} (hε : 0 < ε) (hv0 : v (P.coeff (ofAdd d)) = 0)
    (hb : ∀ i : ℤ, i ≠ d → ((-γ * d + ε + γ * i : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd i))) :
    P.newtonFace v γ = {d} := by
  have hd : v (P.coeff (ofAdd d)) = (((-γ * d) + γ * d : ℝ) : WithTop ℝ) := by simp [hv0]
  have hle (i : ℤ) : (((-γ * d) + γ * i : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd i)) := by
    by_cases hid : i = d
    · subst hid; exact hd.ge
    exact le_trans (WithTop.coe_le_coe.mpr (by linarith)) (hb i hid)
  have hc := intSupportingValue_eq_of_forall_le_of_eq hle hd
  ext i
  rw [mem_newtonFace_iff_of_intSupportingValue_eq hc, Set.mem_singleton_iff]
  refine ⟨fun hi ↦ by_contra fun hid ↦ ?_, fun hi ↦ hi ▸ hd⟩
  have hbi := hb i hid
  rw [hi, WithTop.coe_le_coe] at hbi
  linarith

/-- If `Q - 1` satisfies a positive tilted valuation bound at slope `γ`, then `Q` has Newton
face `{0}` at `γ` and nonzero constant coefficient. -/
theorem newtonFace_eq_singleton_zero_of_isTiltedBound_sub_one
    {Q : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)}
    {γ ε : ℝ} (hε : 0 < ε) (hb : IsTiltedBound v γ ε (Q - 1)) :
    Q.newtonFace v γ = {0} ∧ Q.coeff 1 ≠ 0 := by
  have hb0 : (ε : WithTop ℝ) ≤ v (Q.coeff 1 - 1) := by
    simpa using hb 0
  have hq0 : v (Q.coeff 1) = 0 :=
    (v.map_eq_of_lt_sub
      (by simpa [v.map_one] using lt_of_lt_of_le (WithTop.coe_pos.mpr hε) hb0)).trans
      v.map_one
  refine ⟨newtonFace_eq_singleton_of_isTiltedBound_val_zero hε (by simpa [ofAdd_zero] using hq0)
    fun i hi ↦ ?_, fun hz ↦ by rw [hz, v.map_zero] at hq0; exact WithTop.top_ne_zero hq0⟩
  have hbi := hb i
  rw [coeff_sub, sub_apply, one_def, coeff_single_apply,
    ite_eq_right (fun h ↦ hi (ofAdd.injective (by simpa using h.symm)).symm), sub_zero] at hbi
  simpa using hbi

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
  have hline : c + d + σ * n = (c + σ * a.toAdd) + (d + σ * (n - a.toAdd : ℤ)) := by
    push_cast
    ring
  dsimp only
  rw [hline, WithTop.coe_add, v.map_mul, hv, inv_mul_eq_div,
    mem_newtonFace_iff_of_intSupportingValue_eq hc, mem_newtonFace_iff_of_intSupportingValue_eq hd]
  simp only [ofAdd_sub, ofAdd_toAdd] at hp hq ⊢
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
/-- Multiplicities add under multiplication when both factors have a coefficient of finite
valuation and the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_mul_of_exists_ne_top
    (hP : ∃ i, v (P.coeff i) ≠ ⊤) (hQ : ∃ i, v (Q.coeff i) ≠ ⊤) :
    (P * Q).newtonSlopeMultiplicity v σ =
      P.newtonSlopeMultiplicity v σ + Q.newtonSlopeMultiplicity v σ := by
  obtain ⟨hlP, huP⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace_of_exists_ne_top hP σ
  obtain ⟨hlQ, huQ⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace_of_exists_ne_top hQ σ
  obtain ⟨hl, hu⟩ := isLeast_add_and_isGreatest_add_newtonFace_mul hv hlP huP hlQ huQ
  rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl hu,
    newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hlP huP,
    newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hlQ huQ]
  have := hlP.2 huP.1
  have := hlQ.2 huQ.1
  omega

omit hc hd in
/-- Supporting intercepts add when both factors have a coefficient of finite valuation
and the action preserves the valuation. -/
theorem intSupportingValue_coeff_mul_of_exists_ne_top
    (hP : ∃ i, v (P.coeff i) ≠ ⊤) (hQ : ∃ i, v (Q.coeff i) ≠ ⊤) :
    intSupportingValue (fun n ↦ v ((P * Q).coeff (ofAdd n))) σ =
      intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ +
        intSupportingValue (fun n ↦ v (Q.coeff (ofAdd n))) σ := by
  obtain ⟨hlP, huP⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace_of_exists_ne_top hP σ
  obtain ⟨hlQ, huQ⟩ := isLeast_csInf_and_isGreatest_csSup_newtonFace_of_exists_ne_top hQ σ
  obtain ⟨c, hc, _⟩ := mem_newtonFace.mp hlP.1
  obtain ⟨d, hd, _⟩ := mem_newtonFace.mp hlQ.1
  rw [hc, hd, ← EReal.coe_add]
  exact (newtonFace_mul_aux hv hc hd hlP huP hlQ huQ).1

end Mul

/-- An operator whose coefficients all have infinite valuation has zero multiplicity at every
geometric slope. -/
theorem newtonSlopeMultiplicity_eq_zero_of_forall_eq_top
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} {v : AddValuation K (WithTop ℝ)} {σ : ℝ}
    (h : ∀ i, v (P.coeff i) = ⊤) : P.newtonSlopeMultiplicity v σ = 0 := by
  have hface : P.newtonFace v σ = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty, newtonFace_nonempty_iff]
    simp [h]
  simp [newtonSlopeMultiplicity, hface, Int.csInf_empty, Int.csSup_empty]

/-- An operator of support width zero, that is zero or a Laurent monomial, has multiplicity zero
at every geometric slope. -/
theorem newtonSlopeMultiplicity_eq_zero_of_degWidth_eq_zero
    {P : SkewMonoidAlgebra K (Multiplicative ℤ)} (hP : P.degWidth = 0)
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) : P.newtonSlopeMultiplicity v σ = 0 := by
  rcases eq_or_ne P 0 with rfl | hP0
  · exact newtonSlopeMultiplicity_zero v σ
  · obtain ⟨a, c, -, rfl⟩ := (degWidth_eq_zero_iff_exists_single hP0).mp hP
    exact newtonSlopeMultiplicity_single a c

section UnitMul

variable [MulSemiringAction (Multiplicative ℤ) K]
  {P Q : SkewMonoidAlgebra K (Multiplicative ℤ)}
  {v : AddValuation K (WithTop ℝ)} {σ : ℝ}
  (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)

include hv in
/-- A unit has multiplicity zero at every geometric slope when the coefficient action
preserves the valuation. -/
theorem newtonSlopeMultiplicity_eq_zero_of_isUnit (hP : IsUnit P) :
    P.newtonSlopeMultiplicity v σ = 0 := by
  obtain ⟨u, rfl⟩ := hP
  have h := newtonSlopeMultiplicity_mul_of_exists_ne_top (σ := σ) hv
    (exists_valuation_coeff_ne_top_of_isUnit u.isUnit)
    (exists_valuation_coeff_ne_top_of_isUnit u⁻¹.isUnit)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, newtonSlopeMultiplicity_one] at h
  exact Nat.eq_zero_of_add_eq_zero_right h.symm

include hv in
/-- Right multiplication by a unit preserves the multiplicity at every geometric slope when
the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_mul_right_of_isUnit (hQ : IsUnit Q) :
    (P * Q).newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v σ := by
  by_cases hP : ∃ i, v (P.coeff i) ≠ ⊤
  · rw [newtonSlopeMultiplicity_mul_of_exists_ne_top hv hP
      (exists_valuation_coeff_ne_top_of_isUnit hQ),
      newtonSlopeMultiplicity_eq_zero_of_isUnit hv hQ, add_zero]
  · push Not at hP
    rw [newtonSlopeMultiplicity_eq_zero_of_forall_eq_top
        (forall_valuation_coeff_eq_top_mul_right hP),
      newtonSlopeMultiplicity_eq_zero_of_forall_eq_top hP]

include hv in
/-- Left multiplication by a unit preserves the multiplicity at every geometric slope when
the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_mul_left_of_isUnit (hP : IsUnit P) :
    (P * Q).newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  by_cases hQ : ∃ i, v (Q.coeff i) ≠ ⊤
  · rw [newtonSlopeMultiplicity_mul_of_exists_ne_top hv
      (exists_valuation_coeff_ne_top_of_isUnit hP) hQ,
      newtonSlopeMultiplicity_eq_zero_of_isUnit hv hP, zero_add]
  · push Not at hQ
    rw [newtonSlopeMultiplicity_eq_zero_of_forall_eq_top
        (forall_valuation_coeff_eq_top_mul_left hv hQ),
      newtonSlopeMultiplicity_eq_zero_of_forall_eq_top hQ]

end UnitMul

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
  exact intSupportingValue_coeff_mul_of_exists_ne_top hv
    (exists_valuation_coeff_ne_top hP v) (exists_valuation_coeff_ne_top hQ v)

include hv in
/-- The multiplicities of any geometric slope add under multiplication of nonzero skew
Laurent operators when the coefficient action preserves the valuation. -/
theorem newtonSlopeMultiplicity_mul (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).newtonSlopeMultiplicity v σ =
      P.newtonSlopeMultiplicity v σ + Q.newtonSlopeMultiplicity v σ :=
  newtonSlopeMultiplicity_mul_of_exists_ne_top hv
    (exists_valuation_coeff_ne_top hP v) (exists_valuation_coeff_ne_top hQ v)

/-- Scaling an operator with no negative terms and Newton face `{0}` at `γ` on the left by the
inverse of its constant coefficient keeps it without negative terms and with face `{0}`, and
makes its constant coefficient one. This is the normalization used before splitting off the
contact term with `exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton`. The scalar
sits at `Φ⁰` (exponent `0`), where the coefficient action is trivial. -/
theorem coeff_and_newtonFace_single_inv_mul {γ : ℝ}
    (hs : ∀ i : ℤ, i < 0 → P.coeff (ofAdd i) = 0) (hface : P.newtonFace v γ = {0}) :
    (∀ i : ℤ, i < 0 → (single 1 (P.coeff 1)⁻¹ * P).coeff (ofAdd i) = 0) ∧
      (single 1 (P.coeff 1)⁻¹ * P).coeff (ofAdd 0) = 1 ∧
      (single 1 (P.coeff 1)⁻¹ * P).newtonFace v γ = {0} := by
  have h₀ : P.coeff 1 ≠ 0 := by simpa using coeff_ne_zero_of_newtonFace_eq_singleton hface
  refine ⟨fun i hi ↦ by simp [hs i hi], by simp [inv_mul_cancel₀ h₀], ?_⟩
  have hc : v (P.coeff 1)⁻¹ ≠ ⊤ := v.ne_top_iff.mpr (inv_ne_zero h₀)
  rw [newtonFace_eq_image_add_of_val_shift (P := P) (k := 0) (v (P.coeff 1)⁻¹).untop₀ fun i ↦ by
    rw [coeff_single_mul_ofAdd, one_smul, v.map_mul, WithTop.coe_untop₀_of_ne_top hc, toAdd_one,
      sub_zero], hface]
  simp

omit [MulSemiringAction (Multiplicative ℤ) L] in
/-- Only the zero operator satisfies every tilted valuation bound at a fixed slope. -/
theorem eq_zero_of_forall_isTiltedBound {v : AddValuation L (WithTop ℝ)} {γ : ℝ}
    {f : SkewMonoidAlgebra L (Multiplicative ℤ)} (hf : ∀ r : ℝ, IsTiltedBound v γ r f) :
    f = 0 := by
  by_contra hf0
  obtain ⟨_, hi⟩ := newtonFace_nonempty hf0 v γ
  obtain ⟨c, hc, _⟩ := mem_newtonFace.mp hi
  have hle := (isTiltedBound_iff_coe_le_intSupportingValue.mp (hf (c + 1))).trans_eq hc
  rw [EReal.coe_le_coe_iff] at hle
  linarith

omit [MulSemiringAction (Multiplicative ℤ) L] in
/-- Subtracting a normalized singleton contact term raises the tilted valuation bound strictly
above the supporting line. -/
theorem exists_pos_isTiltedBound_sub_single_of_newtonFace_eq_singleton
    {v : AddValuation L (WithTop ℝ)} {P : SkewMonoidAlgebra L (Multiplicative ℤ)}
    {γ : ℝ} {d : ℤ} (hface : P.newtonFace v γ = {d}) (hcoeff : P.coeff (ofAdd d) = 1) :
    ∃ ε : ℝ, 0 < ε ∧ IsTiltedBound v γ (-γ * d + ε) (P - single (ofAdd d) 1) := by
  obtain ⟨c, hc, hcd⟩ := mem_newtonFace.mp (hface ▸ Set.mem_singleton d)
  rw [hcoeff, v.map_one, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hcd
  set R := P - single (ofAdd d) 1
  rcases eq_or_ne R 0 with hR | hR
  · exact ⟨1, zero_lt_one, by simp [hR]⟩
  obtain ⟨i₀, hi₀⟩ := newtonFace_nonempty hR v γ
  obtain ⟨c', hc', hi₀_eq⟩ := mem_newtonFace.mp hi₀
  have hid : i₀ ≠ d := by
    rintro rfl
    exact coeff_ne_zero_of_mem_newtonFace hi₀ (by simp [R, hcoeff])
  have hR_i₀ : R.coeff (ofAdd i₀) = P.coeff (ofAdd i₀) := by
    simp [R, ofAdd.injective.eq_iff, hid.symm]
  have hlt := lt_of_le_of_ne (coe_le_intSupportingValue_iff.mp hc.ge i₀) fun h ↦ by
    have : i₀ ∈ P.newtonFace v γ := (mem_newtonFace_iff_of_intSupportingValue_eq hc).mpr h.symm
    simp [hface, hid] at this
  rw [← hR_i₀, hi₀_eq, WithTop.coe_lt_coe] at hlt
  have hε : 0 < c' + γ * d := by linarith
  refine ⟨c' + γ * d, hε, isTiltedBound_iff_coe_le_intSupportingValue.mpr ?_⟩
  simpa [neg_mul, add_assoc] using hc'.ge

end DivisionRing

/-! ### Equivariant coefficient maps -/

/-- An equivariant coefficient map that scales valuations by a positive factor `r` preserves
Newton faces after scaling the geometric slope by `r`. -/
theorem newtonFace_mapRingHom {K L : Type*} [Ring K] [Ring L]
    [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]
    (f : K →+*[Multiplicative ℤ] L)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (σ : ℝ) :
    (mapRingHom f P).newtonFace vL (r * σ) = P.newtonFace vK σ := by
  ext i
  rw [← neg_neg (r * σ), ← neg_neg σ, mem_newtonFace_neg_iff_upper, mem_newtonFace_neg_iff_upper]
  simp only [coeff_mapRingHom, hval, ne_eq, WithTop.map_eq_top_iff, WithTop.untop₀_map_mul,
    neg_neg]
  refine and_congr_right fun _ ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  have hL : -(r * (vK (P.coeff (ofAdd n))).untop₀) - -(r * σ) * (n : ℝ) =
      r * (-(vK (P.coeff (ofAdd n))).untop₀ - -σ * (n : ℝ)) := by ring
  have hR : -(r * (vK (P.coeff (ofAdd i))).untop₀) - -(r * σ) * (i : ℝ) =
      r * (-(vK (P.coeff (ofAdd i))).untop₀ - -σ * (i : ℝ)) := by ring
  rw [hL, hR]; exact mul_le_mul_iff_right₀ hr

/-- An equivariant coefficient map that scales valuations by a positive factor `r` preserves
Newton slope multiplicities after scaling the geometric slope by `r`. -/
theorem newtonSlopeMultiplicity_mapRingHom {K L : Type*} [Ring K] [Ring L]
    [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]
    (f : K →+*[Multiplicative ℤ] L)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (σ : ℝ) :
    (mapRingHom f P).newtonSlopeMultiplicity vL (r * σ) = P.newtonSlopeMultiplicity vK σ := by
  rw [newtonSlopeMultiplicity_def, newtonSlopeMultiplicity_def, newtonFace_mapRingHom f hr hval]

end SkewMonoidAlgebra
