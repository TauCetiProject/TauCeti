/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Convex.Sequence.FiniteSlopeMultiset
import TauCeti.Analysis.Convex.Sequence.Vertex
import TauCeti.Data.Rat.NumDenDvd

/-!
# Global invariants of skew Laurent Newton polygons

Over any ring, the contact points of a lower Newton face give finite support and, for integral
finite valuations, rationality
for `SkewMonoidAlgebra.newtonSlopeMultiplicity`. For a nonzero skew Laurent operator `P` with
finite endpoint valuations, translating its support interval to `[0, degWidth P]` gives a finite
convex polygon represented by `TauCeti.FiniteSlopeData`. The slope multiset gives the width and
weighted-sum identities. The two formulas
`finsum_newtonSlopeMultiplicity_eq_degWidth_of_finite_endpoints`
and `finsum_mul_newtonSlopeMultiplicity_of_finite_endpoints` apply over rings.

* `finite_support_newtonSlopeMultiplicity`: only finitely many geometric slopes have nonzero
  multiplicity;
* `finsum_newtonSlopeMultiplicity_eq_degWidth`: the multiplicities sum to `P.degWidth`;
* `finsum_mul_newtonSlopeMultiplicity`: the slope-weighted sum equals the valuation difference
  `v (coeff laurentSupDegree P) - v (coeff laurentInfDegree P)` when `P ≠ 0` and is zero for
  `P = 0`, since `untop₀` sends the valuation of zero to zero;
* `exists_rat_eq_and_den_dvd_of_newtonSlopeMultiplicity_ne_zero`: for integral valuations, every
  slope of positive multiplicity is rational with reduced denominator dividing its multiplicity.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1 and Theorem 2.2.1.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
-/

public noncomputable section

open Multiplicative TauCeti

namespace SkewMonoidAlgebra

variable {L : Type*} [Ring L]

section Bridge

variable {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (v : AddValuation L (WithTop ℝ))

/-- Coefficient valuations of `P`, shifted so that the least support exponent sits at `0`. -/
private def shiftedHeights (P : SkewMonoidAlgebra L (Multiplicative ℤ))
    (v : AddValuation L (WithTop ℝ)) (k : ℕ) : WithTop ℝ :=
  v (P.coeff (ofAdd (P.laurentInfDegree + k)))

private def FiniteEndpoints (P : SkewMonoidAlgebra L (Multiplicative ℤ))
    (v : AddValuation L (WithTop ℝ)) : Prop :=
  v (P.coeff (ofAdd P.laurentInfDegree)) ≠ ⊤ ∧ v (P.coeff (ofAdd P.laurentSupDegree)) ≠ ⊤

private theorem shiftedHeights_eq_top_of_gt {k : ℕ} (hk : P.degWidth < k) :
    shiftedHeights P v k = ⊤ := by
  have hgt : P.laurentSupDegree < P.laurentInfDegree + k := by
    have := laurentInfDegree_add_degWidth P
    omega
  rw [shiftedHeights, coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inr hgt),
    v.map_zero]

private theorem isAdmissible_shiftedHeights : IsAdmissible (shiftedHeights P v) :=
  isAdmissible_of_forall_gt fun _ hk ↦ shiftedHeights_eq_top_of_gt v hk

private theorem isLowerConvexEnvelope_shiftedHeights :
    IsLowerConvexEnvelope (shiftedHeights P v) (lowerConvexEnvelope (shiftedHeights P v)) :=
  isLowerConvexEnvelope_lowerConvexEnvelope (isAdmissible_shiftedHeights v)

private theorem lowerConvexEnvelope_shiftedHeights_ne_top_iff (hP : FiniteEndpoints P v) (n : ℕ) :
    lowerConvexEnvelope (shiftedHeights P v) n ≠ ⊤ ↔ 0 ≤ n ∧ n ≤ 0 + P.degWidth := by
  rw [lowerConvexEnvelope_ne_top_iff (isAdmissible_shiftedHeights v), zero_add]
  refine ⟨?_, fun ⟨_, hn⟩ ↦
    ⟨0, Nat.zero_le n, P.degWidth, hn, by simpa [shiftedHeights] using hP.1,
      by simpa [shiftedHeights, laurentInfDegree_add_degWidth] using hP.2⟩⟩
  rintro ⟨_, _, k, hnk, _, hk⟩
  refine ⟨Nat.zero_le n, le_trans hnk ?_⟩
  by_contra hlt
  exact hk (shiftedHeights_eq_top_of_gt v (not_le.mp hlt))

private def slopeData (hP : FiniteEndpoints P v) : FiniteSlopeData ℝ :=
  FiniteSlopeData.ofIsConvexSeq (isLowerConvexEnvelope_shiftedHeights v).isConvexSeq
    (lowerConvexEnvelope_shiftedHeights_ne_top_iff v hP)

private theorem heights_slopeData (hP : FiniteEndpoints P v) :
    (slopeData v hP).heights = lowerConvexEnvelope (shiftedHeights P v) :=
  FiniteSlopeData.heights_ofIsConvexSeq _ _

private theorem heights_slopeData_zero (hP : FiniteEndpoints P v) :
    (slopeData v hP).heights 0 = shiftedHeights P v 0 := by
  rw [heights_slopeData]
  exact lowerConvexEnvelope_eq_of_forall_lt (isAdmissible_shiftedHeights v) fun _ hn ↦
    (Nat.not_lt_zero _ hn).elim

private theorem heights_slopeData_degWidth (hP : FiniteEndpoints P v) :
    (slopeData v hP).heights P.degWidth = shiftedHeights P v P.degWidth := by
  rw [heights_slopeData]
  exact lowerConvexEnvelope_eq_of_forall_gt fun _ hk ↦ shiftedHeights_eq_top_of_gt v hk

private theorem shiftedSupportingLine_apply (σ c : ℝ) (k : ℕ) :
    c - σ * P.laurentInfDegree + σ * ((P.laurentInfDegree + (k : ℤ) : ℤ) : ℝ) =
      c + σ * (k : ℝ) := by
  push_cast
  ring

private theorem mem_supportingFace_shiftedHeights_iff {σ c : ℝ} {k : ℕ} :
    k ∈ supportingFace (shiftedHeights P v) σ c ↔
      v (P.coeff (ofAdd (P.laurentInfDegree + k))) =
        ((c - σ * P.laurentInfDegree + σ * ((P.laurentInfDegree + (k : ℤ) : ℤ) : ℝ) :
          ℝ) : WithTop ℝ) := by
  rw [mem_supportingFace, shiftedHeights, shiftedSupportingLine_apply]

private theorem intSupportingValue_eq_of_isSupportingLine_shiftedHeights
    {σ c : ℝ} {l : ℕ}
    (hcA : IsSupportingLine (shiftedHeights P v) σ c)
    (hlA : l ∈ supportingFace (shiftedHeights P v) σ c) :
    intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ =
      ((c - σ * P.laurentInfDegree : ℝ) : EReal) := by
  let d : ℝ := c - σ * P.laurentInfDegree
  have hle (n : ℤ) : ((d + σ * n : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd n)) := by
    by_cases hlo : n < P.laurentInfDegree
    · rw [coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inl hlo), v.map_zero]
      exact le_top
    have hk : P.laurentInfDegree + ((n - P.laurentInfDegree).toNat : ℤ) = n := by omega
    have h := (isSupportingLine_iff_forall.mp hcA) (n - P.laurentInfDegree).toNat
    rw [shiftedHeights, hk] at h
    have hline := shiftedSupportingLine_apply (P := P) σ c (n - P.laurentInfDegree).toNat
    rw [hk] at hline
    simpa only [d, hline] using h
  exact intSupportingValue_eq_of_forall_le_of_eq hle
    ((mem_supportingFace_shiftedHeights_iff v).mp hlA)

private theorem isLeast_and_isGreatest_newtonFace_of_shiftedHeights
    (hP : FiniteEndpoints P v) {σ : ℝ} {l u : ℕ}
    (hf : IsFiniteFace (slopeData v hP).heights σ l u) :
    IsLeast (P.newtonFace v σ) (P.laurentInfDegree + l) ∧
      IsGreatest (P.newtonFace v σ) (P.laurentInfDegree + u) := by
  have hh := heights_slopeData v hP ▸ isLowerConvexEnvelope_shiftedHeights (P := P) v
  obtain ⟨c, hcA, hl, hu⟩ := hh.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hf
  let d : ℝ := c - σ * P.laurentInfDegree
  have hd : intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = d :=
    intSupportingValue_eq_of_isSupportingLine_shiftedHeights v hcA hl.1
  have hcontact (k : ℕ) (hk : k ∈ supportingFace (shiftedHeights P v) σ c) :
      k ∈ (fun m : ℕ ↦ P.laurentInfDegree + m) ⁻¹' P.newtonFace v σ := by
    rw [Set.mem_preimage, mem_newtonFace_iff_of_intSupportingValue_eq hd]
    exact (mem_supportingFace_shiftedHeights_iff v).mp hk
  have hbound (n : ℤ) (hn : n ∈ P.newtonFace v σ) :
      P.laurentInfDegree + l ≤ n ∧ n ≤ P.laurentInfDegree + u := by
    have hne : P.coeff (ofAdd n) ≠ 0 := coeff_ne_zero_of_mem_newtonFace hn
    have hge := (laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero hne).1
    set k : ℕ := (n - P.laurentInfDegree).toNat
    have hk_eq : P.laurentInfDegree + k = n := by omega
    have hk_mem : k ∈ supportingFace (shiftedHeights P v) σ c := by
      rw [mem_supportingFace_shiftedHeights_iff, hk_eq]
      exact (mem_newtonFace_iff_of_intSupportingValue_eq hd).mp hn
    have hkl := hl.2 hk_mem
    have hku := hu.2 hk_mem
    exact ⟨by omega, by omega⟩
  exact ⟨⟨hcontact l hl.1, fun n hn ↦ (hbound n hn).1⟩,
    ⟨hcontact u hu.1, fun n hn ↦ (hbound n hn).2⟩⟩

private theorem newtonSlopeMultiplicity_eq_count_slopeMultiset (hP : FiniteEndpoints P v) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = (slopeData v hP).slopeMultiset.count σ := by
  obtain ⟨l, u, hf⟩ := (slopeData v hP).exists_isFiniteFace_heights σ
  obtain ⟨hl, hu⟩ := isLeast_and_isGreatest_newtonFace_of_shiftedHeights v hP hf
  rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl hu,
    FiniteSlopeData.count_slopeMultiset_of_isFiniteFace _ hf]
  omega

end Bridge

/-! ### Global Newton polygon invariants -/

section Ring

variable {A : Type*} [Ring A]

private theorem exists_contacts_of_newtonSlopeMultiplicity_ne_zero
    {P : SkewMonoidAlgebra A (Multiplicative ℤ)} {v : AddValuation A (WithTop ℝ)}
    {σ : ℝ} (hσ : P.newtonSlopeMultiplicity v σ ≠ 0) :
    ∃ i j : ℤ, i ∈ P.newtonFace v σ ∧ j ∈ P.newtonFace v σ ∧
      P.newtonSlopeMultiplicity v σ = (j - i).toNat ∧
      σ = ((v (P.coeff (ofAdd j))).untop₀ - (v (P.coeff (ofAdd i))).untop₀) /
        ((j - i).toNat : ℝ) := by
  have hn : (P.newtonFace v σ).Nonempty := by
    by_contra he
    exact hσ (by simp [newtonSlopeMultiplicity_def, Set.not_nonempty_iff_eq_empty.mp he])
  let i := sInf (P.newtonFace v σ)
  let j := sSup (P.newtonFace v σ)
  have hi : i ∈ P.newtonFace v σ := (hn.isLeast_csInf (P.newtonFace_finite v σ)).1
  have hj : j ∈ P.newtonFace v σ := (hn.isGreatest_csSup (P.newtonFace_finite v σ)).1
  refine ⟨i, j, hi, hj,
    newtonSlopeMultiplicity_def _ _ _, ?_⟩
  have hpos : 0 < (j - i).toNat := Nat.pos_of_ne_zero
    ((newtonSlopeMultiplicity_def P v σ).symm ▸ hσ)
  obtain ⟨c, hc, hci⟩ := mem_newtonFace.mp hi
  rw [hci, (mem_newtonFace_iff_of_intSupportingValue_eq hc).mp hj]
  apply (eq_div_iff (by positivity)).mpr
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]
  simp only [WithTop.untop₀_coe]
  ring

/-- Only finitely many slopes of a skew Laurent operator have positive multiplicity. -/
theorem finite_support_newtonSlopeMultiplicity
    (P : SkewMonoidAlgebra A (Multiplicative ℤ)) (v : AddValuation A (WithTop ℝ)) :
    (Function.support (P.newtonSlopeMultiplicity v)).Finite := by
  let s := P.support.finite_toSet.image toAdd
  let y (i : ℤ) := (v (P.coeff (ofAdd i))).untop₀
  refine ((s.prod s).image (fun p ↦ (y p.2 - y p.1) / ((p.2 - p.1).toNat : ℝ))).subset ?_
  intro σ hσ
  obtain ⟨i, j, hi, hj, _, he⟩ := exists_contacts_of_newtonSlopeMultiplicity_ne_zero hσ
  exact ⟨(i, j), ⟨⟨ofAdd i, mem_support_iff.mpr (coeff_ne_zero_of_mem_newtonFace hi), rfl⟩,
    ⟨ofAdd j, mem_support_iff.mpr (coeff_ne_zero_of_mem_newtonFace hj), rfl⟩⟩, he.symm⟩

/-- For an integer-valued additive valuation, every geometric slope of positive multiplicity of a
skew Laurent operator is rational, with reduced denominator dividing its multiplicity. -/
theorem exists_rat_eq_and_den_dvd_of_newtonSlopeMultiplicity_ne_zero
    {P : SkewMonoidAlgebra A (Multiplicative ℤ)} {v : AddValuation A (WithTop ℝ)}
    (hint : ∀ x : A, v x ≠ ⊤ → ∃ z : ℤ, v x = ((z : ℝ) : WithTop ℝ))
    {σ : ℝ} (hσ : P.newtonSlopeMultiplicity v σ ≠ 0) :
    ∃ q : ℚ, (q : ℝ) = σ ∧ q.den ∣ P.newtonSlopeMultiplicity v σ := by
  obtain ⟨i, j, hi, hj, hm, he⟩ := exists_contacts_of_newtonSlopeMultiplicity_ne_zero hσ
  obtain ⟨_, _, hi⟩ := mem_newtonFace.mp hi
  obtain ⟨_, _, hj⟩ := mem_newtonFace.mp hj
  obtain ⟨a, ha⟩ := hint _ (hi.symm ▸ WithTop.coe_ne_top)
  obtain ⟨b, hb⟩ := hint _ (hj.symm ▸ WithTop.coe_ne_top)
  rw [hm] at hσ ⊢
  refine ⟨(b - a : ℤ) / ((j - i).toNat : ℚ), ?_,
    (Rat.den_dvd_iff_exists_eq_intCast_div hσ).mpr ⟨b - a, rfl⟩⟩
  rw [he, ha, hb]
  simp

end Ring

/-- Over any ring, the multiplicities sum to the support width provided the lowest and
highest coefficients of a nonzero operator have finite valuations. -/
theorem finsum_newtonSlopeMultiplicity_eq_degWidth_of_finite_endpoints
    (P : SkewMonoidAlgebra L (Multiplicative ℤ)) (v : AddValuation L (WithTop ℝ))
    (hlo : P ≠ 0 → v (P.coeff (ofAdd P.laurentInfDegree)) ≠ ⊤)
    (hhi : P ≠ 0 → v (P.coeff (ofAdd P.laurentSupDegree)) ≠ ⊤) :
    ∑ᶠ σ : ℝ, P.newtonSlopeMultiplicity v σ = P.degWidth := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hP : FiniteEndpoints P v := ⟨hlo hP, hhi hP⟩
  simp_rw [newtonSlopeMultiplicity_eq_count_slopeMultiset v hP]
  have hcount := Multiset.finsum_count_eq_card (R := ℕ) (slopeData v hP).slopeMultiset
  simp only [Nat.cast_id] at hcount
  rw [hcount, FiniteSlopeData.card_slopeMultiset]
  exact FiniteSlopeData.ofIsConvexSeq_length _ _

/-- The slope-weighted sum of multiplicities of a skew Laurent operator equals the valuation
difference between its highest and lowest nonzero coefficients for `P ≠ 0`. Both sides are zero
for `P = 0`, using `untop₀` on the right. This holds over any ring when a nonzero operator has
finite valuations at both endpoints. -/
theorem finsum_mul_newtonSlopeMultiplicity_of_finite_endpoints
    (P : SkewMonoidAlgebra L (Multiplicative ℤ)) (v : AddValuation L (WithTop ℝ))
    (hlo : P ≠ 0 → v (P.coeff (ofAdd P.laurentInfDegree)) ≠ ⊤)
    (hhi : P ≠ 0 → v (P.coeff (ofAdd P.laurentSupDegree)) ≠ ⊤) :
    ∑ᶠ σ : ℝ, σ * (P.newtonSlopeMultiplicity v σ : ℝ) =
      (v (P.coeff (ofAdd P.laurentSupDegree))).untop₀ -
        (v (P.coeff (ofAdd P.laurentInfDegree))).untop₀ := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hP : FiniteEndpoints P v := ⟨hlo hP, hhi hP⟩
  let s := (slopeData v hP).slopeMultiset
  have hweighted : ∑ᶠ σ : ℝ, σ * (P.newtonSlopeMultiplicity v σ : ℝ) = s.sum := by
    calc
      _ = ∑ᶠ σ, s.count σ • σ := finsum_congr fun σ ↦ by
        rw [newtonSlopeMultiplicity_eq_count_slopeMultiset v hP, nsmul_eq_mul, mul_comm]
      _ = s.sum := by
        simpa only [Multiset.map_id'] using Multiset.finsum_count_nsmul_eq_sum_map s (fun σ ↦ σ)
  have hstart : (slopeData v hP).start = 0 := FiniteSlopeData.ofIsConvexSeq_start _ _
  have hlen : (slopeData v hP).length = P.degWidth := FiniteSlopeData.ofIsConvexSeq_length _ _
  rw [hweighted, FiniteSlopeData.sum_slopeMultiset]
  simp only [hstart, hlen, zero_add, heights_slopeData_degWidth v hP, heights_slopeData_zero v hP,
    shiftedHeights, laurentInfDegree_add_degWidth, Nat.cast_zero, add_zero]

/-- The geometric slope multiplicities of a skew Laurent operator sum to its support width
`P.degWidth`. -/
theorem finsum_newtonSlopeMultiplicity_eq_degWidth
    {L : Type*} [DivisionRing L]
    (P : SkewMonoidAlgebra L (Multiplicative ℤ)) (v : AddValuation L (WithTop ℝ)) :
    ∑ᶠ σ : ℝ, P.newtonSlopeMultiplicity v σ = P.degWidth := by
  refine finsum_newtonSlopeMultiplicity_eq_degWidth_of_finite_endpoints P v ?_ ?_
  · exact fun hP ↦ v.ne_top_iff.mpr (coeff_laurentInfDegree_ne_zero hP)
  · exact fun hP ↦ v.ne_top_iff.mpr (coeff_laurentSupDegree_ne_zero hP)

/-- The slope-weighted sum of multiplicities of a skew Laurent operator equals the valuation
difference between its highest and lowest nonzero coefficients for `P ≠ 0`. Both sides are zero
for `P = 0`, using `untop₀` on the right. -/
theorem finsum_mul_newtonSlopeMultiplicity
    {L : Type*} [DivisionRing L]
    (P : SkewMonoidAlgebra L (Multiplicative ℤ)) (v : AddValuation L (WithTop ℝ)) :
    ∑ᶠ σ : ℝ, σ * (P.newtonSlopeMultiplicity v σ : ℝ) =
      (v (P.coeff (ofAdd P.laurentSupDegree))).untop₀ -
        (v (P.coeff (ofAdd P.laurentInfDegree))).untop₀ := by
  refine finsum_mul_newtonSlopeMultiplicity_of_finite_endpoints P v ?_ ?_
  · exact fun hP ↦ v.ne_top_iff.mpr (coeff_laurentInfDegree_ne_zero hP)
  · exact fun hP ↦ v.ne_top_iff.mpr (coeff_laurentSupDegree_ne_zero hP)

end SkewMonoidAlgebra
