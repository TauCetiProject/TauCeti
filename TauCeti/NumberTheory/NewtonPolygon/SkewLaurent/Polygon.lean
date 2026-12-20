/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
import TauCeti.Analysis.Convex.Sequence.Envelope
import TauCeti.Analysis.Convex.Sequence.FiniteSlopeMultiset
import TauCeti.Analysis.Convex.Sequence.Rationality
import TauCeti.Analysis.Convex.Sequence.SlopeData.Basic
import TauCeti.Analysis.Convex.Sequence.Vertex

/-!
# Global invariants of skew Laurent Newton polygons

For a skew Laurent operator `P` over a division ring `L` with an additive valuation
`v : AddValuation L (WithTop ℝ)`, shifting the support interval `[laurentInfDegree P,
laurentSupDegree P]` to `[0, degWidth P]` produces a finite convex polygon represented by
`TauCeti.FiniteSlopeData`. Reading off its slope multiset gives four global properties of
`SkewMonoidAlgebra.newtonSlopeMultiplicity`:

* `finite_support_newtonSlopeMultiplicity`: only finitely many geometric slopes have nonzero
  multiplicity;
* `finsum_newtonSlopeMultiplicity_eq_degWidth`: the multiplicities sum to `P.degWidth`;
* `finsum_mul_newtonSlopeMultiplicity`: the slope-weighted sum equals the valuation difference
  `v (coeff laurentSupDegree P) - v (coeff laurentInfDegree P)`;
* `exists_rat_eq_and_den_dvd_newtonSlopeMultiplicity`: for an integer-valued valuation, every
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

variable {L : Type*} [DivisionRing L]

section Bridge

variable {P : SkewMonoidAlgebra L (Multiplicative ℤ)} (v : AddValuation L (WithTop ℝ))

/-- Coefficient valuations of `P`, shifted so that the least support exponent sits at `0`. -/
private def shiftedHeights (P : SkewMonoidAlgebra L (Multiplicative ℤ))
    (v : AddValuation L (WithTop ℝ)) (k : ℕ) : WithTop ℝ :=
  v (P.coeff (ofAdd (P.laurentInfDegree + k)))

private theorem laurentInfDegree_add_degWidth (P : SkewMonoidAlgebra L (Multiplicative ℤ)) :
    P.laurentInfDegree + P.degWidth = P.laurentSupDegree := by
  have hle := P.laurentInfDegree_le_laurentSupDegree
  rw [degWidth_eq_toNat_sub]
  omega

private theorem shiftedHeights_zero_ne_top (hP : P ≠ 0) :
    shiftedHeights P v 0 ≠ ⊤ := by
  simp only [shiftedHeights, Nat.cast_zero, add_zero]
  exact v.ne_top_iff.mpr (coeff_laurentInfDegree_ne_zero hP)

private theorem shiftedHeights_degWidth_ne_top (hP : P ≠ 0) :
    shiftedHeights P v P.degWidth ≠ ⊤ := by
  rw [shiftedHeights, laurentInfDegree_add_degWidth]
  exact v.ne_top_iff.mpr (coeff_laurentSupDegree_ne_zero hP)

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

private theorem lowerConvexEnvelope_shiftedHeights_ne_top_iff (hP : P ≠ 0) (n : ℕ) :
    lowerConvexEnvelope (shiftedHeights P v) n ≠ ⊤ ↔ 0 ≤ n ∧ n ≤ 0 + P.degWidth := by
  rw [lowerConvexEnvelope_ne_top_iff (isAdmissible_shiftedHeights v), zero_add]
  refine ⟨?_, fun ⟨_, hn⟩ ↦
    ⟨0, Nat.zero_le n, P.degWidth, hn, shiftedHeights_zero_ne_top v hP,
      shiftedHeights_degWidth_ne_top v hP⟩⟩
  rintro ⟨_, _, k, hnk, _, hk⟩
  refine ⟨Nat.zero_le n, le_trans hnk ?_⟩
  by_contra hlt
  exact hk (shiftedHeights_eq_top_of_gt v (not_le.mp hlt))

private def slopeData (hP : P ≠ 0) : FiniteSlopeData ℝ :=
  FiniteSlopeData.ofIsConvexSeq (isLowerConvexEnvelope_shiftedHeights v).isConvexSeq
    (lowerConvexEnvelope_shiftedHeights_ne_top_iff v hP)

private theorem heights_slopeData (hP : P ≠ 0) :
    (slopeData v hP).heights = lowerConvexEnvelope (shiftedHeights P v) :=
  FiniteSlopeData.heights_ofIsConvexSeq _ _

private theorem heights_slopeData_zero (hP : P ≠ 0) :
    (slopeData v hP).heights 0 = shiftedHeights P v 0 := by
  rw [heights_slopeData]
  exact lowerConvexEnvelope_eq_of_forall_lt (isAdmissible_shiftedHeights v) fun _ hn ↦
    (Nat.not_lt_zero _ hn).elim

private theorem heights_slopeData_degWidth (hP : P ≠ 0) :
    (slopeData v hP).heights P.degWidth = shiftedHeights P v P.degWidth := by
  rw [heights_slopeData]
  exact lowerConvexEnvelope_eq_of_forall_gt fun _ hk ↦ shiftedHeights_eq_top_of_gt v hk

private theorem isFiniteFace_supportingFace (hP : P ≠ 0) (σ : ℝ) :
    ∃ l u : ℕ, IsFiniteFace (slopeData v hP).heights σ l u :=
  (slopeData v hP).exists_isFiniteFace_heights σ

private theorem intSupportingValue_eq_of_isSupportingLine_shiftedHeights
    {σ c : ℝ} {l : ℕ}
    (hcA : IsSupportingLine (shiftedHeights P v) σ c)
    (hlA : l ∈ supportingFace (shiftedHeights P v) σ c) :
    intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ =
      ((c - σ * P.laurentInfDegree : ℝ) : EReal) := by
  let d : ℝ := c - σ * P.laurentInfDegree
  have hline (n : ℤ) : d + σ * n = c + σ * ((n - P.laurentInfDegree : ℤ) : ℝ) := by
    dsimp [d]; push_cast; ring
  have hle (n : ℤ) : ((d + σ * n : ℝ) : WithTop ℝ) ≤ v (P.coeff (ofAdd n)) := by
    by_cases hlo : n < P.laurentInfDegree
    · rw [coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (.inl hlo), v.map_zero]
      exact le_top
    have hk : P.laurentInfDegree + ((n - P.laurentInfDegree).toNat : ℤ) = n := by omega
    have h := (isSupportingLine_iff_forall.mp hcA) (n - P.laurentInfDegree).toNat
    rw [shiftedHeights, hk] at h
    have hcast : ((n - P.laurentInfDegree).toNat : ℝ) = ((n - P.laurentInfDegree : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hline, ← hcast]
    exact h
  have hcontact : v (P.coeff (ofAdd (P.laurentInfDegree + l))) =
      ((d + σ * ((P.laurentInfDegree + l : ℤ) : ℝ) : ℝ) : WithTop ℝ) := by
    have h := mem_supportingFace.mp hlA
    rw [shiftedHeights] at h
    rw [h, hline]
    congr 2; push_cast; ring
  exact intSupportingValue_eq_of_forall_le_of_eq hle hcontact

private theorem isLeast_and_isGreatest_newtonFace_of_isFiniteFace
    (hP : P ≠ 0) {σ : ℝ} {l u : ℕ}
    (hf : IsFiniteFace (slopeData v hP).heights σ l u) :
    IsLeast (P.newtonFace v σ) (P.laurentInfDegree + l) ∧
      IsGreatest (P.newtonFace v σ) (P.laurentInfDegree + u) := by
  have hh := heights_slopeData v hP ▸ isLowerConvexEnvelope_shiftedHeights (P := P) v
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hcA : IsSupportingLine (shiftedHeights P v) σ c := hh.isSupportingLine_iff.mp hc
  have hlA : l ∈ supportingFace (shiftedHeights P v) σ c := by
    have hmem : l ∈ supportingFace (slopeData v hP).heights σ c :=
      hface.symm.subset ⟨le_rfl, hf.left_le_right⟩
    rw [mem_supportingFace] at hmem ⊢
    rwa [← hh.eq_left_of_isFiniteFace hf]
  have huA : u ∈ supportingFace (shiftedHeights P v) σ c := by
    have hmem : u ∈ supportingFace (slopeData v hP).heights σ c :=
      hface.symm.subset ⟨hf.left_le_right, le_rfl⟩
    rw [mem_supportingFace] at hmem ⊢
    rwa [← hh.eq_right_of_isFiniteFace hf]
  let d : ℝ := c - σ * P.laurentInfDegree
  have hline (n : ℤ) : d + σ * n = c + σ * ((n - P.laurentInfDegree : ℤ) : ℝ) := by
    dsimp [d]; push_cast; ring
  have hd : intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ = d :=
    intSupportingValue_eq_of_isSupportingLine_shiftedHeights v hcA hlA
  have hcontact (k : ℕ) (hk : k ∈ supportingFace (shiftedHeights P v) σ c) :
      k ∈ (fun m : ℕ ↦ P.laurentInfDegree + m) ⁻¹' P.newtonFace v σ := by
    rw [Set.mem_preimage, mem_newtonFace_iff_of_intSupportingValue_eq hd]
    have h := mem_supportingFace.mp hk
    rw [shiftedHeights] at h
    rw [h, hline]
    congr 2; push_cast; ring
  have hbound (n : ℤ) (hn : n ∈ P.newtonFace v σ) :
      P.laurentInfDegree + l ≤ n ∧ n ≤ P.laurentInfDegree + u := by
    have hne : P.coeff (ofAdd n) ≠ 0 := coeff_ne_zero_of_mem_newtonFace hn
    have hge : P.laurentInfDegree ≤ n := by
      by_contra hlt
      exact hne (coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt
        (.inl (not_le.mp hlt)))
    set k : ℕ := (n - P.laurentInfDegree).toNat
    have hk_eq : P.laurentInfDegree + k = n := by omega
    have hk_mem : k ∈ supportingFace (shiftedHeights P v) σ c := by
      rw [mem_supportingFace, shiftedHeights, hk_eq,
        (mem_newtonFace_iff_of_intSupportingValue_eq hd).mp hn, hline]
      congr 3; exact_mod_cast (by omega : (k : ℤ) = n - P.laurentInfDegree).symm
    have hsub : k ∈ Set.Icc l u := hface.subset (hh.supportingFace_subset hcA hk_mem)
    rw [Set.mem_Icc] at hsub
    exact ⟨by omega, by omega⟩
  exact ⟨⟨hcontact l hlA, fun n hn ↦ (hbound n hn).1⟩,
    ⟨hcontact u huA, fun n hn ↦ (hbound n hn).2⟩⟩

private theorem newtonSlopeMultiplicity_eq_count_slopeMultiset (hP : P ≠ 0) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = (slopeData v hP).slopeMultiset.count σ := by
  obtain ⟨l, u, hf⟩ := isFiniteFace_supportingFace v hP σ
  obtain ⟨hl, hu⟩ := isLeast_and_isGreatest_newtonFace_of_isFiniteFace v hP hf
  rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl hu,
    FiniteSlopeData.count_slopeMultiset_of_isFiniteFace _ hf]
  omega

end Bridge

/-! ### Global Newton polygon invariants -/

/-- Only finitely many geometric slopes of a skew Laurent operator have positive multiplicity. -/
theorem finite_support_newtonSlopeMultiplicity
    (P : SkewMonoidAlgebra L (Multiplicative ℤ)) (v : AddValuation L (WithTop ℝ)) :
    (Function.support (P.newtonSlopeMultiplicity v)).Finite := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp [Function.support]
  refine (slopeData v hP).slopeMultiset.toFinset.finite_toSet.subset fun σ hσ ↦ ?_
  rw [Function.mem_support, newtonSlopeMultiplicity_eq_count_slopeMultiset v hP σ] at hσ
  simpa using Multiset.count_pos.mp (Nat.pos_of_ne_zero hσ)

/-- The geometric slope multiplicities of a skew Laurent operator sum to its support width
`P.degWidth`. -/
theorem finsum_newtonSlopeMultiplicity_eq_degWidth
    (P : SkewMonoidAlgebra L (Multiplicative ℤ)) (v : AddValuation L (WithTop ℝ)) :
    ∑ᶠ σ : ℝ, P.newtonSlopeMultiplicity v σ = P.degWidth := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  let s := (slopeData v hP).slopeMultiset
  have hsupp : Function.support (P.newtonSlopeMultiplicity v) ⊆ s.toFinset := fun σ hσ ↦ by
    rw [Function.mem_support, newtonSlopeMultiplicity_eq_count_slopeMultiset v hP σ] at hσ
    simpa [s] using Multiset.count_pos.mp (Nat.pos_of_ne_zero hσ)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsum : ∑ σ ∈ s.toFinset, P.newtonSlopeMultiplicity v σ =
      ∑ σ ∈ s.toFinset, s.count σ :=
    Finset.sum_congr rfl fun σ _ ↦ newtonSlopeMultiplicity_eq_count_slopeMultiset v hP σ
  rw [hsum, Multiset.toFinset_sum_count_eq, FiniteSlopeData.card_slopeMultiset]
  exact FiniteSlopeData.ofIsConvexSeq_length _ _

/-- The slope-weighted sum of multiplicities of a skew Laurent operator equals the valuation
difference between its highest and lowest nonzero coefficients. -/
theorem finsum_mul_newtonSlopeMultiplicity
    (P : SkewMonoidAlgebra L (Multiplicative ℤ)) (v : AddValuation L (WithTop ℝ)) :
    ∑ᶠ σ : ℝ, σ * (P.newtonSlopeMultiplicity v σ : ℝ) =
      (v (P.coeff (ofAdd P.laurentSupDegree))).untop₀ -
        (v (P.coeff (ofAdd P.laurentInfDegree))).untop₀ := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  let s := (slopeData v hP).slopeMultiset
  have hsupp : Function.support (fun σ : ℝ ↦ σ * (P.newtonSlopeMultiplicity v σ : ℝ)) ⊆
      s.toFinset := fun σ hσ ↦ by
    have hmul : P.newtonSlopeMultiplicity v σ ≠ 0 := by
      intro hz
      exact hσ (by simp [hz])
    rw [newtonSlopeMultiplicity_eq_count_slopeMultiset v hP σ] at hmul
    simpa [s] using Multiset.count_pos.mp (Nat.pos_of_ne_zero hmul)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsum : ∑ σ ∈ s.toFinset, σ * (P.newtonSlopeMultiplicity v σ : ℝ) =
      ∑ σ ∈ s.toFinset, s.count σ • σ :=
    Finset.sum_congr rfl fun σ _ ↦ by
      rw [newtonSlopeMultiplicity_eq_count_slopeMultiset v hP σ, nsmul_eq_mul, mul_comm]
  have hcount : ∑ σ ∈ s.toFinset, s.count σ • σ = s.sum := by
    have h := congrArg Multiset.sum (Multiset.toFinset_sum_count_nsmul_eq s)
    simpa only [Multiset.sum_sum, Multiset.sum_nsmul, Multiset.sum_singleton] using h
  rw [hsum, hcount, FiniteSlopeData.sum_slopeMultiset]
  have hstart : (slopeData v hP).start = 0 := FiniteSlopeData.ofIsConvexSeq_start _ _
  have hlen : (slopeData v hP).length = P.degWidth := FiniteSlopeData.ofIsConvexSeq_length _ _
  rw [hstart, hlen, zero_add, heights_slopeData_degWidth v hP, heights_slopeData_zero v hP,
    shiftedHeights, shiftedHeights, laurentInfDegree_add_degWidth, Nat.cast_zero, add_zero]

/-- For an integer-valued additive valuation, every geometric slope of positive multiplicity of a
skew Laurent operator is rational, with reduced denominator dividing its multiplicity. -/
theorem exists_rat_eq_and_den_dvd_newtonSlopeMultiplicity
    {P : SkewMonoidAlgebra L (Multiplicative ℤ)} {v : AddValuation L (WithTop ℝ)}
    (hint : ∀ x : L, x ≠ 0 → ∃ z : ℤ, v x = ((z : ℝ) : WithTop ℝ))
    {σ : ℝ} (hσ : P.newtonSlopeMultiplicity v σ ≠ 0) :
    ∃ q : ℚ, (q : ℝ) = σ ∧ q.den ∣ P.newtonSlopeMultiplicity v σ := by
  have hP : P ≠ 0 := by
    rintro rfl
    exact hσ (by simp)
  obtain ⟨l, u, hf⟩ := isFiniteFace_supportingFace v hP σ
  have hm : P.newtonSlopeMultiplicity v σ = u - l := by
    rw [newtonSlopeMultiplicity_eq_count_slopeMultiset v hP σ,
      FiniteSlopeData.count_slopeMultiset_of_isFiniteFace _ hf]
  have hlu : l < u := Nat.lt_of_sub_pos (by omega)
  have hh := heights_slopeData v hP ▸ isLowerConvexEnvelope_shiftedHeights (P := P) v
  rw [hm]
  refine hh.exists_rat_eq_and_den_dvd_of_isFiniteFace (fun k hk ↦ ?_) hf hlu
  rw [shiftedHeights] at hk ⊢
  exact hint _ (fun hz ↦ hk (by rw [hz, v.map_zero]))

end SkewMonoidAlgebra
