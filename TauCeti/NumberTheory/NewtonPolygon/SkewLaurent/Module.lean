/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Adjoint
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.PrincipalIdeal
public import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Analysis.Convex.Sequence.FiniteSlopeMultiset
import TauCeti.Analysis.Convex.Sequence.Rationality

/-!
# Newton polygon invariants for cyclic skew Laurent presentations

This file develops the operator-level properties needed to attach Newton polygons and degrees
to finite-dimensional difference modules via cyclic presentations `D ⧸ Ideal.span {P}`, where
`D = SkewMonoidAlgebra K (Multiplicative ℤ)`:

* The formal adjoint negates geometric slopes and preserves multiplicities
  (`SkewMonoidAlgebra.newtonSlopeMultiplicity_adjoint_unop`), while an equivariant coefficient
  map that scales valuations by a positive constant `r` scales geometric slopes by `r`
  (`SkewMonoidAlgebra.newtonSlopeMultiplicity_mapRingHom`).
* For a nonzero operator, only finitely many geometric slopes have positive multiplicity, their
  multiplicities sum to the support width `degWidth P`, their weighted sum recovers the
  valuation drop between the extreme coefficients, and for integral valuations the reduced
  denominator of every slope divides its multiplicity.
* When two nonzero operators present isomorphic left `D`-modules, their Newton slope
  multiplicities agree at every slope
  (`SkewMonoidAlgebra.newtonSlopeMultiplicity_eq_of_quotientEquiv`), proved by strong induction
  on the support width using the formal adjoint.
* A short exact sequence of cyclic left `D`-modules induces a factorization `P = R * Q` of the
  middle generator and hence additivity of slope multiplicities
  (`SkewMonoidAlgebra.newtonSlopeMultiplicity_eq_add_of_exact`).

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1 and Theorem 2.2.1.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §1.3.
-/

public noncomputable section

open Multiplicative TauCeti

namespace SkewMonoidAlgebra

/-! ### Adjoint and coefficient-map behavior -/

section AdjointAndMap

/-- For a valuation-invariant action, the formal adjoint reflects Newton faces across zero,
negating both the geometric slope and the contact indices. -/
@[simp]
theorem newtonFace_adjoint_unop {K : Type*} [CommRing K]
    [MulSemiringAction (Multiplicative ℤ) K] {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (σ : ℝ) :
    (adjoint K P).unop.newtonFace v σ = Neg.neg '' P.newtonFace v (-σ) := by
  have hval (n : ℤ) : v ((adjoint K P).unop.coeff (ofAdd n)) = v (P.coeff (ofAdd (-n))) := by
    rw [coeff_adjoint_unop, hv, ofAdd_neg]
  have hmem (i : ℤ) : i ∈ (adjoint K P).unop.newtonFace v σ ↔ -i ∈ P.newtonFace v (-σ) := by
    rw [← neg_neg σ, mem_newtonFace_neg_iff_upper, mem_newtonFace_neg_iff_upper]
    simp only [hval, neg_neg]
    refine and_congr_right fun _ ↦ ⟨fun h m hm ↦ ?_, fun h n hn ↦ ?_⟩
    · simpa [neg_mul, mul_neg] using h (-m) (by simpa using hm)
    · simpa [neg_mul, mul_neg] using h (-n) hn
  ext i
  exact ⟨fun hi ↦ ⟨-i, (hmem i).mp hi, neg_neg i⟩,
    by rintro ⟨j, hj, rfl⟩; exact (hmem (-j)).mpr (by simpa using hj)⟩

/-- For a valuation-invariant action, the formal adjoint negates geometric slopes while
preserving their multiplicities. -/
@[simp]
theorem newtonSlopeMultiplicity_adjoint_unop {K : Type*} [CommRing K]
    [MulSemiringAction (Multiplicative ℤ) K] {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (σ : ℝ) :
    (adjoint K P).unop.newtonSlopeMultiplicity v σ = P.newtonSlopeMultiplicity v (-σ) := by
  let s := P.newtonFace v (-σ)
  have hface : (adjoint K P).unop.newtonFace v σ = Neg.neg '' s := newtonFace_adjoint_unop hv P σ
  rcases s.eq_empty_or_nonempty with hs | hs
  · have h1 : (adjoint K P).unop.newtonFace v σ = ∅ := by rw [hface, hs, Set.image_empty]
    simp [newtonSlopeMultiplicity_def, h1, show P.newtonFace v (-σ) = ∅ from hs]
  · have hf : s.Finite := P.newtonFace_finite v (-σ)
    have hlo : IsLeast s (sInf s) := hs.isLeast_csInf hf
    have hhi : IsGreatest s (sSup s) := hs.isGreatest_csSup hf
    have hlo' : IsLeast ((adjoint K P).unop.newtonFace v σ) (-sSup s) := by
      rw [hface]
      exact ⟨⟨sSup s, hhi.1, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hhi.2 hx)⟩
    have hhi' : IsGreatest ((adjoint K P).unop.newtonFace v σ) (-sInf s) := by
      rw [hface]
      exact ⟨⟨sInf s, hlo.1, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hlo.2 hx)⟩
    rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hlo' hhi',
      newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hlo hhi, neg_sub_neg]

/-- An equivariant coefficient map that scales valuations by a positive factor `r` preserves
Newton faces after scaling the geometric slope by `r`. -/
theorem newtonFace_mapRingHom {K L : Type*} [Ring K] [Ring L]
    [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]
    (f : K →+* L) (hf : ∀ (g : Multiplicative ℤ) (x : K), f (g • x) = g • f x)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (σ : ℝ) :
    (mapRingHom f hf P).newtonFace vL (r * σ) = P.newtonFace vK σ := by
  have hne (x : K) : vL (f x) ≠ ⊤ ↔ vK x ≠ ⊤ := by
    rw [hval]; cases vK x with
    | top => simp
    | coe a => simp only [WithTop.map_coe, ne_eq, WithTop.coe_ne_top, not_false_eq_true]
  have huntop (x : K) (hx : vK x ≠ ⊤) : (vL (f x)).untop₀ = r * (vK x).untop₀ := by
    rw [hval]; cases h : vK x with | top => exact absurd h hx | coe a => simp
  ext i
  rw [← neg_neg (r * σ), ← neg_neg σ, mem_newtonFace_neg_iff_upper, mem_newtonFace_neg_iff_upper]
  simp only [coeff_mapRingHom, hne, neg_neg]
  refine and_congr_right fun hi ↦ forall_congr' fun n ↦ imp_congr_right fun hn ↦ ?_
  rw [huntop _ hn, huntop _ hi]
  have hL : -(r * (vK (P.coeff (ofAdd n))).untop₀) - -(r * σ) * (n : ℝ) =
      r * (-(vK (P.coeff (ofAdd n))).untop₀ - -σ * (n : ℝ)) := by ring
  have hR : -(r * (vK (P.coeff (ofAdd i))).untop₀) - -(r * σ) * (i : ℝ) =
      r * (-(vK (P.coeff (ofAdd i))).untop₀ - -σ * (i : ℝ)) := by ring
  rw [hL, hR]; exact mul_le_mul_iff_right₀ hr

/-- An equivariant coefficient map that scales valuations by a positive factor `r` preserves
Newton slope multiplicities after scaling the geometric slope by `r`. -/
theorem newtonSlopeMultiplicity_mapRingHom {K L : Type*} [Ring K] [Ring L]
    [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]
    (f : K →+* L) (hf : ∀ (g : Multiplicative ℤ) (x : K), f (g • x) = g • f x)
    {vK : AddValuation K (WithTop ℝ)} {vL : AddValuation L (WithTop ℝ)}
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL (f x) = (vK x).map (r * ·))
    (P : SkewMonoidAlgebra K (Multiplicative ℤ)) (σ : ℝ) :
    (mapRingHom f hf P).newtonSlopeMultiplicity vL (r * σ) = P.newtonSlopeMultiplicity vK σ := by
  rw [newtonSlopeMultiplicity_def, newtonSlopeMultiplicity_def, newtonFace_mapRingHom f hf hr hval]

end AdjointAndMap

/-! ### Finite slope multisets, total length, degree, and denominator divisibility -/

section SlopeMultiset

variable {K : Type*} [DivisionRing K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

private def shiftedHeights (P : D) (v : AddValuation K (WithTop ℝ)) (k : ℕ) : WithTop ℝ :=
  v (P.coeff (ofAdd (P.laurentInfDegree + k)))

private theorem shiftedHeights_eq_top_of_gt {P : D} (v : AddValuation K (WithTop ℝ)) {k : ℕ}
    (hk : P.degWidth < k) : shiftedHeights P v k = ⊤ := by
  rw [shiftedHeights]; have hle := P.laurentInfDegree_le_laurentSupDegree
  rw [degWidth_eq_toNat_sub] at hk
  rw [coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (Or.inr (by omega)), v.map_zero]

private theorem shiftedHeights_zero_ne_top {P : D} (hP : P ≠ 0) (v : AddValuation K (WithTop ℝ)) :
    shiftedHeights P v 0 ≠ ⊤ := by
  simpa [shiftedHeights] using v.ne_top_iff.mpr (coeff_laurentInfDegree_ne_zero hP)

private theorem shiftedHeights_degWidth_ne_top {P : D} (hP : P ≠ 0)
    (v : AddValuation K (WithTop ℝ)) : shiftedHeights P v P.degWidth ≠ ⊤ := by
  have hle := P.laurentInfDegree_le_laurentSupDegree
  rw [shiftedHeights, show P.laurentInfDegree + (P.degWidth : ℤ) = P.laurentSupDegree by
    rw [degWidth_eq_toNat_sub]; omega]
  exact v.ne_top_iff.mpr (coeff_laurentSupDegree_ne_zero hP)

private theorem isAdmissible_shiftedHeights (P : D) (v : AddValuation K (WithTop ℝ)) :
    IsAdmissible (shiftedHeights P v) := by
  have hfin : {k : ℕ | shiftedHeights P v k ≠ ⊤}.Finite :=
    (Set.finite_Iic P.degWidth).subset fun k hk ↦
      le_of_not_gt fun hgt ↦ hk (shiftedHeights_eq_top_of_gt v hgt)
  exact isAdmissible_iff_exists_supportingValue_ne_bot.mpr
    ⟨0, supportingValue_ne_bot_of_finite hfin 0⟩

private theorem lowerConvexEnvelope_shiftedHeights_ne_top_iff {P : D} (hP : P ≠ 0)
    (v : AddValuation K (WithTop ℝ)) (k : ℕ) :
    lowerConvexEnvelope (shiftedHeights P v) k ≠ ⊤ ↔ 0 ≤ k ∧ k ≤ 0 + P.degWidth := by
  rw [lowerConvexEnvelope_ne_top_iff (isAdmissible_shiftedHeights P v)]
  exact ⟨fun ⟨_, _, j, _, _, hj⟩ ↦ ⟨Nat.zero_le k, by
      by_contra hgt; exact hj (shiftedHeights_eq_top_of_gt v (by omega))⟩,
    fun ⟨_, _⟩ ↦ ⟨0, Nat.zero_le k, P.degWidth, by omega,
      shiftedHeights_zero_ne_top hP v, shiftedHeights_degWidth_ne_top hP v⟩⟩

private def shiftedSlopeData {P : D} (hP : P ≠ 0) (v : AddValuation K (WithTop ℝ)) :
    FiniteSlopeData ℝ :=
  FiniteSlopeData.ofIsConvexSeq (isConvexSeq_lowerConvexEnvelope (shiftedHeights P v))
    (lowerConvexEnvelope_shiftedHeights_ne_top_iff hP v)

private theorem newtonFace_eq_image_supportingFace {P : D} (v : AddValuation K (WithTop ℝ))
    {σ c : ℝ} (hac : IsSupportingLine (shiftedHeights P v) σ c) {l : ℕ}
    (hl : l ∈ supportingFace (shiftedHeights P v) σ c) :
    P.newtonFace v σ = (fun k : ℕ ↦ P.laurentInfDegree + k) ''
      supportingFace (shiftedHeights P v) σ c := by
  have hshift := intSupportingValue_comp_add_right
    (fun n : ℤ ↦ v (P.coeff (ofAdd n))) P.laurentInfDegree σ
  have hfun : (fun n : ℤ ↦ v (P.coeff (ofAdd (n + P.laurentInfDegree)))) =
      Function.extend ((↑) : ℕ → ℤ) (shiftedHeights P v) ⊤ := by
    funext n
    rcases lt_or_ge n 0 with hn | hn
    · rw [Function.extend_natCast_of_neg _ _ hn, Pi.top_apply,
        coeff_eq_zero_of_lt_laurentInfDegree_or_laurentSupDegree_lt (Or.inl (by omega)), v.map_zero]
    · lift n to ℕ using hn; rw [Nat.cast_injective.extend_apply, shiftedHeights, add_comm]
  rw [hfun, intSupportingValue_extend, supportingValue_eq_coe_of_mem_supportingFace hac hl]
    at hshift
  have hsupp : intSupportingValue (fun n ↦ v (P.coeff (ofAdd n))) σ =
      ((c - σ * P.laurentInfDegree : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    have h := congrArg (· - ((σ * P.laurentInfDegree : ℝ) : EReal)) hshift
    rwa [EReal.add_sub_cancel_right, eq_comm] at h
  ext i; rw [mem_newtonFace_iff_of_intSupportingValue_eq hsupp]
  refine ⟨fun hi ↦ ?_, fun ⟨k, hk, hki⟩ ↦ ?_⟩
  · have hne : P.coeff (ofAdd i) ≠ 0 :=
      fun h0 ↦ WithTop.coe_ne_top (by rw [h0, v.map_zero] at hi; exact hi.symm)
    have hli := (laurentInfDegree_le_and_le_laurentSupDegree_of_coeff_ne_zero hne).1
    have hidx : P.laurentInfDegree + ((i - P.laurentInfDegree).toNat : ℤ) = i := by omega
    refine ⟨(i - P.laurentInfDegree).toNat, ?_, hidx⟩
    rw [mem_supportingFace, shiftedHeights, hidx, hi]; congr 1
    rw [show (((i - P.laurentInfDegree).toNat : ℕ) : ℝ) = (i : ℝ) - P.laurentInfDegree by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_sub]]; ring
  · subst hki; rw [mem_supportingFace, shiftedHeights] at hk; rw [hk]; congr 1; push_cast; ring

private theorem isFiniteFace_shiftedSlopeData {P : D} (hP : P ≠ 0)
    (v : AddValuation K (WithTop ℝ)) (σ : ℝ) :
    ∃ l u : ℕ, IsFiniteFace (lowerConvexEnvelope (shiftedHeights P v)) σ l u ∧
      (shiftedSlopeData hP v).slopeMultiset.count σ = u - l ∧
      P.newtonSlopeMultiplicity v σ = u - l := by
  have hh := isLowerConvexEnvelope_lowerConvexEnvelope (isAdmissible_shiftedHeights P v)
  obtain ⟨l, u, hf⟩ := (shiftedSlopeData hP v).exists_isFiniteFace_heights σ
  rw [shiftedSlopeData, FiniteSlopeData.heights_ofIsConvexSeq] at hf
  obtain ⟨c, hac, hl, hu⟩ := hh.exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace hf
  have hcount : (shiftedSlopeData hP v).slopeMultiset.count σ = u - l :=
    (shiftedSlopeData hP v).count_slopeMultiset_of_isFiniteFace
      (by rwa [shiftedSlopeData, FiniteSlopeData.heights_ofIsConvexSeq])
  have hface_eq := newtonFace_eq_image_supportingFace v hac hl.1
  have hl' : IsLeast (P.newtonFace v σ) (P.laurentInfDegree + l) := by
    rw [hface_eq]; exact ⟨⟨l, hl.1, rfl⟩, by rintro _ ⟨k, hk, rfl⟩; dsimp; have := hl.2 hk; omega⟩
  have hu' : IsGreatest (P.newtonFace v σ) (P.laurentInfDegree + u) := by
    rw [hface_eq]; exact ⟨⟨u, hu.1, rfl⟩, by rintro _ ⟨k, hk, rfl⟩; dsimp; have := hu.2 hk; omega⟩
  exact ⟨l, u, hf, hcount, by
    rw [newtonSlopeMultiplicity_eq_of_isLeast_of_isGreatest hl' hu']; omega⟩

private theorem count_shiftedSlopeData {P : D} (hP : P ≠ 0) (v : AddValuation K (WithTop ℝ))
    (σ : ℝ) : (shiftedSlopeData hP v).slopeMultiset.count σ = P.newtonSlopeMultiplicity v σ := by
  obtain ⟨_, _, _, hc, hm⟩ := isFiniteFace_shiftedSlopeData hP v σ; exact hc.trans hm.symm

/-- Only finitely many geometric slopes of a skew Laurent operator have positive multiplicity. -/
theorem finite_support_newtonSlopeMultiplicity (P : D) (v : AddValuation K (WithTop ℝ)) :
    (Function.support (P.newtonSlopeMultiplicity v)).Finite := by
  classical
  by_cases hP : P = 0
  · subst hP; simp [Function.support]
  refine (shiftedSlopeData hP v).slopeMultiset.toFinset.finite_toSet.subset fun σ hσ ↦ ?_
  rw [Function.mem_support, ← count_shiftedSlopeData hP v σ] at hσ
  rw [Finset.mem_coe, Multiset.mem_toFinset]
  exact Multiset.count_pos.mp (Nat.pos_of_ne_zero hσ)

/-- The sum of the multiplicities of all geometric slopes equals the support width. -/
theorem finsum_newtonSlopeMultiplicity (P : D) (v : AddValuation K (WithTop ℝ)) :
    ∑ᶠ σ : ℝ, P.newtonSlopeMultiplicity v σ = P.degWidth := by
  classical
  by_cases hP : P = 0
  · subst hP; simp
  let d := shiftedSlopeData hP v
  have hsupp : Function.support (P.newtonSlopeMultiplicity v) ⊆ d.slopeMultiset.toFinset :=
    fun σ hσ ↦ by
      rw [Function.mem_support, ← count_shiftedSlopeData hP v σ] at hσ
      rw [Finset.mem_coe, Multiset.mem_toFinset]
      exact Multiset.count_pos.mp (Nat.pos_of_ne_zero hσ)
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_congr rfl fun σ _ ↦ (count_shiftedSlopeData hP v σ).symm,
    Multiset.toFinset_sum_count_eq, d.card_slopeMultiset]
  exact FiniteSlopeData.ofIsConvexSeq_length _ _

/-- For a nonzero operator, the slope-weighted sum of multiplicities (in the module slope
convention `μ = -σ`) equals the valuation drop from the lowest to the highest coefficient. -/
theorem finsum_mul_newtonSlopeMultiplicity_neg {P : D} (hP : P ≠ 0)
    (v : AddValuation K (WithTop ℝ)) :
    ∑ᶠ μ : ℝ, μ * (P.newtonSlopeMultiplicity v (-μ) : ℝ) =
      (v (P.coeff (ofAdd P.laurentInfDegree))).untop₀ -
        (v (P.coeff (ofAdd P.laurentSupDegree))).untop₀ := by
  classical
  let d := shiftedSlopeData hP v
  have hneg : ∑ᶠ μ : ℝ, μ * (P.newtonSlopeMultiplicity v (-μ) : ℝ) =
      -(∑ᶠ σ : ℝ, σ * (P.newtonSlopeMultiplicity v σ : ℝ)) := by
    have h := finsum_comp_equiv (Equiv.neg ℝ)
      (f := fun σ : ℝ ↦ (-σ) * (P.newtonSlopeMultiplicity v σ : ℝ))
    simp only [Equiv.neg_apply, neg_neg] at h
    rw [h]; simp_rw [neg_mul]; exact finsum_neg_distrib _
  have hsupp : Function.support (fun σ : ℝ ↦ σ * (P.newtonSlopeMultiplicity v σ : ℝ)) ⊆
      d.slopeMultiset.toFinset := fun σ hσ ↦ by
    have hne : P.newtonSlopeMultiplicity v σ ≠ 0 := fun hz ↦ by simp [hz] at hσ
    rw [← count_shiftedSlopeData hP v σ] at hne
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
  have hsum : ∑ σ ∈ d.slopeMultiset.toFinset, σ * (P.newtonSlopeMultiplicity v σ : ℝ) =
      d.slopeMultiset.sum := by
    rw [Finset.sum_congr rfl fun σ _ ↦ show σ * (P.newtonSlopeMultiplicity v σ : ℝ) =
        d.slopeMultiset.count σ • σ by
          rw [← count_shiftedSlopeData hP v σ, nsmul_eq_mul, mul_comm]]
    simpa [id] using (Finset.sum_multiset_map_count d.slopeMultiset id).symm
  have hh0 : (d.heights d.start).untop₀ = (v (P.coeff (ofAdd P.laurentInfDegree))).untop₀ := by
    dsimp only [d, shiftedSlopeData]; congr 1
    rw [FiniteSlopeData.heights_ofIsConvexSeq, FiniteSlopeData.ofIsConvexSeq_start,
      lowerConvexEnvelope_eq_of_forall_lt (isAdmissible_shiftedHeights P v)
        (fun _ hn ↦ absurd hn (Nat.not_lt_zero _)),
      shiftedHeights, Nat.cast_zero, add_zero]
  have hh1 : (d.heights (d.start + d.length)).untop₀ =
      (v (P.coeff (ofAdd P.laurentSupDegree))).untop₀ := by
    dsimp only [d, shiftedSlopeData]; congr 1
    have hle := P.laurentInfDegree_le_laurentSupDegree
    rw [FiniteSlopeData.heights_ofIsConvexSeq, FiniteSlopeData.ofIsConvexSeq_start,
      FiniteSlopeData.ofIsConvexSeq_length, zero_add,
      lowerConvexEnvelope_eq_of_forall_gt (fun _ hn ↦ shiftedHeights_eq_top_of_gt v hn),
      shiftedHeights, show P.laurentInfDegree + (P.degWidth : ℤ) = P.laurentSupDegree by
        rw [degWidth_eq_toNat_sub]; omega]
  rw [hneg, finsum_eq_sum_of_support_subset _ hsupp, hsum, d.sum_slopeMultiset, hh0, hh1, neg_sub]

/-- When all nonzero coefficient valuations are integral, every geometric slope of positive
multiplicity is rational and its reduced denominator divides its multiplicity. -/
theorem exists_rat_and_den_dvd_of_newtonSlopeMultiplicity_pos {P : D}
    {v : AddValuation K (WithTop ℝ)}
    (hint : ∀ x : K, x ≠ 0 → ∃ z : ℤ, v x = ((z : ℝ) : WithTop ℝ))
    {σ : ℝ} (hpos : 0 < P.newtonSlopeMultiplicity v σ) :
    ∃ q : ℚ, (q : ℝ) = σ ∧ q.den ∣ P.newtonSlopeMultiplicity v σ := by
  have hP : P ≠ 0 := by rintro rfl; simp at hpos
  obtain ⟨l, u, hf, _, hm⟩ := isFiniteFace_shiftedSlopeData hP v σ
  have hh := isLowerConvexEnvelope_lowerConvexEnvelope (isAdmissible_shiftedHeights P v)
  obtain ⟨q, hq, hdvd⟩ := hh.exists_rat_eq_and_den_dvd_of_isFiniteFace
    (fun k hk ↦ hint _ (v.ne_top_iff.mp hk)) hf (by omega)
  exact ⟨q, hq, hm ▸ hdvd⟩

end SlopeMultiset

/-! ### Presentation independence and short exact additivity -/

section PresentationIndependence

variable {K : Type*} [Field K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

private theorem mk_one_ne_zero_of_not_isUnit {Q : D} (hQ : Q ≠ 0) (hnu : ¬ IsUnit Q) :
    (Submodule.Quotient.mk 1 : D ⧸ Ideal.span {Q}) ≠ 0 := by
  intro h1
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp h1)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hd := degWidth_mul hu0 hQ; rw [hu, degWidth_one] at hd
  exact hnu (isUnit_iff_ne_zero_and_degWidth_eq_zero.mpr ⟨hQ, by omega⟩)

private theorem mk_smul_one {I : Ideal D} (d : D) :
    d • (Submodule.Quotient.mk 1 : D ⧸ I) = Submodule.Quotient.mk d := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

private theorem mul_right_liftQ_comp_eq_id {A X Y Z : D} (h : X * Y - 1 = -(Z * A)) :
    ∀ x : D, (Submodule.Quotient.mk (x * X * Y) : D ⧸ Ideal.span {A}) =
      Submodule.Quotient.mk x := fun x ↦ by
  rw [Submodule.Quotient.eq]
  have heq : x * X * Y - x = (-(x * Z)) * A := by
    calc x * X * Y - x = x * (X * Y - 1) := by rw [mul_assoc, mul_sub, mul_one]
      _ = x * -(Z * A) := by rw [h]
      _ = (-(x * Z)) * A := by rw [mul_neg, neg_mul, mul_assoc]
  exact heq ▸ Ideal.mem_span_singleton'.mpr ⟨-(x * Z), rfl⟩

private theorem adjoint_quotient_equiv_of_identities
    {P Q A B C U V E : D}
    (hPA : P * A = B * Q) (hAV : A * V = U * B)
    (hBE : B * E - P * U = 1) (hAC : A * C - U * P = 1) :
    Nonempty ((D ⧸ Ideal.span {(adjoint K B).unop}) ≃ₗ[D]
      (D ⧸ Ideal.span {(adjoint K A).unop})) := by
  let adj : D → D := fun x ↦ (adjoint K x).unop
  have h1 : adj A * adj P = adj Q * adj B := by
    simpa only [adj, map_mul, MulOpposite.unop_mul] using congrArg adj hPA
  have h2 : adj V * adj A = adj B * adj U := by
    simpa only [adj, map_mul, MulOpposite.unop_mul] using congrArg adj hAV
  have h3 : adj E * adj B - adj U * adj P = 1 := by
    simpa only [adj, map_sub, MulOpposite.unop_sub, map_mul, MulOpposite.unop_mul,
      map_one, MulOpposite.unop_one] using congrArg adj hBE
  have h4 : adj C * adj A - adj P * adj U = 1 := by
    simpa only [adj, map_sub, MulOpposite.unop_sub, map_mul, MulOpposite.unop_mul,
      map_one, MulOpposite.unop_one] using congrArg adj hAC
  let f₀ : D →ₗ[D] (D ⧸ Ideal.span {adj A}) :=
    (Submodule.mkQ (Ideal.span {adj A})).comp (LinearMap.mulRight D (-adj U))
  let g₀ : D →ₗ[D] (D ⧸ Ideal.span {adj B}) :=
    (Submodule.mkQ (Ideal.span {adj B})).comp (LinearMap.mulRight D (adj P))
  have hf_ker : Ideal.span {adj B} ≤ LinearMap.ker f₀ := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    simp only [f₀, LinearMap.comp_apply, LinearMap.mulRight_apply, Submodule.mkQ_apply,
      mul_neg, ← h2, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton'.mpr ⟨-adj V, by rw [neg_mul]⟩
  have hg_ker : Ideal.span {adj A} ≤ LinearMap.ker g₀ := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    simp only [g₀, LinearMap.comp_apply, LinearMap.mulRight_apply, Submodule.mkQ_apply,
      h1, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton'.mpr ⟨adj Q, rfl⟩
  refine ⟨LinearEquiv.ofLinearMap (Submodule.liftQ _ f₀ hf_ker) (Submodule.liftQ _ g₀ hg_ker) ?_ ?_⟩
  · refine LinearMap.ext fun x ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact mul_right_liftQ_comp_eq_id (by rw [mul_neg, ← h4]; abel) x
  · refine LinearMap.ext fun y ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact mul_right_liftQ_comp_eq_id (by rw [neg_mul, ← h3]; abel) y

private theorem exists_reduced_image_of_quotientEquiv
    {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0) (hnu : ¬ IsUnit Q)
    (φ : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) :
    ∃ A B : D, A ≠ 0 ∧ B ≠ 0 ∧ A.degWidth < Q.degWidth ∧ P * A = B * Q ∧
      φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
  obtain ⟨A₀, hA₀⟩ := Submodule.Quotient.mk_surjective _ (φ (Submodule.Quotient.mk 1))
  obtain ⟨u, hmonic, hwin, h₀⟩ := exists_unit_mul_monic hQ
  obtain ⟨q, A, hqA, hAwin⟩ :=
    exists_eq_mul_add_of_monic_of_isUnit_coeff_zero hmonic hwin h₀.isUnit A₀
  have hφ1 : φ (Submodule.Quotient.mk 1) = Submodule.Quotient.mk A := by
    rw [← hA₀, Submodule.Quotient.eq, hqA, add_sub_cancel_right]
    exact Ideal.mem_span_singleton'.mpr ⟨q * (u : D), mul_assoc _ _ _⟩
  have hA0 : A ≠ 0 := by
    intro hz; rw [hz, Submodule.Quotient.mk_zero] at hφ1
    have h1P : (Submodule.Quotient.mk 1 : D ⧸ Ideal.span {P}) = 0 :=
      φ.injective (by simpa using hφ1)
    have h0 : φ.symm (Submodule.Quotient.mk 1) = 0 := by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (φ.symm (Submodule.Quotient.mk 1))
      rw [← hx, ← mk_smul_one x, h1P, smul_zero]
    exact mk_one_ne_zero_of_not_isUnit hQ hnu (φ.symm.injective (by simpa using h0))
  have hQpos : 0 < Q.degWidth :=
    Nat.pos_of_ne_zero fun hz ↦ hnu (isUnit_iff_ne_zero_and_degWidth_eq_zero.mpr ⟨hQ, hz⟩)
  have hPAmem : P * A ∈ Ideal.span {Q} := by
    rw [← Submodule.Quotient.mk_eq_zero]
    calc (Submodule.Quotient.mk (P * A) : D ⧸ Ideal.span {Q})
        = P • φ (Submodule.Quotient.mk 1) := by rw [hφ1, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = φ (Submodule.Quotient.mk P) := by rw [← map_smul, mk_smul_one]
      _ = 0 := by
        rw [(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton P)),
          map_zero]
  obtain ⟨B, hBQ⟩ := Ideal.mem_span_singleton'.mp hPAmem
  have hB0 : B ≠ 0 := by intro hz; rw [hz, zero_mul] at hBQ; exact mul_ne_zero hP hA0 hBQ.symm
  exact ⟨A, B, hA0, hB0, degWidth_lt_of_window_zero hQpos hAwin, hBQ.symm, hφ1⟩

private theorem exists_adjoint_quotientEquiv_of_quotientEquiv
    {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0) (hnu : ¬ IsUnit Q)
    (φ : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) :
    ∃ A B : D, A ≠ 0 ∧ B ≠ 0 ∧ A.degWidth < Q.degWidth ∧ P * A = B * Q ∧
      Nonempty ((D ⧸ Ideal.span {(adjoint K B).unop}) ≃ₗ[D]
        (D ⧸ Ideal.span {(adjoint K A).unop})) := by
  obtain ⟨A, B, hA0, hB0, hAdeg, hPA, hφ1⟩ := exists_reduced_image_of_quotientEquiv hP hQ hnu φ
  obtain ⟨C, hC⟩ := Submodule.Quotient.mk_surjective _ (φ.symm (Submodule.Quotient.mk 1))
  have hAC_mem : A * C - 1 ∈ Ideal.span {P} := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    calc (Submodule.Quotient.mk (A * C) : D ⧸ Ideal.span {P})
        = A • φ.symm (Submodule.Quotient.mk 1) := by
          rw [← hC, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = φ.symm (Submodule.Quotient.mk A) := by rw [← map_smul, mk_smul_one]
      _ = Submodule.Quotient.mk 1 := by rw [← hφ1, LinearEquiv.symm_apply_apply]
  have hCA_mem : C * A - 1 ∈ Ideal.span {Q} := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    calc (Submodule.Quotient.mk (C * A) : D ⧸ Ideal.span {Q})
        = C • φ (Submodule.Quotient.mk 1) := by rw [hφ1, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = φ (Submodule.Quotient.mk C) := by rw [← map_smul, mk_smul_one]
      _ = Submodule.Quotient.mk 1 := by rw [hC, LinearEquiv.apply_symm_apply]
  have hQC_mem : Q * C ∈ Ideal.span {P} := by
    rw [← Submodule.Quotient.mk_eq_zero]
    calc (Submodule.Quotient.mk (Q * C) : D ⧸ Ideal.span {P})
        = Q • φ.symm (Submodule.Quotient.mk 1) := by
          rw [← hC, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      _ = φ.symm (Submodule.Quotient.mk Q) := by rw [← map_smul, mk_smul_one]
      _ = 0 := by
        rw [(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.subset_span (Set.mem_singleton Q)),
          map_zero]
  obtain ⟨U, hU⟩ := Ideal.mem_span_singleton'.mp hAC_mem
  obtain ⟨V, hV⟩ := Ideal.mem_span_singleton'.mp hCA_mem
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.mp hQC_mem
  have hAV : A * V = U * B := mul_right_cancel₀ hQ <| by
    calc A * V * Q = A * (C * A - 1) := by rw [mul_assoc, hV]
      _ = (A * C - 1) * A := by rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
      _ = U * B * Q := by rw [← hU, mul_assoc, hPA, ← mul_assoc]
  have hBE : B * E - P * U = 1 := mul_right_cancel₀ hP <| by
    calc (B * E - P * U) * P = B * (Q * C) - P * (A * C - 1) := by
          rw [sub_mul, mul_assoc, mul_assoc, hE, hU]
      _ = (B * Q) * C - (P * A) * C + P := by
          rw [← mul_assoc B Q C, mul_sub, mul_one, ← mul_assoc P A C]; abel
      _ = 1 * P := by rw [← hPA, sub_self, zero_add, one_mul]
  exact ⟨A, B, hA0, hB0, hAdeg, hPA,
    adjoint_quotient_equiv_of_identities hPA hAV hBE (by rw [hU]; abel)⟩

/-- Presentation independence: isomorphic cyclic quotients by nonzero skew Laurent operators
have identical Newton slope multiplicities at every geometric slope. -/
theorem newtonSlopeMultiplicity_eq_of_quotientEquiv
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {P Q : D} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ := by
  suffices h : ∀ (n : ℕ) {P Q : D}, Q.degWidth = n → P ≠ 0 → Q ≠ 0 →
      Nonempty ((D ⧸ Ideal.span {P}) ≃ₗ[D] (D ⧸ Ideal.span {Q})) →
      ∀ σ : ℝ, P.newtonSlopeMultiplicity v σ = Q.newtonSlopeMultiplicity v σ from
    h Q.degWidth rfl hP hQ ⟨e⟩ σ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro P Q hn hP hQ ⟨e⟩ σ
    by_cases hQu : IsUnit Q
    · have hsubQ : Subsingleton (D ⧸ Ideal.span {Q}) :=
        ⟨fun x y ↦ by
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          rw [Submodule.Quotient.eq]; obtain ⟨u, rfl⟩ := hQu
          exact Ideal.mem_span_singleton'.mpr ⟨(a - b) * ↑u⁻¹,
            by rw [mul_assoc, Units.inv_mul, mul_one]⟩⟩
      have h1P : (1 : D) ∈ Ideal.span {P} := by
        rw [← Submodule.Quotient.mk_eq_zero]; exact e.injective (hsubQ.elim _ _)
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h1P
      have hd := degWidth_mul (by rintro rfl; simp at hw : w ≠ 0) hP
      rw [hw, degWidth_one] at hd
      have hPu : IsUnit P := isUnit_iff_ne_zero_and_degWidth_eq_zero.mpr ⟨hP, by omega⟩
      rw [newtonSlopeMultiplicity_eq_zero_of_isUnit hv hPu,
        newtonSlopeMultiplicity_eq_zero_of_isUnit hv hQu]
    · obtain ⟨A, B, hA, hB, hdeg, hPA, ⟨ψ⟩⟩ :=
        exists_adjoint_quotientEquiv_of_quotientEquiv hP hQ hQu e
      have hBA : B.newtonSlopeMultiplicity v σ = A.newtonSlopeMultiplicity v σ := by
        simpa [newtonSlopeMultiplicity_adjoint_unop hv] using
          ih (adjoint K A).unop.degWidth (by rwa [degWidth_adjoint_unop, ← hn])
            rfl (by simpa using hB) (by simpa using hA) ⟨ψ⟩ (-σ)
      have hmul := congrArg (fun X : D ↦ X.newtonSlopeMultiplicity v σ) hPA
      rw [newtonSlopeMultiplicity_mul hv hP hA, newtonSlopeMultiplicity_mul hv hB hQ, hBA] at hmul
      omega

/-- A short exact sequence of left `D`-modules whose middle term is presented by a nonzero
operator `P` induces a factorization `P = R * Q` presenting the submodule by `R` and the
quotient by `Q`. -/
theorem exists_factor_presentations_of_exact
    {M' M M'' : Type*} [AddCommGroup M'] [Module D M']
    [AddCommGroup M] [Module D M] [AddCommGroup M''] [Module D M'']
    {i : M' →ₗ[D] M} {p : M →ₗ[D] M''}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    {P : D} (hP : P ≠ 0) (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] M) :
    ∃ R Q : D, R ≠ 0 ∧ Q ≠ 0 ∧ P = R * Q ∧
      Nonempty ((D ⧸ Ideal.span {R}) ≃ₗ[D] M') ∧
      Nonempty ((D ⧸ Ideal.span {Q}) ≃ₗ[D] M'') := by
  let m : M := e (Submodule.Quotient.mk 1)
  have hm_smul (d : D) : d • m = e (Submodule.Quotient.mk d) := by rw [← mk_smul_one d, map_smul]
  have hm_surj (x : M) : ∃ d : D, d • m = x := by
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (e.symm x)
    exact ⟨d, by rw [hm_smul, hd, LinearEquiv.apply_symm_apply]⟩
  have hm_zero (d : D) : d • m = 0 ↔ d ∈ Ideal.span {P} := by
    rw [hm_smul, ← map_zero e, e.injective.eq_iff, Submodule.Quotient.mk_eq_zero]
  let f'' : D →ₗ[D] M'' := LinearMap.toSpanSingleton D M'' (p m)
  have hsurj'' : Function.Surjective f'' := fun z ↦ by
    obtain ⟨x, rfl⟩ := hp z; obtain ⟨d, rfl⟩ := hm_surj x; exact ⟨d, by simp [f'']⟩
  obtain ⟨Q, hQspan⟩ := (IsPrincipalIdealRing.principal (LinearMap.ker f'')).principal
  have hker'' : LinearMap.ker f'' = Ideal.span {Q} := hQspan
  have hPm : P • m = 0 := (hm_zero P).mpr (Ideal.subset_span (Set.mem_singleton P))
  obtain ⟨R, hRQ⟩ := Ideal.mem_span_singleton'.mp (show P ∈ Ideal.span {Q} by
    rw [← hker'', LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul, hPm, map_zero])
  have hR0 : R ≠ 0 := by rintro rfl; simp at hRQ; exact hP hRQ.symm
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hRQ; exact hP hRQ.symm
  obtain ⟨m', hm'⟩ : Q • m ∈ LinearMap.range i := by
    rw [hex, LinearMap.mem_ker, map_smul]
    simpa [f''] using (hker'' ▸ Ideal.subset_span (Set.mem_singleton Q) : Q ∈ LinearMap.ker f'')
  let f' : D →ₗ[D] M' := LinearMap.toSpanSingleton D M' m'
  have hsurj' : Function.Surjective f' := fun y ↦ by
    obtain ⟨d, hd⟩ := hm_surj (i y)
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (show d ∈ Ideal.span {Q} by
      rw [← hker'', LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul, hd]
      exact (hex ▸ ⟨y, rfl⟩ : i y ∈ LinearMap.ker p))
    exact ⟨s, hi (by rw [LinearMap.toSpanSingleton_apply, map_smul, hm', smul_smul, hs, hd])⟩
  have hker' : LinearMap.ker f' = Ideal.span {R} := by
    ext s
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← hi.eq_iff, map_zero, map_smul,
      hm', smul_smul, hm_zero, Ideal.mem_span_singleton', Ideal.mem_span_singleton', ← hRQ]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, mul_right_cancel₀ hQ0 (by rwa [mul_assoc])⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, mul_assoc]⟩⟩
  exact ⟨R, Q, hR0, hQ0, hRQ.symm,
    ⟨(Submodule.quotEquivOfEq _ _ hker'.symm).trans (f'.quotKerEquivOfSurjective hsurj')⟩,
    ⟨(Submodule.quotEquivOfEq _ _ hker''.symm).trans (f''.quotKerEquivOfSurjective hsurj'')⟩⟩

/-- Newton slope multiplicities of cyclic skew Laurent presentations are additive in short
exact sequences. -/
theorem newtonSlopeMultiplicity_eq_add_of_exact
    {v : AddValuation K (WithTop ℝ)}
    (hv : ∀ (a : Multiplicative ℤ) (x : K), v (a • x) = v x)
    {M' M M'' : Type*} [AddCommGroup M'] [Module D M']
    [AddCommGroup M] [Module D M] [AddCommGroup M''] [Module D M'']
    {i : M' →ₗ[D] M} {p : M →ₗ[D] M''}
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    {P' P P'' : D} (hP' : P' ≠ 0) (hP : P ≠ 0) (hP'' : P'' ≠ 0)
    (e' : (D ⧸ Ideal.span {P'}) ≃ₗ[D] M')
    (e : (D ⧸ Ideal.span {P}) ≃ₗ[D] M)
    (e'' : (D ⧸ Ideal.span {P''}) ≃ₗ[D] M'') (σ : ℝ) :
    P.newtonSlopeMultiplicity v σ =
      P'.newtonSlopeMultiplicity v σ + P''.newtonSlopeMultiplicity v σ := by
  obtain ⟨R, Q, hR, hQ, hPRQ, ⟨ψ'⟩, ⟨ψ''⟩⟩ :=
    exists_factor_presentations_of_exact hi hp hex hP e
  rw [hPRQ, newtonSlopeMultiplicity_mul hv hR hQ,
    newtonSlopeMultiplicity_eq_of_quotientEquiv hv hR hP' (ψ'.trans e'.symm) σ,
    newtonSlopeMultiplicity_eq_of_quotientEquiv hv hQ hP'' (ψ''.trans e''.symm) σ]

end PresentationIndependence

end SkewMonoidAlgebra
