/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Analysis.InnerProductSpace.Projection.Interval
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Regular

/-!
# Truncation cones and Arthur's translated cutoff

Let `b` be a basis of simple coroots in a Euclidean space with Weyl-invariant inner product.
Index standard parabolics by the subsets of simple roots in their Levis. For `I ⊆ J` the
relative height space is `b.relativeSpan I J` and the relative coroots are `b.relativeBasis h`.
Pairing with them evaluates the relative simple roots up to positive factors. The coordinates
in this basis evaluate the dual fundamental weights. Both cone tests use strict positivity.

* `Module.Basis.arthurTau` and `Module.Basis.arthurHatTau` are the two cone indicators,
  as elements of the incidence algebra on finite subsets.
* `Module.Basis.arthurGammaPrime` is the alternating convolution of the first indicator at `H`
  with the second at `H - T`. Its factorization `Module.Basis.arthurGammaPrime_eq_prod` gives
  compact support and integrability on the relative height space.
* At `T = 0` the two indicators, with the relative rank sign on the dual one, are
  convolution inverses. For arbitrary `T`, `Module.Basis.arthurHatTau_sub` expands the
  translated dual indicator as a sum over `I ⊆ K ⊆ J`, including both endpoints. Each term
  weights the untranslated dual indicator on `[I, K]` by the signed cutoff on `[K, J]`.

The arguments work for any basis, without restrictions on its Gram matrix.

## References

* J. Arthur, *An Introduction to the Trace Formula*, §8 (8.10)–(8.11), §9 (9.1)
  and Lemma 9.2(a).
-/

public noncomputable section

open Finset Submodule
open scoped RealInnerProductSpace

namespace Module.Basis

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Basis ι ℝ E) (H T : E) {I J : Finset ι}

/-! ## The two open cones -/

/-- The strict root-cone indicator `τ`. For each new index, pair the height orthogonal to
the smaller Levi with the corresponding simple coroot. -/
def arthurTau : IncidenceAlgebra ℝ (Finset ι) where
  toFun I J := if I ⊆ J then
    ∏ i ∈ J \ I, if 0 < ⟪H - (span ℝ (b '' (I : Set ι))).starProjection H, b i⟫ then 1 else 0
    else 0
  eq_zero_of_not_le' _ _ h := ite_eq_right h

/-- The strict dual-weight cone indicator `τ̂`. For each new index, test the corresponding
coordinate of the projection onto the coroot span of the larger Levi. -/
def arthurHatTau : IncidenceAlgebra ℝ (Finset ι) where
  toFun I J := if I ⊆ J then
    ∏ i ∈ J \ I, if 0 < b.repr ((span ℝ (b '' (J : Set ι))).starProjection H) i then 1 else 0
    else 0
  eq_zero_of_not_le' _ _ h := ite_eq_right h

/-- The root factors on an interval depend only on its lower endpoint. -/
theorem arthurTau_apply (h : I ⊆ J) :
    b.arthurTau H I J =
      ∏ i ∈ J \ I,
        if 0 < ⟪H - (span ℝ (b '' (I : Set ι))).starProjection H, b i⟫ then 1 else 0 := by
  simp [arthurTau, h]

/-- The dual-weight factors on an interval depend only on its upper endpoint. -/
theorem arthurHatTau_apply (h : I ⊆ J) :
    b.arthurHatTau H I J =
      ∏ i ∈ J \ I,
        if 0 < b.repr ((span ℝ (b '' (J : Set ι))).starProjection H) i then 1 else 0 := by
  simp [arthurHatTau, h]

/-- `τ` tests the inner products of the projected height with the relative coroots. -/
theorem arthurTau_eq_ite (h : I ⊆ J) :
    b.arthurTau H I J =
      if ∀ i, 0 < ⟪(b.relativeSpan I J).orthogonalProjectionOnto H, b.relativeBasis h i⟫
      then 1 else 0 := by
  rw [b.arthurTau_apply H h, ← Finset.prod_coe_sort, Fintype.prod_boole]
  simp_rw [b.inner_orthogonalProjectionOnto_relativeBasis h]

/-- `τ̂` tests the coordinates of the projected height in the relative coroot basis. -/
theorem arthurHatTau_eq_ite (h : I ⊆ J) :
    b.arthurHatTau H I J =
      if ∀ i, 0 < (b.relativeBasis h).repr ((b.relativeSpan I J).orthogonalProjectionOnto H) i
      then 1 else 0 := by
  rw [b.arthurHatTau_apply H h, ← Finset.prod_coe_sort, Fintype.prod_boole]
  simp_rw [b.relativeBasis_repr_orthogonalProjectionOnto h]

@[simp]
theorem arthurTau_self (I : Finset ι) : b.arthurTau H I I = 1 := by
  simp [b.arthurTau_apply H (Subset.refl I)]

@[simp]
theorem arthurHatTau_self (I : Finset ι) : b.arthurHatTau H I I = 1 := by
  simp [b.arthurHatTau_apply H (Subset.refl I)]

/-! ## The translated cutoff -/

/-- The dual-weight indicator with the sign of the relative rank. -/
def signedArthurHatTau : IncidenceAlgebra ℝ (Finset ι) where
  toFun I J := (-1) ^ #(J \ I) * b.arthurHatTau H I J
  eq_zero_of_not_le' _ _ h := by rw [IncidenceAlgebra.apply_eq_zero_of_not_le h, mul_zero]

@[simp]
theorem signedArthurHatTau_apply (I J : Finset ι) :
    b.signedArthurHatTau H I J = (-1) ^ #(J \ I) * b.arthurHatTau H I J := (rfl)

/-- Arthur's `Γ′(H,T)` on every interval of standard parabolics. -/
def arthurGammaPrime : IncidenceAlgebra ℝ (Finset ι) :=
  b.arthurTau H * b.signedArthurHatTau (H - T)

/-- The incidence product formula for the translated cutoff. -/
theorem arthurGammaPrime_eq_mul :
    b.arthurGammaPrime H T = b.arthurTau H * b.signedArthurHatTau (H - T) := (rfl)

/-- The alternating sum defining `Γ′` uses the rank from the intermediate Levi to the top. -/
theorem arthurGammaPrime_apply (I J : Finset ι) :
    b.arthurGammaPrime H T I J = ∑ K ∈ Icc I J,
      (-1) ^ #(J \ K) * b.arthurTau H I K * b.arthurHatTau (H - T) K J := by
  simp [arthurGammaPrime_eq_mul, mul_left_comm, mul_assoc]

@[simp]
theorem arthurGammaPrime_self (I : Finset ι) : b.arthurGammaPrime H T I I = 1 := by
  simp [arthurGammaPrime_apply]

/-- Each relative simple root contributes the difference of the strict root test at `H` and
the strict dual-weight test at `H - T`. This factorization includes all chamber walls. -/
theorem arthurGammaPrime_eq_prod (h : I ⊆ J) :
    b.arthurGammaPrime H T I J = ∏ i : ↥(J \ I),
      ((if 0 < ⟪(b.relativeSpan I J).orthogonalProjectionOnto H, b.relativeBasis h i⟫
        then 1 else 0) -
        if 0 < (b.relativeBasis h).repr ((b.relativeSpan I J).orthogonalProjectionOnto (H - T)) i
        then 1 else 0) := by
  let f (i : ι) : ℝ :=
    if 0 < ⟪H - (span ℝ (b '' (I : Set ι))).starProjection H, b i⟫ then 1 else 0
  let g (i : ι) : ℝ :=
    if 0 < b.repr ((span ℝ (b '' (J : Set ι))).starProjection (H - T)) i then 1 else 0
  trans ∏ i ∈ J \ I, (f i - g i)
  · rw [arthurGammaPrime_apply, prod_sub]
    -- Each intermediate Levi K chooses precisely the dual factors indexed by J \ K.
    refine sum_bij' (fun K _ ↦ J \ K) (fun S _ ↦ J \ S) ?_ ?_ ?_ ?_ ?_
    · exact fun K hK ↦ mem_powerset.mpr (sdiff_subset_sdiff subset_rfl (mem_Icc.mp hK).1)
    · intro S hS
      have hs := mem_powerset.mp hS
      exact mem_Icc.mpr ⟨by grind, sdiff_subset⟩
    · exact fun K hK ↦ Finset.sdiff_sdiff_eq_self (mem_Icc.mp hK).2
    · exact fun S hS ↦ Finset.sdiff_sdiff_eq_self ((mem_powerset.mp hS).trans sdiff_subset)
    · intro K hK
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hK
      rw [b.arthurTau_apply H h₁, b.arthurHatTau_apply (H - T) h₂,
        sdiff_sdiff_sdiff_cancel_left h₂]
  · rw [← Finset.prod_coe_sort]
    simp only [f, g, b.inner_orthogonalProjectionOnto_relativeBasis h,
      b.relativeBasis_repr_orthogonalProjectionOnto h]

/-- The cutoff depends on both arguments only through their relative projections.
In particular one can first project to any larger Levi interval. -/
theorem arthurGammaPrime_congr {H H' T T' : E}
    (hH : (b.relativeSpan I J).orthogonalProjectionOnto H =
      (b.relativeSpan I J).orthogonalProjectionOnto H')
    (hT : (b.relativeSpan I J).orthogonalProjectionOnto T =
      (b.relativeSpan I J).orthogonalProjectionOnto T') :
    b.arthurGammaPrime H T I J = b.arthurGammaPrime H' T' I J := by
  by_cases h : I ≤ J
  · simp only [b.arthurGammaPrime_eq_prod _ _ h, map_sub, hH, hT]
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le h, IncidenceAlgebra.apply_eq_zero_of_not_le h]

/-! ## Support in the relative space -/

variable {H T}

/-- On the support, the projected height and its translate have nonpositive inner product.
In each coordinate the root test and the translated weight test must disagree. -/
theorem inner_nonpos_of_arthurGammaPrime_ne_zero (hne : b.arthurGammaPrime H T I J ≠ 0) :
    ⟪(b.relativeSpan I J).orthogonalProjectionOnto H,
      (b.relativeSpan I J).orthogonalProjectionOnto (H - T)⟫ ≤ 0 := by
  have h : I ⊆ J := IncidenceAlgebra.le_of_ne_zero hne
  rw [b.arthurGammaPrime_eq_prod H T h, Finset.prod_ne_zero_iff] at hne
  rw [← (b.relativeBasis h).sum_repr ((b.relativeSpan I J).orthogonalProjectionOnto (H - T)),
    inner_sum]
  refine sum_nonpos fun i hi ↦ ?_
  rw [real_inner_smul_right]
  specialize hne i hi
  split_ifs at hne with hr hw hw
  · simp at hne
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hw) hr.le
  · exact mul_nonpos_of_nonneg_of_nonpos hw.le (le_of_not_gt hr)
  · simp at hne

/-- The support of `Γ′` projects into the closed ball of radius the length of the projected
translation parameter. -/
theorem norm_le_of_arthurGammaPrime_ne_zero (hne : b.arthurGammaPrime H T I J ≠ 0) :
    ‖(b.relativeSpan I J).orthogonalProjectionOnto H‖ ≤
      ‖(b.relativeSpan I J).orthogonalProjectionOnto T‖ := by
  have h := b.inner_nonpos_of_arthurGammaPrime_ne_zero hne
  rw [map_sub, inner_sub_right, real_inner_self_eq_norm_sq, sub_nonpos, sq] at h
  have hb := h.trans (real_inner_le_norm _ _)
  by_contra! hlt
  exact (mul_lt_mul_of_pos_left hlt ((norm_nonneg _).trans_lt hlt)).not_ge hb

variable (H T)

/-- Arthur's translated cutoff has compact support on the relative height space. -/
theorem hasCompactSupport_arthurGammaPrime (I J : Finset ι) :
    HasCompactSupport fun H : b.relativeSpan I J ↦ b.arthurGammaPrime H T I J := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 ‖(b.relativeSpan I J).orthogonalProjectionOnto T‖) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [orthogonalProjectionOnto_mem_subspace_eq_self] using
    b.norm_le_of_arthurGammaPrime_ne_zero (Function.mem_support.mp hx)

/-! ## Langlands' two cancellation identities and translation -/

/-- At zero translation `Γ′` vanishes on proper intervals, even on chamber walls. -/
@[simp]
theorem arthurGammaPrime_zero : b.arthurGammaPrime H 0 = 1 := by
  ext I J h
  by_cases he : I = J
  · simp [he]
  rw [IncidenceAlgebra.one_apply, ite_eq_right he]
  by_contra hne
  have hz : (b.relativeSpan I J).orthogonalProjectionOnto H = 0 := by
    simpa only [map_zero, norm_zero, norm_le_zero_iff] using
      b.norm_le_of_arthurGammaPrime_ne_zero hne
  obtain ⟨i, hi⟩ := Finset.sdiff_nonempty.mpr (fun h' : J ⊆ I ↦ he (h.antisymm h'))
  rw [b.arthurGammaPrime_eq_prod H 0 h] at hne
  exact hne (prod_eq_zero (mem_univ (⟨i, hi⟩ : ↥(J \ I))) (by simp [hz]))

/-- The strict root indicator convolved with the signed dual-weight indicator is the
incidence identity. -/
@[simp]
theorem arthurTau_mul_signedArthurHatTau : b.arthurTau H * b.signedArthurHatTau H = 1 := by
  simpa only [arthurGammaPrime_eq_mul, sub_zero] using b.arthurGammaPrime_zero H

/-- The reverse Langlands identity, with the sign on the lower interval. -/
@[simp]
theorem signedArthurHatTau_mul_arthurTau : b.signedArthurHatTau H * b.arthurTau H = 1 := by
  have hreg := (b.arthurTau H).isLeftRegular_of_forall_isLeftRegular
    (fun I ↦ by rw [arthurTau_self]; exact isRegular_one.left)
  exact hreg.mul_eq_one_symm (b.arthurTau_mul_signedArthurHatTau H)

/-- The incidence form of Arthur's translation recursion. -/
@[simp]
theorem signedArthurHatTau_mul_arthurGammaPrime :
    b.signedArthurHatTau H * b.arthurGammaPrime H T = b.signedArthurHatTau (H - T) := by
  rw [arthurGammaPrime_eq_mul, ← mul_assoc, signedArthurHatTau_mul_arthurTau, one_mul]

/-- Arthur's recursion (9.1) for the translated dual-weight indicator. The sign uses the
dimension of the relative height space from the intermediate Levi to the top. -/
theorem arthurHatTau_sub (I J : Finset ι) :
    b.arthurHatTau (H - T) I J = ∑ K ∈ Icc I J,
      (-1) ^ #(J \ K) * b.arthurHatTau H I K * b.arthurGammaPrime H T K J := by
  have he := congrArg (fun f : IncidenceAlgebra ℝ (Finset ι) ↦ f I J)
    (b.signedArthurHatTau_mul_arthurGammaPrime H T)
  simp only [IncidenceAlgebra.mul_apply, signedArthurHatTau_apply] at he
  apply mul_left_cancel₀ (pow_ne_zero #(J \ I) (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0)))
  rw [← he, mul_sum]
  refine sum_congr rfl fun K hK ↦ ?_
  obtain ⟨hIK, hKJ⟩ := mem_Icc.mp hK
  have hcard : #(J \ I) = #(K \ I) + #(J \ K) := by
    rw [card_sdiff_of_subset hIK, card_sdiff_of_subset hKJ, card_sdiff_of_subset (hIK.trans hKJ)]
    rw [add_comm, tsub_add_tsub_cancel (card_le_card hKJ) (card_le_card hIK)]
  simp only [hcard, pow_add, mul_assoc, TauCeti.neg_one_pow_mul_neg_one_pow_mul]

/-! ## Rank one -/

/-- When the relative rank is one, the alternating sum has just the two endpoint terms. -/
theorem arthurGammaPrime_of_covBy (h : I ⋖ J) :
    b.arthurGammaPrime H T I J = b.arthurTau H I J - b.arthurHatTau (H - T) I J := by
  have hIJ : Icc I J = {I, J} := by
    rw [← coe_inj, coe_Icc, h.Icc_eq, coe_insert, Finset.coe_singleton]
  simp [arthurGammaPrime_apply, hIJ, h.ne, (covBy_iff_card_sdiff_eq_one.mp h).2,
    sub_eq_neg_add]

/-- The root and dual-weight cones coincide for a rank-one interval. -/
theorem arthurTau_eq_arthurHatTau_of_covBy (h : I ⋖ J) :
    b.arthurTau H I J = b.arthurHatTau H I J := by
  simpa [h.ne, sub_eq_zero] using (b.arthurGammaPrime_of_covBy H 0 h).symm

/-- On the line of the new coroot, nonnegative translation cuts out the half-open interval
`(0,t]`. Projecting both arguments to the relative coroot gives the same values. -/
theorem arthurGammaPrime_smul_insert {i : ι} (hi : i ∉ I) (h : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    b.arthurGammaPrime (h • b i) (t • b i) I (insert i I) = if 0 < h ∧ h ≤ t then 1 else 0 := by
  have hc := covBy_insert hi
  have he (r : ℝ) : b.arthurHatTau (r • b i) I (insert i I) = if 0 < r then 1 else 0 := by
    have hr : r • b i ∈ span ℝ (b '' (↑(insert i I) : Set ι)) :=
      smul_mem _ _ (b.self_mem_span_image.mpr (by simp))
    rw [b.arthurHatTau_apply _ hc.le, starProjection_eq_self_iff.mpr hr]
    simp [hi]
  rw [b.arthurGammaPrime_of_covBy _ _ hc, b.arthurTau_eq_arthurHatTau_of_covBy _ hc,
    ← sub_smul, he, he]
  split_ifs <;> grind

/-! ## Integration of the translated cutoff -/

open MeasureTheory

/-- The signed cutoff has absolute value at most one, even for a translation outside the
positive chamber. -/
theorem norm_arthurGammaPrime_le (I J : Finset ι) : ‖b.arthurGammaPrime H T I J‖ ≤ 1 := by
  by_cases h : I ≤ J
  · rw [b.arthurGammaPrime_eq_prod H T h]
    refine (Finset.norm_prod_le _ _).trans (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) ?_)
    intro i _
    split_ifs <;> simp
  · simp [IncidenceAlgebra.apply_eq_zero_of_not_le h]

/-- For a fixed translation the cutoff is measurable as a function of the ambient height. -/
@[fun_prop]
theorem measurable_arthurGammaPrime [MeasurableSpace E] [OpensMeasurableSpace E] (I J : Finset ι) :
    Measurable fun H ↦ b.arthurGammaPrime H T I J := by
  by_cases h : I ≤ J
  · simp_rw [b.arthurGammaPrime_eq_prod _ T h, ← Basis.coord_apply]
    refine Finset.measurable_prod _ fun i _ ↦ Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_lt measurable_const
        ((b.relativeSpan I J).orthogonalProjectionOnto.continuous.inner
          continuous_const).measurable)
        measurable_const measurable_const
    · have hw := ((b.relativeBasis h).coord i).continuous_of_finiteDimensional
      have hp := (b.relativeSpan I J).orthogonalProjectionOnto.continuous
      exact Measurable.ite (measurableSet_lt measurable_const
        (hw.comp (hp.comp (continuous_id.sub continuous_const))).measurable)
        measurable_const measurable_const
  · simp_rw [IncidenceAlgebra.apply_eq_zero_of_not_le h]
    exact measurable_const

/-- The integral of the translated cutoff on the relative space exists for every measure
finite on compact sets, in particular for any normalization of Haar measure. -/
theorem integrable_arthurGammaPrime (I J : Finset ι) [MeasurableSpace (b.relativeSpan I J)]
    [OpensMeasurableSpace (b.relativeSpan I J)] (μ : Measure (b.relativeSpan I J))
    [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun H : b.relativeSpan I J ↦ b.arthurGammaPrime H T I J) μ := by
  borelize E
  have hm := (b.measurable_arthurGammaPrime T I J).comp
    (continuous_subtypeVal (p := (· ∈ b.relativeSpan I J))).measurable
  refine (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp ?_
  exact IntegrableOn.of_bound (b.hasCompactSupport_arthurGammaPrime T I J).measure_lt_top
    hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ b.norm_arthurGammaPrime_le x T I J)

/-! ## The two cones in type A₂

In a simple coroot basis with the A₂ Gram matrix, the weight coordinates `(1/3, 5/3)`
give root coordinates `(-1, 3)`. At this height every incidence inverse of `τ` needs a
nonzero entry on the full interval, so retaining just the diagonal and singleton steps fails.
-/

example (b : Basis Bool ℝ E) (h₀ : ⟪b false, b false⟫ = 2)
    (h₁ : ⟪b true, b true⟫ = 2) (h₀₁ : ⟪b false, b true⟫ = -1) :
    let H := (1 / 3 : ℝ) • b false + (5 / 3 : ℝ) • b true
    ⟪H, b false⟫ = -1 ∧ ⟪H, b true⟫ = 3 ∧
    b.arthurTau H ∅ {false, true} = 0 ∧ b.arthurHatTau H ∅ {false, true} = 1 ∧
    ∀ f : IncidenceAlgebra ℝ (Finset Bool), f ∅ {false, true} = 0 → b.arthurTau H * f ≠ 1 := by
  intro H
  have h₁₀ : ⟪b true, b false⟫ = -1 := by rw [real_inner_comm, h₀₁]
  have hf : ⟪H, b false⟫ = -1 := by
    norm_num only [H, inner_add_left, real_inner_smul_left, h₀, h₁₀]
  have ht : ⟪H, b true⟫ = 3 := by
    norm_num only [H, inner_add_left, real_inner_smul_left, h₁, h₀₁]
  have hH : H ∈ span ℝ (b '' (({false, true} : Finset Bool) : Set Bool)) :=
    add_mem (smul_mem _ _ (b.self_mem_span_image.mpr (by simp)))
      (smul_mem _ _ (b.self_mem_span_image.mpr (by simp)))
  have hhat : b.arthurHatTau H ∅ {false, true} = 1 := by
    rw [b.arthurHatTau_apply H (empty_subset _), starProjection_eq_self_iff.mpr hH]
    norm_num [H, repr_self_apply]
  refine ⟨hf, ht, ?_, hhat, ?_⟩
  · rw [b.arthurTau_apply H (empty_subset _)]
    norm_num [hf, ht]
  · intro f hz h
    have he := left_inv_eq_right_inv (b.signedArthurHatTau_mul_arthurTau H) h
    rw [← he, b.signedArthurHatTau_apply, hhat] at hz
    norm_num at hz

end Module.Basis
