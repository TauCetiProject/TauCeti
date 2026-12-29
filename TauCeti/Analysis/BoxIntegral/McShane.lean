/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Oriented.Lebesgue

/-!
# The McShane integral and the Lebesgue integral

The McShane integral is the box integral with the parameters
`BoxIntegral.IntegrationParams.McShane`: tagged partitions subordinate to a gauge, with tags
anywhere in the ambient closed box. Unlike the Henstock–Kurzweil integral it is absolute: the
modulus of a McShane integrable real function is McShane integrable, for every box in `ι → ℝ` and
every box-additive volume. On a compact interval of the real line the McShane integral is
therefore the Lebesgue integral.

## Main results

* `BoxIntegral.Integrable.mcShane_abs`: the modulus of a McShane integrable real function is
  McShane integrable;
* `TauCeti.BoxIntegral.hasIntegral_mcShane_iff`: for `a < b`, a function has McShane integral
  `y` on the interval box of `[a, b]` if and only if it is Lebesgue integrable on `[a, b]` with
  integral `y`.

## Implementation notes

The modulus is handled by the Cauchy criterion `BoxIntegral.integrable_iff_cauchy_basis`. Two
partitions `π₁` and `π₂` subordinate to a gauge have a common refinement, which carries the tags
of `π₁` and those of `π₂`. On each box of the refinement choose the tag of `π₁` or that of `π₂`
so that the term of the integral sum of `f` is the larger one, and the other tag for a second
partition. Both are again subordinate to the gauge, so the difference of their integral sums of
`f`, which bounds the difference of the integral sums of `|f|` over `π₁` and `π₂`, is small.

For the comparison with the Lebesgue integral, every McShane integrable function is
Henstock–Kurzweil integrable, and a function is Lebesgue integrable exactly when it and its
modulus are Henstock–Kurzweil integrable
(`TauCeti.BoxIntegral.integrableOn_iff_henstockIntervalIntegrable_abs`). The converse is
Mathlib's `MeasureTheory.IntegrableOn.hasBoxIntegral`.

## References

* V. I. Bogachev, *Measure Theory*, Vol. 1, Springer, 2007, Lemma 5.7.13, p. 359, and
  Theorem 5.7.14, p. 360.
-/

public section

noncomputable section

open MeasureTheory Set

namespace BoxIntegral

variable {ι : Type*} {I : Box ι}

namespace TaggedPrepartition

/-- The common refinement of two tagged prepartitions, with the tag of `π₁` on the boxes
satisfying `p` and the tag of `π₂` on the others. -/
private def mixTags (π₁ π₂ : TaggedPrepartition I) (p : Box ι → Prop) [DecidablePred p] :
    TaggedPrepartition I where
  toPrepartition := (π₁.infPrepartition π₂.toPrepartition).toPrepartition
  tag J := if p J then (π₁.infPrepartition π₂.toPrepartition).tag J
    else (π₂.infPrepartition π₁.toPrepartition).tag J
  tag_mem_Icc J := by split_ifs <;> exact tag_mem_Icc _ _

/-- The boxes of `mixTags π₁ π₂ p` are those of the common refinement of `π₁` and `π₂`. -/
private theorem mixTags_boxes (π₁ π₂ : TaggedPrepartition I) (p : Box ι → Prop)
    [DecidablePred p] : (mixTags π₁ π₂ p).boxes = (π₁.toPrepartition ⊓ π₂.toPrepartition).boxes :=
  rfl

/-- The tag of `mixTags π₁ π₂ p` on a box. -/
private theorem mixTags_tag (π₁ π₂ : TaggedPrepartition I) (p : Box ι → Prop) [DecidablePred p]
    (J : Box ι) : (mixTags π₁ π₂ p).tag J = if p J then (π₁.infPrepartition π₂.toPrepartition).tag J
      else (π₂.infPrepartition π₁.toPrepartition).tag J :=
  rfl

/-- If `π₁` and `π₂` are subordinate to `r`, so is `mixTags π₁ π₂ p`. -/
private theorem mixTags_isSubordinate [Fintype ι] {π₁ π₂ : TaggedPrepartition I}
    {r : (ι → ℝ) → Ioi (0 : ℝ)} (h₁ : π₁.IsSubordinate r) (h₂ : π₂.IsSubordinate r)
    (p : Box ι → Prop) [DecidablePred p] : (mixTags π₁ π₂ p).IsSubordinate r := by
  intro J hJ
  by_cases hp : p J
  · simpa only [mixTags_tag, hp, ↓reduceIte] using h₁.infPrepartition π₂.toPrepartition J hJ
  · simpa only [mixTags_tag, hp, ↓reduceIte] using
      h₂.infPrepartition π₁.toPrepartition J (mem_infPrepartition_comm.1 hJ)

end TaggedPrepartition

open TaggedPrepartition

/-- **McShane and the modulus.** The modulus of a McShane integrable real function is McShane
integrable, for every box-additive volume `vol`. -/
theorem Integrable.mcShane_abs [Fintype ι] {f : (ι → ℝ) → ℝ} {vol : ι →ᵇᵃ (ℝ →L[ℝ] ℝ)}
    (hf : Integrable I IntegrationParams.McShane f vol) :
    Integrable I IntegrationParams.McShane (fun x ↦ |f x|) vol := by
  rw [integrable_iff_cauchy_basis] at hf ⊢
  intro ε hε
  obtain ⟨r, hr, H⟩ := hf ε hε
  -- The McShane base set does not depend on the distortion bound, so one gauge `r 0` serves.
  have hbase : ∀ {c : NNReal} {π : TaggedPrepartition I}, π.IsSubordinate (r 0) →
      IntegrationParams.McShane.MemBaseSet I c (r 0) π := fun h ↦ by
    refine ⟨h, ?_, ?_, ?_⟩ <;> simp [IntegrationParams.McShane]
  refine ⟨fun _ ↦ r 0, fun _ ↦ hr 0, fun c₁ c₂ π₁ π₂ h₁ hp₁ h₂ hp₂ ↦ ?_⟩
  set t₁ := (π₁.infPrepartition π₂.toPrepartition).tag
  set t₂ := (π₂.infPrepartition π₁.toPrepartition).tag
  set p : Box ι → Prop := fun J ↦ vol J (f (t₂ J)) ≤ vol J (f (t₁ J))
  have hpart (q : Box ι → Prop) [DecidablePred q] : (mixTags π₁ π₂ q).IsPartition :=
    -- `IsPartition` only depends on the underlying prepartition
    hp₁.infPrepartition hp₂
  have hmem (q : Box ι → Prop) [DecidablePred q] :
      IntegrationParams.McShane.MemBaseSet I 0 (r 0) (mixTags π₁ π₂ q) :=
    hbase (mixTags_isSubordinate h₁.isSubordinate h₂.isSubordinate q)
  have key := H 0 0 _ _ (hmem p) (hpart p) (hmem (¬ p ·)) (hpart (¬ p ·))
  rw [dist_eq_norm, integralSum, integralSum, mixTags_boxes, mixTags_boxes,
    ← Finset.sum_sub_distrib] at key
  rw [dist_eq_norm, integralSum_sub_partitions _ _ hp₁ hp₂]
  refine (norm_sum_le _ _).trans (le_trans ?_ ((Real.le_norm_self _).trans key))
  -- A real linear map `L` is multiplication by `L 1`, so `‖L |x| - L |y|‖ ≤ ‖L x - L y‖`.
  have habs (L : ℝ →L[ℝ] ℝ) (x y : ℝ) : ‖L |x| - L |y|‖ ≤ ‖L x - L y‖ := by
    have hL (z : ℝ) : L z = z • L 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [← map_sub, ← map_sub, hL, hL (x - y), norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le x y) (norm_nonneg _)
  refine Finset.sum_le_sum fun J _ ↦ (habs _ _ _).trans ?_
  by_cases hJ : p J
  · simp only [mixTags_tag, hJ, not_true_eq_false, ↓reduceIte]
    exact (Real.norm_of_nonneg (sub_nonneg.2 hJ)).le
  · simp only [mixTags_tag, hJ, not_false_eq_true, ↓reduceIte]
    rw [norm_sub_rev]
    exact (Real.norm_of_nonneg (sub_nonneg.2 (not_le.1 hJ).le)).le

end BoxIntegral

namespace TauCeti.BoxIntegral

open _root_.BoxIntegral

variable {f : ℝ → ℝ} {a b y : ℝ}

/-- **McShane is Lebesgue.** For `a < b`, a function has McShane integral `y` on the interval box
of `[a, b]` if and only if it is Lebesgue integrable on `[a, b]` with integral `y`. -/
theorem hasIntegral_mcShane_iff (hab : a < b) :
    HasIntegral (intervalBox a b hab) IntegrationParams.McShane (fun x ↦ f (x 0))
        BoxAdditiveMap.volume y ↔
      IntegrableOn f (Icc a b) ∧ ∫ x in a..b, f x = y := by
  rw [← uIcc_of_le hab.le]
  constructor
  · intro h
    have hH := (hasHenstockIntervalIntegral_iff_of_lt hab).2
      (h.mono IntegrationParams.henstock_le_mcShane)
    have habs := ((hasHenstockIntervalIntegral_iff_of_lt (f := fun x ↦ |f x|) hab).2
      (h.integrable.mcShane_abs.hasIntegral.mono
        IntegrationParams.henstock_le_mcShane)).henstockIntervalIntegrable
    have hint := integrableOn_iff_henstockIntervalIntegrable_abs.2
      ⟨hH.henstockIntervalIntegrable, habs⟩
    exact ⟨hint, (hH.eq_intervalIntegral hint.intervalIntegrable).symm⟩
  · rintro ⟨hint, rfl⟩
    exact hint.intervalIntegrable.hasBoxIntegral hab _ rfl

end TauCeti.BoxIntegral
