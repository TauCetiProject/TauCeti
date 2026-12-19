/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Double
public import TauCeti.Analysis.Complex.Circle.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Order.ProjIcc

/-!
# The double of a compact interval is the circle

For `a < b`, the double `D([a, b])` of the compact interval, two copies of `[a, b]` glued along
their endpoints, is homeomorphic to the circle. The parameter `x = 1 - 2 (t - a) / (b - a)`, which
runs from `1` at `a` to `-1` at `b`, is sent to the point `x + √(1 - x²) I` of the upper unit
semicircle on the first copy and to its conjugate on the second copy. The two semicircles meet at
`±1`, the images of the two endpoints.

## Main declarations

* `TauCeti.BoundaryDouble.iccHomeomorphCircle`: the double of `[a, b]` is the circle.
* `TauCeti.BoundaryDouble.coe_iccHomeomorphCircle_inl`: the first copy goes to the upper unit
  semicircle.
* `TauCeti.BoundaryDouble.iccHomeomorphCircle_inr`: the second copy goes to the conjugate, the
  lower unit semicircle.
* `TauCeti.BoundaryDouble.iccHomeomorphCircle_inl_bot`,
  `TauCeti.BoundaryDouble.coe_iccHomeomorphCircle_inl_top`: the endpoints go to `1` and `-1`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Example 9.32 (doubles).
-/

public section

open Set Function Circle Fact.Manifold
open scoped Manifold

namespace TauCeti.BoundaryDouble

variable {a b : ℝ} [Fact (a < b)]

/-- The interval `[a, b]` with its manifold-with-boundary charts, read in the model
`EuclideanHalfSpace (0 + 1)` of the double `BoundaryDouble 0`. Instance search does not unfold
`0 + 1` to `1`, so the Mathlib instance has to be restated. -/
@[reducible] noncomputable local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc a b) :=
  instIccChartedSpace a b

/-- The boundary of the interval `[a, b]`, as a manifold with boundary, is its two endpoints. -/
private theorem mem_boundary_Icc_iff {t : Icc a b} :
    t ∈ (𝓡∂ (0 + 1)).boundary (Icc a b) ↔ (t : ℝ) = a ∨ (t : ℝ) = b := by
  change t ∈ (𝓡∂ 1).boundary (Icc a b) ↔ _
  rw [boundary_Icc, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff]
  rfl

/-- The parameter `1 - 2 (t - a) / (b - a)` of `[a, b]`, running from `1` at `a` to `-1` at
`b`. -/
private noncomputable def height (t : Icc a b) : Icc (-1 : ℝ) 1 :=
  projIcc (-1) 1 (by norm_num) (1 - 2 * ((t : ℝ) - a) / (b - a))

omit [Fact (a < b)] in
private theorem continuous_height : Continuous (height (a := a) (b := b)) :=
  continuous_projIcc.comp (by fun_prop)

private theorem coe_height (t : Icc a b) :
    (height t : ℝ) = 1 - 2 * ((t : ℝ) - a) / (b - a) := by
  have hab : 0 < b - a := sub_pos.2 Fact.out
  rw [height, projIcc_of_mem]
  constructor
  · rw [le_sub_comm, sub_neg_eq_add, div_le_iff₀ hab]
    linarith [t.property.2]
  · rw [sub_le_self_iff]
    exact div_nonneg (by linarith [t.property.1]) hab.le

private theorem height_injective : Injective (height (a := a) (b := b)) := by
  intro s t h
  have hab : b - a ≠ 0 := (sub_pos.2 Fact.out).ne'
  have := congrArg Subtype.val h
  rw [coe_height, coe_height] at this
  field_simp at this
  exact Subtype.ext (by linarith)

private theorem height_surjective : Surjective (height (a := a) (b := b)) := by
  intro x
  have hab : 0 < b - a := sub_pos.2 Fact.out
  have h₁ : a ≤ a + (1 - (x : ℝ)) / 2 * (b - a) :=
    le_add_of_nonneg_right (mul_nonneg (by linarith [x.property.2]) hab.le)
  have h₂ : a + (1 - (x : ℝ)) / 2 * (b - a) ≤ b := by
    nlinarith [x.property.1]
  refine ⟨⟨_, h₁, h₂⟩, Subtype.ext ?_⟩
  rw [coe_height]
  field_simp
  ring

private theorem height_sq_eq_one_iff {t : Icc a b} :
    (height t : ℝ) ^ 2 = 1 ↔ (t : ℝ) = a ∨ (t : ℝ) = b := by
  have hab : b - a ≠ 0 := (sub_pos.2 Fact.out).ne'
  rw [sq, mul_self_eq_one_iff, coe_height]
  constructor
  · rintro (h | h) <;> field_simp at h
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h]
    · simp
    · right
      field_simp
      ring

/-- The continuous map from the doubled interval to the circle. -/
private noncomputable def doubleMap :
    C(DoubleAlong ((𝓡∂ (0 + 1)).boundary (Icc a b)), Circle) :=
  DoubleAlong.desc _
    ⟨fun t ↦ upperSemicircle (height t), continuous_upperSemicircle.comp continuous_height⟩
    ⟨fun t ↦ (upperSemicircle (height t))⁻¹,
      (continuous_upperSemicircle.comp continuous_height).inv⟩
    fun t ↦ by
      simp only [ContinuousMap.coe_mk, inv_upperSemicircle_of_sq_eq_one
        (height_sq_eq_one_iff.2 (mem_boundary_Icc_iff.1 t.property))]

private theorem doubleMap_inl (t : Icc a b) :
    doubleMap (DoubleAlong.inl _ t) = upperSemicircle (height t) :=
  DoubleAlong.desc_inl _ _ _ _ t

private theorem doubleMap_inr (t : Icc a b) :
    doubleMap (DoubleAlong.inr _ t) = (upperSemicircle (height t))⁻¹ :=
  DoubleAlong.desc_inr _ _ _ _ t

private theorem doubleMap_injective : Injective (doubleMap (a := a) (b := b)) := by
  intro p q hpq
  induction p using DoubleAlong.induction_on with
  | hl s =>
    induction q using DoubleAlong.induction_on with
    | hl t =>
      rw [doubleMap_inl, doubleMap_inl] at hpq
      rw [height_injective (upperSemicircle_injective hpq)]
    | hr t =>
      rw [doubleMap_inl, doubleMap_inr] at hpq
      obtain ⟨hh, hsq⟩ := upperSemicircle_eq_inv_iff.1 hpq
      obtain rfl := height_injective hh
      exact (DoubleAlong.inl_eq_inr_iff _).2
        ⟨rfl, mem_boundary_Icc_iff.2 (height_sq_eq_one_iff.1 hsq)⟩
  | hr s =>
    induction q using DoubleAlong.induction_on with
    | hl t =>
      rw [doubleMap_inr, doubleMap_inl] at hpq
      obtain ⟨hh, hsq⟩ := upperSemicircle_eq_inv_iff.1 hpq.symm
      obtain rfl := height_injective hh
      exact (DoubleAlong.inr_eq_inl_iff _).2
        ⟨rfl, mem_boundary_Icc_iff.2 (height_sq_eq_one_iff.1 hsq)⟩
    | hr t =>
      rw [doubleMap_inr, doubleMap_inr, inv_inj] at hpq
      rw [height_injective (upperSemicircle_injective hpq)]

private theorem doubleMap_surjective : Surjective (doubleMap (a := a) (b := b)) := by
  intro v
  obtain ⟨x, hv⟩ := exists_upperSemicircle_eq_or_inv_eq v
  obtain ⟨t, rfl⟩ := height_surjective (a := a) (b := b) x
  rcases hv with hv | hv
  · exact ⟨DoubleAlong.inl _ t, by rw [doubleMap_inl, hv]⟩
  · exact ⟨DoubleAlong.inr _ t, by rw [doubleMap_inr, hv]⟩

variable (a b) in
/-- **The double of a compact interval is the circle.** For `a < b`, the double of `[a, b]` is
homeomorphic to the circle: the parameter `x = 1 - 2 (t - a) / (b - a)` goes to the upper unit
semicircle on the first copy and to the lower one on the second. -/
noncomputable def iccHomeomorphCircle : BoundaryDouble 0 (Icc a b) ≃ₜ Circle :=
  (homeomorphDoubleAlong 0 (Icc a b)).trans <|
    IsHomeomorph.homeomorph doubleMap (isHomeomorph_iff_continuous_bijective.2
      ⟨doubleMap.continuous, doubleMap_injective, doubleMap_surjective⟩)

private theorem iccHomeomorphCircle_apply (p : BoundaryDouble 0 (Icc a b)) :
    iccHomeomorphCircle a b p = doubleMap (homeomorphDoubleAlong 0 (Icc a b) p) := by
  rw [iccHomeomorphCircle, Homeomorph.trans_apply, IsHomeomorph.homeomorph_apply]

/-- The first copy of `[a, b]` goes to the upper unit semicircle, with real part
`x = 1 - 2 (t - a) / (b - a)`. -/
theorem coe_iccHomeomorphCircle_inl (t : Icc a b) :
    (iccHomeomorphCircle a b (inl t) : ℂ) =
      ((1 - 2 * ((t : ℝ) - a) / (b - a) : ℝ) : ℂ) +
        (√(1 - (1 - 2 * ((t : ℝ) - a) / (b - a)) ^ 2) : ℝ) * Complex.I := by
  rw [iccHomeomorphCircle_apply, homeomorphDoubleAlong_inl, doubleMap_inl, coe_upperSemicircle,
    coe_height]

/-- The second copy of `[a, b]` goes to the lower unit semicircle: its image is the inverse, that
is the conjugate, of the image of the same point of the first copy. -/
theorem iccHomeomorphCircle_inr (t : Icc a b) :
    iccHomeomorphCircle a b (inr t) = (iccHomeomorphCircle a b (inl t))⁻¹ := by
  rw [iccHomeomorphCircle_apply, iccHomeomorphCircle_apply, homeomorphDoubleAlong_inl,
    homeomorphDoubleAlong_inr, doubleMap_inl, doubleMap_inr]

/-- The left endpoint `a` goes to `1`. -/
@[simp]
theorem iccHomeomorphCircle_inl_bot : iccHomeomorphCircle a b (inl ⊥) = 1 := by
  refine Circle.ext ?_
  rw [coe_iccHomeomorphCircle_inl]
  simp

/-- The right endpoint `b` goes to `-1`. -/
@[simp]
theorem coe_iccHomeomorphCircle_inl_top : (iccHomeomorphCircle a b (inl ⊤) : ℂ) = -1 := by
  have hab : b - a ≠ 0 := (sub_pos.2 Fact.out).ne'
  rw [coe_iccHomeomorphCircle_inl, Icc.coe_top, mul_div_assoc, div_self hab]
  norm_num

end TauCeti.BoundaryDouble
