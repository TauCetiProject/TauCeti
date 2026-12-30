/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Connected.HausdorffMeasure
import TauCeti.Analysis.Real.OfDigits
import TauCeti.Geometry.Euclidean.PlaneProjection.Length
import TauCeti.Geometry.Euclidean.PlaneProjection.SelfSimilar
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CantorSet
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.DigitRestricted
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Digits

/-!
# The projections of the four-corner Cantor set

The four-corner Cantor set is the product of two copies of the set of the numbers in `[0, 1]` with
an expansion in base `4` whose digits are all `0` or `3`. It is a compact set of Hausdorff dimension
`1`, and its projections have length zero in almost every direction. So a compact set in the plane
needs dimension greater than `1`, and not only at least `1`, in Marstrand's theorem on projections
of positive length. By Kaufman's theorem its `1`-capacity is zero.

The exceptional null set of directions is not empty: `2 * x + y`, for `x` and `y` with base `4`
digits in `{0, 3}`, takes every value in `[0, 3]`, because `{0, 3, 6, 9} = 3 • {0, 1, 2, 3}`. So the
projection in the direction `arctan (1 / 2)` contains an interval.
-/

public section

open MeasureTheory Set
open scoped Real

namespace TauCeti

/-- The numbers in `[0, 1]` with a base `4` expansion whose digits are all `0` or `3`. -/
noncomputable def quarterCantorSet : Set ℝ :=
  Real.ofDigits '' {a : ℕ → Fin 4 | ∀ k, a k = 0 ∨ a k = 3}

theorem mem_quarterCantorSet_iff {x : ℝ} : x ∈ quarterCantorSet ↔
    ∃ a : ℕ → Fin 4, (∀ k, a k = 0 ∨ a k = 3) ∧ Real.ofDigits a = x :=
  Iff.rfl

theorem isCompact_quarterCantorSet : IsCompact quarterCantorSet := by
  refine IsCompact.image ?_ Real.continuous_ofDigits
  exact isCompact_pi_infinite (s := fun _ ↦ {e : Fin 4 | e = 0 ∨ e = 3}) fun _ ↦
    (toFinite _).isCompact

@[simp]
theorem zero_mem_quarterCantorSet : 0 ∈ quarterCantorSet :=
  ⟨fun _ ↦ 0, fun _ ↦ .inl rfl, Real.ofDigits_const_zero⟩

/-- An element of `quarterCantorSet` is another one with a digit `0` or `3` put in front of its
expansion. -/
theorem mem_quarterCantorSet_iff_exists_digit {x : ℝ} : x ∈ quarterCantorSet ↔
    ∃ e : Fin 4, (e = 0 ∨ e = 3) ∧ ∃ y ∈ quarterCantorSet, x = 4⁻¹ * (y + (e : ℕ)) := by
  have h (a : ℕ → Fin 4) :
      Real.ofDigits a = 4⁻¹ * (Real.ofDigits (fun n ↦ a (n + 1)) + (a 0 : ℕ)) := by
    rw [(isCodingMap_ofDigits (b := 4) (by norm_num)).apply_eq a, digitIFS_apply, div_eq_inv_mul,
      Nat.cast_ofNat]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a 0, ha 0, _, ⟨_, fun k ↦ ha (k + 1), rfl⟩, h a⟩
  · rintro ⟨e, he, _, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨fun n ↦ Nat.casesOn n e a, fun k ↦ by cases k; exacts [he, ha _], h _⟩

theorem dimH_quarterCantorSet : dimH quarterCantorSet = ENNReal.ofReal (1 / 2) := by
  rw [dimH_symmetricCantor (c := 1 / 4) (by norm_num) (by norm_num) isCompact_quarterCantorSet
    ⟨0, zero_mem_quarterCantorSet⟩]
  · have h : Real.log (1 / 4)⁻¹ = 2 * Real.log 2 := by
      rw [← Real.log_rpow two_pos]
      norm_num
    have := Real.log_pos one_lt_two
    rw [h]
    congr 1
    field_simp
  · ext x
    rw [mem_quarterCantorSet_iff_exists_digit]
    simp only [mem_union, mem_image, or_and_right, exists_or, exists_eq_left]
    refine or_congr (exists_congr fun y ↦ and_congr_right fun _ ↦ ?_)
      (exists_congr fun y ↦ and_congr_right fun _ ↦ ?_)
    · rw [eq_comm]
      simp
    · rw [eq_comm]
      norm_num [Fin.coe_ofNat_eq_mod, mul_add]

theorem isTotallyDisconnected_quarterCantorSet : IsTotallyDisconnected quarterCantorSet := by
  refine isTotallyDisconnected_of_hausdorffMeasure_lt_top (d := (3 / 4 : NNReal))
    (by norm_num [← NNReal.coe_lt_coe]) ?_
  rw [hausdorffMeasure_of_dimH_lt]
  · exact ENNReal.zero_lt_top
  · rw [dimH_quarterCantorSet, ENNReal.ofReal_lt_coe_iff (by positivity)]
    norm_num

/-- The four-corner Cantor set in the Euclidean plane: both coordinates have a base `4` expansion
whose digits are all `0` or `3`. -/
noncomputable def fourCornerCantorSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i, x i ∈ quarterCantorSet}

@[simp]
theorem mem_fourCornerCantorSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ fourCornerCantorSet ↔ ∀ i, x i ∈ quarterCantorSet :=
  Iff.rfl

theorem isCompact_fourCornerCantorSet : IsCompact fourCornerCantorSet :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_pi_infinite fun _ ↦ isCompact_quarterCantorSet)

theorem zero_mem_fourCornerCantorSet : 0 ∈ fourCornerCantorSet :=
  fun _ ↦ zero_mem_quarterCantorSet

theorem isTotallyDisconnected_fourCornerCantorSet : IsTotallyDisconnected fourCornerCantorSet := by
  intro t ht htp x hx y hy
  ext i
  exact isTotallyDisconnected_quarterCantorSet _ (image_subset_iff.2 fun z hz ↦ ht hz i)
    (htp.image (fun z ↦ z i) (by fun_prop)) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- The digit vectors of the four-corner Cantor set: both coordinates are `0` or `3`. -/
def fourCornerDigits : Finset (Fin 2 → Fin 4) :=
  {d | ∀ i, d i = 0 ∨ d i = 3}

@[simp]
theorem mem_fourCornerDigits_iff {d : Fin 2 → Fin 4} :
    d ∈ fourCornerDigits ↔ ∀ i, d i = 0 ∨ d i = 3 := by
  simp [fourCornerDigits]

/-- The four-corner Cantor set has four digit vectors. -/
@[simp]
theorem card_fourCornerDigits : fourCornerDigits.card = 4 := by
  decide

/-- **The four-corner Cantor set is self-similar**: it is the union of its four copies of a quarter
of its size, one for each digit vector in `fourCornerDigits`. -/
theorem iUnion_image_fourCornerCantorSet :
    ⋃ d ∈ fourCornerDigits, (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (4 : ℝ)⁻¹ • (x + WithLp.toLp 2 fun j ↦ ((d j : ℕ) : ℝ))) '' fourCornerCantorSet =
        fourCornerCantorSet := by
  ext x
  simp only [mem_iUnion, exists_prop, mem_fourCornerDigits_iff]
  constructor
  · rintro ⟨d, hd, y, hy, rfl⟩ i
    exact mem_quarterCantorSet_iff_exists_digit.2 ⟨d i, hd i, y i, hy i, by simp [mul_add]⟩
  · intro hx
    choose d hd y hy hxy using fun i ↦ mem_quarterCantorSet_iff_exists_digit.1 (hx i)
    refine ⟨d, hd, WithLp.toLp 2 y, hy, ?_⟩
    ext i
    simp [hxy, mul_add]

/-- The four-corner Cantor set has Hausdorff dimension `1`. -/
theorem dimH_fourCornerCantorSet : dimH fourCornerCantorSet = 1 := by
  rw [dimH_digitRestricted_euclideanSpace (m := 4) (by norm_num) fourCornerDigits
    isCompact_fourCornerCantorSet ⟨0, zero_mem_fourCornerCantorSet⟩
    (by simpa only [Nat.cast_ofNat] using iUnion_image_fourCornerCantorSet), card_fourCornerDigits,
    div_self (Real.log_pos (by norm_num)).ne', ENNReal.ofReal_one]

/-- **The projections of the four-corner Cantor set have length zero in almost every direction.**
Its Hausdorff dimension is `1`, so in Marstrand's theorem
`IsSigmaCompact.ae_volume_image_planeLineProj_pos` the hypothesis `1 < dimH A` cannot be weakened to
`1 ≤ dimH A`. -/
theorem ae_volume_image_planeLineProj_fourCornerCantorSet :
    ∀ᵐ θ, volume (planeLineProj θ '' fourCornerCantorSet) = 0 := by
  refine isCompact_fourCornerCantorSet.ae_volume_image_planeLineProj_eq_zero_of_iUnion_image_eq
    (ι := fourCornerDigits) (r := 4⁻¹)
    (b := fun d ↦ (4 : ℝ)⁻¹ • WithLp.toLp 2 fun j ↦ ((d.val j : ℕ) : ℝ))
    isTotallyDisconnected_fourCornerCantorSet (by norm_num [abs_of_pos])
    (by rw [Fintype.card_coe, card_fourCornerDigits]; norm_num [abs_of_pos]) ?_
  conv_rhs => rw [← iUnion_image_fourCornerCantorSet]
  simp only [iUnion_subtype, smul_add]

/-- The Favard length of the four-corner Cantor set is zero. -/
example : ∫⁻ θ in Ico 0 π, volume (planeLineProj θ '' fourCornerCantorSet) = 0 := by
  rw [lintegral_congr_ae (ae_restrict_of_ae ae_volume_image_planeLineProj_fourCornerCantorSet),
    lintegral_zero]

/-- By Kaufman's theorem the four-corner Cantor set has zero `1`-capacity. -/
example : capacity 1 fourCornerCantorSet = 0 := by
  by_contra h
  obtain ⟨θ, h₁, h₂⟩ := ((ae_volume_image_planeLineProj_pos h).and
    ae_volume_image_planeLineProj_fourCornerCantorSet).exists
  exact h₁.ne' h₂

/-- For `t ∈ [0, 1]` the number `3 * t` is `2 * x + y` with `x` and `y` in `quarterCantorSet`. -/
private theorem exists_two_mul_add_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ quarterCantorSet, ∃ y ∈ quarterCantorSet, 2 * x + y = 3 * t := by
  obtain ⟨a, -, rfl⟩ := Real.ofDigits_SurjOn (b := 4) (by norm_num) ht
  -- The digit `c` is `(2 * e c + f c) / 3` for digits `e c` and `f c` in `{0, 3}`.
  let e : Fin 4 → Fin 4 := ![0, 0, 3, 3]
  let f : Fin 4 → Fin 4 := ![0, 3, 0, 3]
  have hef : ∀ c : Fin 4, 2 * (e c : ℕ) + (f c : ℕ) = 3 * (c : ℕ) := by decide
  refine ⟨_, ⟨fun k ↦ e (a k), fun k ↦ ?_, rfl⟩, _, ⟨fun k ↦ f (a k), fun k ↦ ?_, rfl⟩, ?_⟩
  · exact (by decide : ∀ c, e c = 0 ∨ e c = 3) _
  · exact (by decide : ∀ c, f c = 0 ∨ f c = 3) _
  simp only [Real.ofDigits]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (Real.summable_ofDigitsTerm.mul_left 2).tsum_add
    Real.summable_ofDigitsTerm]
  refine tsum_congr fun k ↦ ?_
  have := congrArg (Nat.cast (R := ℝ)) (hef (a k))
  push_cast at this
  simp only [Real.ofDigitsTerm]
  linear_combination ((4 : ℕ) ^ (k + 1) : ℝ)⁻¹ * this

/-- The projection of the four-corner Cantor set in the direction `arctan (1 / 2)` has positive
length: the exceptional null set of directions is not empty. -/
example : 0 < volume (planeLineProj (Real.arctan (1 / 2)) '' fourCornerCantorSet) := by
  set s := Real.sin (Real.arctan (1 / 2)) with hs
  have hc : Real.cos (Real.arctan (1 / 2)) = 2 * s := by
    rw [hs, Real.sin_arctan, Real.cos_arctan]
    ring
  have hs₀ : 0 < s := Real.sin_arctan_pos.2 (by norm_num)
  have hsub : Icc 0 (s * 3) ⊆ planeLineProj (Real.arctan (1 / 2)) '' fourCornerCantorSet := by
    intro u hu
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_two_mul_add_eq (t := u / (s * 3))
      ⟨by have := hu.1; positivity, div_le_one_of_le₀ hu.2 (by positivity)⟩
    refine ⟨!₂[x, y], fun i ↦ by fin_cases i <;> simpa, ?_⟩
    rw [planeLineProj_apply, hc, ← hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp at hxy
    linarith
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simpa using hs₀

end TauCeti
