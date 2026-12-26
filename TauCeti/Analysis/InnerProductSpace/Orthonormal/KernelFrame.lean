/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Alternating
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.MeasureTheory.Function.SpecialFunctions.FrameSign

/-!
# Orthonormal frames of the kernel of a functional on a plane

Let `τ = (τ₀, …, τₖ)` be an orthonormal frame of a `(k + 1)`-plane `P` of a real inner product
space `V`, and let `a` be a continuous linear functional on `V`. The **frame gradient**
`∇ = ∑ᵢ a(τᵢ) τᵢ` is the vector of `P` representing the restriction of `a` to `P`. If it is not
zero, the kernel of `a` in `P` is a `k`-plane, the orthogonal complement in `P` of the unit vector
`ν = ∇ / ‖∇‖`. This file constructs an orthonormal frame `σ` of this kernel, the **kernel frame**,
which depends measurably on `τ` and `a`: it is the image of `τ₁, …, τₖ` under the reflection
exchanging `τ₀` and `ν`.

The frames `(ν, σ₁, …, σₖ)` and `τ` of `P` differ by an orthogonal map, of determinant
`ε = ±1` (`TauCeti.kernelFrameSign`). Hence, for every alternating `k`-form `ω`,

`(a ∧ ω)(τ₀, …, τₖ) = ε ‖∇‖ ω(σ₁, …, σₖ)`,

where `a ∧ ω` is the alternatization of `v ↦ a(v) ω`. This is the pointwise identity behind the
slicing of a rectifiable current: the slice of an oriented plane by a function with differential `a`
is the kernel of `a`, oriented by `ε σ`, and `‖∇‖` is the coarea Jacobian.

## Main declarations

* `TauCeti.frameGradient`, `TauCeti.kernelFrame`, `TauCeti.kernelFrameSign`.
* `Orthonormal.kernelFrame`: the kernel frame is orthonormal.
* `Orthonormal.span_range_kernelFrame`: it spans `P ⊓ ker a` when the gradient is not zero.
* `Orthonormal.alternatizeUncurryFin_smulRight_apply`: the identity for `a ∧ ω`.
* `Measurable.kernelFrame`, `Measurable.kernelFrameSign`: measurability in the frame and the
  functional.
-/

public section

noncomputable section

open Module Set Submodule
open scoped RealInnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι] {k : ℕ}

/-- The gradient of a functional `a` along a frame `τ`, `∑ i, a (τ i) • τ i`. For an orthonormal
frame it represents `a` on the span of the frame (`Orthonormal.inner_frameGradient`). -/
def frameGradient (τ : ι → V) (a : V →L[ℝ] ℝ) : V := ∑ i, a (τ i) • τ i

theorem frameGradient_def (τ : ι → V) (a : V →L[ℝ] ℝ) :
    frameGradient τ a = ∑ i, a (τ i) • τ i := (rfl)

/-- The unit normal of the kernel of `a` in the plane of `τ`: the normalized frame gradient. -/
private def unitGradient (τ : ι → V) (a : V →L[ℝ] ℝ) : V :=
  ‖frameGradient τ a‖⁻¹ • frameGradient τ a

/-- The **kernel frame** of a functional `a` along a frame `τ₀, …, τₖ`: the image of `τ₁, …, τₖ`
under the reflection that exchanges `τ₀` and the normalized gradient `ν` of `a` along the frame. For
an orthonormal `τ` it is orthonormal (`Orthonormal.kernelFrame`) and spans the kernel of `a` in the
span of `τ`, unless `a` vanishes there (`Orthonormal.span_range_kernelFrame`). -/
def kernelFrame (τ : Fin (k + 1) → V) (a : V →L[ℝ] ℝ) (j : Fin k) : V :=
  reflection (ℝ ∙ (‖frameGradient τ a‖⁻¹ • frameGradient τ a - τ 0))ᗮ (τ j.succ)

theorem kernelFrame_def (τ : Fin (k + 1) → V) (a : V →L[ℝ] ℝ) (j : Fin k) :
    kernelFrame τ a j =
      reflection (ℝ ∙ (‖frameGradient τ a‖⁻¹ • frameGradient τ a - τ 0))ᗮ (τ j.succ) := (rfl)

/-- The explicit formula for the reflection defining the kernel frame. -/
private theorem kernelFrame_eq (τ : Fin (k + 1) → V) (a : V →L[ℝ] ℝ) (j : Fin k) :
    kernelFrame τ a j = τ j.succ - (2 * (⟪unitGradient τ a - τ 0, τ j.succ⟫ /
      ‖unitGradient τ a - τ 0‖ ^ 2)) • (unitGradient τ a - τ 0) := by
  rw [kernelFrame, reflection_orthogonal_apply, reflection_singleton_apply, unitGradient, neg_sub,
    mul_smul, ofNat_smul_eq_nsmul ℝ 2]
  simp

/-- The sign `ε = ±1` comparing the orientation of the frame `(ν, σ)` with that of `τ`, where `ν`
is the normalized gradient of `a` along `τ` and `σ` is the kernel frame. -/
def kernelFrameSign (τ : Fin (k + 1) → V) (a : V →L[ℝ] ℝ) : ℤ :=
  frameSign τ (Fin.cons (‖frameGradient τ a‖⁻¹ • frameGradient τ a) (kernelFrame τ a))

theorem kernelFrameSign_def (τ : Fin (k + 1) → V) (a : V →L[ℝ] ℝ) :
    kernelFrameSign τ a =
      frameSign τ (Fin.cons (‖frameGradient τ a‖⁻¹ • frameGradient τ a) (kernelFrame τ a)) :=
  (rfl)

@[simp]
theorem abs_kernelFrameSign (τ : Fin (k + 1) → V) (a : V →L[ℝ] ℝ) : |kernelFrameSign τ a| = 1 :=
  abs_frameSign _ _

theorem frameGradient_mem_span (τ : ι → V) (a : V →L[ℝ] ℝ) :
    frameGradient τ a ∈ span ℝ (range τ) :=
  sum_mem fun i _ ↦ smul_mem _ _ (subset_span (mem_range_self i))

private theorem unitGradient_mem_span (τ : ι → V) (a : V →L[ℝ] ℝ) :
    unitGradient τ a ∈ span ℝ (range τ) :=
  smul_mem _ _ (frameGradient_mem_span τ a)

/-- The kernel frame lies in the span of the frame. -/
theorem kernelFrame_mem_span (τ : Fin (k + 1) → V) (a : V →L[ℝ] ℝ) (j : Fin k) :
    kernelFrame τ a j ∈ span ℝ (range τ) := by
  rw [kernelFrame_eq]
  exact sub_mem (subset_span (mem_range_self _)) (smul_mem _ _
    (sub_mem (unitGradient_mem_span τ a) (subset_span (mem_range_self _))))

end TauCeti

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι] {k : ℕ}

namespace Orthonormal

/-- The gradient along an orthonormal frame represents the functional on the span of the frame. -/
theorem inner_frameGradient {τ : ι → V} (hτ : Orthonormal ℝ τ) (a : V →L[ℝ] ℝ) {v : V}
    (hv : v ∈ span ℝ (range τ)) : ⟪frameGradient τ a, v⟫ = a v := by
  classical
  induction hv using span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp [frameGradient, sum_inner, real_inner_smul_left, orthonormal_iff_ite.1 hτ]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, map_add]
  | smul c x _ hx => rw [real_inner_smul_right, hx, map_smul, smul_eq_mul]

/-- The gradient along an orthonormal frame vanishes exactly when the functional vanishes on the
frame. -/
theorem frameGradient_eq_zero_iff {τ : ι → V} (hτ : Orthonormal ℝ τ) {a : V →L[ℝ] ℝ} :
    frameGradient τ a = 0 ↔ ∀ i, a (τ i) = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ by simp [frameGradient, h]⟩
  rw [← hτ.inner_frameGradient a (subset_span (mem_range_self i)), h, inner_zero_left]

/-- If `a` vanishes on the orthogonal complement of the plane of an orthonormal frame, in the sense
that it is unchanged by projecting to the plane, the gradient has the norm of `a`. -/
theorem norm_frameGradient {τ : ι → V} [(span ℝ (range τ)).HasOrthogonalProjection]
    (hτ : Orthonormal ℝ τ) {a : V →L[ℝ] ℝ}
    (ha : a ∘L (span ℝ (range τ)).starProjection = a) : ‖frameGradient τ a‖ = ‖a‖ := by
  have h : innerSL ℝ (frameGradient τ a) = a := by
    ext v
    have hP := frameGradient_mem_span τ a
    rw [innerSL_apply_apply, ← starProjection_eq_self_iff.2 hP,
      inner_starProjection_left_eq_right,
      hτ.inner_frameGradient a (starProjection_apply_mem _ _)]
    exact congr($ha v)
  rw [← innerSL_apply_norm (𝕜 := ℝ), h]

/-- The kernel frame of an orthonormal frame is orthonormal. -/
theorem kernelFrame {τ : Fin (k + 1) → V} (hτ : Orthonormal ℝ τ) (a : V →L[ℝ] ℝ) :
    Orthonormal ℝ (kernelFrame τ a) :=
  (hτ.comp _ (Fin.succ_injective k)).comp_linearIsometryEquiv _

/-- The kernel frame is orthogonal to the gradient. -/
theorem inner_frameGradient_kernelFrame {τ : Fin (k + 1) → V} (hτ : Orthonormal ℝ τ)
    (a : V →L[ℝ] ℝ) (j : Fin k) : ⟪frameGradient τ a, TauCeti.kernelFrame τ a j⟫ = 0 := by
  rcases eq_or_ne (frameGradient τ a) 0 with h0 | h0
  · rw [h0, inner_zero_left]
  set ν := ‖frameGradient τ a‖⁻¹ • frameGradient τ a
  -- The reflection sends the unit vector `ν` to `τ 0`.
  have hν : ‖ν‖ = ‖τ 0‖ := by simp [ν, hτ.norm_eq_one, norm_smul, h0]
  have h : ⟪ν, TauCeti.kernelFrame τ a j⟫ = 0 := by
    rw [kernelFrame_def, ← reflection_reflection (ℝ ∙ (ν - τ 0))ᗮ ν,
      LinearIsometryEquiv.inner_map_map, reflection_sub hν]
    exact hτ.inner_eq_zero (Fin.succ_ne_zero j).symm
  rw [real_inner_smul_left] at h
  exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 h0))

/-- The functional vanishes on the kernel frame. -/
theorem map_kernelFrame {τ : Fin (k + 1) → V} (hτ : Orthonormal ℝ τ) (a : V →L[ℝ] ℝ) (j : Fin k) :
    a (TauCeti.kernelFrame τ a j) = 0 := by
  rw [← hτ.inner_frameGradient a (kernelFrame_mem_span τ a j), hτ.inner_frameGradient_kernelFrame]

/-- **The kernel frame spans the kernel.** If `a` does not vanish on the plane of the orthonormal
frame `τ`, the kernel frame spans the kernel of `a` in this plane. -/
theorem span_range_kernelFrame {τ : Fin (k + 1) → V} (hτ : Orthonormal ℝ τ) {a : V →L[ℝ] ℝ}
    (ha : frameGradient τ a ≠ 0) :
    span ℝ (range (TauCeti.kernelFrame τ a)) =
      span ℝ (range τ) ⊓ LinearMap.ker a.toLinearMap := by
  have hfin : FiniteDimensional ℝ (span ℝ (range τ)) := .span_of_finite ℝ (finite_range τ)
  have hle : span ℝ (range (TauCeti.kernelFrame τ a)) ≤
      span ℝ (range τ) ⊓ LinearMap.ker a.toLinearMap := span_le.2 <| by
    rintro _ ⟨j, rfl⟩
    exact ⟨kernelFrame_mem_span τ a j, hτ.map_kernelFrame a j⟩
  have hlt : span ℝ (range τ) ⊓ LinearMap.ker a.toLinearMap < span ℝ (range τ) := by
    refine inf_le_left.lt_of_ne fun h ↦ ha (hτ.frameGradient_eq_zero_iff.2 fun i ↦ ?_)
    exact (h.symm ▸ subset_span (mem_range_self i) :
      τ i ∈ span ℝ (range τ) ⊓ LinearMap.ker a.toLinearMap).2
  have : FiniteDimensional ℝ ↥(span ℝ (range τ) ⊓ LinearMap.ker a.toLinearMap) :=
    finiteDimensional_of_le inf_le_left
  refine eq_of_le_of_finrank_le hle ?_
  have h1 := finrank_lt_finrank_of_lt hlt
  rw [finrank_span_eq_card hτ.linearIndependent, Fintype.card_fin] at h1
  rw [finrank_span_eq_card (hτ.kernelFrame a).linearIndependent, Fintype.card_fin]
  omega

/-- **The wedge with a functional on a frame.** For an orthonormal frame `τ₀, …, τₖ`, a functional
`a` and an alternating `k`-form `ω`, the form `a ∧ ω` takes on `τ` the value `ε ‖∇‖ ω(σ)`, where
`∇` is the gradient of `a` along the frame, `σ` the kernel frame and `ε` its sign. -/
theorem alternatizeUncurryFin_smulRight_apply {τ : Fin (k + 1) → V} (hτ : Orthonormal ℝ τ)
    (a : V →L[ℝ] ℝ) (ω : V [⋀^Fin k]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight ω) τ =
      kernelFrameSign τ a * (‖frameGradient τ a‖ * ω (TauCeti.kernelFrame τ a)) := by
  rcases eq_or_ne (frameGradient τ a) 0 with h0 | h0
  · simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, hτ.frameGradient_eq_zero_iff.1 h0,
      h0]
  set ν := ‖frameGradient τ a‖⁻¹ • frameGradient τ a with hν
  set ρ : Fin (k + 1) → V := Fin.cons ν (TauCeti.kernelFrame τ a) with hρ_def
  have hνspan : ν ∈ span ℝ (range τ) := smul_mem _ _ (frameGradient_mem_span τ a)
  have hρspan (j) : ρ j ∈ span ℝ (range τ) := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact hνspan
    · exact kernelFrame_mem_span τ a j
  have hρ : Orthonormal ℝ ρ := by
    have h0j (j) : ⟪ν, TauCeti.kernelFrame τ a j⟫ = 0 := by
      rw [hν, real_inner_smul_left, hτ.inner_frameGradient_kernelFrame, mul_zero]
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [ρ, hν, norm_smul, h0]
    · simpa [ρ, (Fin.succ_ne_zero j).symm] using h0j j
    · simpa [ρ, real_inner_comm] using h0j i
    · simpa [ρ] using orthonormal_iff_ite.1 (hτ.kernelFrame a) i j
  have haν : a ν = ‖frameGradient τ a‖ := by
    rw [hν, map_smul, ← hτ.inner_frameGradient a (frameGradient_mem_span τ a),
      real_inner_self_eq_norm_sq, smul_eq_mul]
    field_simp
  -- On the frame `ρ = (ν, σ)`, only the term of `ν` survives.
  have hval : ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight ω) ρ =
      ‖frameGradient τ a‖ * ω (TauCeti.kernelFrame τ a) := by
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    simp [ρ, haν, hτ.map_kernelFrame, Fin.removeNth_zero]
  -- The change of frame from `τ` to `ρ` has sign `ε`.
  have hsign := (ContinuousAlternatingMap.alternatizeUncurryFin
    (a.smulRight ω)).toAlternatingMap.map_eq_frameSign_smul_of_mem_span hτ hρ hρspan
  have hε : (kernelFrameSign τ a : ℝ) * kernelFrameSign τ a = 1 := by
    have h : |(kernelFrameSign τ a : ℝ)| = 1 := by exact_mod_cast abs_kernelFrameSign τ a
    rw [← abs_mul_abs_self, h, one_mul]
  rw [← hval]
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap, zsmul_eq_mul] at hsign
  rw [hsign, ← mul_assoc, kernelFrameSign_def, ← hν, ← hρ_def]
  rw [kernelFrameSign_def, ← hν, ← hρ_def] at hε
  rw [hε, one_mul]

end Orthonormal

section Measurable

variable {X : Type*} [MeasurableSpace X] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] {a : X → V →L[ℝ] ℝ}

/-- The frame gradient depends measurably on the frame and the functional. -/
@[fun_prop]
theorem Measurable.frameGradient {τ : X → ι → V} (hτ : Measurable τ) (ha : Measurable a) :
    Measurable fun x ↦ frameGradient (τ x) (a x) := by
  simp only [frameGradient_def]
  have h (i) : Measurable fun x ↦ a x (τ x i) :=
    (MeasureTheory.measurable_uncurry_of_continuous_of_measurable
      (u := fun (v : V) (L : V →L[ℝ] ℝ) ↦ L v)
      (fun L ↦ L.continuous) fun v ↦ (ContinuousLinearMap.apply ℝ ℝ v).measurable).comp
      (((measurable_pi_apply i).comp hτ).prodMk ha)
  exact Finset.measurable_sum _ fun i _ ↦ (h i).smul ((measurable_pi_apply i).comp hτ)

/-- The kernel frame depends measurably on the frame and the functional. -/
@[fun_prop]
theorem Measurable.kernelFrame {τ : X → Fin (k + 1) → V} (hτ : Measurable τ) (ha : Measurable a) :
    Measurable fun x ↦ kernelFrame (τ x) (a x) := by
  refine Measurable.of_eval fun j ↦ ?_
  simp only [kernelFrame_eq, unitGradient]
  have h (i) : Measurable fun x ↦ τ x i := (measurable_pi_apply i).comp hτ
  have hg := hτ.frameGradient ha
  have hν := (hg.norm.inv.smul hg).sub (h 0)
  exact (h _).sub ((((hν.inner (h _)).div (hν.norm.pow_const 2)).const_mul 2).smul hν)

/-- The sign of the kernel frame depends measurably on the frame and the functional. -/
@[fun_prop]
theorem Measurable.kernelFrameSign {τ : X → Fin (k + 1) → V} (hτ : Measurable τ)
    (ha : Measurable a) : Measurable fun x ↦ kernelFrameSign (τ x) (a x) := by
  simp only [kernelFrameSign_def]
  refine hτ.frameSign (Measurable.of_eval fun j ↦ ?_)
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · exact (hτ.frameGradient ha).norm.inv.smul (hτ.frameGradient ha)
  · exact (measurable_pi_apply j).comp (hτ.kernelFrame ha)

end Measurable
