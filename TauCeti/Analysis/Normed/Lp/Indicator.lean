/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.Algebra.Group.Indicator
import Mathlib.Analysis.Normed.Group.Indicator
import TauCeti.MeasureTheory.Measure.AddContent.Basic

/-!
# Indicator functions in `ℓ^∞` and the finitely additive measure of a functional

The indicator function of a set `s` is a bounded function `lp.indicatorOne 𝕜 s` of norm at most `1`,
and disjoint unions become sums. A linear map `φ` out of `ℓ^∞` therefore gives a finitely additive
set function `s ↦ φ 1_s` on all subsets, `LinearMap.toAddContentLpInfty φ`, which is bounded by
`‖φ‖` when `φ` is continuous.

## Main definitions

* `lp.indicatorOne`: the indicator function of a set in `ℓ^∞`.
* `LinearMap.toAddContentLpInfty`: the finitely additive set function `s ↦ φ 1_s`.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace lp

variable {ι : Type*} (𝕜 : Type*) [NormedField 𝕜]

/-- The indicator function of `s`, as an element of `ℓ^∞`. -/
noncomputable def indicatorOne (s : Set ι) : lp (fun _ : ι => 𝕜) ∞ :=
  ⟨s.indicator 1, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    exact (norm_indicator_le_norm_self _ k).trans (by simp)⟩⟩

@[simp]
theorem indicatorOne_apply (s : Set ι) (k : ι) : indicatorOne 𝕜 s k = s.indicator 1 k := (rfl)

@[simp]
theorem indicatorOne_empty : indicatorOne 𝕜 (∅ : Set ι) = 0 :=
  lp.ext <| funext fun k => by simp

@[simp]
theorem indicatorOne_univ : indicatorOne 𝕜 (univ : Set ι) = 1 :=
  lp.ext <| funext fun k => by simp

/-- The indicator function of a point is the unit vector at that point. -/
theorem indicatorOne_singleton [DecidableEq ι] (i : ι) :
    indicatorOne 𝕜 {i} = lp.single ∞ i (1 : 𝕜) :=
  lp.ext <| funext fun k => by
    by_cases h : k = i
    · subst h; simp
    · simp [h]

theorem indicatorOne_union {s t : Set ι} (h : Disjoint s t) :
    indicatorOne 𝕜 (s ∪ t) = indicatorOne 𝕜 s + indicatorOne 𝕜 t :=
  lp.ext <| funext fun k => by simp [indicator_union_of_disjoint h]

theorem norm_indicatorOne_le (s : Set ι) : ‖indicatorOne 𝕜 s‖ ≤ 1 :=
  norm_le_of_forall_le zero_le_one fun k => by
    rw [indicatorOne_apply]
    exact (norm_indicator_le_norm_self _ k).trans (by simp)

end lp

variable {ι 𝕜 : Type*} [NormedField 𝕜]

/-- The finitely additive set function `s ↦ φ 1_s` of a linear map `φ` out of `ℓ^∞`. -/
noncomputable def LinearMap.toAddContentLpInfty {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (φ : lp (fun _ : ι => 𝕜) ∞ →ₗ[𝕜] E) : AddContent E (univ : Set (Set ι)) :=
  isSetRing_univ.addContent_of_union (fun s => φ (lp.indicatorOne 𝕜 s)) (by simp)
    fun _ _ h => by rw [lp.indicatorOne_union 𝕜 h, map_add]

@[simp 900] -- Prefer normalization at the whole space to expanding the content.
theorem LinearMap.toAddContentLpInfty_apply {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (φ : lp (fun _ : ι => 𝕜) ∞ →ₗ[𝕜] E) (s : Set ι) :
    φ.toAddContentLpInfty s = φ (lp.indicatorOne 𝕜 s) := (rfl)

/-- The total mass of `s ↦ φ 1_s` is the value of `φ` at the constant function `1`. -/
@[simp]
theorem LinearMap.toAddContentLpInfty_univ {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (φ : lp (fun _ : ι => 𝕜) ∞ →ₗ[𝕜] E) : φ.toAddContentLpInfty univ = φ 1 := by
  simp

/-- The set function `s ↦ φ 1_s` of a continuous linear map `φ` out of `ℓ^∞` is bounded by `‖φ‖`. -/
theorem ContinuousLinearMap.norm_toAddContentLpInfty_le {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (φ : lp (fun _ : ι => 𝕜) ∞ →L[𝕜] E) (s : Set ι) :
    ‖(φ : lp (fun _ : ι => 𝕜) ∞ →ₗ[𝕜] E).toAddContentLpInfty s‖ ≤ ‖φ‖ :=
  (φ.le_opNorm_of_le (lp.norm_indicatorOne_le 𝕜 s)).trans_eq (mul_one _)
