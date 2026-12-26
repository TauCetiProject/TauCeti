/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Maps that are differentiable on a domain and continuous on its closure

Multiplication by `a` maps `ball 0 R` into `ball 0 S` when `0 < S` and `‖a‖ * R ≤ S`
(`Metric.mapsTo_mul_ball`). Precomposition preserves differentiability on the source ball and
continuity on its closure (`DiffContOnCl.comp_mul_ball`), over any nontrivially normed field.
The equal-radius result for `‖a‖ ≤ 1` is `DiffContOnCl.comp_const_mul`.

A map `Φ : E → Π i, F' i` is differentiable on `s` and continuous on `closure s` exactly when each
coordinate is (`TauCeti.diffContOnCl_pi`). The assembly lemma
`TauCeti.forall_exists_diffContOnCl_iff` uses this to combine coordinatewise solutions of a
boundary problem, given as restrictions of such maps to a set `t` and subject to a pointwise
condition on a set `b`, into one solution with values in `ι → F`.
-/

public section

namespace TauCeti

open Set

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A map to a finite product is differentiable on `s` and continuous on `closure s` exactly when
each coordinate is. -/
theorem diffContOnCl_pi [Fintype ι] {F' : ι → Type*} [∀ i, NormedAddCommGroup (F' i)]
    [∀ i, NormedSpace 𝕜 (F' i)] {Φ : E → Π i, F' i} {s : Set E} :
    DiffContOnCl 𝕜 Φ s ↔ ∀ i, DiffContOnCl 𝕜 (fun x => Φ x i) s :=
  ⟨fun h i => ⟨differentiableOn_pi.mp h.differentiableOn i, continuousOn_pi.mp h.continuousOn i⟩,
    fun h => ⟨differentiableOn_pi.mpr fun i => (h i).differentiableOn,
      continuousOn_pi.mpr fun i => (h i).continuousOn⟩⟩

/-- Coordinatewise solutions assemble into one map to `ι → F`: a map `g` on `t` has each
coordinate the restriction of a function differentiable on `s`, continuous on its closure and
satisfying the condition `P i w` at the points `w ∈ b`, exactly when `g` itself is the restriction
of such a map `E → ι → F`. -/
theorem forall_exists_diffContOnCl_iff [Fintype ι] {s t b : Set E} (P : ι → E → F → Prop)
    (g : t → ι → F) :
    (∀ i, ∃ u : E → F, DiffContOnCl 𝕜 u s ∧ (∀ w ∈ b, P i w (u w)) ∧
        t.domRestrict u = fun z => g z i) ↔
      ∃ u : E → ι → F, DiffContOnCl 𝕜 u s ∧ (∀ w ∈ b, ∀ i, P i w (u w i)) ∧
        t.domRestrict u = g := by
  constructor
  · intro h
    choose u hu hb hg using h
    refine ⟨fun z i => u i z, diffContOnCl_pi.mpr hu, fun w hw i => hb i w hw, ?_⟩
    funext z i
    exact congrFun (hg i) z
  · rintro ⟨u, hu, hb, rfl⟩ i
    exact ⟨fun z => u z i, diffContOnCl_pi.mp hu i, fun w hw => hb w hw i, rfl⟩

end TauCeti

/-- Multiplication by `a` maps `ball 0 R` into `ball 0 S` when `0 < S` and `‖a‖ * R ≤ S`. -/
theorem Metric.mapsTo_mul_ball {𝕜 : Type*} [NormedField 𝕜] {a : 𝕜} {R S : ℝ}
    (hS : 0 < S) (ha : ‖a‖ * R ≤ S) :
    Set.MapsTo (fun z : 𝕜 ↦ a * z) (Metric.ball 0 R) (Metric.ball 0 S) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul]
  rcases eq_or_lt_of_le (norm_nonneg a) with hzero | hpos
  · rw [← hzero, zero_mul]
    exact hS
  · exact (mul_lt_mul_of_pos_left hz hpos).trans_le ha

/-- If `f` is differentiable on `ball 0 S` and continuous on its closure, then so is
`z ↦ f (a * z)` on `ball 0 R` whenever `0 < S` and `‖a‖ * R ≤ S`. -/
theorem DiffContOnCl.comp_mul_ball {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {R S : ℝ}
    (hf : DiffContOnCl 𝕜 f (Metric.ball 0 S)) {a : 𝕜} (hS : 0 < S)
    (ha : ‖a‖ * R ≤ S) :
    DiffContOnCl 𝕜 (fun z ↦ f (a * z)) (Metric.ball 0 R) :=
  hf.comp ((differentiable_id.const_mul a).diffContOnCl) (Metric.mapsTo_mul_ball hS ha)

/-- Precomposing with multiplication by `a`, for `‖a‖ ≤ 1`, preserves being differentiable on the
ball `ball 0 R` and continuous on its closure, including when that ball is empty. -/
theorem DiffContOnCl.comp_const_mul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {R : ℝ}
    (hf : DiffContOnCl 𝕜 f (Metric.ball 0 R)) {a : 𝕜} (ha : ‖a‖ ≤ 1) :
    DiffContOnCl 𝕜 (fun z ↦ f (a * z)) (Metric.ball 0 R) := by
  by_cases hR : 0 < R
  · exact hf.comp_mul_ball hR (mul_le_of_le_one_left hR.le ha)
  · rw [Metric.ball_eq_empty.mpr (le_of_not_gt hR)]
    exact ⟨differentiableOn_empty, by simp⟩
