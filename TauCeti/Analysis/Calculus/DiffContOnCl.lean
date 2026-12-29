/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Analysis.Normed.Module.Ball

/-!
# Maps that are differentiable on a domain and continuous on its closure

Let `F` be a normed space over a nontrivially normed field `𝕜`. If `f : F → E` is differentiable on
`ball 0 S` and continuous on its closure, then `z ↦ f (a • z)` is differentiable on `ball 0 R` and
continuous on its closure when `0 < S` and `‖a‖ * R ≤ S` (`DiffContOnCl.comp_smul_ball`). For
`‖a‖ ≤ 1` the same ball can be used on both sides (`DiffContOnCl.comp_const_smul`). For `F = 𝕜`
the action is multiplication, `a • z = a * z`. Precomposing a map `f : 𝕜 → E` with the affine map
`z ↦ c + a * z` carries this property from `ball c (‖a‖ * R)` to `ball 0 R`
(`DiffContOnCl.comp_const_add_mul`).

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

/-- If `f` is differentiable on `ball 0 S` and continuous on its closure, then so is
`z ↦ f (a • z)` on `ball 0 R` whenever `0 < S` and `‖a‖ * R ≤ S`. -/
theorem DiffContOnCl.comp_smul_ball {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : F → E} {R S : ℝ} (hf : DiffContOnCl 𝕜 f (Metric.ball 0 S)) {a : 𝕜} (hS : 0 < S)
    (ha : ‖a‖ * R ≤ S) :
    DiffContOnCl 𝕜 (fun z ↦ f (a • z)) (Metric.ball 0 R) :=
  hf.comp ((differentiable_id.const_smul a).diffContOnCl) fun _ hz ↦
    TauCeti.smul_mem_ball_zero_of_norm_mul_le hS ha hz

/-- Precomposing with the scalar action of `a`, for `‖a‖ ≤ 1`, preserves being differentiable on
the ball `ball 0 R` and continuous on its closure, including when that ball is empty. -/
theorem DiffContOnCl.comp_const_smul {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : F → E} {R : ℝ} (hf : DiffContOnCl 𝕜 f (Metric.ball 0 R)) {a : 𝕜} (ha : ‖a‖ ≤ 1) :
    DiffContOnCl 𝕜 (fun z ↦ f (a • z)) (Metric.ball 0 R) := by
  by_cases hR : 0 < R
  · exact hf.comp_smul_ball hR (mul_le_of_le_one_left hR.le ha)
  · rw [Metric.ball_eq_empty.mpr (le_of_not_gt hR)]
    exact ⟨differentiableOn_empty, by simp⟩

/-- If `f` is differentiable on the ball `ball c (‖a‖ * R)` and continuous on its closure, then
`z ↦ f (c + a * z)` is differentiable on `ball 0 R` and continuous on its closure. For `a = 0` this
is a constant function. -/
theorem DiffContOnCl.comp_const_add_mul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {c a : 𝕜} {R : ℝ}
    (hf : DiffContOnCl 𝕜 f (Metric.ball c (‖a‖ * R))) :
    DiffContOnCl 𝕜 (fun z ↦ f (c + a * z)) (Metric.ball 0 R) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using diffContOnCl_const
  refine hf.comp (g := fun z ↦ c + a * z) (by fun_prop : Differentiable 𝕜 _).diffContOnCl
    fun z hz ↦ ?_
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) (norm_pos_iff.2 ha)
