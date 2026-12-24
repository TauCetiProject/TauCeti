/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic

/-!
# Maps that are differentiable on a domain and continuous on its closure

Precomposing with multiplication by a scalar `a` with `‖a‖ ≤ 1` preserves being differentiable on
the ball `ball 0 R` and continuous on its closure (`DiffContOnCl.comp_const_mul`).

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

/-- Precomposing with multiplication by `a`, for `‖a‖ ≤ 1`, preserves being differentiable on the
ball `ball 0 R` and continuous on its closure. -/
theorem DiffContOnCl.comp_const_mul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {R : ℝ}
    (hf : DiffContOnCl 𝕜 f (Metric.ball 0 R)) {a : 𝕜} (ha : ‖a‖ ≤ 1) :
    DiffContOnCl 𝕜 (fun z ↦ f (a * z)) (Metric.ball 0 R) :=
  hf.comp ((differentiable_id.const_mul a).diffContOnCl) fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) ha).trans_lt hz

open Complex Metric

/-- Nonnegative real dilation maps the unit disc into any strictly larger concentric disc. -/
theorem Complex.mapsTo_ofReal_mul_ball {ρ r : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) :
    Set.MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball 0 1) (ball 0 ρ) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  calc
    r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz.le hr
    _ = r := mul_one r
    _ < ρ := hrρ

/-- Rescaling a holomorphic disc by a smaller nonnegative real radius gives a unit-disc map. -/
theorem DiffContOnCl.comp_ofReal_mul_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : ℂ → E} {ρ r : ℝ} (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ))
    (hr : 0 ≤ r) (hrρ : r < ρ) :
    DiffContOnCl ℂ (fun z : ℂ ↦ H ((r : ℂ) * z)) (ball 0 1) := by
  exact hH.comp (((differentiable_const (c := (r : ℂ))).mul
    differentiable_id).diffContOnCl) (Complex.mapsTo_ofReal_mul_ball hr hrρ)
