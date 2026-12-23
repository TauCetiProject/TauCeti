/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.Topology.PathSpace.CollaredTrans
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle

/-!
# Frames along the collared concatenation of two paths

The collared concatenation `Path.collaredTrans γ₁ γ₂` of two paths runs through `γ₁` along
`t ↦ β (6 t - 1)` on `[0, 1/2]` and through `γ₂` along `t ↦ β (6 t - 4)` on `(1/2, 1]`, with
`β = unitInterval.smoothTransition` (`Path.collaredTrans_apply_of_le'`,
`Path.collaredTrans_apply_of_lt'`). This file is about frames `ψ` of the tangent bundle along a map
`f` running through `γ₁` and `γ₂` in this way, which run through frames `ψ₁` along `γ₁` and `ψ₂`
along `γ₂` in the same way. Such a frame along the input end of a pair of pants is the frame in
which the Riemann–Roch formula for the pair of pants reads the two inputs.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplecticFrame.collared`: if `ψ₁` and `ψ₂` are symplectic frames
  meeting where the paths meet, `ψ` is a symplectic frame.
* `TauCeti.SmoothAlmostComplexStructure.apply_I_smul_of_collared`: if `ψ₁` and `ψ₂` are complex
  linear for an almost complex structure `J`, so is `ψ`.
* `TauCeti.SmoothTwoForm.frame_apply_halves_of_collared`: on the two halves `t ↦ t / 2` and
  `t ↦ (1 + t) / 2` of the unit interval, `ψ` runs through `ψ₁` and `ψ₂` along `t ↦ β (3 t - 1)`,
  and it is periodic when `ψ₁` and `ψ₂` are periodic and agree at the start.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : unitInterval → M}

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I M} {ω₀ : SymplecticForm W}

/-- A frame along a map running through two paths as their collared concatenation does, which runs
through symplectic frames along the two paths in the same way, meeting where the paths meet, is a
symplectic frame. -/
theorem IsSymplecticFrame.collared {a b c : M} {γ₁ : Path a b} {γ₂ : Path b c}
    {ψ₁ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₁ t)} {ψ₂ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hψ₁ : IsSymplecticFrame σ ω₀ γ₁ ψ₁) (hψ₂ : IsSymplecticFrame σ ω₀ γ₂ ψ₂)
    (hψ₁₂ : ∀ v, ψ₁ 1 v = ψ₂ 0 v)
    (hf₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      f t = γ₁ (unitInterval.smoothTransition (6 * t - 1)))
    (hf₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      f t = γ₂ (unitInterval.smoothTransition (6 * t - 4)))
    {ψ : ∀ t, W ≃L[ℝ] TangentSpace I (f t)}
    (hψψ₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ v,
      ψ t v = ψ₁ (unitInterval.smoothTransition (6 * t - 1)) v)
    (hψψ₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → ∀ v,
      ψ t v = ψ₂ (unitInterval.smoothTransition (6 * t - 4)) v) :
    IsSymplecticFrame σ ω₀ f ψ := by
  have hs₁ : Continuous fun q : unitInterval × W ↦ 6 * (q.1 : ℝ) - 1 := by fun_prop
  have hs₄ : Continuous fun q : unitInterval × W ↦ 6 * (q.1 : ℝ) - 4 := by fun_prop
  have hF₁ := hψ₁.continuous.comp
    ((unitInterval.continuous_smoothTransition.comp hs₁).prodMk continuous_snd)
  have hF₂ := hψ₂.continuous.comp
    ((unitInterval.continuous_smoothTransition.comp hs₄).prodMk continuous_snd)
  refine ⟨(Continuous.if_le hF₁ hF₂ (continuous_subtypeVal.comp continuous_fst)
    (continuous_const (y := (1 / 2 : ℝ))) fun q hq ↦ ?_).congr fun q ↦ ?_, fun t v w ↦ ?_⟩
  · -- At the junction both frames are at the point where the two paths meet.
    have hq' : (q.1 : ℝ) = 1 / 2 := hq
    have h₁ : unitInterval.smoothTransition (6 * (q.1 : ℝ) - 1) = 1 :=
      unitInterval.smoothTransition_of_one_le (by rw [hq']; norm_num)
    have h₀ : unitInterval.smoothTransition (6 * (q.1 : ℝ) - 4) = 0 :=
      unitInterval.smoothTransition_of_nonpos (by rw [hq']; norm_num)
    refine TotalSpace.ext ?_ (heq_of_eq ?_)
    · simp only [Function.comp_apply, h₁, h₀, Path.target, Path.source]
    · exact (congrArg (fun s ↦ (ψ₁ s q.2 : E)) h₁).trans
        ((hψ₁₂ q.2).trans (congrArg (fun s ↦ (ψ₂ s q.2 : E)) h₀).symm)
  · split_ifs with hq
    · exact TotalSpace.ext (hf₁ q.1 hq).symm (heq_of_eq (hψψ₁ q.1 hq q.2).symm)
    · exact TotalSpace.ext (hf₂ q.1 (not_le.1 hq)).symm
        (heq_of_eq (hψψ₂ q.1 (not_le.1 hq) q.2).symm)
  · rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · rw [hψψ₁ t ht v, hψψ₁ t ht w, hf₁ t ht]
      exact hψ₁.apply_apply _ v w
    · rw [hψψ₂ t ht v, hψψ₂ t ht w, hf₂ t ht]
      exact hψ₂.apply_apply _ v w

omit [IsManifold I ∞ M] in
/-- Let `ψ` be a frame along a map running through two maps `γ₁` and `γ₂` of the unit interval as
their collared concatenation would, which runs through frames `ψ₁` along `γ₁` and `ψ₂` along `γ₂`
in the same way. Assume that `ψ₁` and `ψ₂` are periodic and agree at the start, so that `ψ₁` ends
where `ψ₂` starts. Then on the two halves `t ↦ t / 2` and `t ↦ (1 + t) / 2` of the unit interval
`ψ` reads as `ψ₁` and `ψ₂` reparametrized by `t ↦ β (3 t - 1)`, `β = unitInterval.smoothTransition`;
moreover `ψ` is periodic and takes the same value at the start of the two halves,
`ψ 0 = ψ (b 0)`. -/
theorem frame_apply_halves_of_collared {γ₁ γ₂ : unitInterval → M}
    {ψ : ∀ t, W ≃L[ℝ] TangentSpace I (f t)}
    {ψ₁ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₁ t)} {ψ₂ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₂ t)}
    (h₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ v,
      ψ t v = ψ₁ (unitInterval.smoothTransition (6 * t - 1)) v)
    (h₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → ∀ v,
      ψ t v = ψ₂ (unitInterval.smoothTransition (6 * t - 4)) v)
    (p₁ : ∀ v, ψ₁ 0 v = ψ₁ 1 v) (p₂ : ∀ v, ψ₂ 0 v = ψ₂ 1 v) (p₁₂ : ∀ v, ψ₁ 0 v = ψ₂ 0 v)
    {a b : unitInterval → unitInterval} (ha : ∀ t, (a t : ℝ) = t / 2)
    (hb : ∀ t, (b t : ℝ) = (1 + t) / 2) :
    (∀ t v, ψ (a t) v = ψ₁ (unitInterval.smoothTransition (3 * t - 1)) v) ∧
      (∀ t v, ψ (b t) v = ψ₂ (unitInterval.smoothTransition (3 * t - 1)) v) ∧
      (∀ v, ψ 0 v = ψ 1 v) ∧ ∀ v, ψ 0 v = ψ (b 0) v := by
  -- Each vector `v` gives maps of the unit interval into `E` shaped like the collared
  -- concatenation, to which the lemmas about such maps apply.
  have hr (t : unitInterval) (v : W) :
      (ψ (b t) v : E) = ψ₂ (unitInterval.smoothTransition (3 * t - 1)) v :=
    apply_half_right_of_collaredTrans_shape (g := fun t ↦ (ψ t v : E))
      (g₁ := fun t ↦ (ψ₁ t v : E)) (g₂ := fun t ↦ (ψ₂ t v : E)) (fun t ht ↦ h₁ t ht v)
      (fun t ht ↦ h₂ t ht v) ((p₁ v).symm.trans (p₁₂ v)) (hb t)
  have h0 (v : W) : (ψ 0 v : E) = ψ₂ 0 v :=
    (apply_zero_of_collaredTrans_shape (g := fun t ↦ (ψ t v : E))
      (g₁ := fun t ↦ (ψ₁ t v : E)) fun t ht ↦ h₁ t ht v).trans (p₁₂ v)
  refine ⟨fun t v ↦ apply_half_left_of_collaredTrans_shape (g := fun t ↦ (ψ t v : E))
    (g₁ := fun t ↦ (ψ₁ t v : E)) (fun t ht ↦ h₁ t ht v) (ha t), hr,
    fun v ↦ (h0 v).trans ((p₂ v).trans ?_), fun v ↦ ?_⟩
  · exact (apply_one_of_collaredTrans_shape (g := fun t ↦ (ψ t v : E))
      (g₂ := fun t ↦ (ψ₂ t v : E)) fun t ht ↦ h₂ t ht v).symm
  · refine (h0 v).trans ((congrArg (fun s ↦ (ψ₂ s v : E)) ?_).trans (hr 0 v).symm)
    exact (unitInterval.smoothTransition_of_nonpos (by norm_num)).symm

end SmoothTwoForm

namespace SmoothAlmostComplexStructure

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- A frame along a map running through two maps `γ₁` and `γ₂` of the unit interval as their
collared concatenation would, which runs through frames along `γ₁` and `γ₂` complex linear for an
almost complex structure `J` in the same way, is complex linear for `J`. -/
theorem apply_I_smul_of_collared (J : SmoothAlmostComplexStructure I M)
    {γ₁ γ₂ : unitInterval → M}
    (hf₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 →
      f t = γ₁ (unitInterval.smoothTransition (6 * t - 1)))
    (hf₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) →
      f t = γ₂ (unitInterval.smoothTransition (6 * t - 4)))
    {ψ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₁ t)} {ψ₂ : ∀ t, G ≃L[ℝ] TangentSpace I (γ₂ t)}
    (hψ₁J : ∀ t v, ψ₁ t (Complex.I • v) = J (γ₁ t) (ψ₁ t v))
    (hψ₂J : ∀ t v, ψ₂ t (Complex.I • v) = J (γ₂ t) (ψ₂ t v))
    {ψ : ∀ t, G ≃L[ℝ] TangentSpace I (f t)}
    (hψψ₁ : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → ∀ v,
      ψ t v = ψ₁ (unitInterval.smoothTransition (6 * t - 1)) v)
    (hψψ₂ : ∀ t : unitInterval, 1 / 2 < (t : ℝ) → ∀ v,
      ψ t v = ψ₂ (unitInterval.smoothTransition (6 * t - 4)) v) (t : unitInterval) (v : G) :
    ψ t (Complex.I • v) = J (f t) (ψ t v) := by
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · rw [hψψ₁ t ht, hψψ₁ t ht]
    exact J.apply_I_smul_of_eq (hf₁ t ht) (hψ₁J _) v
  · rw [hψψ₂ t ht, hψψ₂ t ht]
    exact J.apply_I_smul_of_eq (hf₂ t ht) (hψ₂J _) v

end SmoothAlmostComplexStructure

end TauCeti
