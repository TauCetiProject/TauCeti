/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Probability.Distributions.Fernique
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The stabilization track between two embeddings

Two embeddings `e₀, e₁ : M → V` become isotopic after stabilization: in `V × V`, the maps
`x ↦ (cos θ • e₀ x, sin θ • e₁ x)` are injective immersions for every `θ`, and they join
`(e₀, 0)` to `(0, e₁)`. Composing with the rotation `(u, v) ↦ (cos θ • u + sin θ • v,
-sin θ • u + cos θ • v)` of `V × V` gives the *stabilization track*
`TauCeti.stabilizationTrack e₀ e₁ θ x`, equal to
`(cos² θ • e₀ x + sin² θ • e₁ x, (sin θ * cos θ) • (e₁ x - e₀ x))`. It runs from `(e₀, 0)` at
`θ = 0` to `(e₁, 0)` at `θ = π / 2`, and stays at `(e₀ x, 0)` at every point `x` where
`e₀ x = e₁ x`.

A coordinate `h : M → W` may be carried along unchanged: if `x ↦ (e₀ x, h x)` and
`x ↦ (e₁ x, h x)` are injective, or have injective derivatives, then so does
`x ↦ (stabilizationTrack e₀ e₁ θ x, h x)` for every `θ`. For neat embeddings of a manifold with
boundary, `h` is the collar coordinate, which the track holds fixed.

## Main definitions

* `TauCeti.stabilizationMap θ`: the linear map
  `(u, v) ↦ (cos² θ • u + sin² θ • v, (sin θ * cos θ) • (v - u))` of `V × V`.
* `TauCeti.stabilizationTrack e₀ e₁ θ x`: the stabilization track, `stabilizationMap θ` applied to
  `(e₀ x, e₁ x)`.

## Main results

* `ContinuousLinearMap.rotation_neg_apply_rotation_apply`: the rotation by `-θ` undoes the
  rotation by `θ`.
* `TauCeti.stabilizationTrack_zero`, `TauCeti.stabilizationTrack_pi_div_two`: the endpoints.
* `TauCeti.stabilizationTrack_of_eq`: the track is constant where `e₀` and `e₁` agree.
* `Function.Injective.stabilizationTrack_prodMk`: injectivity at every time.
* `TauCeti.mvfderiv_stabilizationTrack_apply`: the derivative of the track is the track of the
  derivatives.
* `Function.Injective.mfderiv_stabilizationTrack_prodMk`: injective derivative at every time.
* `ContMDiff.stabilizationTrack`: joint smoothness in time and the source point.
-/

public section

noncomputable section

open Real Function
open scoped Manifold ContDiff Real

namespace TauCeti

section Linear

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rotation by `-θ` undoes the rotation by `θ`. -/
@[simp]
theorem _root_.ContinuousLinearMap.rotation_neg_apply_rotation_apply (θ : ℝ) (p : V × V) :
    ContinuousLinearMap.rotation (-θ) (ContinuousLinearMap.rotation θ p) = p := by
  ext <;> simp only [ContinuousLinearMap.rotation_apply, cos_neg, sin_neg]
  · linear_combination (norm := module) (cos_sq_add_sin_sq θ) • p.1
  · linear_combination (norm := module) (cos_sq_add_sin_sq θ) • p.2

/-! ### The linear map -/

/-- The linear map `(u, v) ↦ (cos² θ • u + sin² θ • v, (sin θ * cos θ) • (v - u))` of `V × V`:
the map `(u, v) ↦ (cos θ • u, sin θ • v)` followed by Mathlib's rotation
`ContinuousLinearMap.rotation θ`, `(u, v) ↦ (cos θ • u + sin θ • v, -sin θ • u + cos θ • v)`. -/
def stabilizationMap (θ : ℝ) : (V × V) →L[ℝ] (V × V) :=
  (ContinuousLinearMap.rotation θ).comp
    ((cos θ • ContinuousLinearMap.id ℝ V).prodMap (sin θ • ContinuousLinearMap.id ℝ V))

theorem stabilizationMap_def (θ : ℝ) :
    stabilizationMap (V := V) θ = (ContinuousLinearMap.rotation θ).comp
      ((cos θ • ContinuousLinearMap.id ℝ V).prodMap (sin θ • ContinuousLinearMap.id ℝ V)) :=
  (rfl)

@[simp]
theorem stabilizationMap_apply (θ : ℝ) (p : V × V) :
    stabilizationMap θ p = (cos θ ^ 2 • p.1 + sin θ ^ 2 • p.2, (sin θ * cos θ) • (p.2 - p.1)) := by
  ext <;> simp [stabilizationMap_def, ContinuousLinearMap.rotation_apply, smul_smul] <;> module

/-- The stabilization map determines at least one input component: two pairs with the same image
agree in their first or in their second component (the first when `cos θ ≠ 0`, the second when
`sin θ ≠ 0`). -/
theorem fst_eq_or_snd_eq_of_stabilizationMap_apply_eq {θ : ℝ} {p q : V × V}
    (h : stabilizationMap θ p = stabilizationMap θ q) : p.1 = q.1 ∨ p.2 = q.2 := by
  -- Undo the rotation: what remains is `(cos θ • u, sin θ • v)`.
  have h' := congrArg (ContinuousLinearMap.rotation (-θ)) h
  simp only [stabilizationMap_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.rotation_neg_apply_rotation_apply] at h'
  replace h' : cos θ • p.1 = cos θ • q.1 ∧ sin θ • p.2 = sin θ • q.2 := Prod.ext_iff.1 h'
  by_cases hc : cos θ = 0
  · have hs : sin θ ≠ 0 := fun hs ↦ by simpa [hs, hc] using sin_sq_add_cos_sq θ
    exact Or.inr (smul_right_injective V hs h'.2)
  · exact Or.inl (smul_right_injective V hc h'.1)

/-! ### The track -/

variable {M : Type*}

/-- The stabilization track from `(e₀, 0)` to `(e₁, 0)`: at time `θ`, the map
`x ↦ (cos² θ • e₀ x + sin² θ • e₁ x, (sin θ * cos θ) • (e₁ x - e₀ x))`. -/
def stabilizationTrack (e₀ e₁ : M → V) (θ : ℝ) (x : M) : V × V :=
  stabilizationMap θ (e₀ x, e₁ x)

theorem stabilizationTrack_def (e₀ e₁ : M → V) (θ : ℝ) (x : M) :
    stabilizationTrack e₀ e₁ θ x = stabilizationMap θ (e₀ x, e₁ x) :=
  (rfl)

theorem stabilizationTrack_apply (e₀ e₁ : M → V) (θ : ℝ) (x : M) :
    stabilizationTrack e₀ e₁ θ x =
      (cos θ ^ 2 • e₀ x + sin θ ^ 2 • e₁ x, (sin θ * cos θ) • (e₁ x - e₀ x)) := by
  rw [stabilizationTrack_def, stabilizationMap_apply]

/-- The stabilization track starts at `(e₀, 0)`. -/
@[simp]
theorem stabilizationTrack_zero (e₀ e₁ : M → V) (x : M) :
    stabilizationTrack e₀ e₁ 0 x = (e₀ x, 0) := by
  simp [stabilizationTrack_apply]

/-- The stabilization track ends at `(e₁, 0)`. -/
@[simp]
theorem stabilizationTrack_pi_div_two (e₀ e₁ : M → V) (x : M) :
    stabilizationTrack e₀ e₁ (π / 2) x = (e₁ x, 0) := by
  simp [stabilizationTrack_apply]

/-- The stabilization track stays at `(e₀ x, 0)` at a point `x` where `e₀` and `e₁` agree. -/
@[simp]
theorem stabilizationTrack_of_eq {e₀ e₁ : M → V} {x : M} (h : e₀ x = e₁ x) (θ : ℝ) :
    stabilizationTrack e₀ e₁ θ x = (e₀ x, 0) := by
  simp only [stabilizationTrack_apply, h, sub_self, smul_zero, ← add_smul, cos_sq_add_sin_sq,
    one_smul]

/-- Carrying a coordinate `h` along, the stabilization track is injective at every time when
`e₀` and `e₁` are, jointly with `h`. -/
theorem _root_.Function.Injective.stabilizationTrack_prodMk {e₀ e₁ : M → V} {h : M → W}
    (h₀ : Injective fun x ↦ (e₀ x, h x)) (h₁ : Injective fun x ↦ (e₁ x, h x)) (θ : ℝ) :
    Injective fun x ↦ (stabilizationTrack e₀ e₁ θ x, h x) := by
  intro x y hxy
  simp only [Prod.mk.injEq, stabilizationTrack_def] at hxy
  obtain ⟨hxy, hh⟩ := hxy
  rcases fst_eq_or_snd_eq_of_stabilizationMap_apply_eq hxy with he | he
  · exact h₀ (Prod.ext he hh)
  · exact h₁ (Prod.ext he hh)

end Linear

/-! ### Derivatives and smoothness -/

variable {V W M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of the stabilization track at a point where `e₀` and `e₁` are differentiable
is the stabilization track of their derivatives. -/
theorem mvfderiv_stabilizationTrack_apply {e₀ e₁ : M → V} {x : M}
    (he₀ : MDifferentiableAt I 𝓘(ℝ, V) e₀ x) (he₁ : MDifferentiableAt I 𝓘(ℝ, V) e₁ x) (θ : ℝ)
    (v : TangentSpace I x) :
    mvfderiv I (stabilizationTrack e₀ e₁ θ) x v =
      stabilizationTrack (mvfderiv I e₀ x) (mvfderiv I e₁ x) θ v := by
  have hT : stabilizationTrack e₀ e₁ θ = stabilizationMap θ ∘ fun z ↦ (e₀ z, e₁ z) :=
    funext fun z ↦ stabilizationTrack_def e₀ e₁ θ z
  rw [hT, (stabilizationMap θ).mvfderiv_comp_apply (he₀.prodMk_space he₁),
    MDifferentiableAt.mvfderiv_prodMk_apply he₀ he₁, stabilizationTrack_def]

/-- Carrying a coordinate `h` along, the stabilization track has injective derivative at every time
where `e₀` and `e₁` do, jointly with `h`. -/
theorem _root_.Function.Injective.mfderiv_stabilizationTrack_prodMk {e₀ e₁ : M → V} {h : M → W}
    {x : M} (h₀ : Injective (mfderiv I 𝓘(ℝ, V × W) (fun x ↦ (e₀ x, h x)) x))
    (h₁ : Injective (mfderiv I 𝓘(ℝ, V × W) (fun x ↦ (e₁ x, h x)) x)) (θ : ℝ) :
    Injective (mfderiv I 𝓘(ℝ, (V × V) × W) (fun x ↦ (stabilizationTrack e₀ e₁ θ x, h x)) x) := by
  obtain ⟨he₀, hh⟩ := (mdifferentiableAt_prod_module_iff _).1
    (mdifferentiableAt_of_mfderiv_injective h₀)
  -- `Prod.fst ∘ fun x ↦ (e₀ x, h x)` is `e₀` up to beta reduction, and likewise for `h`.
  replace he₀ : MDifferentiableAt I 𝓘(ℝ, V) e₀ x := he₀
  replace hh : MDifferentiableAt I 𝓘(ℝ, W) h x := hh
  have he₁ : MDifferentiableAt I 𝓘(ℝ, V) e₁ x := ((mdifferentiableAt_prod_module_iff _).1
    (mdifferentiableAt_of_mfderiv_injective h₁)).1
  have hTd : MDifferentiableAt I 𝓘(ℝ, V × V) (stabilizationTrack e₀ e₁ θ) x :=
    (funext fun z ↦ (stabilizationTrack_def e₀ e₁ θ z).symm :
      (stabilizationMap θ ∘ fun z ↦ (e₀ z, e₁ z)) = _) ▸
      (stabilizationMap θ).mdifferentiableAt.comp x (he₀.prodMk_space he₁)
  rw [← injective_mvfderiv_iff] at h₀ h₁ ⊢
  -- In derivatives, the track of `e₀, e₁` is the track of their derivatives.
  have hD : ⇑(mvfderiv I (fun x ↦ (stabilizationTrack e₀ e₁ θ x, h x)) x) = fun v ↦
      (stabilizationTrack (mvfderiv I e₀ x) (mvfderiv I e₁ x) θ v, mvfderiv I h x v) := by
    ext1 v
    rw [MDifferentiableAt.mvfderiv_prodMk_apply hTd hh,
      mvfderiv_stabilizationTrack_apply he₀ he₁]
  have hD₀ : ⇑(mvfderiv I (fun x ↦ (e₀ x, h x)) x) =
      fun v ↦ (mvfderiv I e₀ x v, mvfderiv I h x v) :=
    funext fun v ↦ MDifferentiableAt.mvfderiv_prodMk_apply he₀ hh v
  have hD₁ : ⇑(mvfderiv I (fun x ↦ (e₁ x, h x)) x) =
      fun v ↦ (mvfderiv I e₁ x v, mvfderiv I h x v) :=
    funext fun v ↦ MDifferentiableAt.mvfderiv_prodMk_apply he₁ hh v
  rw [hD₀] at h₀
  rw [hD₁] at h₁
  rw [hD]
  exact h₀.stabilizationTrack_prodMk h₁ θ

/-- The stabilization track is jointly `C^k` in time and the source point. -/
theorem _root_.ContMDiff.stabilizationTrack {k : ℕ∞ω} {e₀ e₁ : M → V}
    (he₀ : ContMDiff I 𝓘(ℝ, V) k e₀) (he₁ : ContMDiff I 𝓘(ℝ, V) k e₁) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V × V) k fun p : ℝ × M ↦ stabilizationTrack e₀ e₁ p.1 p.2 := by
  have hcos : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) k fun p : ℝ × M ↦ cos p.1 ^ 2 :=
    ((contDiff_cos.pow 2).contMDiff).comp contMDiff_fst
  have hsin : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) k fun p : ℝ × M ↦ sin p.1 ^ 2 :=
    ((contDiff_sin.pow 2).contMDiff).comp contMDiff_fst
  have hsc : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) k fun p : ℝ × M ↦ sin p.1 * cos p.1 :=
    ((contDiff_sin.mul contDiff_cos).contMDiff).comp contMDiff_fst
  have h₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) k fun p : ℝ × M ↦ e₀ p.2 := he₀.comp contMDiff_snd
  have h₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) k fun p : ℝ × M ↦ e₁ p.2 := he₁.comp contMDiff_snd
  simp only [stabilizationTrack_apply]
  exact ((hcos.smul h₀).add (hsin.smul h₁)).prodMk_space (hsc.smul (h₁.sub h₀))

end TauCeti
