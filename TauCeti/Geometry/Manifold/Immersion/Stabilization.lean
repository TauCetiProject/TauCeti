/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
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

* `TauCeti.stabilizationTrack_zero`, `TauCeti.stabilizationTrack_pi_div_two`: the endpoints.
* `TauCeti.stabilizationTrack_of_eq`: the track is constant where `e₀` and `e₁` agree.
* `TauCeti.injective_stabilizationTrack_prodMk`: injectivity at every time.
* `TauCeti.injective_mfderiv_stabilizationTrack_prodMk`: injective derivative at every time.
* `TauCeti.contMDiff_stabilizationTrack`: joint smoothness in time and the source point.
-/

public section

noncomputable section

open Real Function
open scoped Manifold ContDiff Real

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The linear map -/

/-- The linear map `(u, v) ↦ (cos² θ • u + sin² θ • v, (sin θ * cos θ) • (v - u))` of `V × V`:
the map `(u, v) ↦ (cos θ • u, sin θ • v)` followed by the rotation
`(u, v) ↦ (cos θ • u + sin θ • v, -sin θ • u + cos θ • v)`. -/
def stabilizationMap (θ : ℝ) : (V × V) →L[ℝ] (V × V) :=
  (cos θ ^ 2 • ContinuousLinearMap.fst ℝ V V + sin θ ^ 2 • ContinuousLinearMap.snd ℝ V V).prod
    ((sin θ * cos θ) • (ContinuousLinearMap.snd ℝ V V - ContinuousLinearMap.fst ℝ V V))

@[simp]
theorem stabilizationMap_apply (θ : ℝ) (p : V × V) :
    stabilizationMap θ p = (cos θ ^ 2 • p.1 + sin θ ^ 2 • p.2, (sin θ * cos θ) • (p.2 - p.1)) :=
  (rfl)

/-- The stabilization map loses no information: two pairs with the same image agree in their
first or in their second component (the first when `cos θ ≠ 0`, the second when `sin θ ≠ 0`). -/
theorem fst_eq_or_snd_eq_of_stabilizationMap_apply_eq {θ : ℝ} {p q : V × V}
    (h : stabilizationMap θ p = stabilizationMap θ q) : p.1 = q.1 ∨ p.2 = q.2 := by
  rw [← sub_eq_zero, ← map_sub, stabilizationMap_apply, Prod.mk_eq_zero] at h
  obtain ⟨h₁, h₂⟩ := h
  set u := (p - q).1
  set v := (p - q).2
  -- Undo the rotation: `cos θ • u` and `sin θ • v` are combinations of the two components.
  have hu : (cos θ * (sin θ ^ 2 + cos θ ^ 2)) • u = 0 := by
    linear_combination (norm := module) cos θ • h₁ - sin θ • h₂
  have hv : (sin θ * (sin θ ^ 2 + cos θ ^ 2)) • v = 0 := by
    linear_combination (norm := module) sin θ • h₁ + cos θ • h₂
  rw [sin_sq_add_cos_sq, mul_one] at hu hv
  by_cases hc : cos θ = 0
  · have hs : sin θ ≠ 0 := fun hs ↦ by simpa [hs, hc] using sin_sq_add_cos_sq θ
    exact Or.inr (sub_eq_zero.1 ((smul_eq_zero.1 hv).resolve_left hs))
  · exact Or.inl (sub_eq_zero.1 ((smul_eq_zero.1 hu).resolve_left hc))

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
      (cos θ ^ 2 • e₀ x + sin θ ^ 2 • e₁ x, (sin θ * cos θ) • (e₁ x - e₀ x)) :=
  (rfl)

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
theorem stabilizationTrack_of_eq {e₀ e₁ : M → V} {x : M} (h : e₀ x = e₁ x) (θ : ℝ) :
    stabilizationTrack e₀ e₁ θ x = (e₀ x, 0) := by
  simp only [stabilizationTrack_apply, h, sub_self, smul_zero, ← add_smul, sin_sq_add_cos_sq,
    add_comm (cos θ ^ 2), one_smul]

/-- Carrying a coordinate `h` along, the stabilization track is injective at every time when
`e₀` and `e₁` are, jointly with `h`. -/
theorem injective_stabilizationTrack_prodMk {e₀ e₁ : M → V} {h : M → W}
    (h₀ : Injective fun x ↦ (e₀ x, h x)) (h₁ : Injective fun x ↦ (e₁ x, h x)) (θ : ℝ) :
    Injective fun x ↦ (stabilizationTrack e₀ e₁ θ x, h x) := by
  intro x y hxy
  simp only [Prod.mk.injEq, stabilizationTrack_def] at hxy
  obtain ⟨hxy, hh⟩ := hxy
  rcases fst_eq_or_snd_eq_of_stabilizationMap_apply_eq hxy with he | he
  · exact h₀ (Prod.ext he hh)
  · exact h₁ (Prod.ext he hh)

variable [NormedAddCommGroup W] [NormedSpace ℝ W]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Carrying a coordinate `h` along, the stabilization track has injective derivative at every time
where `e₀` and `e₁` do, jointly with `h`. -/
theorem injective_mfderiv_stabilizationTrack_prodMk {e₀ e₁ : M → V} {h : M → W} {x : M}
    (h₀ : Injective (mfderiv I 𝓘(ℝ, V × W) (fun x ↦ (e₀ x, h x)) x))
    (h₁ : Injective (mfderiv I 𝓘(ℝ, V × W) (fun x ↦ (e₁ x, h x)) x)) (θ : ℝ) :
    Injective (mfderiv I 𝓘(ℝ, (V × V) × W) (fun x ↦ (stabilizationTrack e₀ e₁ θ x, h x)) x) := by
  -- Off the differentiable case, a derivative `0` is injective only on a trivial tangent space.
  by_cases hd : MDifferentiableAt I 𝓘(ℝ, V × W) (fun x ↦ (e₀ x, h x)) x ∧
      MDifferentiableAt I 𝓘(ℝ, V × W) (fun x ↦ (e₁ x, h x)) x
  swap
  · have : Subsingleton (TangentSpace I x) := by
      rcases not_and_or.1 hd with hd | hd
      · rw [mfderiv_zero_of_not_mdifferentiableAt hd] at h₀
        exact ⟨fun v w ↦ h₀ rfl⟩
      · rw [mfderiv_zero_of_not_mdifferentiableAt hd] at h₁
        exact ⟨fun v w ↦ h₁ rfl⟩
    exact injective_of_subsingleton _
  have he₀ : MDifferentiableAt I 𝓘(ℝ, V) e₀ x :=
    (ContinuousLinearMap.fst ℝ V W).mdifferentiableAt.comp x hd.1
  have he₁ : MDifferentiableAt I 𝓘(ℝ, V) e₁ x :=
    (ContinuousLinearMap.fst ℝ V W).mdifferentiableAt.comp x hd.2
  have hh : MDifferentiableAt I 𝓘(ℝ, W) h x :=
    (ContinuousLinearMap.snd ℝ V W).mdifferentiableAt.comp x hd.1
  have hp : MDifferentiableAt I 𝓘(ℝ, V × V) (fun z ↦ (e₀ z, e₁ z)) x := he₀.prodMk_space he₁
  have hT : stabilizationTrack e₀ e₁ θ = stabilizationMap θ ∘ fun z ↦ (e₀ z, e₁ z) :=
    funext fun z ↦ stabilizationTrack_def e₀ e₁ θ z
  have hTd : MDifferentiableAt I 𝓘(ℝ, V × V) (stabilizationTrack e₀ e₁ θ) x :=
    hT ▸ (stabilizationMap θ).mdifferentiableAt.comp x hp
  -- On normed spaces, `mfderiv` and `mvfderiv` agree on tangent vectors.
  change Injective (mvfderiv I (fun x ↦ (stabilizationTrack e₀ e₁ θ x, h x)) x)
  change Injective (mvfderiv I (fun x ↦ (e₀ x, h x)) x) at h₀
  change Injective (mvfderiv I (fun x ↦ (e₁ x, h x)) x) at h₁
  rw [injective_iff_map_eq_zero] at h₀ h₁ ⊢
  intro v hv
  rw [MDifferentiableAt.mvfderiv_prodMk_apply hTd hh, Prod.mk_eq_zero, hT,
    (stabilizationMap θ).mvfderiv_comp_apply hp, MDifferentiableAt.mvfderiv_prodMk_apply he₀ he₁]
    at hv
  obtain ⟨hv₁, hv₂⟩ := hv
  rcases fst_eq_or_snd_eq_of_stabilizationMap_apply_eq (q := 0) (hv₁.trans (map_zero _).symm)
    with hv₀ | hv₀
  · exact h₀ v (by rw [MDifferentiableAt.mvfderiv_prodMk_apply he₀ hh, hv₂]; exact Prod.ext hv₀ rfl)
  · exact h₁ v (by rw [MDifferentiableAt.mvfderiv_prodMk_apply he₁ hh, hv₂]; exact Prod.ext hv₀ rfl)

/-- The stabilization track is jointly `C^k` in time and the source point. -/
theorem contMDiff_stabilizationTrack {k : ℕ∞ω} {e₀ e₁ : M → V}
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
  have hd : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) k fun p : ℝ × M ↦ e₁ p.2 - e₀ p.2 :=
    (ContinuousLinearMap.snd ℝ V V - ContinuousLinearMap.fst ℝ V V).contMDiff.comp
      (h₀.prodMk_space h₁)
  exact ((hcos.smul h₀).add (hsin.smul h₁)).prodMk_space (hsc.smul hd)

end TauCeti
