/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The projector attached to a character of a subgroup

Let `Z` be a normal subgroup of a group `G`, for instance its centre, let `μ` be a measure on
`G ⧸ Z`, let `H` be a subgroup of `G` and `ψ` a character of `G`. This file studies the function

`e_H^ψ(g) = ψ(g)⁻¹ / vol(H Z / Z)` for `g ∈ H`, and `e_H^ψ(g) = 0` otherwise.

If `Z ≤ H` and `Z` acts by the scalars `ψ` in a representation `π` of `G`, then `e_H^ψ(g) π(g)`
depends only on the class of `g` modulo `Z`, and its integral over `G ⧸ Z` is the projection onto
the vectors on which `H` acts by `ψ`. This file treats the one-dimensional case: `e_H^ψ` acts on a
character `η` of `G` by `1` if `η = ψ` on `H`, and by `0` otherwise. The statements take the
integrand as a function `F` on `G ⧸ Z` whose value at the class of `g` is `e_H^ψ(g) η(g)`. This
hypothesis on `F` is meant for the case that `Z ≤ H` and `η = ψ` on `Z`, in which `e_H^ψ η` descends
to `G ⧸ Z`.

## Main definitions

* `Subgroup.characterProjector`: the function `e_H^ψ`.

## Main results

* `Subgroup.characterProjector_mul_left`, `Subgroup.characterProjector_mul_right`: `e_H^ψ`
  transforms by `ψ⁻¹` under translation by `H`.
* `Subgroup.characterProjector_mul_character`: twisting `ψ` by `η` multiplies `e_H^ψ` by `η⁻¹`.
* `Subgroup.integral_characterProjector_mul_eq_one`,
  `Subgroup.integral_characterProjector_mul_eq_zero`: the action of `e_H^ψ` on a character of `G`.
-/

public section

open MeasureTheory

namespace Subgroup

variable {G : Type*} [Group G] {Z : Subgroup G} [MeasurableSpace (G ⧸ Z)]
  {𝕜 : Type*} [RCLike 𝕜]

/-- The function `e_H^ψ` attached to a character `ψ` of `G` and a subgroup `H`: it is
`ψ(g)⁻¹ / vol(H Z / Z)` for `g ∈ H`, and zero outside `H`. The volume is taken in `G ⧸ Z`. -/
noncomputable def characterProjector (H : Subgroup G) (μ : Measure (G ⧸ Z)) (ψ : G →* 𝕜ˣ) :
    G → 𝕜 :=
  (H : Set G).indicator fun g ↦
    ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ * ((ψ g)⁻¹ : 𝕜ˣ)

variable {H : Subgroup G} {μ : Measure (G ⧸ Z)} {ψ : G →* 𝕜ˣ} {g h : G}

theorem characterProjector_apply_of_mem (hg : g ∈ H) :
    characterProjector H μ ψ g =
      ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ * ((ψ g)⁻¹ : 𝕜ˣ) :=
  Set.indicator_of_mem hg _

@[simp]
theorem characterProjector_apply_of_notMem (hg : g ∉ H) : characterProjector H μ ψ g = 0 :=
  Set.indicator_of_notMem hg _

/-- `e_H^ψ(1)` is the inverse of the volume of `H Z / Z`. -/
@[simp]
theorem characterProjector_one :
    characterProjector H μ ψ 1 = ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ := by
  simp [characterProjector_apply_of_mem (one_mem H)]

/-- `e_H^ψ(h g) = ψ(h)⁻¹ e_H^ψ(g)` for `h ∈ H`. -/
theorem characterProjector_mul_left (hh : h ∈ H) (g : G) :
    characterProjector H μ ψ (h * g) = ((ψ h)⁻¹ : 𝕜ˣ) * characterProjector H μ ψ g := by
  by_cases hg : g ∈ H
  · rw [characterProjector_apply_of_mem hg, characterProjector_apply_of_mem (mul_mem hh hg),
      map_mul, mul_inv, Units.val_mul]
    ring
  · simp [hg, H.mul_mem_cancel_left hh]

/-- `e_H^ψ(g h) = ψ(h)⁻¹ e_H^ψ(g)` for `h ∈ H`. -/
theorem characterProjector_mul_right (hh : h ∈ H) (g : G) :
    characterProjector H μ ψ (g * h) = ((ψ h)⁻¹ : 𝕜ˣ) * characterProjector H μ ψ g := by
  by_cases hg : g ∈ H
  · rw [characterProjector_apply_of_mem hg, characterProjector_apply_of_mem (mul_mem hg hh),
      map_mul, mul_inv, Units.val_mul]
    ring
  · simp [hg, H.mul_mem_cancel_right hh]

/-- Twisting the character `ψ` by a character `η` of `G` multiplies `e_H^ψ` by `η⁻¹`. -/
theorem characterProjector_mul_character (η : G →* 𝕜ˣ) (g : G) :
    characterProjector H μ (ψ * η) g = ((η g)⁻¹ : 𝕜ˣ) * characterProjector H μ ψ g := by
  by_cases hg : g ∈ H
  · rw [characterProjector_apply_of_mem hg, characterProjector_apply_of_mem hg,
      _root_.mul_apply, mul_inv, Units.val_mul]
    ring
  · simp [hg]

/-- `e_H^ψ` is continuous if `H` is open and `ψ` is continuous. -/
theorem continuous_characterProjector [TopologicalSpace G] [ContinuousMul G]
    (hH : IsOpen (H : Set G)) (hψ : Continuous ψ) : Continuous (characterProjector H μ ψ) :=
  Continuous.indicator (by simp [IsClopen.frontier_eq ⟨H.isClosed_of_isOpen hH, hH⟩])
    (continuous_const.mul (Units.continuous_coe_inv.comp hψ))

section Character

variable {η : G →* 𝕜ˣ} {F : G ⧸ Z → 𝕜}

/-- `e_H^ψ` acts by `1` on a character `η` of `G` that agrees with `ψ` on `H`. -/
theorem integral_characterProjector_mul_eq_one
    (hm : MeasurableSet ((↑) '' (H : Set G) : Set (G ⧸ Z)))
    (h₀ : μ ((↑) '' (H : Set G)) ≠ 0) (h₁ : μ ((↑) '' (H : Set G)) ≠ ⊤)
    (hF : ∀ g : G, F g = characterProjector H μ ψ g * η g) (hη : ∀ h ∈ H, η h = ψ h) :
    ∫ q, F q ∂μ = 1 := by
  have hFi : F = ((↑) '' (H : Set G) : Set (G ⧸ Z)).indicator fun _ ↦
      ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ := by
    ext q
    by_cases hq : q ∈ ((↑) '' (H : Set G) : Set (G ⧸ Z))
    · obtain ⟨g, hg, rfl⟩ := hq
      rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hg), hF, hη g hg,
        characterProjector_apply_of_mem hg, mul_assoc, Units.inv_mul, mul_one]
    · rw [Set.indicator_of_notMem hq]
      induction q using QuotientGroup.induction_on with
      | H g => rw [hF, characterProjector_apply_of_notMem fun hg ↦ hq ⟨g, hg, rfl⟩, zero_mul]
  rw [hFi, integral_indicator_const _ hm, RCLike.real_smul_eq_coe_mul, mul_inv_cancel₀]
  exact RCLike.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨h₀, h₁⟩)

/-- `e_H^ψ` acts by `0` on a character `η` of `G` that differs from `ψ` on `H`. -/
theorem integral_characterProjector_mul_eq_zero [Z.Normal] [MeasurableMul (G ⧸ Z)]
    [μ.IsMulLeftInvariant] (hF : ∀ g : G, F g = characterProjector H μ ψ g * η g) (hh : h ∈ H)
    (hη : η h ≠ ψ h) : ∫ q, F q ∂μ = 0 := by
  have hq (q : G ⧸ Z) : F (h * q) = ((ψ h)⁻¹ * η h : 𝕜ˣ) * F q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_mul, hF, hF, characterProjector_mul_left hh, map_mul, Units.val_mul,
        Units.val_mul, mul_mul_mul_comm]
  have h1 := integral_mul_left_eq_self (μ := μ) F (h : G ⧸ Z)
  simp only [hq, integral_const_mul] at h1
  by_contra hne
  exact hη (inv_mul_eq_one.1 (Units.ext ((mul_eq_right₀ hne).1 h1))).symm

/-- The integrand of `e_H^ψ` against a continuous character `η` of `G` is integrable if `H` is open
and compact modulo `Z` and `ψ` is continuous. -/
theorem integrable_characterProjector_mul [TopologicalSpace G] [ContinuousMul G]
    [OpensMeasurableSpace (G ⧸ Z)] [IsFiniteMeasureOnCompacts μ] (hH : IsOpen (H : Set G))
    (hHc : IsCompact ((↑) '' (H : Set G) : Set (G ⧸ Z))) (hψ : Continuous ψ) (hη : Continuous η)
    (hF : ∀ g : G, F g = characterProjector H μ ψ g * η g) : Integrable F μ := by
  have hc : Continuous F := (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 <|
    ((continuous_characterProjector hH hψ).mul (Units.continuous_val.comp hη)).congr
      fun g ↦ (hF g).symm
  have hs : Function.support F ⊆ (↑) '' (H : Set G) := fun q hq ↦ by
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨g, by_contra fun hg ↦ hq (by
      rw [hF, characterProjector_apply_of_notMem (mt SetLike.mem_coe.2 hg), zero_mul]), rfl⟩
  exact (integrableOn_iff_integrable_of_support_subset hs).1
    (hc.continuousOn.integrableOn_compact' hHc (QuotientGroup.isOpenMap_coe _ hH).measurableSet)

end Character

end Subgroup
