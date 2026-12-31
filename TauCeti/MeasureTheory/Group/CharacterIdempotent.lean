/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Group.Integral

/-!
# The idempotent attached to a character of a subgroup

Let `Z` be a normal subgroup of a group `G`, for instance its centre, let `μ` be a measure on
`G ⧸ Z`, let `H` be a subgroup of `G` and `ψ` a character of `H`. This file studies the function

`e_H^ψ(g) = ψ(g)⁻¹ / vol(H Z / Z)` for `g ∈ H`, and `e_H^ψ(g) = 0` otherwise

on `G`. The character `ψ` need not extend to `G`.

If `Z ≤ H` and `Z` acts by the scalars `ψ` in a representation `π` of `G`, then `e_H^ψ(g) π(g)`
depends only on the class of `g` modulo `Z`, and its integral over `G ⧸ Z` is the projector onto
the vectors on which `H` acts by `ψ`. This file treats the one-dimensional case: `e_H^ψ` acts on a
character `η` of `G` by `1` if `η = ψ` on `H`, and by `0` otherwise. The statements take the
integrand as a function `F` on `G ⧸ Z` whose value at the class of `g` is `e_H^ψ(g) η(g)`. Such a
function exists if `Z ≤ H` and `η = ψ` on `Z`
(`Subgroup.exists_forall_eq_characterIdempotent_mul`).

## Main definitions

* `Subgroup.characterIdempotent`: the function `e_H^ψ`.

## Main results

* `Subgroup.characterIdempotent_mul_left`, `Subgroup.characterIdempotent_mul_right`: `e_H^ψ`
  transforms by `ψ⁻¹` under translation by `H`.
* `Subgroup.characterIdempotent_mul_character`: twisting `ψ` by the restriction of a character `η`
  of `G` multiplies `e_H^ψ` by `η⁻¹`.
* `Subgroup.exists_forall_eq_characterIdempotent_mul`: `e_H^ψ η` descends to `G ⧸ Z` if `Z ≤ H` and
  `η = ψ` on `Z`.
* `Subgroup.integral_characterIdempotent_mul_eq_one`,
  `Subgroup.integral_characterIdempotent_mul_eq_zero`: the action of `e_H^ψ` on a character of `G`.
  For `H` open and compact modulo `Z`, the first is
  `Subgroup.integral_characterIdempotent_mul_eq_one_of_isOpen`.
-/

public section

open MeasureTheory

namespace Subgroup

variable {G : Type*} [Group G] {Z : Subgroup G} [MeasurableSpace (G ⧸ Z)]
  {𝕜 : Type*} [RCLike 𝕜]

/-- The idempotent function `e_H^ψ` attached to a character `ψ` of a subgroup `H` of `G`: it is
`ψ(g)⁻¹ / vol(H Z / Z)` for `g ∈ H`, and zero outside `H`. The volume is taken in `G ⧸ Z`. -/
noncomputable def characterIdempotent (H : Subgroup G) (μ : Measure (G ⧸ Z)) (ψ : H →* 𝕜ˣ) :
    G → 𝕜 :=
  Function.extend (↑) (fun h : H ↦ ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ * ((ψ h)⁻¹ : 𝕜ˣ)) 0

variable {H : Subgroup G} {μ : Measure (G ⧸ Z)} {ψ : H →* 𝕜ˣ}

@[simp]
theorem characterIdempotent_apply_coe (h : H) :
    characterIdempotent H μ ψ h = ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ * ((ψ h)⁻¹ : 𝕜ˣ) :=
  Subtype.val_injective.extend_apply _ _ h

@[simp]
theorem characterIdempotent_apply_of_notMem {g : G} (hg : g ∉ H) :
    characterIdempotent H μ ψ g = 0 :=
  Function.extend_apply' _ _ g fun ⟨h, hh⟩ ↦ hg (hh ▸ h.property)

/-- `e_H^ψ(1)` is the inverse of the volume of `H Z / Z`. -/
@[simp]
theorem characterIdempotent_one :
    characterIdempotent H μ ψ 1 = ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ := by
  simpa using characterIdempotent_apply_coe (μ := μ) (ψ := ψ) 1

/-- `e_H^ψ(h g) = ψ(h)⁻¹ e_H^ψ(g)` for `h ∈ H`. -/
theorem characterIdempotent_mul_left (h : H) (g : G) :
    characterIdempotent H μ ψ (h * g) = ((ψ h)⁻¹ : 𝕜ˣ) * characterIdempotent H μ ψ g := by
  by_cases hg : g ∈ H
  · lift g to H using hg
    rw [← coe_mul, characterIdempotent_apply_coe, characterIdempotent_apply_coe, map_mul, mul_inv,
      Units.val_mul]
    ring
  · simp [hg, H.mul_mem_cancel_left h.property]

/-- `e_H^ψ(g h) = ψ(h)⁻¹ e_H^ψ(g)` for `h ∈ H`. -/
theorem characterIdempotent_mul_right (h : H) (g : G) :
    characterIdempotent H μ ψ (g * h) = ((ψ h)⁻¹ : 𝕜ˣ) * characterIdempotent H μ ψ g := by
  by_cases hg : g ∈ H
  · lift g to H using hg
    rw [← coe_mul, characterIdempotent_apply_coe, characterIdempotent_apply_coe, map_mul, mul_inv,
      Units.val_mul]
    ring
  · simp [hg, H.mul_mem_cancel_right h.property]

/-- Twisting `ψ` by the restriction to `H` of a character `η` of `G` multiplies `e_H^ψ` by
`η⁻¹`. -/
theorem characterIdempotent_mul_character (η : G →* 𝕜ˣ) (g : G) :
    characterIdempotent H μ (ψ * η.domRestrict H) g =
      ((η g)⁻¹ : 𝕜ˣ) * characterIdempotent H μ ψ g := by
  by_cases hg : g ∈ H
  · lift g to H using hg
    rw [characterIdempotent_apply_coe, characterIdempotent_apply_coe, _root_.mul_apply,
      MonoidHom.domRestrict_apply, mul_inv, Units.val_mul]
    ring
  · simp [hg]

/-- `e_H^ψ` is continuous if `H` is open and `ψ` is continuous. -/
theorem continuous_characterIdempotent [TopologicalSpace G] [ContinuousMul G]
    (hH : IsOpen (H : Set G)) (hψ : Continuous ψ) : Continuous (characterIdempotent H μ ψ) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  by_cases hg : g ∈ H
  · lift g to H using hg
    refine hH.isOpenEmbedding_subtypeVal.continuousAt_iff.1 (Continuous.continuousAt ?_)
    exact (continuous_const.mul (Units.continuous_coe_inv.comp hψ)).congr
      fun h ↦ (characterIdempotent_apply_coe h).symm
  · refine continuousAt_const.congr (f := fun _ ↦ (0 : 𝕜)) ?_
    filter_upwards [(H.isClosed_of_isOpen hH).isOpen_compl.mem_nhds hg] with x hx
    exact (characterIdempotent_apply_of_notMem hx).symm

section Character

variable {η : G →* 𝕜ˣ} {F : G ⧸ Z → 𝕜}

/-- If `Z ≤ H` and the character `η` of `G` agrees with `ψ` on `Z`, then `e_H^ψ η` descends to a
function on `G ⧸ Z`. -/
theorem exists_forall_eq_characterIdempotent_mul (hZ : Z ≤ H)
    (hη : ∀ h : H, (h : G) ∈ Z → η h = ψ h) :
    ∃ F : G ⧸ Z → 𝕜, ∀ g : G, F g = characterIdempotent H μ ψ g * η g := by
  refine ⟨fun q ↦ characterIdempotent H μ ψ q.out * η q.out, fun g ↦ ?_⟩
  obtain ⟨⟨z, hz⟩, hzg⟩ := QuotientGroup.mk_out_eq_mul Z g
  have h := characterIdempotent_mul_right (μ := μ) (ψ := ψ) ⟨z, hZ hz⟩ g
  have h' := hη ⟨z, hZ hz⟩ hz
  dsimp only at hzg h h' ⊢
  rw [hzg, h, map_mul, h', Units.val_mul]
  linear_combination (characterIdempotent H μ ψ g * η g) * Units.inv_mul (ψ ⟨z, hZ hz⟩)

/-- `e_H^ψ` acts by `1` on a character `η` of `G` that agrees with `ψ` on `H`. -/
theorem integral_characterIdempotent_mul_eq_one
    (hm : MeasurableSet ((↑) '' (H : Set G) : Set (G ⧸ Z)))
    (h₀ : μ ((↑) '' (H : Set G)) ≠ 0) (h₁ : μ ((↑) '' (H : Set G)) ≠ ⊤)
    (hF : ∀ g : G, F g = characterIdempotent H μ ψ g * η g) (hη : ∀ h : H, η h = ψ h) :
    ∫ q, F q ∂μ = 1 := by
  have hFi : F = ((↑) '' (H : Set G) : Set (G ⧸ Z)).indicator fun _ ↦
      ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ := by
    ext q
    by_cases hq : q ∈ ((↑) '' (H : Set G) : Set (G ⧸ Z))
    · rw [Set.indicator_of_mem hq]
      obtain ⟨g, hg, rfl⟩ := hq
      lift g to H using hg
      rw [hF, hη, characterIdempotent_apply_coe, mul_assoc, Units.inv_mul, mul_one]
    · rw [Set.indicator_of_notMem hq]
      induction q using QuotientGroup.induction_on with
      | H g => rw [hF, characterIdempotent_apply_of_notMem fun hg ↦ hq ⟨g, hg, rfl⟩, zero_mul]
  rw [hFi, integral_indicator_const _ hm, RCLike.real_smul_eq_coe_mul, mul_inv_cancel₀]
  exact RCLike.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨h₀, h₁⟩)

/-- For `H` open and compact modulo `Z`, `e_H^ψ` acts by `1` on a character `η` of `G` that agrees
with `ψ` on `H`. -/
theorem integral_characterIdempotent_mul_eq_one_of_isOpen [TopologicalSpace G] [ContinuousMul G]
    [OpensMeasurableSpace (G ⧸ Z)] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hH : IsOpen (H : Set G)) (hHc : IsCompact ((↑) '' (H : Set G) : Set (G ⧸ Z)))
    (hF : ∀ g : G, F g = characterIdempotent H μ ψ g * η g) (hη : ∀ h : H, η h = ψ h) :
    ∫ q, F q ∂μ = 1 :=
  have ho := QuotientGroup.isOpenMap_coe (N := Z) _ hH
  integral_characterIdempotent_mul_eq_one ho.measurableSet
    (ho.measure_pos μ ⟨_, 1, one_mem _, rfl⟩).ne' hHc.measure_ne_top hF hη

/-- `e_H^ψ` acts by `0` on a character `η` of `G` that differs from `ψ` on `H`. -/
theorem integral_characterIdempotent_mul_eq_zero [Z.Normal] [MeasurableMul (G ⧸ Z)]
    [μ.IsMulLeftInvariant] (hF : ∀ g : G, F g = characterIdempotent H μ ψ g * η g) {h : H}
    (hη : η h ≠ ψ h) : ∫ q, F q ∂μ = 0 := by
  refine TauCeti.integral_eq_zero_of_mul_left_eq_smul (g := ((h : G) : G ⧸ Z))
    (c := (((ψ h)⁻¹ * η h : 𝕜ˣ) : 𝕜)) (fun hc ↦ hη ?_) fun q ↦ ?_
  · exact (inv_mul_eq_one.1 (Units.val_eq_one.1 hc)).symm
  · induction q using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_mul, hF, hF, characterIdempotent_mul_left, map_mul, Units.val_mul,
        Units.val_mul, smul_eq_mul, mul_mul_mul_comm]

/-- The integrand of `e_H^ψ` against a continuous character `η` of `G` is integrable if `H` is open
and compact modulo `Z` and `ψ` is continuous. -/
theorem integrable_characterIdempotent_mul [TopologicalSpace G] [ContinuousMul G]
    [OpensMeasurableSpace (G ⧸ Z)] [IsFiniteMeasureOnCompacts μ] (hH : IsOpen (H : Set G))
    (hHc : IsCompact ((↑) '' (H : Set G) : Set (G ⧸ Z))) (hψ : Continuous ψ) (hη : Continuous η)
    (hF : ∀ g : G, F g = characterIdempotent H μ ψ g * η g) : Integrable F μ := by
  have hc : Continuous F := (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 <|
    ((continuous_characterIdempotent hH hψ).mul (Units.continuous_val.comp hη)).congr
      fun g ↦ (hF g).symm
  have hs : Function.support F ⊆ (↑) '' (H : Set G) := fun q hq ↦ by
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨g, by_contra fun hg ↦ hq (by
      rw [hF, characterIdempotent_apply_of_notMem (mt SetLike.mem_coe.2 hg), zero_mul]), rfl⟩
  exact (integrableOn_iff_integrable_of_support_subset hs).1
    (hc.continuousOn.integrableOn_compact' hHc (QuotientGroup.isOpenMap_coe _ hH).measurableSet)

end Character

end Subgroup
