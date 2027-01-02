/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# The idempotent attached to a character of a subgroup

Let `Z` be a normal subgroup of a group `G`, for instance its centre, let `μ` be a measure on
`G ⧸ Z`, let `H` be a subgroup of `G` and `ψ` a character of `H`. This file studies the function

`e_H^ψ(g) = ψ(g)⁻¹ / vol(H Z / Z)` for `g ∈ H`, and `e_H^ψ(g) = 0` otherwise

on `G`. The character `ψ` need not extend to `G`.

It is zero if the volume of `H Z / Z` is zero or infinite. Its convolution square modulo `Z` is
`e_H^ψ` itself (`Subgroup.integral_characterIdempotent_mul_characterIdempotent`).

Let `μ` be left-invariant, and suppose that the image of `H` in `G ⧸ Z` is measurable of finite
nonzero volume, for instance that `μ` is a Haar measure and `H` is open and compact modulo `Z`. If
`Z ≤ H` and `Z` acts by the scalars `ψ` in a representation `π` of `G`, then `e_H^ψ(g) π(g)` depends
only on the class of `g` modulo `Z`, and its integral over `G ⧸ Z` is the projector onto the vectors
on which `H` acts by `ψ`. This file treats the one-dimensional case: `e_H^ψ` acts on a character `η`
of `G` by `1` if `η = ψ` on `H`, and by `0` otherwise. The statements take the integrand as a
function `F` on `G ⧸ Z` whose value at the class of `g` is `e_H^ψ(g) η(g)`. Such a function exists
if `Z ≤ H` and `η = ψ` on `Z` (`Subgroup.exists_forall_eq_characterIdempotent_mul`).

## Main definitions

* `Subgroup.characterIdempotent`: the function `e_H^ψ`.

## Main results

* `Subgroup.characterIdempotent_mul_left`, `Subgroup.characterIdempotent_mul_right`: `e_H^ψ`
  transforms by `ψ⁻¹` under translation by `H`.
* `Subgroup.characterIdempotent_mul_character`: twisting `ψ` by the restriction of a character `η`
  of `G` multiplies `e_H^ψ` by `η⁻¹`.
* `Subgroup.continuous_characterIdempotent`, `Subgroup.isLocallyConstant_characterIdempotent`: for
  `H` open, `e_H^ψ` is continuous if `ψ` is continuous, and locally constant if `ψ` is smooth.
* `Subgroup.integral_characterIdempotent_mul_characterIdempotent`: `e_H^ψ` is idempotent for the
  convolution modulo `Z`. The integrand descends to `G ⧸ Z` if `Z ≤ H`
  (`Subgroup.exists_forall_eq_characterIdempotent_mul_characterIdempotent`).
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
`ψ(g)⁻¹ / vol(H Z / Z)` for `g ∈ H`, and zero outside `H`. The volume is taken in `G ⧸ Z`; if it is
zero or infinite, the function is zero. -/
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

/-- `e_H^ψ` is locally constant if `H` is open and `ψ` is smooth. -/
theorem isLocallyConstant_characterIdempotent [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hH : IsOpen (H : Set G)) (hψ : TauCeti.IsSmoothCharacter ψ) :
    IsLocallyConstant (characterIdempotent H μ ψ) := by
  refine OpenSubgroup.isLocallyConstant_of_forall_mul_eq
    ⟨ψ.ker.map H.subtype, hH.isOpenMap_subtypeVal _ (TauCeti.isSmoothCharacter_iff.1 hψ)⟩ ?_
  rintro _ ⟨u, hu, rfl⟩ g
  rw [subtype_apply, characterIdempotent_mul_left, MonoidHom.mem_ker.1 hu, inv_one, Units.val_one,
    one_mul]

variable {F : G ⧸ Z → 𝕜}

/-- The integral of a function on `G ⧸ Z` that is equal to `c` at the classes of the elements of `H`
and vanishes at those of the other elements of `G`. -/
private theorem integral_eq_measureReal_mul {c : 𝕜}
    (hm : MeasurableSet ((↑) '' (H : Set G) : Set (G ⧸ Z))) (hF : ∀ h : H, F (h : G) = c)
    (hF' : ∀ g ∉ H, F (g : G) = 0) :
    ∫ q, F q ∂μ = ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜) * c := by
  have hFi : F = ((↑) '' (H : Set G) : Set (G ⧸ Z)).indicator fun _ ↦ c := by
    ext q
    by_cases hq : q ∈ ((↑) '' (H : Set G) : Set (G ⧸ Z))
    · rw [Set.indicator_of_mem hq]
      obtain ⟨g, hg, rfl⟩ := hq
      exact hF ⟨g, hg⟩
    · rw [Set.indicator_of_notMem hq]
      induction q using QuotientGroup.induction_on with
      | H g => exact hF' g fun hg ↦ hq ⟨g, hg, rfl⟩
  rw [hFi, integral_indicator_const _ hm, RCLike.real_smul_eq_coe_mul]

/-- If `Z ≤ H`, the integrand `x ↦ e_H^ψ(x) e_H^ψ(x⁻¹ g)` of the convolution square of `e_H^ψ`
descends to a function on `G ⧸ Z`. -/
theorem exists_forall_eq_characterIdempotent_mul_characterIdempotent (hZ : Z ≤ H) (g : G) :
    ∃ F : G ⧸ Z → 𝕜, ∀ x : G,
      F x = characterIdempotent H μ ψ x * characterIdempotent H μ ψ (x⁻¹ * g) := by
  refine ⟨fun q ↦ characterIdempotent H μ ψ q.out * characterIdempotent H μ ψ (q.out⁻¹ * g),
    fun x ↦ ?_⟩
  obtain ⟨⟨z, hz⟩, hzx⟩ := QuotientGroup.mk_out_eq_mul Z x
  have h := characterIdempotent_mul_right (μ := μ) (ψ := ψ) ⟨z, hZ hz⟩ x
  have h' := characterIdempotent_mul_left (μ := μ) (ψ := ψ) ⟨z, hZ hz⟩⁻¹ (x⁻¹ * g)
  dsimp only [coe_inv] at hzx h h' ⊢
  rw [hzx, h, mul_inv_rev, mul_assoc z⁻¹, h', map_inv, inv_inv, mul_mul_mul_comm, Units.inv_mul,
    one_mul]

/-- **`e_H^ψ` is idempotent** for the convolution modulo `Z`: the integral of
`e_H^ψ(x) e_H^ψ(x⁻¹ g)` over `x ∈ G ⧸ Z` is `e_H^ψ(g)`. -/
theorem integral_characterIdempotent_mul_characterIdempotent
    (hm : MeasurableSet ((↑) '' (H : Set G) : Set (G ⧸ Z))) {g : G}
    (hF : ∀ x : G, F x = characterIdempotent H μ ψ x * characterIdempotent H μ ψ (x⁻¹ * g)) :
    ∫ q, F q ∂μ = characterIdempotent H μ ψ g := by
  rw [integral_eq_measureReal_mul hm (c := ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹ *
    characterIdempotent H μ ψ g) (fun h ↦ ?_) fun x hx ↦ by simp [hF, hx]]
  · by_cases h₀ : ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜) = 0
    · by_cases hg : g ∈ H
      · lift g to H using hg
        rw [characterIdempotent_apply_coe, h₀, inv_zero, zero_mul, zero_mul]
      · simp [hg]
    · rw [mul_inv_cancel_left₀ h₀]
  · rw [hF, ← coe_inv, characterIdempotent_mul_left, characterIdempotent_apply_coe, map_inv,
      inv_inv, mul_assoc, Units.inv_mul_cancel_left]

section Character

variable {η : G →* 𝕜ˣ}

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

/-- If the image of `H` in `G ⧸ Z` has finite nonzero volume, `e_H^ψ` acts by `1` on a character `η`
of `G` that agrees with `ψ` on `H`. -/
theorem integral_characterIdempotent_mul_eq_one
    (hm : MeasurableSet ((↑) '' (H : Set G) : Set (G ⧸ Z)))
    (h₀ : μ ((↑) '' (H : Set G)) ≠ 0) (h₁ : μ ((↑) '' (H : Set G)) ≠ ⊤)
    (hF : ∀ g : G, F g = characterIdempotent H μ ψ g * η g) (hη : ∀ h : H, η h = ψ h) :
    ∫ q, F q ∂μ = 1 := by
  rw [integral_eq_measureReal_mul hm (c := ((μ.real ((↑) '' (H : Set G)) : ℝ) : 𝕜)⁻¹)
    (fun h ↦ ?_) fun g hg ↦ by simp [hF, hg], mul_inv_cancel₀]
  · exact RCLike.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨h₀, h₁⟩)
  · rw [hF, hη, characterIdempotent_apply_coe, mul_assoc, Units.inv_mul, mul_one]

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

/-- For a left-invariant measure, `e_H^ψ` acts by `0` on a character `η` of `G` that differs from
`ψ` on `H`. -/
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
