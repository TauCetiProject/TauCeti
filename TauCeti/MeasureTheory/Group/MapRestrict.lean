/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod

/-!
# Pushing a restricted invariant measure forward along a homomorphism

Let `μ` be a measure on a group `Z`, `π : Z →* G` a measurable homomorphism and `O ⊆ Z`. If `μ` is
left invariant and every `h : G` has a preimage `g` under `π` whose left translation preserves
`O`, then the pushforward `ν = π_*(μ|_O)` is left invariant; similarly on the right. Suppose `μ`
is invariant under left and right translations and every `h : G` has a preimage whose left and
right translations preserve `O` (`MonoidHom.HasStableLifts π O`); for instance `O` is a subgroup
with `π '' O = G`, the lifts being taken in `O`. If moreover `μ` is s-finite, then for every
s-finite left invariant measure `η` on `G` and every measurable `K ⊆ G`,
`η K • ν = μ (π ⁻¹' K ∩ O) • η`, and also `η K • ν = μ (π ⁻¹' K ∩ O) • η.inv`; when
`0 < η K < ∞`, this determines `ν` from the single value `μ (π ⁻¹' K ∩ O)`. No regularity or
uniqueness of Haar measures is used: the comparison is the computation
`MeasureTheory.measure_mul_lintegral_eq` of Halmos.

The model case is a ring homomorphism `π : 𝔸_f → F` from the finite adeles to a finite product of
local fields reading the components at a set of places, with `O` the vectors integral at the other
places: it carries the Haar measure of the finite adelic vectors, restricted to `O`, to a Haar
measure on the vectors over the product of local fields.

## Main definitions

* `MonoidHom.HasStableLifts π O`: every element of `G` has a preimage under `π` whose left and
  right translations preserve `O`.

## Main results

* `MeasureTheory.Measure.isMulLeftInvariant_map_restrict`,
  `MeasureTheory.Measure.isMulRightInvariant_map_restrict`: `π_*(μ|_O)` is left (right) invariant.
* `MeasureTheory.Measure.measure_smul_map_restrict_eq_smul_inv`:
  `η K • π_*(μ|_O) = μ (π ⁻¹' K ∩ O) • η.inv`.
* `MeasureTheory.Measure.measure_smul_map_restrict_eq_smul_of_isMulLeftInvariant`:
  `η K • π_*(μ|_O) = μ (π ⁻¹' K ∩ O) • η`.

## Attribution

`MonoidHom.HasStableLifts` and the translation and comparison results are adapted from
`New.HasStableLifts`, `New.map_restrict_apply_preimage_mul_mul`,
`New.isMulLeftInvariant_map_restrict` and `New.measure_smul_map_restrict_eq_smul_inv` in
`src/Lib/General/Measure/HaarModulus.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The right invariance and the comparison
with `η` itself are new here.
-/

public section

open MeasureTheory Measure Set

variable {Z G : Type*} [Group Z] [Group G]

namespace MonoidHom

/-- Every `h : G` has a preimage `g` under `π` whose left and right translations preserve the set
`O`: `g * x ∈ O ↔ x ∈ O` and `x * g ∈ O ↔ x ∈ O`. -/
@[to_additive AddMonoidHom.HasAddStableLifts /-- Every `h : G` has a preimage `g` under `π` whose
left and right translations preserve the set `O`: `g + x ∈ O ↔ x ∈ O` and `x + g ∈ O ↔ x ∈ O`. -/]
def HasStableLifts (π : Z →* G) (O : Set Z) : Prop :=
  ∀ h : G, ∃ g : Z, π g = h ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O

/-- The defining property of `MonoidHom.HasStableLifts`. -/
@[to_additive AddMonoidHom.hasAddStableLifts_iff
/-- The defining property of `AddMonoidHom.HasAddStableLifts`. -/]
theorem hasStableLifts_iff {π : Z →* G} {O : Set Z} : π.HasStableLifts O ↔
    ∀ h : G, ∃ g : Z, π g = h ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O :=
  Iff.rfl

end MonoidHom

namespace MeasureTheory.Measure

section Translation

variable [MeasurableSpace Z] [MeasurableMul Z] [MeasurableSpace G] [MeasurableMul G]
  (μ : Measure Z) {π : Z →* G} {O : Set Z}

/-- Let `μ` be a left invariant measure on `Z` and `π : Z →* G` measurable, such that every
`a : G` has a preimage whose left translation preserves `O`. Then the pushforward of
`μ.restrict O` gives every left translate of a measurable set `S` the measure
`μ (π ⁻¹' S ∩ O)`. -/
@[to_additive /-- Let `μ` be a left invariant measure on `Z` and `π : Z →+ G` measurable, such
that every `a : G` has a preimage whose left translation preserves `O`. Then the pushforward of
`μ.restrict O` gives every left translate of a measurable set `S` the measure
`μ (π ⁻¹' S ∩ O)`. -/]
theorem map_restrict_preimage_mul_left [μ.IsMulLeftInvariant] (hπ : Measurable π)
    (h_lift : ∀ a : G, ∃ g : Z, π g = a ∧ ∀ x : Z, g * x ∈ O ↔ x ∈ O) (a : G) {S : Set G}
    (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ a * x) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  -- Translate by a lift `g` of `a`, which preserves `O` and `μ`.
  obtain ⟨g, rfl, hg⟩ := h_lift a
  have h_set : π ⁻¹' ((fun x : G ↦ π g * x) ⁻¹' S) ∩ O =
      (fun z : Z ↦ g * z) ⁻¹' (π ⁻¹' S ∩ O) := by
    ext z
    simp [hg]
  rw [map_apply hπ (measurable_const_mul _ hS), restrict_apply (hπ (measurable_const_mul _ hS)),
    h_set, measure_preimage_mul]

/-- Let `μ` be a right invariant measure on `Z` and `π : Z →* G` measurable, such that every
`b : G` has a preimage whose right translation preserves `O`. Then the pushforward of
`μ.restrict O` gives every right translate of a measurable set `S` the measure
`μ (π ⁻¹' S ∩ O)`. -/
@[to_additive /-- Let `μ` be a right invariant measure on `Z` and `π : Z →+ G` measurable, such
that every `b : G` has a preimage whose right translation preserves `O`. Then the pushforward of
`μ.restrict O` gives every right translate of a measurable set `S` the measure
`μ (π ⁻¹' S ∩ O)`. -/]
theorem map_restrict_preimage_mul_right [μ.IsMulRightInvariant] (hπ : Measurable π)
    (h_lift : ∀ b : G, ∃ g : Z, π g = b ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O) (b : G) {S : Set G}
    (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ x * b) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  -- Translate by a lift `g` of `b`, which preserves `O` and `μ`.
  obtain ⟨g, rfl, hg⟩ := h_lift b
  have h_set : π ⁻¹' ((fun x : G ↦ x * π g) ⁻¹' S) ∩ O =
      (fun z : Z ↦ z * g) ⁻¹' (π ⁻¹' S ∩ O) := by
    ext z
    simp [hg]
  rw [map_apply hπ (measurable_mul_const _ hS), restrict_apply (hπ (measurable_mul_const _ hS)),
    h_set, measure_preimage_mul_right]

/-- Let `μ` be a left invariant measure on `Z` and `π : Z →* G` measurable, such that every
`a : G` has a preimage whose left translation preserves `O`. Then the pushforward of
`μ.restrict O` is left invariant. -/
@[to_additive /-- Let `μ` be a left invariant measure on `Z` and `π : Z →+ G` measurable, such
that every `a : G` has a preimage whose left translation preserves `O`. Then the pushforward of
`μ.restrict O` is left invariant. -/]
theorem isMulLeftInvariant_map_restrict [μ.IsMulLeftInvariant] (hπ : Measurable π)
    (h_lift : ∀ a : G, ∃ g : Z, π g = a ∧ ∀ x : Z, g * x ∈ O ↔ x ∈ O) :
    ((μ.restrict O).map π).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun a S hS ↦ ?_
  rw [map_restrict_preimage_mul_left μ hπ h_lift a hS, map_apply hπ hS, restrict_apply (hπ hS)]

/-- Let `μ` be a right invariant measure on `Z` and `π : Z →* G` measurable, such that every
`b : G` has a preimage whose right translation preserves `O`. Then the pushforward of
`μ.restrict O` is right invariant. -/
@[to_additive /-- Let `μ` be a right invariant measure on `Z` and `π : Z →+ G` measurable, such
that every `b : G` has a preimage whose right translation preserves `O`. Then the pushforward of
`μ.restrict O` is right invariant. -/]
theorem isMulRightInvariant_map_restrict [μ.IsMulRightInvariant] (hπ : Measurable π)
    (h_lift : ∀ b : G, ∃ g : Z, π g = b ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O) :
    ((μ.restrict O).map π).IsMulRightInvariant := by
  refine (forall_measure_preimage_mul_right_iff _).1 fun b S hS ↦ ?_
  rw [map_restrict_preimage_mul_right μ hπ h_lift b hS, map_apply hπ hS, restrict_apply (hπ hS)]

end Translation

section Comparison

variable [MeasurableSpace Z] [MeasurableMul Z] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] (μ : Measure Z) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ]
  (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G} {O : Set Z}

/-- Let `μ` be an s-finite bi-invariant measure on `Z`, `η` an s-finite left invariant measure on
`G`, `π : Z →* G` measurable with `MonoidHom.HasStableLifts π O`, and `K` measurable in `G`. Then
`η K` times the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)` times `η.inv`, the image of
`η` under inversion. -/
@[to_additive measure_smul_map_restrict_eq_smul_neg /-- Let `μ` be an s-finite bi-invariant
measure on `Z`, `η` an s-finite left invariant measure on `G`, `π : Z →+ G` measurable with
`AddMonoidHom.HasAddStableLifts π O`, and `K` measurable in `G`. Then `η K` times the pushforward
of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)` times `η.neg`, the image of `η` under negation. -/]
theorem measure_smul_map_restrict_eq_smul_inv (hπ : Measurable π) (h_lift : π.HasStableLifts O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv := by
  -- The pushforward `ν` is left invariant and gives all right translates of `K` the same measure.
  set ν : Measure G := (μ.restrict O).map π
  have h_left : ν.IsMulLeftInvariant := isMulLeftInvariant_map_restrict μ hπ fun a ↦
    (h_lift a).imp fun _ hg ↦ ⟨hg.1, hg.2.1⟩
  have h_right (x : G) : ν ((fun z : G ↦ z * x) ⁻¹' K) = μ (π ⁻¹' K ∩ O) :=
    map_restrict_preimage_mul_right μ hπ (fun b ↦ (h_lift b).imp fun _ hg ↦ ⟨hg.1, hg.2.2⟩) x hK
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_int : η K * ∫⁻ y, f y ∂ν = ∫⁻ x, ν ((fun z : G ↦ z * x) ⁻¹' K) * f x⁻¹ ∂η :=
    measure_mul_lintegral_eq η ν hK f hf
  simpa (disch := fun_prop) [Measure.inv, lintegral_map, h_right] using h_int

/-- Let `μ` be an s-finite bi-invariant measure on `Z`, `η` an s-finite left invariant measure on
`G`, `π : Z →* G` measurable with `MonoidHom.HasStableLifts π O`, and `K` measurable in `G`. Then
`η K` times the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)` times `η`. -/
@[to_additive measure_smul_map_restrict_eq_smul_of_isAddLeftInvariant /-- Let `μ` be an s-finite
bi-invariant measure on `Z`, `η` an s-finite left invariant measure on `G`, `π : Z →+ G`
measurable with `AddMonoidHom.HasAddStableLifts π O`, and `K` measurable in `G`. Then `η K` times
the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)` times `η`. -/]
theorem measure_smul_map_restrict_eq_smul_of_isMulLeftInvariant (hπ : Measurable π)
    (h_lift : π.HasStableLifts O) {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η := by
  have h_eq := measure_smul_map_restrict_eq_smul_inv μ η hπ h_lift hK
  set ν : Measure G := (μ.restrict O).map π
  set c := μ (π ⁻¹' K ∩ O)
  rw [h_eq]
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul, zero_smul]
  by_cases hc_top : c = ⊤
  · -- `∞ • η.inv` and `∞ • η` only see the null sets, which inversion preserves.
    rw [hc_top]
    ext S -
    simp only [smul_apply, inv_apply, smul_eq_mul, ENNReal.top_mul', measure_inv_null]
  -- Comparing `ν` with itself shows `ν.inv = ν`; then invert `h_eq`.
  have h_left : ν.IsMulLeftInvariant := isMulLeftInvariant_map_restrict μ hπ fun a ↦
    (h_lift a).imp fun _ hg ↦ ⟨hg.1, hg.2.1⟩
  have hνK : ν K = c := by rw [map_apply hπ hK, restrict_apply (hπ hK)]
  have h_self := measure_smul_map_restrict_eq_smul_inv μ ν hπ h_lift hK
  rw [hνK] at h_self
  have h_ν : ν.inv = ν := by
    ext S -
    have h_S := congrArg (fun m : Measure G ↦ m S) h_self
    simp only [smul_apply, smul_eq_mul] at h_S
    exact ((ENNReal.mul_right_inj hc0 hc_top).1 h_S).symm
  have h_inv : (η K • ν).inv = (c • η.inv).inv := congrArg Measure.inv h_eq
  rw [← h_eq]
  rwa [inv_def, Measure.map_smul, ← inv_def, h_ν, inv_def (_ • _), Measure.map_smul, ← inv_def,
    Measure.inv_inv] at h_inv <;> fun_prop

end Comparison

end MeasureTheory.Measure
