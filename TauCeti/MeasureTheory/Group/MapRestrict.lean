/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod

/-!
# Pushing a restricted invariant measure forward along a homomorphism

Let `μ` be a measure on a group `Z` invariant under left and right translations, `π : Z →* G` a
measurable homomorphism, and `O ⊆ Z` a measurable set. Suppose every `h : G` has a preimage `g`
under `π` whose left and right translations preserve `O` (`MonoidHom.HasStableLifts π O`); for
instance `O` is a subgroup with `π '' O = G`, the lifts being taken in `O`. Then the pushforward
`ν = π_*(μ|_O)` is left invariant. If moreover `μ` is s-finite, then for every s-finite left
invariant measure `η` on `G` and every measurable `K ⊆ G`,
`η K • ν = μ (π ⁻¹' K ∩ O) • η.inv`; when `0 < η K < ∞`, this determines `ν` from the single
value `μ (π ⁻¹' K ∩ O)`. In the commutative case, for `μ` inversion invariant and `O` stable under
inversion, `η.inv` can be replaced by `η`. No regularity or uniqueness of
Haar measures is used: the comparison is the computation `MeasureTheory.measure_mul_lintegral_eq`
of Halmos.

The model case is a ring homomorphism `π : 𝔸_f → F` from the finite adeles to a finite product of
local fields reading the components at a set of places, with `O` the vectors integral at the other
places: it carries the Haar measure of the finite adelic vectors, restricted to `O`, to a Haar
measure on the vectors over the product of local fields.

## Main definitions

* `MonoidHom.HasStableLifts π O`: every element of `G` has a preimage under `π` whose left and
  right translations preserve `O`.

## Main results

* `MeasureTheory.Measure.isMulLeftInvariant_map_restrict`: `π_*(μ|_O)` is left invariant.
* `MeasureTheory.Measure.measure_smul_map_restrict_eq_smul_inv`:
  `η K • π_*(μ|_O) = μ (π ⁻¹' K ∩ O) • η.inv`.
* `MeasureTheory.Measure.measure_smul_map_restrict_eq_smul_of_isInvInvariant`: in a commutative
  group, for `μ`
  inversion invariant and `O` stable under inversion, `η K • π_*(μ|_O) = μ (π ⁻¹' K ∩ O) • η`.

## Attribution

`MonoidHom.HasStableLifts` and the first two results are adapted from `New.HasStableLifts`,
`New.map_restrict_apply_preimage_mul_mul`, `New.isMulLeftInvariant_map_restrict` and
`New.measure_smul_map_restrict_eq_smul_inv` in `src/Lib/General/Measure/HaarModulus.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The commutative form is new here.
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

variable [MeasurableSpace Z] [MeasurableMul Z] [MeasurableSpace G] [MeasurableMul₂ G]
  (μ : Measure Z) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {π : Z →* G} {O : Set Z}

/-- Let `μ` be a bi-invariant measure on `Z`, `π : Z →* G` measurable and `O` measurable with
`MonoidHom.HasStableLifts π O`. Then the pushforward of `μ.restrict O` gives every two-sided
translate of a measurable set `S` the measure `μ (π ⁻¹' S ∩ O)`. -/
@[to_additive /-- Let `μ` be a bi-invariant measure on `Z`, `π : Z →+ G` measurable and `O`
measurable with `AddMonoidHom.HasAddStableLifts π O`. Then the pushforward of `μ.restrict O`
gives every two-sided translate of a measurable set `S` the measure `μ (π ⁻¹' S ∩ O)`. -/]
theorem map_restrict_preimage_mul_mul (hπ : Measurable π) (hO : MeasurableSet O)
    (h_lift : π.HasStableLifts O) (a b : G) {S : Set G} (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ a * x * b) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  -- Translate by lifts `g` of `a` and `g'` of `b`, which preserve `O` and `μ`.
  obtain ⟨g, rfl, hg_left, -⟩ := h_lift a
  obtain ⟨g', rfl, -, hg'_right⟩ := h_lift b
  have h_set : π ⁻¹' ((fun x : G ↦ π g * x * π g') ⁻¹' S) ∩ O =
      (fun z : Z ↦ g * z) ⁻¹' ((fun z : Z ↦ z * g') ⁻¹' (π ⁻¹' S ∩ O)) := by
    ext z
    simp [hg_left, hg'_right]
  rw [map_apply hπ (by measurability), restrict_apply' hO, h_set, measure_preimage_mul,
    measure_preimage_mul_right]

/-- Let `μ` be a bi-invariant measure on `Z`, `π : Z →* G` measurable and `O` measurable with
`MonoidHom.HasStableLifts π O`. Then the pushforward of `μ.restrict O` is left invariant. -/
@[to_additive /-- Let `μ` be a bi-invariant measure on `Z`, `π : Z →+ G` measurable and `O`
measurable with `AddMonoidHom.HasAddStableLifts π O`. Then the pushforward of `μ.restrict O` is
left invariant. -/]
theorem isMulLeftInvariant_map_restrict (hπ : Measurable π) (hO : MeasurableSet O)
    (h_lift : π.HasStableLifts O) : ((μ.restrict O).map π).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun a S hS ↦ ?_
  rw [map_apply hπ hS, restrict_apply' hO]
  simpa using map_restrict_preimage_mul_mul μ hπ hO h_lift a 1 hS

variable [MeasurableInv G] [SFinite μ] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant]

/-- Let `μ` be an s-finite bi-invariant measure on `Z`, `η` an s-finite left invariant measure on
`G`, `π : Z →* G` measurable, `O` measurable with `MonoidHom.HasStableLifts π O`, and `K`
measurable in `G`. Then `η K` times the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)`
times `η.inv`, the image of `η` under inversion. -/
@[to_additive measure_smul_map_restrict_eq_smul_neg /-- Let `μ` be an s-finite bi-invariant
measure on `Z`, `η` an s-finite left invariant measure on `G`, `π : Z →+ G` measurable, `O`
measurable with `AddMonoidHom.HasAddStableLifts π O`, and `K` measurable in `G`. Then `η K` times
the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)` times `η.neg`, the image of `η` under
negation. -/]
theorem measure_smul_map_restrict_eq_smul_inv (hπ : Measurable π) (hO : MeasurableSet O)
    (h_lift : π.HasStableLifts O) {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv := by
  -- The pushforward `ν` is left invariant and gives all right translates of `K` the same measure.
  set ν : Measure G := (μ.restrict O).map π
  have h_left : ν.IsMulLeftInvariant := isMulLeftInvariant_map_restrict μ hπ hO h_lift
  have h_right (x : G) : ν ((fun z : G ↦ z * x) ⁻¹' K) = μ (π ⁻¹' K ∩ O) := by
    simpa using map_restrict_preimage_mul_mul μ hπ hO h_lift 1 x hK
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have h_int : η K * ∫⁻ y, f y ∂ν = ∫⁻ x, ν ((fun z : G ↦ z * x) ⁻¹' K) * f x⁻¹ ∂η :=
    measure_mul_lintegral_eq η ν hK f hf
  simpa (disch := fun_prop) [Measure.inv, lintegral_map, h_right] using h_int

section Comm

variable {Z G : Type*} [CommGroup Z] [CommGroup G] [MeasurableSpace Z] [MeasurableMul Z]
  [MeasurableInv Z] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (μ : Measure Z) [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [SFinite μ]
  (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G} {O : Set Z}

/-- Let `Z` and `G` be commutative groups, `μ` an s-finite left and inversion invariant measure on
`Z`, `η` an s-finite left invariant measure on `G`, `π : Z →* G` measurable, `O` measurable,
stable under inversion and with `MonoidHom.HasStableLifts π O`, and `K` measurable in `G`. Then
`η K` times the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)` times `η`. -/
@[to_additive measure_smul_map_restrict_eq_smul_of_isNegInvariant /-- Let `Z` and `G` be
commutative additive groups, `μ` an s-finite left and
negation invariant measure on `Z`, `η` an s-finite left invariant measure on `G`, `π : Z →+ G`
measurable, `O` measurable, stable under negation and with `AddMonoidHom.HasAddStableLifts π O`,
and `K` measurable in `G`. Then `η K` times the pushforward of `μ.restrict O` equals
`μ (π ⁻¹' K ∩ O)` times `η`. -/]
theorem measure_smul_map_restrict_eq_smul_of_isInvInvariant (hπ : Measurable π)
    (hO : MeasurableSet O) (hO_inv : ∀ x : Z, x⁻¹ ∈ O ↔ x ∈ O) (h_lift : π.HasStableLifts O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η := by
  set ν : Measure G := (μ.restrict O).map π
  -- `ν` is inversion invariant, since `μ` and `O` are and `π` commutes with inversion.
  have h_ν : ν.inv = ν := by
    ext S hS
    rw [inv_apply, map_apply hπ hS.inv, map_apply hπ hS, restrict_apply' hO, restrict_apply' hO,
      ← measure_inv μ]
    congr 1
    ext z
    simp [hO_inv]
  -- Invert both sides of `measure_smul_map_restrict_eq_smul_inv`.
  have h_inv : (η K • ν).inv = (μ (π ⁻¹' K ∩ O) • η.inv).inv :=
    congrArg Measure.inv (measure_smul_map_restrict_eq_smul_inv μ η hπ hO h_lift hK)
  rwa [inv_def, Measure.map_smul, ← inv_def, h_ν, inv_def (_ • _), Measure.map_smul, ← inv_def,
    Measure.inv_inv] at h_inv <;> fun_prop

end Comm

end MeasureTheory.Measure
