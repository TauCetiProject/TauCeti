/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Pushing a restricted invariant measure forward along a homomorphism

Let `μ` be a measure on a group `Z`, `π : Z → G` a measurable multiplicative map to a type with
a multiplication and `O ⊆ Z`. If every `h : G` has a preimage under `π` whose left translation
preserves both `O` and `μ`, then the pushforward `ν = π_*(μ|_O)` is left invariant. The corresponding
condition on right translations gives right invariance. Now let `G` be a group and `π : Z →* G` a
measurable homomorphism. Suppose
`μ` is invariant under left and right translations and every `h : G` has a preimage whose left and
right translations preserve `O` (`MonoidHom.HasStableLifts π O`); for instance `O` is a subgroup
with `π '' O = G`, the lifts being taken in `O` (`MonoidHom.HasStableLifts.of_subgroup`). If
moreover `ν` is s-finite, as it is when `μ.restrict O` is, then for every s-finite left invariant
measure `η` on `G` and every measurable `K ⊆ G`, `η K • ν = μ (π ⁻¹' K ∩ O) • η`, and also
`η K • ν = μ (π ⁻¹' K ∩ O) • η.inv`; when `0 < η K < ∞`, this determines `ν` from the single value
`μ (π ⁻¹' K ∩ O)`. No regularity or uniqueness of Haar measures is used: these are the
comparisons `MeasureTheory.Measure.measure_smul_eq_smul_inv` and
`MeasureTheory.Measure.measure_smul_eq_smul` of a left and right invariant measure with `η`,
which rest on the computation `MeasureTheory.measure_mul_lintegral_eq` of Halmos, applied to `ν`.

The model case is a ring homomorphism `π : 𝔸_f → F` from the finite adeles to a finite product of
local fields reading the components at a set of places, with `O` the vectors integral at the other
places: it carries the Haar measure of the finite adelic vectors, restricted to `O`, to a Haar
measure on the vectors over the product of local fields.

## Main definitions

* `MonoidHom.HasStableLifts π O`: every element of `G` has a preimage under `π` whose left and
  right translations preserve `O`.

## Main results

* `MonoidHom.HasStableLifts.of_subgroup`: if `π` maps a subgroup `H` onto `G`, then `π` has lifts
  stabilising `H`.
* `MeasureTheory.Measure.isMulLeftInvariant_map_restrict`,
  `MeasureTheory.Measure.isMulRightInvariant_map_restrict`: `π_*(μ|_O)` is left (right) invariant
  if every element has a lift whose left (right) translation preserves `O` and `μ`.
* `MeasureTheory.Measure.measure_smul_map_restrict_eq_smul_inv`:
  `η K • π_*(μ|_O) = μ (π ⁻¹' K ∩ O) • η.inv`.
* `MeasureTheory.Measure.measure_smul_map_restrict_eq_smul`:
  `η K • π_*(μ|_O) = μ (π ⁻¹' K ∩ O) • η`.
* `MeasureTheory.Measure.isMulRightInvariant_of_hasStableLifts`: if `π_*(μ|_O)` is s-finite and
  `0 < μ (π ⁻¹' K ∩ O) < ∞` for some measurable `K`, every s-finite left invariant measure on `G`
  is right invariant.

## Attribution

`MonoidHom.HasStableLifts` and the translation and comparison results are adapted from
`New.HasStableLifts`, `New.map_restrict_apply_preimage_mul_mul`,
`New.isMulLeftInvariant_map_restrict` and `New.measure_smul_map_restrict_eq_smul_inv` in
`src/Lib/General/Measure/HaarModulus.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The lemmas about `MonoidHom.HasStableLifts`,
the right invariance and the comparison with `η` itself are new here.
`MeasureTheory.Measure.isMulRightInvariant_of_hasStableLifts` is adapted from
`New.isMulLeftInvariant_measure_smul_inv` in the same file.
-/

public section

open MeasureTheory Measure Set

open scoped Pointwise

variable {Z G : Type*}

namespace MonoidHom

variable [MulOne Z] [MulOne G]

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

namespace HasStableLifts

variable {π : Z →* G} {O : Set Z}

/-- If `π` has lifts stabilising `O`, every `h : G` has a preimage under `π` whose left
translation preserves `O`. -/
@[to_additive /-- If `π` has lifts stabilising `O`, every `h : G` has a preimage under `π` whose
left translation preserves `O`. -/]
theorem exists_left (hπ : π.HasStableLifts O) (h : G) :
    ∃ g : Z, π g = h ∧ ∀ x : Z, g * x ∈ O ↔ x ∈ O :=
  (hπ h).imp fun _ hg ↦ ⟨hg.1, hg.2.1⟩

/-- If `π` has lifts stabilising `O`, every `h : G` has a preimage under `π` whose right
translation preserves `O`. -/
@[to_additive /-- If `π` has lifts stabilising `O`, every `h : G` has a preimage under `π` whose
right translation preserves `O`. -/]
theorem exists_right (hπ : π.HasStableLifts O) (h : G) :
    ∃ g : Z, π g = h ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O :=
  (hπ h).imp fun _ hg ↦ ⟨hg.1, hg.2.2⟩

end HasStableLifts

end MonoidHom

variable [Group Z]

/-- If every `h : G` has a preimage under `π` in the subgroup `H`, then `π` has lifts stabilising
`H`: translation by an element of `H` preserves `H`. -/
@[to_additive /-- If every `h : G` has a preimage under `π` in the additive subgroup `H`, then `π`
has lifts stabilising `H`: translation by an element of `H` preserves `H`. -/]
theorem MonoidHom.HasStableLifts.of_subgroup [MulOne G] {π : Z →* G} (H : Subgroup Z)
    (hH : ∀ h : G, ∃ g ∈ H, π g = h) : π.HasStableLifts H :=
  fun h ↦ (hH h).imp fun _ hg ↦
    ⟨hg.2, fun _ ↦ H.mul_mem_cancel_left hg.1, fun _ ↦ H.mul_mem_cancel_right hg.1⟩

namespace MeasureTheory.Measure

section Translation

variable [Mul G] [MeasurableSpace Z] [MeasurableMul Z] [MeasurableSpace G] [MeasurableMul G]
  (μ : Measure Z) {F : Type*} [FunLike F Z G] [MulHomClass F Z G] {π : F} {O : Set Z}

/-- Let `π : Z → G` be measurable and multiplicative and let `a : G` have a preimage whose
left translation preserves `O` and `μ`. Then the pushforward of
`μ.restrict O` assigns to the preimage of a measurable set `S` under left translation by `a`
the measure `μ (π ⁻¹' S ∩ O)`. -/
@[to_additive /-- Let `π : Z → G` be measurable and additive and let `a : G` have a preimage whose
left translation preserves `O` and `μ`. Then the pushforward of
`μ.restrict O` assigns to the preimage of a measurable set `S` under left translation by `a`
the measure `μ (π ⁻¹' S ∩ O)`. -/]
theorem map_restrict_preimage_mul_left (hπ : Measurable π) {a : G}
    (h_lift : ∃ g : Z, π g = a ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ μ.map (g * ·) = μ) {S : Set G}
    (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ a * x) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  -- Translate by a lift `g` of `a`, which preserves `O` and `μ`.
  obtain ⟨g, rfl, hg, hμg⟩ := h_lift
  have h_set : π ⁻¹' ((fun x : G ↦ π g * x) ⁻¹' S) ∩ O =
      (fun z : Z ↦ g * z) ⁻¹' (π ⁻¹' S ∩ O) := by
    ext z
    simp [hg]
  rw [map_apply hπ (measurable_const_mul _ hS), restrict_apply (hπ (measurable_const_mul _ hS)),
    h_set]
  calc
    _ = μ.map (g * ·) (π ⁻¹' S ∩ O) := ((MeasurableEquiv.mulLeft g).map_apply _).symm
    _ = _ := by rw [hμg]

/-- Let `π : Z → G` be measurable and multiplicative and let `b : G` have a preimage whose
right translation preserves `O` and `μ`. Then the pushforward of
`μ.restrict O` assigns to the preimage of a measurable set `S` under right translation by `b`
the measure `μ (π ⁻¹' S ∩ O)`. -/
@[to_additive /-- Let `π : Z → G` be measurable and additive and let `b : G` have a preimage whose
right translation preserves `O` and `μ`. Then the pushforward of
`μ.restrict O` assigns to the preimage of a measurable set `S` under right translation by `b`
the measure `μ (π ⁻¹' S ∩ O)`. -/]
theorem map_restrict_preimage_mul_right (hπ : Measurable π) {b : G}
    (h_lift : ∃ g : Z, π g = b ∧ (∀ x : Z, x * g ∈ O ↔ x ∈ O) ∧ μ.map (· * g) = μ) {S : Set G}
    (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ x * b) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  -- Translate by a lift `g` of `b`, which preserves `O` and `μ`.
  obtain ⟨g, rfl, hg, hμg⟩ := h_lift
  have h_set : π ⁻¹' ((fun x : G ↦ x * π g) ⁻¹' S) ∩ O =
      (fun z : Z ↦ z * g) ⁻¹' (π ⁻¹' S ∩ O) := by
    ext z
    simp [hg]
  rw [map_apply hπ (measurable_mul_const _ hS), restrict_apply (hπ (measurable_mul_const _ hS)),
    h_set]
  calc
    _ = μ.map (· * g) (π ⁻¹' S ∩ O) := ((MeasurableEquiv.mulRight g).map_apply _).symm
    _ = _ := by rw [hμg]

/-- Let `π : Z → G` be measurable and multiplicative, such that every `a : G` has a preimage
whose left translation preserves `O` and `μ`. Then the
pushforward of `μ.restrict O` is left invariant. -/
@[to_additive /-- Let `π : Z → G` be measurable and additive, such that every `a : G` has a preimage
whose left translation preserves `O` and `μ`. Then
the pushforward of `μ.restrict O` is left invariant. -/]
theorem isMulLeftInvariant_map_restrict (hπ : Measurable π)
    (h_lift : ∀ a : G, ∃ g : Z, π g = a ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ μ.map (g * ·) = μ) :
    ((μ.restrict O).map π).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun a S hS ↦ ?_
  rw [map_restrict_preimage_mul_left μ hπ (h_lift a) hS, map_apply hπ hS, restrict_apply (hπ hS)]

/-- Let `π : Z → G` be measurable and multiplicative, such that every `b : G` has a preimage
whose right translation preserves `O` and `μ`. Then the
pushforward of `μ.restrict O` is right invariant. -/
@[to_additive /-- Let `π : Z → G` be measurable and additive, such that every `b : G` has a preimage
whose right translation preserves `O` and `μ`. Then
the pushforward of `μ.restrict O` is right invariant. -/]
theorem isMulRightInvariant_map_restrict (hπ : Measurable π)
    (h_lift : ∀ b : G, ∃ g : Z, π g = b ∧ (∀ x : Z, x * g ∈ O ↔ x ∈ O) ∧ μ.map (· * g) = μ) :
    ((μ.restrict O).map π).IsMulRightInvariant := by
  refine (forall_measure_preimage_mul_right_iff _).1 fun b S hS ↦ ?_
  rw [map_restrict_preimage_mul_right μ hπ (h_lift b) hS, map_apply hπ hS, restrict_apply (hπ hS)]

end Translation

section Comparison

variable [Group G] [MeasurableSpace Z] [MeasurableMul Z] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] (μ : Measure Z) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {O : Set Z} (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
  [SFinite ((μ.restrict O).map π)]

/-- Let `μ` be a bi-invariant measure on `Z`, `η` an s-finite left invariant measure on `G`,
`π : Z →* G` measurable with `MonoidHom.HasStableLifts π O` and s-finite pushforward of
`μ.restrict O`, and `K` measurable in `G`. Then `η K` times the pushforward of `μ.restrict O`
equals `μ (π ⁻¹' K ∩ O)` times `η.inv`, the image of `η` under inversion. -/
@[to_additive measure_smul_map_restrict_eq_smul_neg /-- Let `μ` be a bi-invariant measure on `Z`,
`η` an s-finite left invariant measure on `G`, `π : Z →+ G` measurable with
`AddMonoidHom.HasAddStableLifts π O` and s-finite pushforward of `μ.restrict O`, and `K`
measurable in `G`. Then `η K` times the pushforward of `μ.restrict O` equals `μ (π ⁻¹' K ∩ O)`
times `η.neg`, the image of `η` under negation. -/]
theorem measure_smul_map_restrict_eq_smul_inv (hπ : Measurable π) (h_lift : π.HasStableLifts O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv := by
  -- The pushforward is left and right invariant, and gives `K` the mass `μ (π ⁻¹' K ∩ O)`.
  have := isMulLeftInvariant_map_restrict μ hπ fun a ↦ by
    obtain ⟨g, hg, hO⟩ := h_lift.exists_left a
    exact ⟨g, hg, hO, map_mul_left_eq_self μ g⟩
  have := isMulRightInvariant_map_restrict μ hπ fun b ↦
    (h_lift.exists_right b).imp fun g hg ↦ ⟨hg.1, hg.2, map_mul_right_eq_self μ g⟩
  rw [measure_smul_eq_smul_inv η _ K, map_apply hπ hK, restrict_apply (hπ hK)]

/-- Let `μ` be a bi-invariant measure on `Z`, `η` an s-finite left invariant measure on `G`,
`π : Z →* G` measurable with `MonoidHom.HasStableLifts π O` and s-finite pushforward of
`μ.restrict O`, and `K` measurable in `G`. Then `η K` times the pushforward of `μ.restrict O`
equals `μ (π ⁻¹' K ∩ O)` times `η`. -/
@[to_additive addMeasure_smul_map_restrict_eq_smul /-- Let `μ` be a
bi-invariant measure on `Z`, `η` an s-finite left invariant measure on `G`, `π : Z →+ G`
measurable with `AddMonoidHom.HasAddStableLifts π O` and s-finite pushforward of `μ.restrict O`,
and `K` measurable in `G`. Then `η K` times the pushforward of `μ.restrict O` equals
`μ (π ⁻¹' K ∩ O)` times `η`. -/]
theorem measure_smul_map_restrict_eq_smul (hπ : Measurable π)
    (h_lift : π.HasStableLifts O) {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η := by
  -- The pushforward is left and right invariant, and gives `K` the mass `μ (π ⁻¹' K ∩ O)`.
  have := isMulLeftInvariant_map_restrict μ hπ fun a ↦ by
    obtain ⟨g, hg, hO⟩ := h_lift.exists_left a
    exact ⟨g, hg, hO, map_mul_left_eq_self μ g⟩
  have := isMulRightInvariant_map_restrict μ hπ fun b ↦
    (h_lift.exists_right b).imp fun g hg ↦ ⟨hg.1, hg.2, map_mul_right_eq_self μ g⟩
  rw [measure_smul_eq_smul η _ K, map_apply hπ hK, restrict_apply (hπ hK)]

end Comparison

section Descent

variable [Group G] [MeasurableSpace Z] [MeasurableMul Z]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {π : Z →* G} {O : Set Z}

/-- **Right invariance descends along lifts.** Let `μ` be a measure on `Z` invariant under left and
right translations, `π : Z →* G` measurable with `MonoidHom.HasStableLifts π O` and s-finite
pushforward of `μ.restrict O`, and `K` a measurable subset of `G` with `0 < μ (π ⁻¹' K ∩ O) < ∞`.
Then every s-finite left invariant measure on `G` is right invariant. -/
@[to_additive /-- **Right invariance descends along lifts.** Let `μ` be a measure on `Z` invariant
under left and right translations, `π : Z →+ G` measurable with
`AddMonoidHom.HasAddStableLifts π O` and s-finite pushforward of `μ.restrict O`, and `K` a
measurable subset of `G` with `0 < μ (π ⁻¹' K ∩ O) < ∞`. Then every s-finite left invariant measure
on `G` is right invariant. -/]
theorem isMulRightInvariant_of_hasStableLifts (μ : Measure Z) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] [SFinite ((μ.restrict O).map π)] (hπ : Measurable π)
    (h_lift : π.HasStableLifts O) {K : Set G} (hK : MeasurableSet K)
    (h_ne : μ (π ⁻¹' K ∩ O) ≠ 0) (h_top : μ (π ⁻¹' K ∩ O) ≠ ⊤)
    (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] : η.IsMulRightInvariant := by
  -- `η` is a multiple of the pushforward of `μ.restrict O`, which is right invariant.
  have := isMulRightInvariant_map_restrict μ hπ fun b ↦
    (h_lift.exists_right b).imp fun g hg ↦ ⟨hg.1, hg.2, map_mul_right_eq_self μ g⟩
  have h_eq : η = ((μ (π ⁻¹' K ∩ O))⁻¹ * η K) • (μ.restrict O).map π := by
    rw [mul_smul, measure_smul_map_restrict_eq_smul μ η hπ h_lift hK, smul_smul,
      ENNReal.inv_mul_cancel h_ne h_top, one_smul]
  rw [h_eq]
  infer_instance

end Descent

end MeasureTheory.Measure
