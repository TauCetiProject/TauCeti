/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Hypersurface
public import TauCeti.Analysis.PDE.CompressibleEuler.DomainOfDependence.Basic
public import TauCeti.Analysis.PDE.HalfSpaceDomain
import TauCeti.Analysis.Calculus.TangentCone.OneSided
import TauCeti.Topology.ContinuousOn.NhdsWithin

/-!
# Wedge domains

Let `φ` be a function on an open region `W` of the spacetime `ℝ × E`. Its wedge at the time `t₀` is
the half-space `t₀ ≤ t` with the points of `W` where `φ < 0` removed. Solutions of the
characteristic Cauchy problem, with data on a piece of the initial slice and on the hypersurface
`C = {φ = 0}`, live on *wedge domains*: the relatively open subsets of the wedge. They play the role
which the relatively open subsets of the half-space (`TauCeti.IsHalfSpaceDomain`) have for the
Cauchy problem. A wedge domain may contain points of `C`, near which it lies on one side of `C`, and
points of the edge, near which it is a corner between `C` and the initial slice.

## Main declarations

* `TauCeti.CompressibleEuler.IsWedgeDomain`: wedge domains.
* `TauCeti.CompressibleEuler.isWedgeDomain_iff_mem_nhdsWithin`: the description by neighbourhoods
  within the wedge.
* `TauCeti.CompressibleEuler.IsWedgeDomain.iUnion` and
  `TauCeti.CompressibleEuler.IsWedgeDomain.inter`: unions and finite intersections of wedge domains
  are wedge domains.
* `TauCeti.CompressibleEuler.IsWedgeDomain.isLocallyClosed`: if `W` is open and `φ` is continuous on
  `W`, then wedge domains are locally closed in spacetime.
* `TauCeti.CompressibleEuler.IsWedgeDomain.mem_nhds_of_pos`: if `W` is open and `φ` is continuous on
  `W`, then a wedge domain is a neighbourhood of its points in `W` after the time `t₀` where
  `φ > 0`.
* `TauCeti.CompressibleEuler.IsWedgeDomain.uniqueDiffOn`: if `φ` is differentiable on `W` and the
  spatial part of `dφ` does not vanish on `C`, then wedge domains in `W` are uniquely
  differentiable, also at the edge.
* `TauCeti.CompressibleEuler.IsWedgeDomain.inter_region`: restriction to an open subset of the
  region.
* `TauCeti.CompressibleEuler.wedgeCharacteristicBoundary`: the characteristic boundary of a wedge
  domain, which does not contain the points of `C`.
-/

public section

open Filter Set Topology

namespace TauCeti.CompressibleEuler

section Topology

variable {E : Type*} [TopologicalSpace E] {t₀ : ℝ} {W V D D' : Set (ℝ × E)} {φ : ℝ × E → ℝ}
  {p : ℝ × E}

/-- The wedge of a continuous function on an open region is closed. -/
theorem isClosed_characteristicWedge (hW : IsOpen W) (hφ : ContinuousOn φ W) :
    IsClosed (characteristicWedge t₀ W φ) := by
  rw [characteristicWedge_eq_sdiff]
  exact (isClosed_le continuous_const continuous_fst).sdiff
    (hφ.isOpen_inter_preimage hW isOpen_Iio)

/-- A wedge domain of `φ` in `W` at the time `t₀`: a relatively open subset of the wedge, the
half-space `t₀ ≤ t` with the points of `W` where `φ < 0` removed. -/
def IsWedgeDomain (t₀ : ℝ) (W : Set (ℝ × E)) (φ : ℝ × E → ℝ) (D : Set (ℝ × E)) : Prop :=
  ∃ V : Set (ℝ × E), IsOpen V ∧ D = V ∩ characteristicWedge t₀ W φ

/-- A wedge domain is the trace on the wedge of an open set. -/
theorem isWedgeDomain_def :
    IsWedgeDomain t₀ W φ D ↔ ∃ V : Set (ℝ × E), IsOpen V ∧ D = V ∩ characteristicWedge t₀ W φ :=
  Iff.rfl

/-- The wedge is a wedge domain. -/
@[simp]
theorem isWedgeDomain_characteristicWedge (t₀ : ℝ) (W : Set (ℝ × E)) (φ : ℝ × E → ℝ) :
    IsWedgeDomain t₀ W φ (characteristicWedge t₀ W φ) :=
  ⟨univ, isOpen_univ, (univ_inter _).symm⟩

/-- The empty set is a wedge domain. -/
@[simp]
theorem isWedgeDomain_empty (t₀ : ℝ) (W : Set (ℝ × E)) (φ : ℝ × E → ℝ) :
    IsWedgeDomain t₀ W φ ∅ :=
  ⟨∅, isOpen_empty, (empty_inter _).symm⟩

/-- For the empty region nothing is removed from the half-space, and the wedge domains are the
half-space domains. -/
@[simp]
theorem isWedgeDomain_empty_region_iff : IsWedgeDomain t₀ ∅ φ D ↔ IsHalfSpaceDomain t₀ D := by
  rw [isWedgeDomain_def, isHalfSpaceDomain_def, characteristicWedge_empty_region]

namespace IsWedgeDomain

/-- A wedge domain is contained in the wedge. -/
theorem subset (hD : IsWedgeDomain t₀ W φ D) : D ⊆ characteristicWedge t₀ W φ :=
  (exists_isOpen_eq_inter_iff.1 hD).1

/-- A wedge domain is contained in the half-space `[t₀, ∞) × E`. -/
theorem subset_Ici_prod (hD : IsWedgeDomain t₀ W φ D) : D ⊆ Ici t₀ ×ˢ univ :=
  fun _ hp ↦ ⟨(mem_characteristicWedge.1 (hD.subset hp)).1, mem_univ _⟩

/-- A wedge domain is a neighbourhood, within the wedge, of each of its points. -/
theorem mem_nhdsWithin (hD : IsWedgeDomain t₀ W φ D) (hp : p ∈ D) :
    D ∈ 𝓝[characteristicWedge t₀ W φ] p :=
  (exists_isOpen_eq_inter_iff.1 hD).2 p hp

end IsWedgeDomain

/-- A set is a wedge domain when it is contained in the wedge and is a neighbourhood, within the
wedge, of each of its points. -/
theorem isWedgeDomain_iff_mem_nhdsWithin : IsWedgeDomain t₀ W φ D ↔
    D ⊆ characteristicWedge t₀ W φ ∧ ∀ p ∈ D, D ∈ 𝓝[characteristicWedge t₀ W φ] p :=
  exists_isOpen_eq_inter_iff

namespace IsWedgeDomain

/-- The intersection of a wedge domain with an open set is a wedge domain. -/
theorem inter_isOpen (hD : IsWedgeDomain t₀ W φ D) (hV : IsOpen V) :
    IsWedgeDomain t₀ W φ (D ∩ V) :=
  exists_isOpen_inter_eq_inter_of_isOpen hD hV

/-- The intersection of two wedge domains is a wedge domain. -/
theorem inter (hD : IsWedgeDomain t₀ W φ D) (hD' : IsWedgeDomain t₀ W φ D') :
    IsWedgeDomain t₀ W φ (D ∩ D') :=
  exists_isOpen_inter_eq_inter hD hD'

/-- A union of wedge domains is a wedge domain. -/
theorem iUnion {ι : Sort*} {D : ι → Set (ℝ × E)} (hD : ∀ i, IsWedgeDomain t₀ W φ (D i)) :
    IsWedgeDomain t₀ W φ (⋃ i, D i) :=
  exists_isOpen_iUnion_eq_inter hD

/-- The union of a set of wedge domains is a wedge domain. -/
theorem sUnion {𝒟 : Set (Set (ℝ × E))} (h : ∀ D ∈ 𝒟, IsWedgeDomain t₀ W φ D) :
    IsWedgeDomain t₀ W φ (⋃₀ 𝒟) := by
  rw [sUnion_eq_iUnion]
  exact .iUnion fun D ↦ h D D.property

/-- The union of two wedge domains is a wedge domain. -/
theorem union (hD : IsWedgeDomain t₀ W φ D) (hD' : IsWedgeDomain t₀ W φ D') :
    IsWedgeDomain t₀ W φ (D ∪ D') := by
  rw [union_eq_iUnion]
  exact .iUnion fun b ↦ by cases b <;> assumption

/-- **Restriction of the region.** The part of a wedge domain in an open set `V` is a wedge domain
for the smaller region `W ∩ V`, although the wedge of `W ∩ V` is larger than that of `W`. -/
theorem inter_region (hD : IsWedgeDomain t₀ W φ D) (hV : IsOpen V) :
    IsWedgeDomain t₀ (W ∩ V) φ (D ∩ V) := by
  obtain ⟨V', hV', rfl⟩ := hD
  refine ⟨V' ∩ V, hV'.inter hV, ?_⟩
  ext p
  simp only [mem_inter_iff, mem_characteristicWedge]
  tauto

/-- If `W` is open and `φ` is continuous on `W`, then a wedge domain is locally closed in
spacetime. -/
theorem isLocallyClosed (hD : IsWedgeDomain t₀ W φ D) (hW : IsOpen W) (hφ : ContinuousOn φ W) :
    IsLocallyClosed D := by
  obtain ⟨V, hV, rfl⟩ := hD
  exact ⟨V, _, hV, isClosed_characteristicWedge hW hφ, rfl⟩

/-- If `W` is open and `φ` is continuous on `W`, then a wedge domain is a neighbourhood in spacetime
of its points `p` after the time `t₀` which lie in `W` and have `φ p > 0`. -/
theorem mem_nhds_of_pos (hD : IsWedgeDomain t₀ W φ D) (hW : IsOpen W) (hφ : ContinuousOn φ W)
    (hp : p ∈ D) (hpW : p ∈ W) (ht : t₀ < p.1) (hpos : 0 < φ p) : D ∈ 𝓝 p := by
  obtain ⟨V, hV, rfl⟩ := hD
  filter_upwards [hV.mem_nhds hp.1, continuous_fst.continuousAt.eventually_const_lt ht,
    (hφ.continuousAt (hW.mem_nhds hpW)).eventually_const_lt hpos] with q h₁ h₂ h₃
  exact ⟨h₁, mem_characteristicWedge.2 ⟨h₂.le, fun _ ↦ h₃.le⟩⟩

end IsWedgeDomain

/-! ### The characteristic boundary of a wedge domain -/

/-- The characteristic boundary of a wedge domain `D`: the part of its frontier after the time `t₀`
(`TauCeti.CompressibleEuler.characteristicBoundary`) which is not on the hypersurface
`C = {φ = 0}` carrying the data. -/
def wedgeCharacteristicBoundary (t₀ : ℝ) (W : Set (ℝ × E)) (φ : ℝ × E → ℝ) (D : Set (ℝ × E)) :
    Set (ℝ × E) :=
  characteristicBoundary t₀ D \ characteristicHypersurface t₀ W φ

/-- The characteristic boundary of a wedge domain is its characteristic boundary as a subset of the
half-space, without the hypersurface carrying the data. -/
theorem wedgeCharacteristicBoundary_eq_sdiff : wedgeCharacteristicBoundary t₀ W φ D =
    characteristicBoundary t₀ D \ characteristicHypersurface t₀ W φ := (rfl)

/-- Membership in the characteristic boundary of a wedge domain. -/
@[simp]
theorem mem_wedgeCharacteristicBoundary : p ∈ wedgeCharacteristicBoundary t₀ W φ D ↔
    (p ∈ frontier D ∧ t₀ < p.1) ∧ p ∉ characteristicHypersurface t₀ W φ := by
  rw [wedgeCharacteristicBoundary_eq_sdiff, Set.mem_sdiff, mem_characteristicBoundary]

/-- For the empty region there is no hypersurface, and the characteristic boundary is that of
half-space domains. -/
@[simp]
theorem wedgeCharacteristicBoundary_empty_region :
    wedgeCharacteristicBoundary t₀ ∅ φ D = characteristicBoundary t₀ D := by
  ext p
  simp

/-- If `W` is open and `φ` is continuous on `W`, then a wedge domain does not meet its
characteristic boundary inside `W`. -/
theorem IsWedgeDomain.notMem_wedgeCharacteristicBoundary (hD : IsWedgeDomain t₀ W φ D)
    (hW : IsOpen W) (hφ : ContinuousOn φ W) (hp : p ∈ D) (hpW : p ∈ W) :
    p ∉ wedgeCharacteristicBoundary t₀ W φ D := by
  rw [mem_wedgeCharacteristicBoundary]
  rintro ⟨⟨hfr, ht⟩, hC⟩
  have hne : φ p ≠ 0 := fun h ↦ hC (mem_characteristicHypersurface.2 ⟨hpW, le_of_lt ht, h⟩)
  have hpos : 0 < φ p := ((mem_characteristicWedge.1 (hD.subset hp)).2 hpW).lt_of_ne hne.symm
  exact hfr.2 (mem_interior_iff_mem_nhds.2 (hD.mem_nhds_of_pos hW hφ hp hpW ht hpos))

/-- If the region is the whole spacetime and `φ` is continuous, then the wedge itself has empty
characteristic boundary. -/
theorem wedgeCharacteristicBoundary_characteristicWedge_univ (hφ : Continuous φ) :
    wedgeCharacteristicBoundary t₀ univ φ (characteristicWedge t₀ univ φ) = ∅ :=
  eq_empty_of_forall_notMem fun p hp ↦
    (isWedgeDomain_characteristicWedge t₀ univ φ).notMem_wedgeCharacteristicBoundary isOpen_univ
      hφ.continuousOn
      ((isClosed_characteristicWedge isOpen_univ hφ.continuousOn).frontier_subset
        (mem_wedgeCharacteristicBoundary.1 hp).1.1)
      (mem_univ p) hp

end Topology

/-! ### Unique differentiability -/

section UniqueDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ : ℝ} {W D : Set (ℝ × E)}
  {φ : ℝ × E → ℝ} {p : ℝ × E}

/-- A wedge domain is uniquely differentiable at each of its points `p` in the region, if `φ` is
differentiable at `p` and the spatial part of `dφ` does not vanish at `p` in case `φ p = 0`. The
point may lie on the hypersurface `{φ = 0}`, on the initial slice, or on both. -/
theorem IsWedgeDomain.uniqueDiffWithinAt (hD : IsWedgeDomain t₀ W φ D)
    (hφ : DifferentiableAt ℝ φ p) (hp : p ∈ D) (hpW : p ∈ W)
    (hd : φ p = 0 → (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) :
    UniqueDiffWithinAt ℝ D p := by
  obtain ⟨V, hV, rfl⟩ := hD
  obtain ⟨hpt, hpφ⟩ := mem_characteristicWedge.1 hp.2
  replace hpφ := hpφ hpW
  rcases hpφ.eq_or_lt with h₀ | hpos
  · -- At a point with `φ = 0`, the directions with `0 < dt` and `0 < dφ` point into the wedge.
    obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero (hd h₀.symm)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hu
    refine (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).uniqueDiffWithinAt_of_eventually_lt_of_lt
      hφ.hasFDerivAt ⟨(1, 0) + ((1 - fderiv ℝ φ p (1, 0)) * (fderiv ℝ φ p (0, u))⁻¹) • (0, u),
        by simp, ?_⟩ ?_
    · rw [map_add, map_smul, smul_eq_mul, inv_mul_cancel_right₀ hu, add_sub_cancel]
      exact one_pos
    · filter_upwards [hV.mem_nhds hp.1] with q hq ht hlt
      exact ⟨hq, mem_characteristicWedge.2 ⟨hpt.trans ht.le, fun _ ↦ hpφ.trans hlt.le⟩⟩
  · -- At a point with `φ > 0`, the wedge domain agrees with a half-space domain.
    refine (((hV.isHalfSpaceDomain_inter t₀).uniqueDiffOn p
      ⟨hp.1, hpt, mem_univ _⟩).inter (hφ.continuousAt.eventually_const_lt hpos)).mono ?_
    rintro q ⟨⟨hqV, hqt, -⟩, hq⟩
    exact ⟨hqV, mem_characteristicWedge.2 ⟨hqt, fun _ ↦ le_of_lt hq⟩⟩

/-- **Wedge domains in the region are uniquely differentiable**, if `φ` is differentiable on the
region and the spatial part of `dφ` does not vanish on the hypersurface `{φ = 0}`. -/
theorem IsWedgeDomain.uniqueDiffOn (hD : IsWedgeDomain t₀ W φ D) (hDW : D ⊆ W)
    (hφ : ∀ p ∈ W, DifferentiableAt ℝ φ p)
    (hd : ∀ p ∈ characteristicHypersurface t₀ W φ,
      (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0) : UniqueDiffOn ℝ D :=
  fun p hp ↦ hD.uniqueDiffWithinAt (hφ p (hDW hp)) hp (hDW hp) fun h ↦
    hd p (mem_characteristicHypersurface.2 ⟨hDW hp, (hD.subset_Ici_prod hp).1, h⟩)

end UniqueDiff

end TauCeti.CompressibleEuler
