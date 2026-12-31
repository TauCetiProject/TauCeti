/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Multiplicity
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Disc
import TauCeti.Geometry.Manifold.Transversality.HausdorffMeasure

/-!
# The weighted decomposition of a positive cohomology assignment

Let `A` be a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) to a closed
subset `Z` of an almost complex manifold `(Y, J)`. In Taubes's reconstruction of a pseudoholomorphic
curve from the large-parameter limits of Seiberg–Witten solutions, `Z` is the support of the
limiting curve and the charges of `A` are its intersection numbers with discs, counted with
multiplicities. This file shows that `A` is determined by its charges on small discs through the
points of `Z` off a set `S` of locally zero measure in codimension two. It also shows that when `Y`
has dimension four and `Z` is a finite union of closed sets `Zs i`, each connected off `S` and
meeting the others only in `S`, and `B i` are given assignments to the `Zs i`, each counting `Zs i`
once off `S`, then `A` is `∑ i, m i • B i` with one positive integer multiplicity `m i` for each of
them.

**Discs in general position.** Let `Z` have locally finite Hausdorff measure in codimension two,
that is, locally finite `μH[dim Y - 2]` in the charts at its points; on a four-manifold this is
locally finite area. A disc `σ` with compact `σ⁻¹(Z)` can meet `Z` in a complicated set, but it is
homotopic, without `Z` crossing the boundary, to a disc `τ` meeting `Z` in finitely many points
(`ContinuousOn.exists_contMDiff_homotopy_finite_inter_preimage`). Moreover `τ` can be chosen to miss
any prescribed set `S` of locally zero measure in codimension two, such as a discrete set of
singular points of `Z`. So the charge of `σ` is the sum of the local charges of `τ`, for every `A`
at once (`TauCeti.PositiveCohomologyAssignment.exists_forall_charge_eq_sum_localCharge`).

**Uniqueness.** Hence two assignments to `Z` are equal as soon as they have the same local charges
at the centres of the discs meeting `Z` only at their centre, in a point off `S`
(`TauCeti.PositiveCohomologyAssignment.ext_of_localCharge_eq`). In particular equality is local on
`Z` off `S`: it suffices that every point of `Z` off `S` has a neighbourhood on whose discs the two
assignments agree (`TauCeti.PositiveCohomologyAssignment.ext_of_forall_exists_mem_nhds`), or that
they have the same restrictions to the members of an open cover
(`TauCeti.PositiveCohomologyAssignment.ext_of_restrictOpen_eq`).

**Multiplicities.** A **sheet chart** of `Z` (`TauCeti.IsSheetChart`) is a chart
`e : B(p₀, δ) × B(0, ε) → Y` in which `Z` is the core `B(p₀, δ) × {0}`. On discs in its target every
assignment to `Z` is an integer multiple of any assignment `B` with charge `1` on the normal disc
`w ↦ e (p₀, ε w)` (`TauCeti.IsSheetChart.exists_forall_charge_eq_mul`); such a `B`
**counts `Z` once** (`TauCeti.PositiveCohomologyAssignment.CountsOnceAt`), as the intersection
numbers with a curve do at its smooth points. Where the closed sets `Zs i` do not meet, assignments
`B i` counting each `Zs i` once sum to an assignment counting the union once
(`TauCeti.PositiveCohomologyAssignment.CountsOnceAt.sum`). The multiple is unique and locally
constant, hence constant along a connected set of such points, and it is positive because both
assignments are positive on a small pseudoholomorphic disc through a point of `Z`. With
uniqueness, when `Y` has dimension four:

* if `Z` is connected off `S` and `B` counts it once there, then `A = m • B` for a positive integer
  `m` (`TauCeti.PositiveCohomologyAssignment.exists_eq_smul_of_isPreconnected`);
* if `Z = ⋃ i, Zs i` is a finite union of closed sets, each connected off `S` and meeting the others
  only in `S`, and each `B i` is an assignment to `Zs i` counting it once off `S`, then
  `A = ∑ i, m i • B i` for positive integers `m i`
  (`TauCeti.PositiveCohomologyAssignment.exists_eq_sum_smul`).

The multiplicities are determined by `A`: the multiples `m • B` are distinct when `B` counts `Z`
once at some point (`TauCeti.PositiveCohomologyAssignment.CountsOnceAt.smul_left_injective`), and
the sums `∑ i, m i • B i` are distinct when each `B i` counts `Zs i` once at some point in no other
`Zs j` (`TauCeti.PositiveCohomologyAssignment.sum_smul_left_injective`).

The sets `Zs i` are meant to be the irreducible components of a pseudoholomorphic curve, the `B i`
the intersection numbers with them, and `S` the discrete set of singular points and of intersections
of components. That the support of `A` is such a curve is not proved here: the sets, the charts and
the assignments `B i` are hypotheses.

## Main definitions

* `TauCeti.PositiveCohomologyAssignment.CountsOnceAt P B y`: `B` has charge `1` on the normal disc
  of a sheet chart of `Z` about `y`; it is characterized by
  `TauCeti.PositiveCohomologyAssignment.countsOnceAt_iff` and introduced by
  `TauCeti.IsSheetChart.countsOnceAt`.

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_forall_charge_eq_sum_localCharge`: charges are
  computed on discs in general position.
* `TauCeti.PositiveCohomologyAssignment.ext_of_localCharge_eq`,
  `TauCeti.PositiveCohomologyAssignment.ext_of_forall_exists_mem_nhds`,
  `TauCeti.PositiveCohomologyAssignment.ext_of_restrictOpen_eq`: an assignment is determined by its
  local charges, and by its restrictions to an open cover, off a set of measure zero.
* `TauCeti.PositiveCohomologyAssignment.CountsOnceAt.sum`: assignments counting disjoint closed
  sets once sum to an assignment counting their union once.
* `TauCeti.PositiveCohomologyAssignment.exists_eq_smul_of_isPreconnected`,
  `TauCeti.PositiveCohomologyAssignment.exists_eq_sum_smul`: an assignment is a sum of positive
  multiples of assignments counting the components of its support once.
* `TauCeti.PositiveCohomologyAssignment.CountsOnceAt.smul_left_injective`,
  `TauCeti.PositiveCohomologyAssignment.sum_smul_left_injective`: the multiplicities are unique.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Metric Module Set Topology
open Complex.UnitDisc TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc ContDiff Manifold

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

namespace PositiveCohomologyAssignment

/-! ### Discs in general position -/

section Generic

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space Y]
  [BoundarylessManifold I Y] {Z S : Set Y}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [T2Space Y]
  [BoundarylessManifold I Y] [IsManifold I ∞ Y] [ChartedSpace H Y] in
/-- Let `Ψ` be a homotopy of closed discs of radius `ρ < 1` whose boundary circles miss a closed set
`Z`. Read on the open disc through `z ↦ ρ z`, it has compact total preimage of `Z`. -/
private theorem isCompact_preimage_comp_subdisc (hZc : IsClosed Z) {ρ : ℝ}
    {hc : ‖(0 : ℂ)‖ + ρ ≤ 1} {hρ : 0 < ρ} (Ψ : C(unitInterval × closedBall (0 : ℂ) ρ, Y))
    (hΨ : ∀ t (z : closedBall (0 : ℂ) ρ), ‖(z : ℂ)‖ = ρ → Ψ (t, z) ∉ Z)
    {F : unitInterval × 𝔻 → Y} {κ : 𝔻 → closedBall (0 : ℂ) ρ}
    (hκ : ∀ z, (κ z : ℂ) = subdisc 0 ρ hc hρ z) (hF : ∀ t z, F (t, z) = Ψ (t, κ z)) :
    IsCompact (F ⁻¹' Z) := by
  have hind : IsInducing κ := by
    refine (IsInducing.subtypeVal.of_comp_iff).1 ?_
    convert (isOpenEmbedding_coe_comp_subdisc (hc := hc) (hr := hρ)).isInducing using 1
    exact funext hκ
  have hFΨ : F ⁻¹' Z = Prod.map id κ ⁻¹' (Ψ ⁻¹' Z) := by
    ext ⟨t, z⟩
    simp [hF]
  rw [hFΨ]
  refine ((IsInducing.id.prodMap hind).isCompact_preimage_iff fun ⟨t, w⟩ hw ↦ ?_).2
    (hZc.preimage Ψ.continuous).isCompact
  have hwρ : ‖(w : ℂ)‖ < ρ :=
    (mem_closedBall_zero_iff.1 w.property).lt_of_ne fun h ↦ hΨ t w h hw
  have hρ1 : ρ ≤ 1 := by simpa using hc
  obtain ⟨v, hv⟩ : ∃ v : 𝔻, (v : ℂ) = w :=
    ⟨Complex.UnitDisc.mk w (hwρ.trans_le hρ1), Complex.UnitDisc.coe_mk _ _⟩
  obtain ⟨z, hz⟩ := (mem_range_subdisc (hc := hc) (hr := hρ) (w := v)).2
    (by rwa [hv, mem_ball_zero_iff])
  exact ⟨(t, z), Prod.ext rfl (Subtype.ext (by rw [Prod.map_snd, hκ, hz, hv]))⟩

/-- **Charges are computed on discs in general position.** Let `Y` be a Hausdorff manifold without
boundary points, let `Z ⊆ Y` be closed of locally finite measure in
codimension two, and let `S ⊆ Y` be a set of locally zero measure in codimension two, both read in
the charts at their points. For every disc `σ` with compact preimage of `Z` there is a disc `τ`
which meets `Z` in a finite set `s` and misses `S`, such that every positive cohomology assignment
to `Z` gives `σ` the sum of its local charges of `τ` over `s`. -/
theorem exists_forall_charge_eq_sum_localCharge (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[(finrank ℝ E : ℝ) - 2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    (hS : ∀ y ∈ S, ∃ U ∈ 𝓝 y, μH[(finrank ℝ E : ℝ) - 2] (extChartAt I y '' (S ∩ U)) = 0)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    ∃ (τ : C(𝔻, Y)) (s : Finset 𝔻), (∀ z, τ z ∈ Z ↔ z ∈ s) ∧ (∀ z, τ z ∉ S) ∧
      ∀ (J : SmoothAlmostComplexStructure I Y) (A : PositiveCohomologyAssignment J Z),
        A.charge σ h = ∑ z ∈ s, A.localCharge τ z := by
  -- `σ` is continuous on a closed disc of radius `ρ < 1` whose interior contains `σ⁻¹(Z)`.
  obtain ⟨ρ₀, ρ, hρ₀, hρ₀ρ, hρ1, hK⟩ := exists_forall_norm_lt_of_isCompact h
  have hρ : 0 < ρ := hρ₀.trans_lt hρ₀ρ
  have hc : ‖(0 : ℂ)‖ + ρ ≤ 1 := by simpa using hρ1.le
  set u : ℂ → Y := Function.extend ((↑) : 𝔻 → ℂ) σ fun _ ↦ σ 0
  have hu (z : 𝔻) : u z = σ z := coe_injective.extend_apply σ _ z
  have hucont : ContinuousOn u (closedBall 0 ρ) := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).trans_lt hρ1
    lift z to 𝔻 using hz1
    refine (isOpenEmbedding_coe.continuousAt_iff.1 ?_).continuousWithinAt
    exact (funext hu : u ∘ ((↑) : 𝔻 → ℂ) = σ) ▸ σ.continuous.continuousAt
  have huZ : ∀ z ∈ sphere (0 : ℂ) ρ, u z ∉ Z := fun z hz huz ↦ by
    have hzρ := mem_sphere_zero_iff_norm.1 hz
    lift z to 𝔻 using hzρ ▸ hρ1
    exact (hzρ ▸ hK z (by rwa [mem_preimage, ← hu])).not_gt hρ₀ρ
  obtain ⟨g, -, hfin, hgS, Ψ, hΨ0, hΨ1, hΨZ⟩ :=
    hucont.exists_contMDiff_homotopy_finite_inter_preimage (I := I) (S := S) hρ.le hZc huZ
      (by simpa using hZ) (by simpa using hS)
  -- Rescale the closed disc of radius `ρ` to the unit disc.
  set e := subdisc 0 ρ hc hρ
  have he (z : 𝔻) : (e z : ℂ) ∈ closedBall (0 : ℂ) ρ :=
    ball_subset_closedBall (mem_range_subdisc.1 ⟨z, rfl⟩)
  let κ : C(𝔻, closedBall (0 : ℂ) ρ) :=
    ⟨fun z ↦ ⟨e z, he z⟩, (continuous_coe.comp e.continuous).subtype_mk _⟩
  let τ : C(𝔻, Y) := ⟨fun z ↦ g (e z), g.continuous.comp (continuous_coe.comp e.continuous)⟩
  let F : (σ.comp e).Homotopy τ :=
    { toFun := fun p ↦ Ψ (p.1, κ p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ (hΨ0 (κ z)).trans (hu (e z))
      map_one_left := fun z ↦ hΨ1 (κ z) }
  have hτ : (τ ⁻¹' Z).Finite :=
    (hfin.preimage (isOpenEmbedding_coe_comp_subdisc (hc := hc) (hr := hρ)).injective.injOn).subset
      fun z hz ↦ ⟨he z, hz⟩
  have hs (z : 𝔻) : τ z ∈ Z ↔ z ∈ hτ.toFinset := by simp
  have h' : IsCompact ((σ.comp e) ⁻¹' Z) :=
    isCompact_subdisc_preimage h fun z hz ↦ by simpa using ((hK z hz).trans hρ₀ρ).ne
  refine ⟨τ, hτ.toFinset, hs, fun z ↦ hgS _ (he z), fun J A ↦ ?_⟩
  rw [A.charge_eq_charge_comp_subdisc h hc hρ
      (fun z hz ↦ mem_ball_zero_iff.2 ((hK z hz).trans hρ₀ρ)) h',
    A.charge_eq_of_homotopy F (isCompact_preimage_comp_subdisc hZc Ψ hΨZ (fun _ ↦ rfl)
      fun _ _ ↦ rfl) h' hτ.isCompact, A.charge_eq_sum_localCharge hτ.isCompact _ hs]

end Generic

/-! ### Uniqueness -/

section Uniqueness

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space Y]
  [BoundarylessManifold I Y] {Z S : Set Y} {J : SmoothAlmostComplexStructure I Y}
  {A B : PositiveCohomologyAssignment J Z}

/-- **A positive cohomology assignment is determined by its local charges.** Let `Y` be a Hausdorff
almost complex manifold without boundary points, let `Z ⊆ Y` be closed of locally finite measure in
codimension two, and let `S ⊆ Y` have locally zero measure in codimension two. If `A` and `B` have
the same local charge at the centre of every disc which meets `Z` only at its centre, in a point off
`S`, then `A = B`. -/
theorem ext_of_localCharge_eq (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[(finrank ℝ E : ℝ) - 2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    (hS : ∀ y ∈ S, ∃ U ∈ 𝓝 y, μH[(finrank ℝ E : ℝ) - 2] (extChartAt I y '' (S ∩ U)) = 0)
    (h : ∀ (σ : C(𝔻, Y)), σ ⁻¹' Z = {0} → σ 0 ∉ S → A.localCharge σ 0 = B.localCharge σ 0) :
    A = B := by
  refine ext fun σ hσ ↦ ?_
  obtain ⟨τ, s, hs, hτS, hτ⟩ := exists_forall_charge_eq_sum_localCharge hZc hZ hS σ hσ
  rw [hτ J A, hτ J B]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  -- Replace `τ` by a small disc about `z`, which meets `Z` only at its centre.
  obtain ⟨R, hR, hisoR⟩ := z.exists_pos_forall_mem_ball_eq s
  obtain ⟨τ', hτ', hτ'0, -, hiso, hloc⟩ := exists_forall_localCharge_eq_charge (I := I) hR
    (fun w hw ↦ hisoR w ((hs w).1 hw)) univ_mem
  have hs' (w : 𝔻) : τ' w ∈ Z ↔ w ∈ ({0} : Finset 𝔻) := by
    rw [Finset.mem_singleton]
    exact ⟨hiso w, fun hw ↦ hw ▸ hτ'0 ▸ (hs z).2 hz⟩
  rw [hloc J A, hloc J B, A.charge_eq_sum_localCharge hτ' _ hs',
    B.charge_eq_sum_localCharge hτ' _ hs', Finset.sum_singleton, Finset.sum_singleton]
  exact h τ' (Set.ext fun w ↦ by simp [hs']) (hτ'0 ▸ hτS z)

/-- **A positive cohomology assignment is determined by its charges on small discs.** Let `Y` be a
Hausdorff almost complex manifold without boundary points, let `Z ⊆ Y` be closed of locally finite
measure in codimension two, and let `S ⊆ Y` have locally zero measure in codimension two. If every
point of `Z` off `S` has a neighbourhood `O` such that `A` and `B` give the same charge to every
disc in `O` with compact preimage of `Z`, then `A = B`. -/
theorem ext_of_forall_exists_mem_nhds (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[(finrank ℝ E : ℝ) - 2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    (hS : ∀ y ∈ S, ∃ U ∈ 𝓝 y, μH[(finrank ℝ E : ℝ) - 2] (extChartAt I y '' (S ∩ U)) = 0)
    (h : ∀ y ∈ Z \ S, ∃ O ∈ 𝓝 y, ∀ (σ : C(𝔻, Y)) (hσ : IsCompact (σ ⁻¹' Z)), range σ ⊆ O →
      A.charge σ hσ = B.charge σ hσ) :
    A = B := by
  refine ext_of_localCharge_eq hZc hZ hS fun σ hσ hσS ↦ ?_
  have hs (z : 𝔻) : σ z ∈ Z ↔ z ∈ ({0} : Finset 𝔻) := by simpa using Set.ext_iff.1 hσ z
  obtain ⟨O, hO, hAB⟩ := h (σ 0) ⟨(hs 0).2 (by simp), hσS⟩
  obtain ⟨τ, hτ, -, hτO, -, hloc⟩ := exists_forall_localCharge_eq_charge (I := I) one_pos
    (fun w hw _ ↦ by simpa using (hs w).1 hw) hO
  rw [hloc J A, hloc J B, hAB τ hτ hτO]

/-- **Positive cohomology assignments are determined locally.** Let `Y` be a Hausdorff almost
complex manifold without boundary points, let `Z ⊆ Y` be closed of locally finite measure in
codimension two, and let `S ⊆ Y` have locally zero measure in codimension two. If `A` and `B` have
the same restrictions to the members of a family of open sets covering `Z` off `S`, then `A = B`. -/
theorem ext_of_restrictOpen_eq (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[(finrank ℝ E : ℝ) - 2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    (hS : ∀ y ∈ S, ∃ U ∈ 𝓝 y, μH[(finrank ℝ E : ℝ) - 2] (extChartAt I y '' (S ∩ U)) = 0)
    {ι : Type*} (U : ι → TopologicalSpace.Opens Y) (hU : Z \ S ⊆ ⋃ i, (U i : Set Y))
    (h : ∀ i, A.restrictOpen (U i) = B.restrictOpen (U i)) : A = B := by
  refine ext_of_forall_exists_mem_nhds hZc hZ hS fun y hy ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hy)
  refine ⟨U i, (U i).isOpen.mem_nhds hi, fun σ hσ hσU ↦ ?_⟩
  let σ' : C(𝔻, U i) := ⟨fun z ↦ ⟨σ z, hσU ⟨z, rfl⟩⟩, σ.continuous.subtype_mk _⟩
  have hσ' : IsCompact (σ' ⁻¹' ((Subtype.val : U i → Y) ⁻¹' Z)) := by rwa [← preimage_comp]
  rw [← A.charge_restrictOpen (U i) (σ' := σ') (fun _ ↦ rfl) hσ' hσ, h i,
    B.charge_restrictOpen (U i) (fun _ ↦ rfl) hσ' hσ]

end Uniqueness

/-! ### Multiplicities along a connected sheet -/

section Multiplicity

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : SmoothAlmostComplexStructure I Y} {Z R : Set Y}

/-- `B` **counts `Z` once** at `y` if `y` lies in the target of a sheet chart of `Z`, with base in
`P`, on whose normal disc `B` has charge `1`. This is the property of the intersection numbers with
a curve at its smooth points, for charts whose normal discs cross the curve positively. -/
def CountsOnceAt (P : Type*) [NormedAddCommGroup P] (B : PositiveCohomologyAssignment J Z)
    (y : Y) : Prop :=
  ∃ (e : OpenPartialHomeomorph (P × ℂ) Y) (p₀ : P) (δ ε : ℝ) (h : IsSheetChart e Z p₀ δ ε),
    y ∈ e.target ∧ B.charge h.normalDisc h.isCompact_preimage_normalDisc = 1

omit [NormedSpace ℝ P] in
/-- `B` counts `Z` once at `y` exactly when `y` lies in the target of a sheet chart of `Z`, with
base in `P`, on whose normal disc `B` has charge `1`. -/
theorem countsOnceAt_iff {B : PositiveCohomologyAssignment J Z} {y : Y} :
    B.CountsOnceAt P y ↔
      ∃ (e : OpenPartialHomeomorph (P × ℂ) Y) (p₀ : P) (δ ε : ℝ) (h : IsSheetChart e Z p₀ δ ε),
        y ∈ e.target ∧ B.charge h.normalDisc h.isCompact_preimage_normalDisc = 1 :=
  Iff.rfl

omit [NormedSpace ℝ P] in
/-- A point in the target of a sheet chart of `Z` on whose normal disc `B` has charge `1` is a point
where `B` counts `Z` once. -/
theorem _root_.TauCeti.IsSheetChart.countsOnceAt {e : OpenPartialHomeomorph (P × ℂ) Y} {p₀ : P}
    {δ ε : ℝ} (h : IsSheetChart e Z p₀ δ ε) {B : PositiveCohomologyAssignment J Z} {y : Y}
    (hy : y ∈ e.target) (hB : B.charge h.normalDisc h.isCompact_preimage_normalDisc = 1) :
    B.CountsOnceAt P y :=
  ⟨e, p₀, δ, ε, h, hy, hB⟩

/-- **Counting a union once.** If `B i` counts `Zs i` once at a point `y` of `Zs i` that lies in
no other `Zs j`, then the sum of the `B j` counts the union of the `Zs j` once at `y`. -/
theorem CountsOnceAt.sum {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    {B : ∀ i, PositiveCohomologyAssignment J (Zs i)} (hZc : ∀ i, IsClosed (Zs i)) {i : ι} {y : Y}
    (hB : (B i).CountsOnceAt P y) (hy : y ∈ Zs i) (hyj : ∀ j ≠ i, y ∉ Zs j) :
    (sum B hZc).CountsOnceAt P y := by
  obtain ⟨e, p₀, δ, ε, h, hye, hB1⟩ := hB
  -- Shrink the chart so that its target misses the other `Zs j`.
  have hO : {x | ∀ j ≠ i, x ∉ Zs j} ∈ 𝓝 y := eventually_all.2 fun j ↦
    eventually_imp_distrib_left.2 fun hj ↦ (hZc j).isOpen_compl.mem_nhds (hyj j hj)
  obtain ⟨e', p, δ', ε', h', hye', hO', hch⟩ := h.exists_target_subset (J := J) hye hy hO
  have hZ (x : Y) (hx : x ∈ e'.target) : x ∈ ⋃ j, Zs j ↔ x ∈ Zs i := by
    refine ⟨fun hxZ ↦ ?_, fun hxi ↦ mem_iUnion.2 ⟨i, hxi⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxZ
    obtain rfl : j = i := of_not_not fun hji ↦ hO' hx j hji hj
    exact hj
  have h'' : IsSheetChart e' (⋃ j, Zs j) p δ' ε' :=
    { h' with
      isSliceChart := isSliceChart_iff.2 fun x hx ↦ (hZ x hx).trans (h'.isSliceChart.mem_iff hx) }
  refine ⟨e', p, δ', ε', h'', hye', ?_⟩
  rw [charge_sum, Finset.sum_eq_single i (fun j _ hj ↦ (B j).charge_eq_zero _ _ fun w hw ↦
    hO' (h''.normalDisc_mem_target w) j hj hw) (by simp)]
  exact ((B i).charge_congr (ContinuousMap.ext fun w ↦ by simp) _ _).trans
    ((hch (B i)).trans hB1)

/-- `A` has multiplicity `m` over `B` near `y`: every disc near `y` with compact preimage of `Z` has
`m` times the charge for `A` that it has for `B`. -/
private def MultAt (A B : PositiveCohomologyAssignment J Z) (m : ℤ) (y : Y) : Prop :=
  ∃ O ∈ 𝓝 y, ∀ (σ : C(𝔻, Y)) (hσ : IsCompact (σ ⁻¹' Z)), range σ ⊆ O →
    A.charge σ hσ = m * B.charge σ hσ

/-- Where `B` counts `Z` once, `A` has a multiplicity over `B`, the same at all nearby points. -/
private theorem CountsOnceAt.exists_eventually_multAt {B : PositiveCohomologyAssignment J Z} {y : Y}
    (hB : B.CountsOnceAt P y) (A : PositiveCohomologyAssignment J Z) :
    ∃ m, ∀ᶠ y' in 𝓝 y, MultAt A B m y' := by
  obtain ⟨e, p₀, δ, ε, h, hy, hB1⟩ := hB
  refine ⟨A.charge h.normalDisc h.isCompact_preimage_normalDisc, ?_⟩
  filter_upwards [e.open_target.mem_nhds hy] with y' hy'
  refine ⟨e.target, e.open_target.mem_nhds hy', fun σ hσ hσe ↦ ?_⟩
  obtain ⟨n, hn⟩ := h.exists_forall_charge_eq_mul (J := J) hσe hσ
  rw [hn A, hn B, hB1, mul_one, mul_comm]

/-- Where `B` counts `Z` once, the multiplicity of `A` over `B` is unique. -/
private theorem MultAt.unique {A B : PositiveCohomologyAssignment J Z} {y : Y} {m m' : ℤ}
    (hm : MultAt A B m y) (hm' : MultAt A B m' y) (hB : B.CountsOnceAt P y) (hy : y ∈ Z) :
    m = m' := by
  obtain ⟨O, hO, hAO⟩ := hm
  obtain ⟨O', hO', hAO'⟩ := hm'
  obtain ⟨e, p₀, δ, ε, h, hye, hB1⟩ := hB
  obtain ⟨e', p, δ', ε', h', -, hO'', hch⟩ :=
    h.exists_target_subset (J := J) hye hy (inter_mem hO hO')
  have hσO : range h'.normalDisc ⊆ O ∩ O' :=
    range_subset_iff.2 fun w ↦ hO'' (h'.normalDisc_mem_target w)
  have h₁ := hAO _ h'.isCompact_preimage_normalDisc (hσO.trans inter_subset_left)
  have h₂ := hAO' _ h'.isCompact_preimage_normalDisc (hσO.trans inter_subset_right)
  rw [hch B, hB1, mul_one] at h₁ h₂
  exact h₁.symm.trans h₂

/-- Near a point in no `Zs j` with `j ≠ i`, the sum of the `m j • B j` has multiplicity `m i` over
the sum of the `B j`. -/
private theorem multAt_sum_smul {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    {B : ∀ i, PositiveCohomologyAssignment J (Zs i)} (hZc : ∀ i, IsClosed (Zs i)) (m : ι → ℕ+)
    {i : ι} {y : Y} (hyj : ∀ j ≠ i, y ∉ Zs j) :
    MultAt (sum (fun j ↦ m j • B j) hZc) (sum B hZc) ((m i : ℕ) : ℤ) y := by
  have hO : ∀ᶠ y' in 𝓝 y, ∀ j ≠ i, y' ∉ Zs j := eventually_all.2 fun j ↦
    eventually_imp_distrib_left.2 fun hj ↦ (hZc j).isOpen_compl.mem_nhds (hyj j hj)
  refine ⟨_, hO, fun σ hσ hσO ↦ ?_⟩
  have hzero (j : ι) (hj : j ≠ i) (hσj : IsCompact (σ ⁻¹' Zs j)) : (B j).charge σ hσj = 0 :=
    (B j).charge_eq_zero σ hσj fun z ↦ hσO ⟨z, rfl⟩ j hj
  rw [charge_sum, charge_sum, Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [charge_smul, hzero j hj, mul_zero]) (by simp),
    Finset.sum_eq_single i (fun j _ hj ↦ hzero j hj _) (by simp), charge_smul]

omit [NormedSpace ℝ P] in
/-- **The multiplicity of a sheet is unique.** If `B` counts `Z` once at some point, then the
positive multiples `m • B` are distinct. -/
theorem CountsOnceAt.smul_left_injective {B : PositiveCohomologyAssignment J Z} {y : Y}
    (hB : B.CountsOnceAt P y) : Function.Injective fun m : ℕ+ ↦ m • B := fun m m' hm ↦ by
  obtain ⟨e, p₀, δ, ε, h, -, hB1⟩ := hB
  have := congrArg (fun A ↦ A.charge h.normalDisc h.isCompact_preimage_normalDisc) hm
  simpa [charge_smul, hB1] using this

/-- **The multiplicities of the components are unique.** If every `Zs i` has a point in no other
`Zs j` at which `B i` counts it once, then `∑ i, m i • B i` determines the positive integers
`m i`. -/
theorem sum_smul_left_injective {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    {B : ∀ i, PositiveCohomologyAssignment J (Zs i)} (hZc : ∀ i, IsClosed (Zs i))
    (hB : ∀ i, ∃ y ∈ Zs i, (∀ j ≠ i, y ∉ Zs j) ∧ (B i).CountsOnceAt P y) :
    Function.Injective fun m : ι → ℕ+ ↦ sum (fun i ↦ m i • B i) hZc := fun m m' hm ↦ by
  funext i
  obtain ⟨y, hy, hyj, hBy⟩ := hB i
  have hmi := multAt_sum_smul (B := B) hZc m hyj
  rw [show sum (fun i ↦ m i • B i) hZc = sum (fun i ↦ m' i • B i) hZc from hm] at hmi
  exact PNat.coe_injective (Int.ofNat_injective (hmi.unique
    (multAt_sum_smul hZc m' hyj) (hBy.sum hZc hy hyj) (mem_iUnion.2 ⟨i, hy⟩)))

/-- Along a preconnected subset of `Z` on which `B` counts `Z` once, `A` has one multiplicity. -/
private theorem exists_forall_multAt (A : PositiveCohomologyAssignment J Z)
    {B : PositiveCohomologyAssignment J Z} (hR : IsPreconnected R) (hRZ : R ⊆ Z)
    (hB : ∀ y ∈ R, B.CountsOnceAt P y) : ∃ m, ∀ y ∈ R, MultAt A B m y := by
  choose! m hm using fun y hy ↦ (hB y hy).exists_eventually_multAt A
  rcases R.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, by simp⟩
  have hcont : ContinuousOn m R := fun y hy ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hm y hy), self_mem_nhdsWithin] with y' hy' hy'R
    exact MultAt.unique hy' (hm y' hy'R).self_of_nhds (hB y' hy'R) (hRZ hy'R)
  exact ⟨m y₀, fun y hy ↦ hR.constant hcont hy hy₀ ▸ (hm y hy).self_of_nhds⟩

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]

/-- The multiplicity along a nonempty connected sheet is positive, since both assignments are
positive on a small pseudoholomorphic disc through a point of the sheet. -/
private theorem MultAt.pos {A B : PositiveCohomologyAssignment J Z} {m : ℤ} {y : Y}
    (hm : MultAt A B m y) (hy : y ∈ Z) (hE : finrank ℝ E = 4) (hZc : IsClosed Z)
    (hZ : ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) : 0 < m := by
  obtain ⟨O, hO, hAB⟩ := hm
  obtain ⟨U, hU, hUZ⟩ := hZ
  obtain ⟨σ, hσ0, hσU, hσ, -, u, hu, -, hhol, -⟩ :=
    A.exists_preimage_eq_singleton_of_mem hE.ge hZc hy (inter_mem hO hU) (ne_top_of_le_ne_top hUZ
      (measure_mono (image_mono (inter_subset_inter_right _ inter_subset_right))))
  have hσc : IsCompact (σ ⁻¹' Z) := hσ ▸ isCompact_singleton
  have hσy : σ 0 ∈ Z := hσ0 ▸ hy
  have hA := A.charge_pos_of_mem hσc u hu hhol hσy
  rw [hAB σ hσc (hσU.trans inter_subset_left)] at hA
  exact pos_of_mul_pos_left hA (B.charge_pos_of_mem hσc u hu hhol hσy).le

/-- Along a preconnected subset of `Z` on which `B` counts `Z` once, `A` has one positive
multiplicity over `B`. -/
private theorem exists_pnat_forall_multAt (A : PositiveCohomologyAssignment J Z)
    {B : PositiveCohomologyAssignment J Z} (hE : finrank ℝ E = 4) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) (hR : IsPreconnected R)
    (hRZ : R ⊆ Z) (hB : ∀ y ∈ R, B.CountsOnceAt P y) :
    ∃ m : ℕ+, ∀ y ∈ R, MultAt A B ((m : ℕ) : ℤ) y := by
  obtain ⟨m, hm⟩ := A.exists_forall_multAt hR hRZ hB
  rcases R.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨1, by simp⟩
  have hpos := (hm y₀ hy₀).pos (hRZ hy₀) hE hZc (hZ y₀ (hRZ hy₀))
  refine ⟨⟨m.toNat, by omega⟩, fun y hy ↦ ?_⟩
  rw [PNat.mk_coe, Int.toNat_of_nonneg hpos.le]
  exact hm y hy

variable [T2Space Y] {S : Set Y}

/-- **A set connected off `S` has one multiplicity.** Let `(Y, J)` be a Hausdorff almost complex
four-manifold without boundary, let `Z ⊆ Y` be closed of locally finite area in the charts at its
points, and let `S ⊆ Y` have locally zero area. Suppose that `Z` is connected off `S` and that the
assignment `B` counts `Z` once at every point of `Z` off `S`. Then every positive cohomology
assignment to `Z` is a positive integer multiple of `B`.

The intended application is to an irreducible pseudoholomorphic curve `Z` with singular set `S`. -/
theorem exists_eq_smul_of_isPreconnected (A : PositiveCohomologyAssignment J Z)
    {B : PositiveCohomologyAssignment J Z} (hE : finrank ℝ E = 4) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    (hS : ∀ y ∈ S, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (S ∩ U)) = 0)
    (hconn : IsPreconnected (Z \ S)) (hB : ∀ y ∈ Z \ S, B.CountsOnceAt P y) :
    ∃ m : ℕ+, A = m • B := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨m, hm⟩ := A.exists_pnat_forall_multAt hE hZc hZ hconn sdiff_subset hB
  have h2 : (finrank ℝ E : ℝ) - 2 = 2 := by rw [hE]; norm_num
  refine ⟨m, ext_of_forall_exists_mem_nhds hZc (by rwa [h2]) (by rwa [h2]) fun y hy ↦ ?_⟩
  obtain ⟨O, hO, hAO⟩ := hm y hy
  exact ⟨O, hO, fun σ hσ hσO ↦ by rw [hAO σ hσ hσO, charge_smul]⟩

/-- **Decomposition into components with multiplicities.** Let `(Y, J)` be a Hausdorff almost
complex four-manifold without boundary, and let `Z = ⋃ i, Zs i` be a finite union of closed sets, of
locally finite area in the charts at its points. Let `S ⊆ Y` have locally zero area, and suppose
that every `Zs i` is connected off `S` and meets the other `Zs j` only in `S`. Let `B i` be
assignments to the `Zs i`, each counting `Zs i` once at every point of `Zs i` off `S`. Then every
positive cohomology assignment to `Z` is `∑ i, m i • B i` for some positive integers `m i`. -/
theorem exists_eq_sum_smul {ι : Type*} [Fintype ι] {Zs : ι → Set Y}
    (A : PositiveCohomologyAssignment J (⋃ i, Zs i))
    {B : ∀ i, PositiveCohomologyAssignment J (Zs i)} (hE : finrank ℝ E = 4)
    (hZc : ∀ i, IsClosed (Zs i))
    (hZ : ∀ y ∈ ⋃ i, Zs i, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' ((⋃ i, Zs i) ∩ U)) ≠ ⊤)
    (hS : ∀ y ∈ S, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (S ∩ U)) = 0)
    (hinter : Pairwise fun i j ↦ Zs i ∩ Zs j ⊆ S) (hconn : ∀ i, IsPreconnected (Zs i \ S))
    (hB : ∀ i, ∀ y ∈ Zs i \ S, (B i).CountsOnceAt P y) :
    ∃ m : ι → ℕ+, A = sum (fun i ↦ m i • B i) hZc := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hc : IsClosed (⋃ i, Zs i) := isClosed_iUnion_of_finite hZc
  choose m hm using fun i ↦ A.exists_pnat_forall_multAt hE hc hZ (hconn i)
    (sdiff_subset.trans (subset_iUnion Zs i)) fun y hy ↦
      (hB i y hy).sum hZc hy.1 fun j hj hyj ↦ hy.2 (hinter hj ⟨hyj, hy.1⟩)
  have h2 : (finrank ℝ E : ℝ) - 2 = 2 := by rw [hE]; norm_num
  refine ⟨m, ext_of_forall_exists_mem_nhds hc (by rwa [h2]) (by rwa [h2]) fun y hy ↦ ?_⟩
  -- Near a point of `Zs i` off `S` only the `i`-th component is present.
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy.1
  obtain ⟨O, hO, hAO⟩ := hm i y ⟨hi, hy.2⟩
  obtain ⟨O', hO', hBO'⟩ := multAt_sum_smul (B := B) hZc m fun j hj hyj ↦
    hy.2 (hinter hj ⟨hyj, hi⟩)
  exact ⟨_, inter_mem hO hO', fun σ hσ hσO ↦ by
    rw [hAO σ hσ (hσO.trans inter_subset_left), hBO' σ hσ (hσO.trans inter_subset_right)]⟩

end Multiplicity

end PositiveCohomologyAssignment

end TauCeti
