/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FirstChernClass
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.Trivialization
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# The first Chern class of a line bundle along a zero-charge limit of its sections

Let `L → Y` be a complex line bundle and let `s k` be continuous sections of `L` along a filter `l`
which form a section zero-charge limit with support `Z` (`TauCeti.IsSectionZeroChargeLimit`): on
every compact set missing `Z` they eventually vanish nowhere, and the zero charges of discs
stabilize. For the framing sections `α` of Seiberg–Witten solutions at large parameter on a closed
symplectic four-manifold, `L` is the twisting line `E` of the `Spinᶜ` structure and `Z` is the limit
of the zero sets of the `α`, the support of the pseudoholomorphic cycle the limit charges
reconstruct. This file relates the first Chern class `c₁(L) ∈ H²(Y; ℤ)`
(`TauCeti.lineFirstChernClass`) to such a limit. Fix a set `S ⊇ Z` with compact complement, for
instance any open neighbourhood of `Z` in a compact `Y`.

* **Vacuum off `S`.** The sections eventually vanish nowhere off `S`
  (`TauCeti.IsSectionZeroChargeLimit.eventually_forall_ne_zero`, in
  `TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge`).
* **The first Chern class is supported near `Z`.** Hence `c₁(L)` is the image of a class of
  `H²(Y, Y ∖ S; ℤ)`, the relative Euler class `s_k^* U` of one of the sections, the pull-back of
  the Thom class `U` of `L`
  (`TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_mem_range_singularCohomologyπ`).
* **A limit with empty support forces the line to be trivial.** On a compact space, if `Z` is
  empty, the sections eventually vanish nowhere, so `L` has a linear trivialization over all of
  `Y` (`TauCeti.IsSectionZeroChargeLimit.exists_trivialization_baseSet_eq_univ`) and `c₁(L) = 0`
  (`TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_eq_zero`). Every class is kept, torsion
  included: if `c₁(L) ≠ 0`, for instance if it is a nonzero torsion class, the support of every
  such limit is nonempty
  (`TauCeti.IsSectionZeroChargeLimit.nonempty_of_lineFirstChernClass_ne_zero`), although every
  real characteristic number of `L` may vanish.
* **Limit charges are charges of lifts of `c₁(L)`.** Eventually along `l`, the zero charges of the
  section `s k` on all discs `σ` with compact `σ⁻¹(S)` are the charges
  (`TauCeti.relativeCharge`) of one class of `H²(Y, Y ∖ S; ℤ)` lifting `c₁(L)`, its relative Euler
  class
  (`TauCeti.IsSectionZeroChargeLimit.eventually_exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq`).
  So the limit zero charge of a disc is the charge of a lift of `c₁(L)` to `H²(Y, Y ∖ S; ℤ)`
  (`TauCeti.IsSectionZeroChargeLimit.exists_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq`):
  the integers from which the limiting cycle is reconstructed are pairings with a relative class
  of `c₁(L)` supported near that cycle.

Only the vacuum half of the definition of a zero-charge limit enters the first three items.

**Limits supported on framed cores.** Suppose now that `Y` is compact and Hausdorff and that `Z`
lies in the union of the cores `f i (S i)` of finitely many framed tubes `τ i : S i × ℂ → Y` with
compact path-connected cores and pairwise disjoint images, as it does for a limit curve whose
embedded components have trivial normal bundles, framed by tubular neighbourhoods. Then `c₁(L)` is
determined by the limit zero charges `mᵢ` of the normal discs of the tubes, the multiplicities of
the limit along the cores:

`c₁(L) = ∑ i, mᵢ • c_(τ i)^* θ`

(`TauCeti.IsSectionZeroChargeLimit.`
`lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_pontryaginThomCollapse`), for
the Thom classes `c_(τ i)^* θ` of the tubes; equivalently `[Y] ⌢ c₁(L) = ∑ i, mᵢ • (f i)_*[S i]`
for a fundamental class `[Y]`
(`TauCeti.IsSectionZeroChargeLimit.`
`exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul`),
and, when the `mᵢ` are natural numbers, `c₁(L) = c₁(𝒪(Σ mᵢ Cᵢ))` for the divisor line of the
cores
(`TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore`).
These identities hold in integral cohomology, torsion included. Eventually along `l`, a section
`s k` vanishes nowhere off the closed tubes of radius `1 / 4`, so its winding numbers around the
cores compute `c₁(L)`
(`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse_of_closedBall`),
and these winding numbers are the limit zero charges, its zeros on a normal disc lying in the
subdisc where the cut-off of the limit does not move it.

**Limits supported on the cores of tubes.** The normal bundles of the cores need not be trivial:
the limit curve may have components of nonzero self-intersection, such as exceptional spheres. Let
`Φ i` be finitely many tubes with path-connected cores on oriented plane bundles `N i`
(`TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.Tube`), with fibre gauges `ρ i` whose closed
disc bundles `Φ i {ρ i ≤ 1}` are closed, the image of each tube missing the closed disc bundles of
the others, and let `Z` lie in the union of the cores. Then

`c₁(L) = ∑ i, mᵢ • i_!(U_(N i))`

(`TauCeti.IsSectionZeroChargeLimit.`
`lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_tubeExtension`),
where `mᵢ` is the limit zero charge of a positively oriented normal disc of `Φ i` in a frame
carrying `{ρ i ≤ 1}` into the open unit disc, and `i_!(U_(N i))` is the tubular extension of the
Thom class of `N i`. Eventually along `l` a section `s k` vanishes nowhere off the open set
`⋃ i, Φ i {ρ i < 1}`, a neighbourhood of `Z` inside the closed disc bundles, so its winding numbers
compute `c₁(L)`
(`TauCeti.lineFirstChernClass_eq_sum_sectionZeroCharge_smul_tubeExtension_of_gaugeDiscBundle`). In
the frame, the points of the closed disc bundle lie in a subdisc of radius `r < 1`, and the zeros
of `s k` on the normal disc with them, so the winding numbers are the limit zero charges.

## Main results

* `TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_mem_range_singularCohomologyπ`: `c₁(L)`
  lifts to `H²(Y, Y ∖ S; ℤ)`.
* `TauCeti.IsSectionZeroChargeLimit.exists_trivialization_baseSet_eq_univ`,
  `TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_eq_zero`: with empty support on a compact
  space, `L` is trivial.
* `TauCeti.IsSectionZeroChargeLimit.exists_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq`:
  the limit zero charges are charges of lifts of `c₁(L)`.
* `TauCeti.IsSectionZeroChargeLimit.`
  `lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_pontryaginThomCollapse`,
  `TauCeti.IsSectionZeroChargeLimit.lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore`:
  for a limit supported on framed cores, `c₁(L) = ∑ i, mᵢ • c_(τ i)^* θ`, and
  `c₁(L) = c₁(𝒪(Σ mᵢ Cᵢ))` for natural multiplicities.
* `TauCeti.IsSectionZeroChargeLimit.`
  `lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_tubeExtension`: for a limit supported on
  the cores of tubes on oriented plane bundles, `c₁(L) = ∑ i, mᵢ • i_!(U_(N i))`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
-/

public section

open AlgebraicTopology Bundle CategoryTheory Filter Function MonoidalCategory Module Set
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc

namespace TauCeti

namespace IsSectionZeroChargeLimit

variable {ι : Type*} {l : Filter ι}

section

variable {Y : Type*} [TopologicalSpace Y]
  {L : Y → Type*} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)] [∀ y, TopologicalSpace (L y)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
  [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]
  {s : ι → ∀ y, L y} {hs : ∀ k, Continuous fun y ↦ TotalSpace.mk' ℂ y (s k y)}

/-- **A limit with empty support forces the line to be trivial.** On a compact space, if the
sections `s k` form a section zero-charge limit with empty support, then `L` has a linear
trivialization over the whole space: eventually the sections vanish nowhere. -/
theorem exists_trivialization_baseSet_eq_univ [CompactSpace Y] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) ∅) :
    ∃ e : Trivialization ℂ (π ℂ L), e.IsLinear ℂ ∧ e.baseSet = univ := by
  obtain ⟨k, hk⟩ := (h.eventually_forall_ne_zero_of_eq_empty rfl).exists
  exact VectorBundle.exists_trivialization_baseSet_eq_univ_iff_exists_continuous_forall_ne_zero.2
    ⟨s k, hs k, hk⟩

end

/-! The cohomological results below live in universe `0`, where singular cohomology is taken. -/

variable {Y : Type} [TopologicalSpace Y]
  {L : Y → Type} [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)] [∀ y, TopologicalSpace (L y)]
  [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
  [∀ y, IsTopologicalAddGroup (L y)] [∀ y, ContinuousSMul ℂ (L y)]
  [∀ y, Module ℝ (L y)] [∀ y, IsScalarTower ℝ ℂ (L y)]
  {s : ι → ∀ y, L y} {hs : ∀ k, Continuous fun y ↦ TotalSpace.mk' ℂ y (s k y)} {Z S : Set Y}

local instance : VectorBundle ℝ ℂ L := VectorBundle.restrictScalars ℝ ℂ ℂ L

/-- **The first Chern class of the line is supported near the support of the limit.** If the
sections `s k` form a section zero-charge limit with support `Z`, and `S ⊇ Z` has compact
complement, then `c₁(L)` is the image in `H²(Y; ℤ)` of a class of `H²(Y, Y ∖ S; ℤ)`: the relative
Euler class of a section vanishing nowhere off `S`. -/
theorem lineFirstChernClass_mem_range_singularCohomologyπ [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hS : IsCompact Sᶜ) (hZS : Z ⊆ S) :
    lineFirstChernClass ℂ L (finrank_self ℂ) ∈ range
      ((TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) := by
  obtain ⟨k, hk⟩ := (h.eventually_forall_ne_zero hS hZS).exists
  rw [lineFirstChernClass_def]
  exact complexEulerClass_mem_range_singularCohomologyπ ℂ L (finrank_self ℂ) (hs k) hk

/-- **A limit with empty support forces `c₁(L) = 0`.** On a compact space, if the sections `s k`
form a section zero-charge limit with empty support, the first Chern class of `L` vanishes, as an
integral class, torsion included. -/
theorem lineFirstChernClass_eq_zero [CompactSpace Y] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) ∅) :
    lineFirstChernClass ℂ L (finrank_self ℂ) = 0 := by
  obtain ⟨k, hk⟩ := (h.eventually_forall_ne_zero_of_eq_empty rfl).exists
  rw [lineFirstChernClass_def]
  exact complexEulerClass_eq_zero_of_forall_ne_zero ℂ L (finrank_self ℂ) (hs k) hk

/-- **A line with nonzero first Chern class gives limits with nonempty support.** On a compact
space, if `c₁(L) ≠ 0`, for instance if `c₁(L)` is a nonzero torsion class, every section
zero-charge limit of sections of `L` has nonempty support. -/
theorem nonempty_of_lineFirstChernClass_ne_zero [CompactSpace Y] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hL : lineFirstChernClass ℂ L (finrank_self ℂ) ≠ 0) : Z.Nonempty := by
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  exact hL h.lineFirstChernClass_eq_zero

/-- **Zero charges along the limit are charges of lifts of `c₁(L)`.** If the sections `s k` form a
section zero-charge limit with support `Z`, and `S ⊇ Z` has compact complement, then eventually
along `l` there is a class `c ∈ H²(Y, Y ∖ S; ℤ)` with image `c₁(L)` in `H²(Y; ℤ)` whose charge on
every disc `σ` with compact `σ⁻¹(S)` is the zero charge of `σ` for `s k`: the relative Euler class
of `s k`. -/
theorem eventually_exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hS : IsCompact Sᶜ) (hZS : Z ⊆ S) :
    ∀ᶠ k in l, ∃ c : (TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 c =
        lineFirstChernClass ℂ L (finrank_self ℂ) ∧
      ∀ (σ : C(𝔻, Y)) (hσ : IsCompact (σ ⁻¹' S)),
        (⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩ : C(Y, TotalSpace ℂ L)).sectionZeroCharge σ =
          relativeCharge c σ hσ := by
  filter_upwards [h.eventually_forall_ne_zero hS hZS] with k hk
  refine ⟨_, ?_, fun σ hσ ↦ ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero
    ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩ hk hσ⟩
  rw [lineFirstChernClass_def, complexEulerClass_def]
  exact (VectorBundleOrientation.eulerClass_eq_singularCohomologyπ_thomPairMapOfNeZero _ _
    (hs k) hk).symm

/-- **Limit zero charges are charges of lifts of `c₁(L)`.** Let the sections `s k` form a section
zero-charge limit with support `Z`, and let `S ⊇ Z` have compact complement. Let `σ` be a disc
sending no point of norm at least `ρ₀ < ρ < 1` into `Z`, cut off at radius `ρ` by the radial
retraction `D_ρ` so that `(σ ∘ D_ρ)⁻¹(S)` is compact. Then the limit zero charge of `σ` is the
charge on `σ ∘ D_ρ` of a class of `H²(Y, Y ∖ S; ℤ)` with image `c₁(L)` in `H²(Y; ℤ)`. -/
theorem exists_singularCohomologyπ_eq_and_limitSectionZeroCharge_eq [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hS : IsCompact Sᶜ) (hZS : Z ⊆ S) {σ : C(𝔻, Y)} {ρ₀ ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hρ₀ : ρ₀ < ρ) (hσ : ∀ z : 𝔻, σ z ∈ Z → ‖(z : ℂ)‖ < ρ₀)
    (hσS : IsCompact ((σ.comp (discRetraction ρ hρ hρ₁)) ⁻¹' S)) :
    ∃ c : (TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2,
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of Y))).singularCohomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 c =
        lineFirstChernClass ℂ L (finrank_self ℂ) ∧
      limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z σ =
        relativeCharge c (σ.comp (discRetraction ρ hρ hρ₁)) hσS := by
  obtain ⟨k, ⟨c, hc, hcharge⟩, hk⟩ :=
    ((h.eventually_exists_singularCohomologyπ_eq_and_sectionZeroCharge_eq hS hZS).and
      (h.eventually_sectionZeroCharge_eq_limitSectionZeroCharge hρ hρ₁ hρ₀ hσ)).exists
  exact ⟨c, hc, hk.symm.trans (hcharge _ hσS)⟩

omit [∀ y, Module ℝ (L y)] [∀ y, IsScalarTower ℝ ℂ (L y)] in
/-- Let `U ⊆ N` be an open neighbourhood of the support `Z` of a section zero-charge limit in a
compact space, and `σ i` finitely many discs meeting `Z` only in their subdiscs of radius `r i < 1`
and meeting `N` only in their closed subdiscs of that radius. Eventually along the limit, a section
vanishes nowhere off `N`, and its zero charges on the `σ i` are the limit zero charges: its zeros
on `σ i` lie in the subdisc of radius `r i`, where the cut-off of the limit does not move them. -/
private theorem eventually_forall_ne_zero_and_sectionZeroCharge_eq_of_norm_le [CompactSpace Y]
    {κ : Type*} [Finite κ] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    {U N : Set Y} (hU : IsOpen U) (hZU : Z ⊆ U) (hUN : U ⊆ N) (σ : κ → C(𝔻, Y)) {r : κ → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) (hσZ : ∀ i z, σ i z ∈ Z → ‖(z : ℂ)‖ < r i)
    (hσN : ∀ i z, σ i z ∈ N → ‖(z : ℂ)‖ ≤ r i) :
    ∀ᶠ k in l, (∀ y ∉ N, s k y ≠ 0) ∧
      ∀ i, (⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩ : C(Y, TotalSpace ℂ L)).sectionZeroCharge
          (σ i) =
        limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z (σ i) := by
  -- The charges of `σ i` cut off at radius `(r i + 1) / 2` converge.
  have hcut (i : κ) := h.eventually_sectionZeroCharge_eq_limitSectionZeroCharge (σ := σ i)
    (ρ₀ := r i) (ρ := (r i + 1) / 2) (by linarith [hr₀ i]) (by linarith [hr₁ i])
    (by linarith [hr₁ i]) (hσZ i)
  filter_upwards [h.eventually_forall_ne_zero hU.isClosed_compl.isCompact hZU,
    eventually_all.2 hcut] with k hk hk'
  refine ⟨fun y hy ↦ hk y fun hyU ↦ hy (hUN hyU), fun i ↦ (Eq.trans ?_ (hk' i))⟩
  -- The zeros of the section on `σ i` lie in `N`, so in the subdisc of radius `r i`.
  refine (ContinuousMap.sectionZeroCharge_comp_discRetraction _ _ _ fun z hz ↦ ?_).symm
  have hz' : σ i z ∈ N := by_contra fun hzN ↦ hk _ (fun hzU ↦ hzN (hUN hzU)) hz
  linarith [hσN i z hz', hr₁ i]

section FramedTube

variable {κ : Type*} {S : κ → Type} [∀ i, TopologicalSpace (S i)] {f : ∀ i, S i → Y}
  {τ : ∀ i, S i × ℂ → Y}

omit [∀ y, Module ℝ (L y)] [∀ y, IsScalarTower ℝ ℂ (L y)] in
/-- Eventually along a section zero-charge limit supported on the cores of framed tubes with
pairwise disjoint images, in a compact space, a section vanishes nowhere off the closed tubes of
radius `1 / 4`, and its zero charges on the normal discs at the points `x i` are the limit zero
charges. -/
private theorem eventually_forall_ne_zero_and_sectionZeroCharge_normalDisc_eq [CompactSpace Y]
    [Finite κ] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (ht : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    (hZ : Z ⊆ ⋃ i, range (f i)) (x : ∀ i, S i) :
    ∀ᶠ k in l, (∀ y ∉ ⋃ i, τ i '' (Prod.snd ⁻¹' Metric.closedBall 0 (1 / 4)), s k y ≠ 0) ∧
      ∀ i, (⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩ : C(Y, TotalSpace ℂ L)).sectionZeroCharge
          ((ht i).normalDisc (x i)) =
        limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z
          ((ht i).normalDisc (x i)) := by
  have hd' : Pairwise fun i j ↦ Disjoint (range (τ i)) (range (f j)) := fun _ j hij ↦
    (hd hij).mono_right (ht j).range_subset_range
  -- The open tubes of radius `1 / 4` form an open neighbourhood `U` of `Z` with compact complement.
  set U := ⋃ i, τ i '' (Prod.snd ⁻¹' Metric.ball 0 (1 / 4))
  have hU : IsOpen U := isOpen_iUnion fun i ↦
    (ht i).isOpenEmbedding.isOpenMap _ (Metric.isOpen_ball.preimage continuous_snd)
  have hZU : Z ⊆ U := hZ.trans (iUnion_mono fun i ↦
    (ht i).range_subset_image_preimage_snd (Metric.mem_ball_self (by norm_num)))
  have hUN : U ⊆ ⋃ i, τ i '' (Prod.snd ⁻¹' Metric.closedBall 0 (1 / 4)) :=
    iUnion_mono fun i ↦ image_mono (preimage_mono Metric.ball_subset_closedBall)
  -- A normal disc meets `Z` only at its centre, and the closed tubes in its subdisc of radius
  -- `1 / 4`.
  refine h.eventually_forall_ne_zero_and_sectionZeroCharge_eq_of_norm_le hU hZU hUN
    (fun i ↦ (ht i).normalDisc (x i)) (r := fun _ ↦ 1 / 4) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun i z hz ↦ ?_) fun i z hz ↦ ?_
  · have hz0 := hZ hz
    rw [← mem_preimage, preimage_normalDisc_iUnion_range ht hd' i (x i), mem_singleton_iff] at hz0
    simp [hz0]
  · rwa [← mem_preimage, preimage_normalDisc_iUnion_image_closedBall ht hd] at hz

variable [∀ i, CompactSpace (S i)] [∀ i, PathConnectedSpace (S i)] [CompactSpace Y] [T2Space Y]
  [Fintype κ] [l.NeBot]

/-- **The first Chern class of a line along a zero-charge limit supported on framed cores.** Let
`τ i` be finitely many framed tubes around compact path-connected cores `f i (S i)` in a compact
Hausdorff space, with pairwise disjoint images, and let the sections `s k` form a section
zero-charge limit whose support lies in the union of the cores. Let `θ` be a class of
`(ℂ⁺, ℂ⁺ ∖ 0)` restricting to the generator of `H²(ℂ, ℂ ∖ {0}; ℤ)` selected by the complex
orientation. Then `c₁(L) = ∑ i, mᵢ • c_(τ i)^* θ`, where `mᵢ` is the limit zero charge of a normal
disc of `τ i`, at any point `x i`, and `c_(τ i)` is the Pontryagin–Thom collapse `Y → ℂ⁺` of
`τ i`. -/
theorem lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_pontryaginThomCollapse
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (ht : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    (hZ : Z ⊆ ⋃ i, range (f i))
    {θ : (onePointThomPair ℂ).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hθ : TopPair.singularCohomologyMap (onePointThomPairIncl ℂ) 2 θ =
      Complex.orientation.localCohomologyClass Complex.finrank_real_complex) (x : ∀ i, S i) :
    lineFirstChernClass ℂ L (finrank_self ℂ) =
      ∑ i, limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z
          ((ht i).normalDisc (x i)) •
        TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomCollapseMap (ht i).isOpenEmbedding)) 2
          ((onePointThomPair ℂ).singularCohomologyπ _ ℤ _ 2 θ) := by
  obtain ⟨k, hk, hk'⟩ :=
    (h.eventually_forall_ne_zero_and_sectionZeroCharge_normalDisc_eq ht hd hZ x).exists
  rw [lineFirstChernClass_eq_sum_sectionZeroCharge_smul_pontryaginThomCollapse_of_closedBall (hs k)
    ht hd (by norm_num) (by norm_num) hk hθ x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hk' i]

attribute [local instance] MonoidalPreadditive.monoidalLinearInt in
/-- **The limit cycle is Poincaré dual to the first Chern class.** Under the hypotheses of
`TauCeti.IsSectionZeroChargeLimit.`
`lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_pontryaginThomCollapse`, capping
a fundamental class `[Y] ∈ H_n(Y; ℤ)` with `c₁(L)` gives the cycle of the cores, each weighted by
the limit zero charge `mᵢ` of its normal discs: there are fundamental classes `[S i] ∈ H_d(S i; ℤ)`,
`2 + d = n`, with

`[Y] ⌢ c₁(L) = ∑ i, mᵢ • (f i)_*[S i]`.

The fundamental classes of the cores are those that `[Y]` induces by the convention "core followed
by fibre", as in
`TauCeti.exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_smul`.
-/
theorem exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (ht : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    (hZ : Z ⊆ ⋃ i, range (f i)) (x : ∀ i, S i) {d n : ℕ} (hn : 2 + d = n)
    {z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} (hz : IsFundamentalClass z) :
    ∃ y : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (S i)),
      (∀ i, IsFundamentalClass (y i)) ∧
      (∀ i (p : S i), singularHomologyToLocalHomology
          (𝟙_ (ModuleCat.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) (f i p) n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
            (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv).app (TopCat.of Y) z) =
        ((ht i).localCross (ModuleCat.of ℤ (ULift.{0} ℤ)) p d 2 n (by omega)).hom
          (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) p d (y i) ⊗ₜ
            complexUnitLocalOrientation)) ∧
        ((TopCat.of Y).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 d n hn
            (lineFirstChernClass ℂ L (finrank_self ℂ))) z =
          ∑ i, limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z
              ((ht i).normalDisc (x i)) •
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨f i, (ht i).continuous⟩))
                (y i) := by
  obtain ⟨k, hk, hk'⟩ :=
    (h.eventually_forall_ne_zero_and_sectionZeroCharge_normalDisc_eq ht hd hZ x).exists
  -- The winding numbers of `s k` around the cores are the limit zero charges.
  obtain ⟨y, hy, hy', hcap⟩ :=
    exists_isFundamentalClass_singularCap_lineFirstChernClass_eq_sum_sectionZeroCharge_of_closedBall
      (hs k) ht hd (by norm_num) (by norm_num) hk x hn hz
  exact ⟨y, hy, hy', hcap.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hk' i])⟩

omit [Fintype κ] in
/-- **A zero-charge limit with natural multiplicities on framed cores has the first Chern class of
`𝒪(Σ mᵢ Cᵢ)`.** Under the hypotheses of
`TauCeti.IsSectionZeroChargeLimit.`
`lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_pontryaginThomCollapse`, if the
limit zero charge of a normal disc of each `τ i` is the natural number `m i`, then
`c₁(L) = c₁(𝒪(Σ mᵢ Cᵢ))` in `H²(Y; ℤ)`, torsion included, for the divisor line `𝒪(Σ mᵢ Cᵢ)` of the
cores (`TauCeti.tubeDivisorCore`). -/
theorem lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore [Finite κ]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (ht : ∀ i, IsFramedTube (f i) (τ i)) (hd : Pairwise (Disjoint on fun i ↦ range (τ i)))
    (hZ : Z ⊆ ⋃ i, range (f i)) (m : κ → ℕ) (x : ∀ i, S i)
    (hm : ∀ i, limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z
      ((ht i).normalDisc (x i)) = m i) :
    lineFirstChernClass ℂ L (finrank_self ℂ) =
      lineFirstChernClass ℂ
        (tubeDivisorCore ht hd (isClosed_iUnion_range_of_isFramedTube ht) m).Fiber
        (finrank_self ℂ) := by
  obtain ⟨k, hk, hk'⟩ :=
    (h.eventually_forall_ne_zero_and_sectionZeroCharge_normalDisc_eq ht hd hZ x).exists
  exact lineFirstChernClass_eq_lineFirstChernClass_tubeDivisorCore_of_closedBall (hs k) ht hd
    (by norm_num) (by norm_num) hk m x fun i ↦ (hk' i).trans (hm i)

end FramedTube

section Tube

variable {κ : Type*} {S : κ → Type} [∀ i, TopologicalSpace (S i)] {N : ∀ i, S i → Type}
  [∀ i x, AddCommGroup (N i x)] [∀ i x, Module ℝ (N i x)] [∀ i x, TopologicalSpace (N i x)]
  [∀ i, TopologicalSpace (TotalSpace ℂ (N i))] [∀ i, FiberBundle ℂ (N i)] {f : ∀ i, C(S i, Y)}
  {Φ : ∀ i, C(TotalSpace ℂ (N i), Y)} {ρ : ∀ i, TotalSpace ℂ (N i) → ℝ}

omit [∀ y, Module ℝ (L y)] [∀ y, IsScalarTower ℝ ℂ (L y)] in
/-- Eventually along a section zero-charge limit supported on the cores of tubes in a compact
space, the image of each tube missing the closed disc bundles `Φ j {ρ j ≤ 1}` of the others, a
section vanishes nowhere off the closed disc bundles, and its zero charges on the normal discs in
frames carrying the disc bundles into the open unit disc are the limit zero charges. -/
private theorem eventually_forall_ne_zero_and_sectionZeroCharge_tubeNormalDisc_eq
    [CompactSpace Y] [Finite κ] [l.NeBot]
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hΦ : ∀ i, Topology.IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hρ : ∀ i, IsFiberGauge (ρ i))
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (Φ j '' gaugeDiscBundle (ρ j)))
    (hZ : Z ⊆ ⋃ i, range (f i)) (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφρ : ∀ i z, ρ i (TotalSpace.mk' ℂ (x i) (φ i z)) ≤ 1 → ‖z‖ < 1) :
    ∀ᶠ k in l, (∀ y ∉ ⋃ i, Φ i '' gaugeDiscBundle (ρ i), s k y ≠ 0) ∧
      ∀ i, (⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩ : C(Y, TotalSpace ℂ L)).sectionZeroCharge
          ((Φ i).tubeNormalDisc (x i) (φ i)) =
        limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z
          ((Φ i).tubeNormalDisc (x i) (φ i)) := by
  have hdf : Pairwise fun i j ↦ Disjoint (range (Φ i)) (range (f j)) := fun _ j hij ↦
    (hd hij).mono_right (range_subset_image_gaugeDiscBundle (hΦf j) (hρ j))
  -- The open sets `Φ i {ρ i < 1}` form an open neighbourhood `U` of `Z` with compact complement.
  set U := ⋃ i, Φ i '' {v | ρ i v < 1}
  have hU : IsOpen U := isOpen_iUnion fun i ↦
    (hΦ i).isOpenMap _ (isOpen_lt (hρ i).continuous continuous_const)
  have hZU : Z ⊆ U := hZ.trans (iUnion_mono fun i ↦ by
    rintro _ ⟨b, rfl⟩
    exact ⟨_, ((hρ i).eq_zero_of_snd_eq_zero (zeroSection_snd ℂ (N i) b)).trans_lt one_pos,
      hΦf i b⟩)
  have hUN : U ⊆ ⋃ i, Φ i '' gaugeDiscBundle (ρ i) :=
    iUnion_mono fun i ↦ image_mono fun v hv ↦ mem_gaugeDiscBundle.2 (le_of_lt hv)
  -- In the frame `φ i`, the points of the fibre where `ρ i ≤ 1` lie in a disc of radius `r i < 1`.
  have hr (i : κ) :
      ∃ r < 1, {z : ℂ | ρ i (TotalSpace.mk' ℂ (x i) (φ i z)) ≤ 1} ⊆ Metric.ball 0 r :=
    exists_lt_subset_ball (isClosed_setOf_apply_mk'_le_one (hρ i).continuous (x i) (φ i))
      fun z hz ↦ mem_ball_zero_iff.2 (hφρ i z hz)
  choose r hr₁ hr using hr
  have hr₀ (i : κ) : 0 < r i := by
    simpa using hr i (show ρ i (TotalSpace.mk' ℂ (x i) (φ i 0)) ≤ 1 from
      ((hρ i).eq_zero_of_snd_eq_zero (by simp)).trans_le zero_le_one)
  -- A normal disc meets `Z` only at its centre, and the closed disc bundles in its subdisc of
  -- radius `r i`.
  refine h.eventually_forall_ne_zero_and_sectionZeroCharge_eq_of_norm_le hU hZU hUN
    (fun i ↦ (Φ i).tubeNormalDisc (x i) (φ i)) (fun i ↦ (hr₀ i).le) hr₁ (fun i z hz ↦ ?_)
    fun i z hz ↦ ?_
  · have hz0 := hZ hz
    rw [← mem_preimage, preimage_tubeNormalDisc_iUnion_range (fun i ↦ (hΦ i).injective) hΦf hdf i
      (x i) (φ i), mem_singleton_iff] at hz0
    simp [hz0, hr₀ i]
  · rw [← mem_preimage, preimage_tubeNormalDisc_iUnion_image_gaugeDiscBundle
      (fun i ↦ (hΦ i).injective) hd i (x i) (φ i)] at hz
    exact (mem_ball_zero_iff.1 (hr i hz)).le

/-- **The first Chern class of a line along a zero-charge limit supported on the cores of tubes.**
Let `Φ i` be finitely many tubes with path-connected cores `f i (S i)` on oriented plane bundles
`N i` in a compact space, and `ρ i` fibre gauges on the `N i` whose closed disc bundles
`Φ i (D_(ρ i)(N i))` are closed, the image of each tube missing the closed disc bundles of the
others. Let the sections `s k` form a section zero-charge limit whose support lies in the union of
the cores. Then

`c₁(L) = ∑ i, mᵢ • i_!(U_(N i))`,

where `mᵢ` is the limit zero charge of a positively oriented normal disc of `Φ i`, in a frame
carrying the disc bundle into the open unit disc, and `i_!(U_(N i))` is the tubular extension of
the Thom class of `N i`. Unlike in
`TauCeti.IsSectionZeroChargeLimit.`
`lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_pontryaginThomCollapse`, the normal bundles
of the cores need not be trivial. -/
theorem lineFirstChernClass_eq_sum_limitSectionZeroCharge_smul_tubeExtension
    [∀ i, VectorBundle ℝ ℂ (N i)] [∀ i x, IsTopologicalAddGroup (N i x)]
    [∀ i x, ContinuousSMul ℝ (N i x)]
    [∀ i, PathConnectedSpace (S i)] [CompactSpace Y] [Fintype κ] [l.NeBot]
    (oN : ∀ i, VectorBundleOrientation ℂ (N i) (Fin 2))
    (h : IsSectionZeroChargeLimit l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z)
    (hΦ : ∀ i, Topology.IsOpenEmbedding (Φ i)) (hΦf : ∀ i b, Φ i (zeroSection ℂ (N i) b) = f i b)
    (hρ : ∀ i, IsFiberGauge (ρ i)) (hD : ∀ i, IsClosed (Φ i '' gaugeDiscBundle (ρ i)))
    (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (Φ j '' gaugeDiscBundle (ρ j)))
    (hZ : Z ⊆ ⋃ i, range (f i)) (x : ∀ i, S i) (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
    (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i))
    (hφρ : ∀ i z, ρ i (TotalSpace.mk' ℂ (x i) (φ i z)) ≤ 1 → ‖z‖ < 1) :
    lineFirstChernClass ℂ L (finrank_self ℂ) =
      ∑ i, limitSectionZeroCharge l (fun k ↦ ⟨fun y ↦ TotalSpace.mk' ℂ y (s k y), hs k⟩) Z
          ((Φ i).tubeNormalDisc (x i) (φ i)) •
        tubeExtension (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℂ (N i)
          (hΦ i) (hΦf i)
          (isClosed_range_of_isClosed_image_gaugeDiscBundle (hΦ i) (hΦf i) (hρ i) (hD i)) 2
          ((oN i).thomClass Complex.finrank_real_complex) := by
  obtain ⟨k, hk, hk'⟩ :=
    (eventually_forall_ne_zero_and_sectionZeroCharge_tubeNormalDisc_eq h hΦ hΦf hρ hd hZ x φ
      hφρ).exists
  rw [lineFirstChernClass_eq_sum_sectionZeroCharge_smul_tubeExtension_of_gaugeDiscBundle (hs k) oN
    hΦ hΦf hρ hD hd hk x φ hφ hφρ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hk' i]

end Tube

end IsSectionZeroChargeLimit

end TauCeti
