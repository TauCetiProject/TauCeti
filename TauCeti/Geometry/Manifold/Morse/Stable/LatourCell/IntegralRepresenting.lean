/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Corner
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Corner.Chart
import TauCeti.Geometry.Manifold.Morse.Stable.Tangent

/-!
# Integral representing chain systems of the trajectory spaces and the Latour cells

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted to
`f` satisfying the Morse–Smale condition, and record broken trajectories and half-trajectories on
countably many levels that avoid the critical values and are dense between them. The compactified
trajectory spaces `L(x, y)` have the boundary faces `L(x, z) × L(z, y)`, and the Latour cells
`Ū(x)`, the compactified unstable manifolds, have the faces `L(x, y) × Ū(y)`. Chains representing
the fundamental classes of these spaces, with boundaries the signed sums of the products over the
faces, exist with integral coefficients as soon as the interiors carry orientations matching on the
faces (`exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_boundaryOrientation`, in
the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`). This file constructs such
orientations in every index, and so removes the hypothesis
(`IsMorseSmale.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting`).

**The orientations.** The interior `Ū(x) ∖ ∂Ū(x)` is a copy of the unstable manifold of `x`, a
contractible manifold, so it has an orientation `τ x`. Choose one for each critical point. On the
open face of `∂Ū(x)` made of the pairs of an unbroken trajectory from `x` to `y` and an unbroken
half-trajectory leaving `y`, the boundary orientation of `τ x` is the product of exactly one
orientation `o x y` of the unbroken trajectories with `τ y`
(`IsMorseSmale.existsUnique_localHomologyCross_eq_boundary`): the half-trajectories leaving `y` form
a connected space, so the sign by which the two differ at a trajectory does not depend on the
half-trajectory. So the relation on the faces of the Latour cells holds by the choice of `o x y`.

**The relation on the faces of the trajectory spaces.** Relation (5.11) of Barraud, Damian,
Humilière and Oancea asks that on the face `L(x, z) × L(z, y)` of `∂L(x, y)` the product orientation
be `(-1) ^ (ind x - ind z)` times the boundary orientation of `o x y`. It follows from the relation
on the faces of the Latour cells (`IsMorseSmale.localHomologyCross_eq_negOnePow_smul_boundary`): the
faces of `∂Ū(x)` at `z` and at `y` meet along `L(x, z) × L(z, y) × Ū(y)`, and comparing the
orientation of `∂Ū(x)` on the two sides of this corner gives the sign. One factor `-1` comes from
crossing the corner, and `(-1) ^ (ind x - ind z - 1)` from moving the normal direction past
`L(x, z)`, which has dimension `ind x - ind z - 1`.

The orientations `o x y` are determined by the orientations `τ` of the unstable manifolds, as in the
source, but they are defined by the boundary orientations of singular homology, and not compared
here with the orientations of level slices
(`TauCeti.IsAdaptedPseudoGradient.morseTrajectoryHomologicalOrientation`) or with the signs of rigid
trajectories (`TauCeti.IsAdaptedPseudoGradient.trajectorySign`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `contractibleSpace_compl_morseLatourCellBoundary`: the unbroken half-trajectories leaving a
  critical point form a contractible space.
* `IsMorseSmale.existsUnique_localHomologyCross_eq_boundary`: orientations of the Latour cells
  determine orientations of the trajectory spaces satisfying the relation on the faces of the cells.
* `IsMorseSmale.localHomologyCross_eq_negOnePow_smul_boundary`: these satisfy relation (5.11).
* `IsMorseSmale.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting`: representing
  twisting and cell chain systems exist over every commutative ring.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces, relation (5.11) and Proposition 5.2.6) and Chapter 7 (the Latour cells).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
-/

public section

noncomputable section

open CategoryTheory Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X}

/-- **The unbroken half-trajectories leaving a critical point form a contractible space.** They are
a copy of the unstable manifold
(`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseLatourCellBoundary`), which for a
Morse function is a copy of a vector space. -/
theorem contractibleSpace_compl_morseLatourCellBoundary (hf : IsMorse 𝓘(ℝ, E) f) (c : ι → ℝ)
    (x : criticalPoints 𝓘(ℝ, E) f) :
    ContractibleSpace ↥(hX.morseLatourCellBoundary c x)ᶜ := by
  obtain ⟨Φ, -⟩ := hX.exists_homeomorph_compl_morseLatourCellBoundary (c := c) (x : M)
  obtain ⟨L, -, j, hj, hrange, -⟩ := hX.exists_isSmoothEmbedding_unstableSet hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
  exact ((Φ.trans (Homeomorph.setCongr hrange.symm)).trans
    hj.isEmbedding.toHomeomorph.symm).contractibleSpace

namespace IsMorseSmale

/-- The face relation in the form of the existence theorems for representing chain systems, with
the degree of the boundary orientation written as a sum, and with the local cross product at
points. -/
private lemma localHomologyIsoOfIsOpenEmbedding_cross_eq_iff {S T K N : Type} [TopologicalSpace S]
    [TopologicalSpace T] [TopologicalSpace K] [T2Space K] [CompactSpace K] [TopologicalSpace N]
    [T2Space N] {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [ChartedSpace E' N] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {j : N → K} [ChartedSpace F' ↥((range j)ᶜ : Set K)] {D : Type*} [TopologicalSpace D]
    {g : D → K} {p q m n : ℕ} (o : HomologicalOrientation N E' n) (hn : finrank ℝ E' = n)
    (hj : IsOpenEmbedding j) (hjg : range j = (range g)ᶜ) (hg : IsCollared g) (hpq : p + q = m)
    (h₁ : p + q + 1 = n) (h₂ : m + 1 = n) {φ : S × T → ↥((range j)ᶜ : Set K)}
    (hφ : IsOpenEmbedding φ) (s : S) (t : T) (u : ℤ)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({s} : Set S) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({t} : Set T) q) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ (s, t) (p + q)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {s} {t} _ _ (a ⊗ₜ b))) =
        u • (o.boundary (F := F') hn hj hjg hg h₁ (φ (s, t))).val ↔
      ∀ h : (⟨φ, hφ.continuous⟩ : C(S × T, _)) ⁻¹' {φ (s, t)} ⊆ {(s, t)},
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨φ, hφ.continuous⟩ h m
          (localHomologyPointCross hpq a b) =
            u • (o.boundary (F := F') hn hj hjg hg h₂ (φ (s, t))).val := by
  subst hpq
  rw [localHomologyPointCross_rfl, localHomologyCrossLeft_apply,
    localHomologyIsoOfIsOpenEmbedding_hom]
  exact ⟨fun e _ ↦ e, fun e ↦ e fun _ hw ↦ hφ.injective hw⟩

/-- The composition maps, into the boundaries written as the complements of the unbroken
half-trajectories. -/
private lemma morseLatourCellComp_mem_compl_range {c : ι → ℝ}
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (x y : criticalPoints 𝓘(ℝ, E) f) (p) : hX.morseLatourCellComp hc x y p ∈
      (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ := by
  rw [compl_range_subtypeVal_compl]
  exact hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x y) p

/-- The composition maps stay injective with a smaller codomain. -/
private lemma injective_codRestrict_morseLatourCellComp {c : ι → ℝ}
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (x y : criticalPoints 𝓘(ℝ, E) f)
    {S : Set (hX.morseLatourCell c x)} (hS : ∀ p, hX.morseLatourCellComp hc x y p ∈ S) :
    Function.Injective ((hX.morseLatourCellComp hc x y).codRestrict S hS) := fun _ _ hpq ↦
  hX.injective_morseLatourCellComp hc x y (by simpa using congrArg Subtype.val hpq)

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Countable ι]
  {F G : criticalPoints 𝓘(ℝ, E) f → criticalPoints 𝓘(ℝ, E) f → Type}
  [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
  [∀ x y, FiniteDimensional ℝ (F x y)]
  [∀ x y : criticalPoints 𝓘(ℝ, E) f,
    ChartedSpace (F x y) ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]
  (hF : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
    finrank ℝ (F x y) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
  [∀ x y, NormedAddCommGroup (G x y)] [∀ x y, NormedSpace ℝ (G x y)]
  [∀ x y, FiniteDimensional ℝ (G x y)]
  [∀ x y : criticalPoints 𝓘(ℝ, E) f, ChartedSpace (G x y) ↥(range (Subtype.val :
    ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ]
  {D B : criticalPoints 𝓘(ℝ, E) f → Type}
  [∀ x, NormedAddCommGroup (D x)] [∀ x, NormedSpace ℝ (D x)] [∀ x, FiniteDimensional ℝ (D x)]
  [∀ x : criticalPoints 𝓘(ℝ, E) f, ChartedSpace (D x) ↥(hX.morseLatourCellBoundary c x)ᶜ]
  (hD : ∀ x : criticalPoints 𝓘(ℝ, E) f,
    finrank ℝ (D x) = (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat)
  [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)] [∀ x, FiniteDimensional ℝ (B x)]
  [∀ x : criticalPoints 𝓘(ℝ, E) f, ChartedSpace (B x) ↥(range (Subtype.val :
    ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ]
  (hB : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
    finrank ℝ (B x) = ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1).toNat)
  (τ : ∀ x : criticalPoints 𝓘(ℝ, E) f,
    HomologicalOrientation ↥(hX.morseLatourCellBoundary c x)ᶜ (D x)
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat)

include hF hB in
/-- **The orientation of the unbroken trajectories by division.** Let `X` satisfy the Morse–Smale
condition and record (half-)trajectories on countably many levels that avoid the critical values and
are dense between them, and let `τ` be orientations of the unbroken half-trajectories `Ū(x) ∖ ∂Ū(x)`
of the Latour cells. For critical points `x` and `y` with `ind y < ind x`, exactly one orientation
`o` of the unbroken trajectories from `x` to `y` satisfies the face relation of the Latour cells: at
each pair `r` of an unbroken trajectory from `x` to `y` and an unbroken half-trajectory leaving `y`,
the product of `o` and `τ y`, carried into `∂Ū(x)` by concatenation, is the boundary orientation of
`τ x` (`TauCeti.HomologicalOrientation.boundary`). -/
theorem existsUnique_localHomologyCross_eq_boundary
    (x y : criticalPoints 𝓘(ℝ, E) f)
    (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x) :
    haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
      h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
    ∃! o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      ∀ (hA : ∀ p, hX.morseLatourCellComp hc x y p ∈
          (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ)
        (hφ : IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
            ↥(hX.morseLatourCellBoundary c y)ᶜ ↦
          (hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))
        (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ × ↥(hX.morseLatourCellBoundary c y)ᶜ),
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
            (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)).hom
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
            (localHomologyCross {r.1} {r.2} _ _ ((o r.1).val ⊗ₜ (τ y r.2).val))) =
        ((τ x).boundary (F := B x) (hD x)
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseLatourCellBoundary hf hc (hdense x))
            (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)
            (by omega)
            ((hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))).val := by
  have := fun x : criticalPoints 𝓘(ℝ, E) f ↦
    h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  have := contractibleSpace_compl_morseLatourCellBoundary (hX := hX) hf c y
  have hA := morseLatourCellComp_mem_compl_range (hX := hX) hc hdense x y
  have hφ := h.isOpenEmbedding_codRestrict_morseLatourCellComp hf hc hdense x y hA
  have hBx := hB x (by omega)
  let : ChartedSpace (F x y × D y) (↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
    ↥(hX.morseLatourCellBoundary c y)ᶜ) := prodChartedSpace (F x y) _ (D y) _
  let : ChartedSpace (B x) (↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
    ↥(hX.morseLatourCellBoundary c y)ᶜ) := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := F x y × D y) _
      (by rw [finrank_prod, hF x y hyx, hD y, hBx]; omega)
  obtain ⟨o, ho, huniq⟩ := HomologicalOrientation.existsUnique_eq_localHomologyPointCross
    (E := F x y) (F := D y) (G := B x) (hF x y hyx) (hD y) rfl (by rw [hBx]; omega)
    (((τ x).boundary (F := B x) (hD x)
      (IsOpen.isOpenEmbedding_subtypeVal
        (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
      (by rw [Subtype.range_coe, Subtype.range_coe])
      (h.isCollared_morseLatourCellBoundary hf hc (hdense x)) (by omega)).comap hφ) (τ y)
  refine ⟨o, fun _ _ r ↦ ?_, fun o' ho' ↦ huniq o' fun a b ↦ ?_⟩
  · rw [localHomologyIsoOfIsOpenEmbedding_hom, ← localHomologyCrossLeft_apply,
      ← localHomologyPointCross_rfl, ← ho]
    exact HomologicalOrientation.localHomologyMap_comap_apply _ hφ r _
  · refine (ConcreteCategory.bijective_of_isIso (localHomologyIsoOfIsOpenEmbedding
      (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ (a, b) _).hom).1 ?_
    rw [localHomologyPointCross_rfl, localHomologyCrossLeft_apply, ho' hA hφ (a, b),
      localHomologyIsoOfIsOpenEmbedding_hom]
    exact HomologicalOrientation.localHomologyMap_comap_apply _ hφ (a, b) _

include hF hB in
/-- **Relation (5.11) follows from the face relation of the Latour cells.** Let `o` and `τ` be
orientations of the unbroken trajectories and of the unbroken half-trajectories such that on every
face `L(x, y) × Ū(y)` of a Latour cell the product orientation is the boundary orientation of `τ x`.
Then for `ind y < ind z < ind x`, on the face `L(x, z) × L(z, y)` of `∂L(x, y)` the product of
`o x z` and `o z y` is `(-1) ^ (ind x - ind z)` times the boundary orientation of `o x y`. This is
relation (5.11) of Barraud, Damian, Humilière and Oancea, in the form that
`exists_isRepresenting_of_boundaryOrientation` takes. The two faces of `∂Ū(x)` at `z` and at `y`
meet along the concatenations that break at `z` and at `y`, and the sign is that of this corner
(`HomologicalOrientation.localHomologyMap_localHomologyPointCross_eq_neg_one_pow_smul_boundary`). -/
theorem localHomologyCross_eq_negOnePow_smul_boundary
    (o : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
      HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
    (horL : haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
        h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
      ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x)
        (hA : ∀ p, hX.morseLatourCellComp hc x y p ∈
          (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ)
        (hφ : IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
            ↥(hX.morseLatourCellBoundary c y)ᶜ ↦
          (hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))
        (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ × ↥(hX.morseLatourCellBoundary c y)ᶜ),
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
            (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)).hom
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
            (localHomologyCross {r.1} {r.2} _ _ ((o x y hyx r.1).val ⊗ₜ (τ y r.2).val))) =
        ((τ x).boundary (F := B x) (hD x)
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseLatourCellBoundary hf hc (hdense x))
            (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)
            (by omega)
            ((hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))).val)
    (x z y : criticalPoints 𝓘(ℝ, E) f)
    (hyz : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f z)
    (hzx : (manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hA : ∀ p, hX.morseBrokenTrajectorySpaceComp hc x z y p ∈
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        hX.morseBrokenTrajectorySpace c x y))ᶜ)
    (hφ : IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
      (hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA (r.1.val, r.2.val))
    (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
      ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) :
    haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
        (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat +
          ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) -
            manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)).hom
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
        (localHomologyCross {r.1} {r.2} _ _ ((o x z hzx r.1).val ⊗ₜ (o z y hyz r.2).val))) =
    ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z).negOnePow •
      ((o x y (hyz.trans hzx)).boundary (F := G x y) (hF x y (hyz.trans hzx))
        (IsOpen.isOpenEmbedding_subtypeVal
          (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
        (by rw [Subtype.range_coe, Subtype.range_coe])
        (h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc hdense x y)
        (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
            manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat +
          ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
        (by omega)
        ((hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA
          (r.1.val, r.2.val))).val := by
  have := fun x : criticalPoints 𝓘(ℝ, E) f ↦
    h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  have := contractibleSpace_compl_morseLatourCellBoundary (hX := hX) hf c y
  have hL := morseLatourCellComp_mem_compl_range (hX := hX) hc hdense
  -- The face relations of the cells, in one degree on every boundary `∂Ū(x)`.
  have key (x y : criticalPoints 𝓘(ℝ, E) f)
      (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x) a b :=
    (localHomologyIsoOfIsOpenEmbedding_cross_eq_iff (F' := B x)
      (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1).toNat) (τ x) (hD x) _ _ _
      (by omega) (by omega) (by omega)
      (h.isOpenEmbedding_codRestrict_morseLatourCellComp hf hc hdense x y (hL x y)) a b 1 _ _).1
      ((horL x y hyx (hL x y) _ (a, b)).trans (one_smul ℤ _).symm)
  simp only [one_smul] at key
  obtain ⟨a, b⟩ := r
  rw [Units.smul_def, (congrArg (fun n : ℤ ↦ (n.negOnePow : ℤ)) (by omega)).trans
      (Int.coe_negOnePow_natCast (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat + 1)),
    localHomologyIsoOfIsOpenEmbedding_cross_eq_iff (F' := G x y) _ _ _ _ _ rfl _ (by omega) hφ]
  intro hab
  refine
    HomologicalOrientation.localHomologyMap_localHomologyPointCross_eq_neg_one_pow_smul_boundary
    (FP := G x y) (FQ := B z) (ιP := Subtype.val) (ιQ := Subtype.val)
    (gP := ⟨fun w ↦ (hX.morseLatourCellComp hc x y).codRestrict _ (hL x y) (w.1, w.2.val),
      by fun_prop⟩)
    (gQ := ⟨fun w ↦ (hX.morseLatourCellComp hc x z).codRestrict _ (hL x z) (w.1.val, w.2),
      by fun_prop⟩)
    (cP := ⟨_, hφ.continuous⟩)
    (cQ := ⟨_, (h.isOpenEmbedding_codRestrict_morseLatourCellComp hf hc hdense z y
      (hL z y)).continuous⟩)
    (o x z hzx) (o z y hyz) (τ y) (o x y (hyz.trans hzx)) (τ z)
    (HomologicalOrientation.boundary (F := B x) (τ x) (hD x) _ _ _ (by omega))
    (hF x z hzx) (hF z y hyz) (hD y) (hB x (by omega)) (hF x y (hyz.trans hzx)) (hD z)
    _ _ _ _ _ _ rfl (n := ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) - 1).toNat)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    ((injective_codRestrict_morseLatourCellComp hc x y _).comp
      (Function.injective_id.prodMap Subtype.val_injective))
    ((injective_codRestrict_morseLatourCellComp hc x z _).comp
      (Subtype.val_injective.prodMap Function.injective_id)) ?_ hφ
    (h.isOpenEmbedding_codRestrict_morseLatourCellComp hf hc hdense z y (hL z y)) ?_
    (fun a b h' ↦ (key x y (hyz.trans hzx) a b h').symm)
    (fun a b h' ↦ (key x z hzx a b h').symm) (key z y hyz) a b hab
  · intro u v a' w hw
    have := hX.eq_of_morseLatourCellComp_eq hc hdense u.property a'.property
      (by simpa using congrArg Subtype.val hw)
    exact hyz.ne (by rw [this])
  · intro a b v
    exact Subtype.ext (by simpa using hX.morseLatourCellComp_assoc hc x z y a.val b.val v.val)

include h hf hc hdense in
/-- **Representing twisting and cell chain systems exist over every commutative ring**, in every
index (Barraud–Damian–Humilière–Oancea, Proposition 5.2.6 and Chapter 7). Let `X` satisfy the
Morse–Smale condition and record broken (half-)trajectories on countably many levels that avoid the
critical values and are dense between them. For every commutative ring `R`, the trajectory spaces
carry fundamental classes `μ x y` with coefficients in `R` relative to their boundaries, and some
twisting chain system `S` represents them; the Latour cells carry fundamental classes `ν x` relative
to their boundaries, and some cell chain system over `S` represents these. No orientations are
assumed: the unbroken half-trajectories leaving a critical point form a contractible manifold, which
is orientable, and any choice of orientations of these determines orientations of the unbroken
trajectories which satisfy the relations on the faces
(`existsUnique_localHomologyCross_eq_boundary`, `localHomologyCross_eq_negOnePow_smul_boundary`). -/
theorem exists_isRepresenting_and_exists_cellChainSystem_isRepresenting
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (R : Type) [CommRing R] :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex R).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) R,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ ∧
        ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
            ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
              (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
              (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
          (∀ x, IsFundamentalClassRel (ν x)) ∧
          ∃ Γ : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) S,
            CellChainSystem.IsRepresenting
              (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
              (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν := by
  have := fun x : criticalPoints 𝓘(ℝ, E) f ↦
    h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  -- Charts of the unbroken (half-)trajectories and of the boundaries.
  have hCF (x y : criticalPoints 𝓘(ℝ, E) f) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ) :=
    h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
      fun _ ↦ by omega
  have hCG (x y : criticalPoints 𝓘(ℝ, E) f) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 2).toNat))
      ↥(range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        hX.morseBrokenTrajectorySpace c x y))ᶜ) := by
    rw [compl_range_subtypeVal_compl]
    exact h.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary hf hc hdense
      fun _ ↦ by omega
  have hCD (x : criticalPoints 𝓘(ℝ, E) f) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat)) ↥(hX.morseLatourCellBoundary c x)ᶜ) := by
    rw [Int.toNat_natCast]
    exact hX.nonempty_chartedSpace_compl_morseLatourCellBoundary hf x
  have hCB (x : criticalPoints 𝓘(ℝ, E) f) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1).toNat))
      ↥(range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ) := by
    rw [compl_range_subtypeVal_compl]
    exact h.nonempty_chartedSpace_morseLatourCellBoundary hf hc (hdense x) fun _ ↦ by omega
  let := fun x y ↦ (hCF x y).some
  let := fun x y ↦ (hCG x y).some
  let := fun x ↦ (hCD x).some
  let := fun x ↦ (hCB x).some
  -- Orientations of the cells, and of the trajectory spaces by division.
  have hτ (x : criticalPoints 𝓘(ℝ, E) f) : Nonempty (HomologicalOrientation
      ↥(hX.morseLatourCellBoundary c x)ᶜ
      (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat))
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat) :=
    have := contractibleSpace_compl_morseLatourCellBoundary (hX := hX) hf c x
    HomologicalOrientation.nonempty_of_simplyConnectedSpace finrank_euclideanSpace_fin
  have τ := fun x ↦ (hτ x).some
  choose o ho using fun x y hyx ↦
    (h.existsUnique_localHomologyCross_eq_boundary hf hc hdense
      (fun x y _ ↦ finrank_euclideanSpace_fin) (fun x ↦ finrank_euclideanSpace_fin)
      (fun x _ ↦ finrank_euclideanSpace_fin) τ x y hyx).exists
  obtain ⟨μ, -, hμ, S, hS, ν, -, hν, Γ, hΓ⟩ :=
    h.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_boundaryOrientation hf hc
      hdense (fun x y _ ↦ finrank_euclideanSpace_fin) (fun x y _ ↦ finrank_euclideanSpace_fin) o
      (fun x ↦ finrank_euclideanSpace_fin) (fun x _ ↦ finrank_euclideanSpace_fin) τ
      (h.localHomologyCross_eq_negOnePow_smul_boundary hf hc hdense
        (fun x y _ ↦ finrank_euclideanSpace_fin) (fun x ↦ finrank_euclideanSpace_fin)
        (fun x _ ↦ finrank_euclideanSpace_fin) τ o ho) ho R
  exact ⟨μ, hμ, S, hS, ν, hν, Γ, hΓ⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
