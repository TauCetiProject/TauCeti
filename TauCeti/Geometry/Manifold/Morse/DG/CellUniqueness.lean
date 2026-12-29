/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Gauge
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.CellUniqueness

/-!
# Integral representing chain systems with fundamental Latour cells are unique up to signs

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted to
`f` satisfying the Morse–Smale condition, and record broken trajectories and half-trajectories on
countably many levels that avoid the critical values and are dense between them. The DG Morse
complex of `f` is built from a twisting chain system `S` on the compactified trajectory spaces
`L(x, y)`, and its comparison with the total space of a fibration from a cell chain system `Γ` over
`S` on the Latour cells `Ū(x)`, the compactified unstable manifolds. Over every commutative ring `k`
there are such systems in which `Γ` represents fundamental classes `ν x` of the cells relative to
their boundaries
(`IsMorseSmale.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting`, in
`TauCeti.IsAdaptedPseudoGradient`). This file shows that `S` is then unique, up to the choice of
the orientations of the cells and up to homotopy.

Let `(S, Γ)` and `(S', Γ')` be two such pairs, `S` representing classes `μ x y` and `S'` classes
`μ' x y` of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)`. There are units `u x` of `k`, signs if
`k = ℤ`, with
`ν' x = (u x)⁻¹ • ν x` and `μ' x y = ((u x)⁻¹ * u y) • μ x y`
(`IsMorseSmale.exists_units_smul_eq_of_cellChainSystem`). The units exist since the unstable
manifolds are connected, and the second relation follows from the first on the faces
`L(x, y) × Ū(y)` of the Latour cells. So the gauge transformation of `S` by `u`
(`TauCeti.TwistingChainSystem.gauge`) represents the same classes as `S'`, and is homotopic to `S'`
(`IsMorseSmale.exists_nonempty_homotopy_gauge_of_cellChainSystem`). The DG Morse complexes of `S`
and `S'` are therefore isomorphic, with coefficients in every DG local system
(`IsMorseSmale.nonempty_dgMorseComplex_iso_of_cellChainSystem`).

The cells are needed for this. If `S` and `S'` only represent fundamental classes of the trajectory
spaces, the classes may differ by a sign on each component of each `L(x, y)`, and these signs need
not come from signs of the critical points. For the height function on the circle, with one minimum
and one maximum joined by two trajectories, the two signed counts `1 - 1` and `1 + 1` both come from
fundamental classes over `ℤ`, and the Morse complexes have different homology. Only the first
extends to the Latour cells, since the cell of the maximum is an interval, whose two ends carry
opposite signs. When `1` is the only unit of `k`, this ambiguity disappears
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.nonempty_dgMorseComplex_iso`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_units_smul_eq_of_cellChainSystem`: the classes of the trajectory spaces and of the cells
  are determined up to units attached to the critical points.
* `exists_nonempty_homotopy_gauge_of_cellChainSystem`: the twisting chain system is determined up
  to a gauge transformation and a homotopy.
* `nonempty_dgMorseComplex_iso_of_cellChainSystem`: the DG Morse complex is determined up to
  isomorphism.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces and Proposition 5.2.8) and Chapter 7 (the Latour cells).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
-/

public section

open CategoryTheory Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type} [CommRing k]
  {S S' : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k}
  {Γ : CellChainSystem
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
    (hX.morseLatourCellComp hc) S}
  {Γ' : CellChainSystem
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
    (hX.morseLatourCellComp hc) S'}

include h hf hdense

/-- The comparison of the classes, for any families of subsets `A` and `B` equal to the boundaries
of the trajectory spaces and of the cells written as the complements of the unbroken
(half-)trajectories, the form of the boundaries in
`TauCeti.CellChainSystem.IsRepresenting.exists_units_smul_eq`. -/
private theorem exists_units_smul_eq_of_compl_range_eq
    {A : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y))}
    (hA : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ = A x y)
    {B : ∀ x : criticalPoints 𝓘(ℝ, E) f, Set (TopCat.of (hX.morseLatourCell c x))}
    (hB : ∀ x : criticalPoints 𝓘(ℝ, E) f, (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      TopCat.of (hX.morseLatourCell c x)))ᶜ = B x)
    {μ μ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc) A S μ)
    (hS' : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc) A S' μ')
    {ν ν' : ∀ x : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (B x)).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}
    (hν : ∀ x, IsFundamentalClassRel (ν x)) (hν' : ∀ x, IsFundamentalClassRel (ν' x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x)) B Γ ν)
    (hΓ' : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x)) B Γ' ν') :
    ∃ u : criticalPoints 𝓘(ℝ, E) f → kˣ, (∀ x, ν' x = (((u x)⁻¹ : kˣ) : k) • ν x) ∧
      ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          μ' x y = (((u x)⁻¹ : kˣ) * u y : k) • μ x y := by
  obtain ⟨rfl, rfl⟩ := And.intro (funext₂ hA) (funext hB)
  -- The inclusions of the unbroken trajectories and half-trajectories, and their charts.
  let o (x y : criticalPoints 𝓘(ℝ, E) f) : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      TopCat.of (hX.morseBrokenTrajectorySpace c x y) := Subtype.val
  let j (x : criticalPoints 𝓘(ℝ, E) f) : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      TopCat.of (hX.morseLatourCell c x) := Subtype.val
  have hjB (x : criticalPoints 𝓘(ℝ, E) f) : (range (j x))ᶜ = hX.morseLatourCellBoundary c x := by
    rw [Subtype.range_coe, compl_compl]
  let (x y : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ :=
    (h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
      fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (EuclideanSpace ℝ
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat)) ↥(hX.morseLatourCellBoundary c x)ᶜ :=
    (hX.nonempty_chartedSpace_compl_morseLatourCellBoundary hf x).some
  let (x : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1).toNat)) ↥(range (j x))ᶜ :=
    Nonempty.some (by
      rw [hjB x]
      exact h.nonempty_chartedSpace_morseLatourCellBoundary hf hc (hdense x) fun _ ↦ by omega)
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  have (x : criticalPoints 𝓘(ℝ, E) f) := h.compactSpace_morseLatourCell hf
    (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  have (x : criticalPoints 𝓘(ℝ, E) f) :=
    hX.contractibleSpace_compl_morseLatourCellBoundary (c := c) hf x
  obtain ⟨u, hu, hu'⟩ := CellChainSystem.IsRepresenting.exists_units_smul_eq
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x)) (o := o) (j := j)
    (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
    (fun _ _ _ _ ↦ finrank_euclideanSpace_fin)
    (fun x y _ _ ↦ by
      rw [Subtype.range_coe, compl_compl]
      exact h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc hdense x y)
    (fun x ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
    (fun _ _ ↦ finrank_euclideanSpace_fin) (fun _ _ ↦ finrank_euclideanSpace_fin)
    (fun x _ ↦ by rw [hjB x]; exact h.isCollared_morseLatourCellBoundary hf hc (hdense x))
    (fun x y _ _ p ↦ hX.morseLatourCellComp_mem_compl_range hc (hdense x y) p)
    (fun x y _ _ ↦ (hX.injective_morseLatourCellComp hc x y).comp
      (Subtype.val_injective.prodMap Subtype.val_injective))
    (fun x y y' _ _ hy ↦ by
      rw [Set.range_restrict_prod]
      exact hX.disjoint_range_morseLatourCellComp_image hc hdense hy)
    (fun x y _ _ ↦ mapsTo_codRestrict_morseLatourCellComp hc x y _)
    hS hS' (fun x _ ↦ hν x) (fun x _ ↦ hν' x) hΓ hΓ'
  exact ⟨u, fun x ↦ hu x (Int.natCast_nonneg _),
    fun x y hyx ↦ hu' x y (Int.natCast_nonneg _) (Nat.cast_lt.2 hyx)⟩

variable
  {μ μ' : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
  (hS : TwistingChainSystem.IsRepresenting
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (ι := hX.morseBrokenTrajectorySpaceComp hc)
    (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
  (hS' : TwistingChainSystem.IsRepresenting
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (ι := hX.morseBrokenTrajectorySpaceComp hc)
    (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S' μ')
  {ν ν' : ∀ x : criticalPoints 𝓘(ℝ, E) f,
    ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}
  (hν : ∀ x, IsFundamentalClassRel (ν x)) (hν' : ∀ x, IsFundamentalClassRel (ν' x))
  (hΓ : CellChainSystem.IsRepresenting
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν)
  (hΓ' : CellChainSystem.IsRepresenting
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ' ν')

include hS hS' hν hν' hΓ hΓ'

/-- **The classes represented by chain systems with fundamental Latour cells are unique up to
units.** Let `S` and `S'` be twisting chain systems on the trajectory spaces, with coefficients in a
commutative ring `k`, representing classes `μ x y` and `μ' x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)`. Suppose that cell chain systems over `S` and over
`S'` represent fundamental classes `ν x` and `ν' x` of the Latour cells relative to their
boundaries. Then there are units `u x` of `k`, attached to the critical points, with
`ν' x = (u x)⁻¹ • ν x` and `μ' x y = ((u x)⁻¹ * u y) • μ x y`.

For `k = ℤ` the units are the signs comparing the two orientations of the unstable manifolds, and
the second relation is the resulting change of the orientations of the trajectory spaces. -/
theorem exists_units_smul_eq_of_cellChainSystem :
    ∃ u : criticalPoints 𝓘(ℝ, E) f → kˣ, (∀ x, ν' x = (((u x)⁻¹ : kˣ) : k) • ν x) ∧
      ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          μ' x y = (((u x)⁻¹ : kˣ) * u y : k) • μ x y :=
  h.exists_units_smul_eq_of_compl_range_eq hf hc hdense
    (fun _ _ ↦ by rw [Subtype.range_coe, compl_compl])
    (fun _ ↦ by rw [Subtype.range_coe, compl_compl]) hS hS' hν hν' hΓ hΓ'

/-- **Representing chain systems with fundamental Latour cells are unique up to gauge and
homotopy**, over every commutative ring and in every index difference
(Barraud–Damian–Humilière–Oancea, Proposition 5.2.8, together with the change of the orientations of
the unstable manifolds). Let `S` and `S'` be twisting chain systems on the trajectory spaces over
which cell chain systems represent fundamental classes of the Latour cells relative to their
boundaries. Then `S'` is homotopic to the gauge transformation of `S` by units attached to the
critical points. -/
theorem exists_nonempty_homotopy_gauge_of_cellChainSystem :
    ∃ u : criticalPoints 𝓘(ℝ, E) f → kˣ, Nonempty ((S.gauge u).Homotopy S') := by
  obtain ⟨u, -, hu⟩ :=
    h.exists_units_smul_eq_of_cellChainSystem hf hc hdense hS hS' hν hν' hΓ hΓ'
  refine ⟨u, h.nonempty_homotopy_of_isRepresenting hf hc hdense (hS.gauge u) ?_⟩
  refine (TwistingChainSystem.isRepresenting_iff _ _).2 fun x y hyx ↦ ?_
  rw [← hu x y (Nat.cast_lt.1 hyx)]
  exact (TwistingChainSystem.isRepresenting_iff _ _).1 hS' x y hyx

/-- **The DG Morse complex does not depend on the representing chain system**, over every
commutative ring `k` and in every index difference. Let `S` and `S'` be twisting chain systems on
the trajectory spaces over which cell chain systems represent fundamental classes of the Latour
cells relative to their boundaries. Then for every DG local system `𝓕` the DG Morse complexes of `S`
and `S'` are isomorphic. In particular the integral DG Morse complex depends neither on the
fundamental chains of the trajectory spaces nor on the orientations of the unstable manifolds. -/
theorem nonempty_dgMorseComplex_iso_of_cellChainSystem
    {Y : Type*} [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀) (𝓕 : DGLocalSystem Y y₀ k) :
    Nonempty (hX.dgMorseComplex hf hdense hθ hc S 𝓕 ≅ hX.dgMorseComplex hf hdense hθ hc S' 𝓕) := by
  obtain ⟨u, -, hu⟩ :=
    h.exists_units_smul_eq_of_cellChainSystem hf hc hdense hS hS' hν hν' hΓ hΓ'
  exact h.nonempty_dgMorseComplex_iso_of_isRepresenting_gauge hf hc hdense u hu hS hS' hθ 𝓕

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
