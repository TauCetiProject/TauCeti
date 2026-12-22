/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LocalToGlobal.Chamber
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Face

/-!
# Kirwan convexity on the closed Weyl chamber, by closure from the principal face

Let a compact connected Lie group `G` act smoothly on a symplectic manifold `(M, σ)`, with
equivariant momentum map `μ : M → 𝔤*`. Fix a maximal torus `T`, an `Ad`-invariant form `B` with
trivial left radical, a root-plane decomposition `𝔤 = t + Σ F_i` with roots `α_i`, and a regular
`X ∈ t`, with closed Weyl chamber `C`. Kirwan's convexity theorem says that the image of the chamber
map `μ₊ : M → C` (`TauCeti.IsRootPlaneDecomposition.chamberMap`) is a convex polytope when `M` is
compact and connected. This file proves its convexity, and the connectedness of its fibres over the
principal face, for proper `μ₊`, from local convexity of `μ₊` on a dense connected set of points.
The argument is the principal cross-section argument of Lerman–Meinrenken–Tolman–Woodward
(Theorem 3.7 and the proof of Theorem 1.1).

**The principal face.** Let `s` be the set of roots that do not vanish on the whole image of `μ₊`.
The image lies in the face `{p ∈ C | α_i(p) = 0 for i ∉ s}`, the smallest face of `C` containing
it, whose relative interior Lerman–Meinrenken–Tolman–Woodward call the principal wall. Its open
star `W` is the open chamber of `X` for the roots `α_i`, `i ∈ s`, and `μ₊` maps `μ₊⁻¹(W)` into the
relative interior of the principal face.

Suppose now that every point of a dense preconnected set `P ⊆ M` lies in a convexity chart of `μ₊`
(`TauCeti.IsConvexChart`).

* **Density and connectedness of `μ₊⁻¹(W)`.** The preimage `μ₊⁻¹(W)` is dense and preconnected
  (`TauCeti.dense_preimage_openChamber_of_isConvexChart`,
  `TauCeti.isPreconnected_preimage_openChamber_of_isConvexChart`).
* **Convexity by closure.** Let `p = μ₊ x₀` for a point `x₀` over `W`. The roots vanishing at `p`
  are those vanishing on the whole image, so they vanish at every value of `μ₊`, and `μ₊` maps every
  connected component of `μ₊⁻¹(W)` onto a convex set
  (`convex_image_connectedComponentIn_chamberMap_of_apply_eq_zero`).
  As `μ₊⁻¹(W)` is preconnected, it is its own component, so `μ₊(μ₊⁻¹(W))` is convex. As `μ₊⁻¹(W)`
  is dense and `μ₊` is closed, the image of `μ₊` is the closure of `μ₊(μ₊⁻¹(W))`, hence convex
  (`TauCeti.IsRootPlaneDecomposition.convex_range_chamberMap_of_isConvexChart`).
* **Fibres over the principal face.** For the same reason the fibres of `μ₊` over the points of
  `W` are preconnected
  (`isPreconnected_preimage_chamberMap_singleton_of_isConvexChart`).

The points of the principal orbit type form a dense set (`ProperSMul.dense_principalPoints`), which
is preconnected when `M` is (`ProperSMul.isPreconnected_principalPoints`). In the local normal form
near a principal orbit, `μ₊` is the chamber map of a coadjoint representation restricted to an
invariant subspace, so it has a convexity chart around every principal point; this is the local
content of Lemma 3.8 of Lerman–Meinrenken–Tolman–Woodward, and it is not proved here. At the points
near which `μ₊` stays on one face, for instance over the open chamber, the charts are known
(`exists_isConvexChart_coe_chamberMap_of_eventually_apply_eq_zero`).

For a nonzero coadjoint orbit of `SU(2)`, a sphere, the chamber map is constant
(`TauCeti.IsRootPlaneDecomposition.chamberMap_orbitMap`), so the whole sphere is a convexity chart,
and the image is a point of the chamber.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `dense_setOf_chamberMap_mem_openChamber_of_isConvexChart`,
  `isPreconnected_setOf_chamberMap_mem_openChamber_of_isConvexChart`: if the chamber map has
  convexity charts around the points of a dense preconnected set, the preimage of the open star of
  the principal face is dense and preconnected.
* `convex_range_chamberMap_of_isConvexChart`: the image of a proper chamber map of a Hamiltonian
  space is then convex.
* `isPreconnected_preimage_chamberMap_singleton_of_isConvexChart`: its fibres over the open star of
  the principal face are then preconnected.

## References

* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Non-abelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Theorems 1.1 and 3.7 (arXiv:dg-ga/9603015).
* F. Kirwan, *Convexity properties of the moment mapping, III*, Invent. Math. 77 (1984), 547–552.
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Set Topology
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

open Lie
open scoped IsMulCommutative

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

-- Use the module topology on the algebraic dual in the chamber-map continuity lemmas.
private local instance : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _

private local instance : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0) {M : Type*} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

include hD hT hB hsep hF ht hX in
/-- At a point `x₀` over the open chamber `W` of the roots not vanishing on the whole image of
`μ₊`, the roots vanishing at `μ₊ x₀` are those vanishing on the whole image. So the open chamber of
the roots not vanishing at `μ₊ x₀` is `W`, and the roots vanishing at `μ₊ x₀` vanish at every value
of `μ₊`. -/
private theorem openChamber_eq_and_apply_eq_zero {x₀ : M}
    (hx₀ : ((hD.chamberMap hT hB hsep hF ht hX μ x₀ : closedChamber α X) : t) ∈
      openChamber (fun i : {i | ∃ y, α i (hD.chamberMap hT hB hsep hF ht hX μ y : t) ≠ 0} ↦ α i)
        X) :
    openChamber (fun i : {i // α i (hD.chamberMap hT hB hsep hF ht hX μ x₀ : t) ≠ 0} ↦ α i) X =
        openChamber (fun i : {i | ∃ y, α i (hD.chamberMap hT hB hsep hF ht hX μ y : t) ≠ 0} ↦
          α i) X ∧
      ∀ y i, α i (hD.chamberMap hT hB hsep hF ht hX μ x₀ : t) = 0 →
        α i (hD.chamberMap hT hB hsep hF ht hX μ y : t) = 0 := by
  have hiff (i : ι) : α i (hD.chamberMap hT hB hsep hF ht hX μ x₀ : t) ≠ 0 ↔
      ∃ y, α i (hD.chamberMap hT hB hsep hF ht hX μ y : t) ≠ 0 :=
    ⟨fun hi ↦ ⟨x₀, hi⟩, fun hi ↦ apply_ne_zero_of_mem_openChamber hx₀ ⟨i, hi⟩⟩
  exact ⟨openChamber_subtype_congr hiff, fun y i hi ↦ not_not.1 fun hy ↦ (hiff i).2 ⟨y, hy⟩ hi⟩

variable [TopologicalSpace M]

include hD hT hB hsep hF ht hX in
/-- **The preimage of the principal face is dense.** Let `μ₊` be the chamber map of a continuous
map `μ : M → 𝔤*`, for instance a momentum map, and suppose that every point of a
dense preconnected set `P` lies in a convexity chart of `μ₊`, as every principal point does. Then
the points mapped into the open star of the principal face, the open chamber of the roots not
vanishing on the whole image of `μ₊`, are dense. -/
theorem dense_setOf_chamberMap_mem_openChamber_of_isConvexChart
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (hμ : Continuous μ) {P : Set M}
    (hP : IsPreconnected P) (hPd : Dense P)
    (hloc : letI : NormedAddCommGroup (GroupLieAlgebra I G) :=
        inferInstanceAs (NormedAddCommGroup E)
      letI : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
      ∀ x ∈ P, ∃ U, x ∈ U ∧ IsConvexChart
        (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) U) :
    Dense {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
      openChamber (fun i : {i | ∃ y, α i (hD.chamberMap hT hB hsep hF ht hX μ y : t) ≠ 0} ↦ α i)
        X} := by
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  have hch := (hD.continuous_chamberMap hT hB hsep hF ht hX hμ).subtypeVal
  exact dense_preimage_openChamber_of_isConvexChart
    (fun i ↦ (LinearMap.continuous_of_finiteDimensional (α i)).comp hch)
    (fun y ↦ (hD.chamberMap hT hB hsep hF ht hX μ y).property) (fun i _ ↦ hX i) hP hPd hloc

include hD hT hB hsep hF ht hX in
/-- **The preimage of the principal face is preconnected.** Let `μ₊` be the chamber map of a
continuous map `μ : M → 𝔤*`, for instance a momentum map, and suppose that every point of a dense
preconnected set `P` lies in a convexity chart of `μ₊`, as every principal point does.
Then the points mapped into the open star of the principal face, the open chamber of the roots not
vanishing on the whole image of `μ₊`, form a preconnected set. -/
theorem isPreconnected_setOf_chamberMap_mem_openChamber_of_isConvexChart
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (hμ : Continuous μ) {P : Set M}
    (hP : IsPreconnected P) (hPd : Dense P)
    (hloc : letI : NormedAddCommGroup (GroupLieAlgebra I G) :=
        inferInstanceAs (NormedAddCommGroup E)
      letI : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
      ∀ x ∈ P, ∃ U, x ∈ U ∧ IsConvexChart
        (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) U) :
    IsPreconnected {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
      openChamber (fun i : {i | ∃ y, α i (hD.chamberMap hT hB hsep hF ht hX μ y : t) ≠ 0} ↦ α i)
        X} := by
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  have hch := (hD.continuous_chamberMap hT hB hsep hF ht hX hμ).subtypeVal
  exact isPreconnected_preimage_openChamber_of_isConvexChart
    (fun i ↦ (LinearMap.continuous_of_finiteDimensional (α i)).comp hch)
    (fun y ↦ (hD.chamberMap hT hB hsep hF ht hX μ y).property) hP hPd hloc

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] [T2Space M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}

include hD hT hB hsep hF ht hX in
/-- **Kirwan convexity on the closed Weyl chamber, from local convexity.** Let a compact connected
Lie group `G` act smoothly on a symplectic manifold `(M, σ)`, with equivariant momentum map `μ`,
and let `μ₊` be its chamber map for a maximal torus `T`, assumed proper (as it is when `M` is
compact). If every point of a dense preconnected set `P ⊆ M` lies in a convexity chart of `μ₊`, as
every principal point does, then the image of `μ₊` is convex: it is the closure of the convex
image of the dense preconnected preimage of the open star of the principal face. -/
theorem convex_range_chamberMap_of_isConvexChart
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    {P : Set M} (hP : IsPreconnected P) (hPd : Dense P)
    (hloc : letI : NormedAddCommGroup (GroupLieAlgebra I G) :=
        inferInstanceAs (NormedAddCommGroup E)
      letI : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
      ∀ x ∈ P, ∃ U, x ∈ U ∧ IsConvexChart
        (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) U) :
    Convex ℝ (range fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [range_eq_empty]
    exact convex_empty
  have hd := hD.dense_setOf_chamberMap_mem_openChamber_of_isConvexChart hT hB hsep hF ht hX
    h.toIsMomentMap.continuous hP hPd hloc
  obtain ⟨x₀, hx₀⟩ := hd.nonempty
  obtain ⟨hW, hface⟩ := hD.openChamber_eq_and_apply_eq_zero hT hB hsep hF ht hX hx₀
  -- `μ₊⁻¹(W)` is preconnected, so it is its own component, and its image is convex.
  have hconv := hD.convex_image_connectedComponentIn_chamberMap_of_apply_eq_zero hT hB hsep hF ht
    hX h hσ hproper (fun y _ i hi ↦ hface y i hi) x₀
  rw [hW, (hD.isPreconnected_setOf_chamberMap_mem_openChamber_of_isConvexChart hT hB hsep hF ht hX
    h.toIsMomentMap.continuous hP hPd hloc).connectedComponentIn hx₀] at hconv
  -- As `μ₊⁻¹(W)` is dense and `μ₊` is closed, the image of `μ₊` is the closure of its image.
  convert hconv.closure using 1
  refine subset_antisymm ?_
    (closure_minimal (image_subset_range _ _) hproper.isClosedMap.isClosed_range)
  rw [← image_univ, ← hd.closure_eq]
  exact image_closure_subset_closure_image hproper.continuous

include hD hT hB hsep hF ht hX in
/-- **Preconnected fibres over the principal face.** Let a compact connected Lie group `G` act
smoothly on a symplectic manifold `(M, σ)`, with equivariant momentum map `μ`, and let `μ₊` be its
chamber map for a maximal torus `T`, assumed proper (as it is when `M` is compact). If every point
of a dense preconnected set `P ⊆ M` lies in a convexity chart of `μ₊`, as every principal point
does, then the fibres of `μ₊` over the open star of the principal face, the open chamber of the
roots not vanishing on the whole image of `μ₊`, are preconnected. -/
theorem isPreconnected_preimage_chamberMap_singleton_of_isConvexChart
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    {P : Set M} (hP : IsPreconnected P) (hPd : Dense P)
    (hloc : letI : NormedAddCommGroup (GroupLieAlgebra I G) :=
        inferInstanceAs (NormedAddCommGroup E)
      letI : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
      ∀ x ∈ P, ∃ U, x ∈ U ∧ IsConvexChart
        (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) U)
    {q : t} (hq : q ∈ openChamber
      (fun i : {i | ∃ y, α i (hD.chamberMap hT hB hsep hF ht hX μ y : t) ≠ 0} ↦ α i) X) :
    IsPreconnected
      ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ⁻¹' {q}) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [eq_empty_of_isEmpty (_ ⁻¹' _)]
    exact isPreconnected_empty
  obtain ⟨x₀, hx₀⟩ := (hD.dense_setOf_chamberMap_mem_openChamber_of_isConvexChart hT hB hsep hF ht
    hX h.toIsMomentMap.continuous hP hPd hloc).nonempty
  obtain ⟨hW, hface⟩ := hD.openChamber_eq_and_apply_eq_zero hT hB hsep hF ht hX hx₀
  have hfib :=
    hD.isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton_of_apply_eq_zero hT
      hB hsep hF ht hX h hσ hproper (fun y _ i hi ↦ hface y i hi) x₀ q
  rw [hW, (hD.isPreconnected_setOf_chamberMap_mem_openChamber_of_isConvexChart hT hB hsep hF ht hX
    h.toIsMomentMap.continuous hP hPd hloc).connectedComponentIn hx₀] at hfib
  -- The fibre over a point of the open star lies in the preimage of the open star.
  convert hfib using 1
  refine (inter_eq_right.2 fun y hy ↦ ?_).symm
  simp only [mem_preimage, mem_singleton_iff] at hy
  rwa [mem_ofPred_eq, hy]

end TauCeti.IsRootPlaneDecomposition
