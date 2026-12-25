/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LocalToGlobal.Operations
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.LocalCrossSection
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Wall

import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Invariance

/-!
# Kirwan convexity over a face of the Weyl chamber

Let a compact connected Lie group `G` act smoothly on a symplectic manifold `(M, σ)`, with
equivariant momentum map `μ : M → 𝔤*`. Fix a maximal torus `T`, an `Ad`-invariant form `B` with
trivial left radical, a root-plane decomposition `𝔤 = t + Σ F_i` with roots `α_i`, and a regular
`X ∈ t`, with closed Weyl chamber `C`. The chamber map `μ₊ : M → C`
(`TauCeti.IsRootPlaneDecomposition.chamberMap`) sends `x` to the point of `C` whose covector lies in
the coadjoint orbit of `μ x`. Over the open chamber `μ₊` has convexity charts
(`TauCeti.IsRootPlaneDecomposition.exists_isConvexChart_coe_chamberMap`). This file proves local
and global convexity of `μ₊` where it stays on one face of `C`; the face of a point `p ∈ C` is cut
out by the roots vanishing at `p`.

* **Local convexity on a face.** If every root vanishing at `μ₊ x` vanishes at `μ₊ y` for all `y`
  near `x`, so that near `x` the chamber map stays on the face of `μ₊ x`, then `x` lies in a
  convexity chart of `μ₊`, read in `t`
  (`TauCeti.IsRootPlaneDecomposition.exists_isConvexChart_coe_chamberMap_of_eventually_apply_eq_zero`).
  For `μ₊ x` in the open chamber the condition is empty.
* **Convexity over the open star of a face.** For `p ∈ t` let `W_p` be the open chamber of the
  roots not vanishing at `p`: the points of `t` at which each of these roots has its sign at `X`.
  For `p ∈ C` its trace on `C` is the open star of the face of `p`, the union of the faces whose
  closure contains it. Suppose that the roots vanishing at `p` vanish at every value of `μ₊` in
  `W_p`. If `μ₊` is proper, as it is for compact `M`, it maps each connected component of
  `μ₊⁻¹(W_p)` onto a convex subset of `t`, and its fibres in such a component are preconnected.

For `p` in the open chamber, `W_p` is the open chamber and the condition is empty. The condition
holds for every `p` in the relative interior of the principal face, the smallest face of `C`
containing the image of `μ₊`, and the convexity of the image of `μ₊⁻¹(W_p)` is then the heart of
the proof of Kirwan's theorem by the principal cross-section. That `μ₊⁻¹(W_p)` is connected and
dense for such `p`, which needs the principal orbit type, is not treated here.

**The local charts.** Put `p = μ₊ x`, let `𝔪_p` be the image of `ad p`, and let `Y_p` be the
symplectic cross-section along `𝔪_p`, a Hamiltonian space of the coadjoint stabilizer `G_p` of
`B p`, which contains the torus `T`. Some translate `z = g • x` lies in `Y_p` with `μ z = B p`.

* On all of `Y_p` the torus momentum map `y ↦ μ y ∘ dι` does not determine `μ₊`, where `dι` is the
  differential of the inclusion of `T`. It does near `z`. The points `y ∈ Y_p` with
  `μ (k • y) = B q` for some `k ∈ G_p` and some `q ∈ C` in the open star of `p` form an open subset
  of `Y_p` (`isOpen_setOf_exists_mem_stabilizer_apply_smul_eq`). If moreover `q` lies on the face
  of `p`, then `G_p` fixes `B q` (`stabilizer_coadjointRepresentation_apply_le_iff`), so
  `μ y = B q = B (μ₊ y)`.
* So `z` has a `T`-invariant open neighbourhood `N` in `M` whose cross-section
  `Y = {y ∈ N | μ y ∈ 𝔪_p°}` has `μ y = B (μ₊ y)` throughout
  (`exists_opens_forall_apply_eq_chamberMap`). On the Hamiltonian torus space `Y`
  the torus convexity theorem (`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`) gives
  convexity charts of `μ₊`, read through the isomorphism `p ↦ (B p) ∘ dι` from `t` onto the dual of
  the Lie algebra of `T`.
* Such a chart is open in `Y_p`, and its saturation under `G` is a convexity chart of `μ₊` in `M`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isConvexChart_univ_smul_image_coe_crossSection_range_ad`).

The global statements follow from the local-to-global principle on the open convex set `W_p`
(`IsProperMap.convex_image_connectedComponentIn_of_isConvexChart`).

Near a point at which `μ₊` leaves the face of its value the torus no longer determines `μ₊`. For
`SU(3)` acting on `ℂ³`, the chamber map sends the origin to `0` and its other points to a ray in a
wall, while the torus momentum map on `Y_0 = ℂ³` has image all of `t*`. Local convexity at such
points is a consequence of the global theorem.

## Main results

All in the namespace `TauCeti.IsRootPlaneDecomposition`.

* `exists_opens_forall_apply_eq_chamberMap`: near a point `z` with `μ z = B p` over which the
  chamber map stays on the face of `p`, the cross-section along the image of `ad p` has
  `μ y = B (μ₊ y)`.
* `eventually_forall_apply_eq_zero_of_mem_openChamber`: if the roots vanishing at `p` vanish at
  every value of the chamber map in the open star `W_p`, then near a point over `W_p` the chamber
  map stays on the face of its value.
* `exists_isConvexChart_coe_chamberMap_of_eventually_apply_eq_zero`: local convexity of the
  chamber map at a point near which it stays on the face of its value.
* `convex_image_connectedComponentIn_chamberMap_of_apply_eq_zero`: a proper chamber map whose
  values in `W_p` are killed by the roots vanishing at `p` has convex image on every connected
  component of `μ₊⁻¹(W_p)`.
* `isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton_of_apply_eq_zero`: its
  fibres there are preconnected.

## References

* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Theorem 3.7 and Section 5 (arXiv:dg-ga/9603015) (the principal
  cross-section).
* J. Hilgert, K.-H. Neeb, W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Mathematica 94 (1994), 129–180, Lemmas 6.6 and 6.12.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Set Filter Topology
open scoped Manifold ContDiff Pointwise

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

/-! ### The cross-section over a face -/

section RootPlanes

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {t : Submodule ℝ (GroupLieAlgebra I G)}
  {ι : Type*} [Finite ι] {α : ι → Dual ℝ t} {F : ι → Submodule ℝ (GroupLieAlgebra I G)}
  {J : (i : ι) → Module.End ℝ (F i)}

/-- Let `k` fix `B p` under the coadjoint action, and let every root vanishing at `p` vanish at
`q ∈ t`. If `ν (k • y) = B q` for a coadjoint-equivariant map `ν`, then `ν y = B q`, since the
coadjoint stabilizer of `B p` fixes `B q`. -/
private theorem apply_eq_of_apply_smul_eq_of_mem_stabilizer
    (hD : IsRootPlaneDecomposition B t α F J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2) {N : Type*} [MulAction G N]
    {ν : N → Dual ℝ (GroupLieAlgebra I G)}
    (hν : ∀ (g : G) (x : N), ν (g • x) = coadjointRepresentation ℝ I G g (ν x)) {k : G} {y : N}
    {p q : t} (hk : k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p))
    (hpq : ∀ i, α i p = 0 → α i q = 0) (hy : ν (k • y) = B q) : ν y = B q := by
  have hV (i : ι) : F i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)
  have hkq := (hD.stabilizer_coadjointRepresentation_apply_le_iff hB hsep hV p q).2 hpq hk
  rw [← inv_smul_smul k y, hν, hy]
  exact Representation.mem_stabilizer.mp (Subgroup.inv_mem _ hkq)

end RootPlanes

variable [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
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
  {X : t} (hX : ∀ i, α i X ≠ 0)
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}

include hD hT hB hsep hF ht hX in
/-- **A `T`-invariant neighbourhood whose cross-section lies over a face.** Let `p` be a point of
the closed chamber and `μ z = B p`, and suppose that near `z` every root vanishing at `p` vanishes
at `μ₊ y`. Then `z` has a `T`-invariant open neighbourhood `N` in the Kirillov locus along the image
`𝔪_p` of `ad p` such that `μ y = B (μ₊ y)` at every point `y ∈ N` with `μ y ∈ 𝔪_p°`. -/
theorem exists_opens_forall_apply_eq_chamberMap (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) {p : t} (hp : p ∈ closedChamber α X) {z : M} (hz : μ z = B p)
    (hface : ∀ᶠ y in 𝓝 z, ∀ i, α i p = 0 →
      α i ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) = 0) :
    ∃ N : TopologicalSpace.Opens M, z ∈ N ∧ (∀ g ∈ T, ∀ y ∈ N, g • y ∈ N) ∧
      N ≤ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
      ∀ y ∈ N, μ y ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator →
        μ y = B (hD.chamberMap hT hB hsep hF ht hX μ y : t) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hK := forall_adjointContinuousLinearMap_mem_range_ad hB hsep (p : GroupLieAlgebra I G)
  have hTp := le_stabilizer_coadjointRepresentation_apply hB ht p
  -- The points of `Y_p` lying over the open star of `p` form an open subset of `Y_p`.
  have hopen := hD.isOpen_setOf_exists_mem_stabilizer_apply_smul_eq hT hB hsep hF ht hX p h (by
    -- The charts of the balanced product `G ×_{G_p} Y_p` and of `G_p` are not instances: the local
    -- diffeomorphism supplies them, as in `isOpenMap_liftRightTranslation_crossSection_range_ad`.
    apply +allowSynthFailures IsLocalHomeomorph.isLocallyInjective
    apply +allowSynthFailures IsLocalDiffeomorph.isLocalHomeomorph
    exact h.isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad hσ hB hsep p
      (EmbeddedLieSubgroupData.ofIsClosed (I := I)
        (isClosed_stabilizer_coadjointRepresentation I (B p))) rfl)
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.mp hface
  obtain ⟨N₀, hN₀o, hN₀⟩ :=
    isOpen_induced_iff.mp (hopen.inter (hOo.preimage continuous_subtypeVal))
  have hzK := h.toIsMomentMap.mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq
    hD (lieInvariant_of_isInvariantForm_adjointRepresentation hB) (fun _ hi ↦ hi) hz
  refine ⟨⟨(T : Set G) • (N₀ ∩ h.kirillovOpens _),
      (hN₀o.inter (h.kirillovOpens _).isOpen).smul_left⟩,
    ⟨1, T.one_mem, z, ⟨?_, hzK.1⟩, one_smul G z⟩, ?_, ?_, ?_⟩
  · refine (Set.ext_iff.mp hN₀ ⟨z, hzK⟩).mpr
      ⟨⟨1, Subgroup.one_mem _, p, hp, fun _ hi ↦ hi, ?_⟩, hzO⟩
    rwa [one_smul]
  · rintro g hg _ ⟨τ, hτ, w, hw, rfl⟩
    exact ⟨g * τ, T.mul_mem hg hτ, w, hw, mul_smul g τ w⟩
  · rintro _ ⟨τ, hτ, w, hw, rfl⟩
    exact h.smul_mem_kirillovOpens hK τ (hTp hτ) w hw.2
  · rintro _ ⟨τ, hτ, w, ⟨hw₀, hwK⟩, rfl⟩ hμS
    have hwS := h.apply_smul_mem_dualAnnihilator hK (hTp (T.inv_mem hτ)) hμS
    rw [inv_smul_smul] at hwS
    -- `w` lies over a point `q` of the face of `p`, and `G_p` fixes `B q`.
    obtain ⟨⟨k, hk, q, hq, -, hkw⟩, hwO⟩ := (Set.ext_iff.mp hN₀ ⟨w, hwK, hwS⟩).mp hw₀
    have hwq : ((hD.chamberMap hT hB hsep hF ht hX μ w : closedChamber α X) : t) = q := by
      rw [← hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul k,
        hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hq hkw]
    have hμw := hD.apply_eq_of_apply_smul_eq_of_mem_stabilizer hB hsep hF h.apply_smul hk
      (fun i hi ↦ hwq ▸ hO w hwO i hi) hkw
    rw [hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul, hwq,
      apply_smul_eq_of_mem_torus hB ht h.apply_smul hτ hμw, hμw]

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] in
include hD hT hB hsep hF ht hX in
/-- **The chamber map stays on its face over the open star.** Let `p ∈ t`, and let `W_p` be the
open chamber of the roots not vanishing at `p`. If the roots vanishing at `p` vanish at every value
of the chamber map `μ₊` of an equivariant momentum map in `W_p`, then near a point `y` over `W_p`
the chamber map stays on the face of `μ₊ y`: every root vanishing at `μ₊ y` vanishes at `μ₊ y'` for
all `y'` near `y`. -/
theorem eventually_forall_apply_eq_zero_of_mem_openChamber (h : σ.IsEquivariantMomentMap μ) {p : t}
    (hface : ∀ y, ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
        openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X →
      ∀ i, α i p = 0 → α i ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) = 0)
    {y : M} (hy : ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
      openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X) :
    ∀ᶠ y' in 𝓝 y, ∀ i, α i ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) = 0 →
      α i ((hD.chamberMap hT hB hsep hF ht hX μ y' : closedChamber α X) : t) = 0 := by
  have hWo : IsOpen (openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X) :=
    isOpen_openChamber fun i ↦ LinearMap.continuous_of_finiteDimensional (α i)
  have hch := (hD.continuous_chamberMap hT hB hsep hF ht hX h.toIsMomentMap.continuous).subtypeVal
  -- Near `y` the chamber map stays over `W_p`, so on the face of `p`, which is the face of `μ₊ y`:
  -- a root vanishing at `μ₊ y ∈ W_p` vanishes at `p`.
  exact eventually_of_mem ((hWo.preimage hch).mem_nhds hy) fun y' hy' i hi ↦
    hface y' hy' i (by_contra fun hp ↦ apply_ne_zero_of_mem_openChamber hy ⟨i, hp⟩ hi)

-- The tangent Lie algebra is the tangent space at the identity, definitionally the model
-- space. Use its norm to read the chamber map in the normed space `t`.
private local instance : NormedAddCommGroup (GroupLieAlgebra I G) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)

include hD hT hB hsep hF ht hX in
/-- **Convexity charts on a cross-section over a face.** Let `T` preserve a subspace `S` of `𝔤`,
and let `N` be a `T`-invariant open subset of the Kirillov locus along `S` such that
`μ y = B (μ₊ y)` at every point `y ∈ N` with `μ y ∈ S°`. Then the chamber map, read in `t`, has a
convexity chart around every point of the cross-section `{y ∈ N | μ y ∈ S°}`, for a Lie group
structure `d` on `T`. -/
private theorem exists_isConvexChart_coe_crossSection_of_forall_apply_eq
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (d : EmbeddedLieSubgroupData I T F')
    {S : Submodule ℝ (GroupLieAlgebra I G)}
    (hTS : ∀ g ∈ T, ∀ Z ∈ S, adjointContinuousLinearMap (I := I) g Z ∈ S)
    (N : TopologicalSpace.Opens M) (hN : ∀ g ∈ T, ∀ y ∈ N, g • y ∈ N)
    (hNK : N ≤ h.kirillovOpens S)
    (hNμ : ∀ y ∈ N, μ y ∈ S.dualAnnihilator →
      μ y = B (hD.chamberMap hT hB hsep hF ht hX μ y : t))
    (z : {x : M // x ∈ N ∧ μ x ∈ S.dualAnnihilator}) :
    ∃ W, z ∈ W ∧ IsConvexChart
      ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ∘
        Subtype.val) W := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isTorus.isCompact
  have : IsTopologicalGroup T := topologicalGroup_of_lieGroup 𝓘(ℝ, F') ∞
  have hreg : ∀ y ∈ N, μ y ∈ S.dualAnnihilator →
      Surjective (S.dualRestrict ∘ₗ h.differential y) := fun y hy ↦
    h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ.isNondegenerate y (hNK hy)
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E' - finrank ℝ S = n := ⟨_, rfl⟩
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := h.crossSectionMulAction hTS N hN
  have := h.contMDiffSMul_crossSection hTS N hN hreg hn d.contMDiff_subtypeVal
  -- The torus preserves `σ`, so the cross-section is a Hamiltonian torus space.
  have hHam := h.hamiltonianTorusData_crossSection hTS N hN hreg hn d.contMDiff_subtypeVal
    fun g hg ↦ h.toIsMomentMap.mpullback_smul_of_mem_connectedComponent hσ.isClosed
      (hT.isTorus.isConnected.isPreconnected.subset_connectedComponent T.one_mem hg)
  have hsymp := h.isSymplectic_mpullback_coe_crossSection (fun y _ _ ↦ h.momentCocycle_eq_zero y)
    (fun _ hy _ ↦ (SmoothTwoForm.IsMomentMap.mem_kirillovOpens _).1 (hNK hy)) hn hσ
  obtain ⟨W, hzW, hW⟩ := hHam.toIsMomentMap.exists_isConvexChart hsymp hHam.mpullback_smul z
  obtain ⟨Ψ, hΨ⟩ := d.exists_continuousLinearEquiv_comp_groupLieAlgebraMap ht
    (hD.separatingLeft_restrict (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep
      (ne_zero_of_forall_apply_ne_zero hX))
  -- On the cross-section the torus momentum map is `Ψ ∘ μ₊`.
  have hΨW : IsConvexChart (Ψ ∘ (fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ∘ Subtype.val) W :=
    hW.congr fun y _ ↦ by
      simp only [Function.comp_apply]
      rw [hΨ]
      -- `LinearMap.toContinuousLinearMap` acts on `F'` here and on the Lie algebra of `T` in
      -- `hΨ`, which is `F'` by definition.
      exact congrArg (fun ν ↦ (LinearMap.toContinuousLinearMap
        (ν.comp (T.subtype.groupLieAlgebraMap 𝓘(ℝ, F') I).toLinearMap) : StrongDual ℝ F'))
        (hNμ y y.property.1 y.property.2)
  exact ⟨W, hzW, (hΨW.continuousLinearEquiv_comp Ψ.symm).congr fun y _ ↦ Ψ.symm_apply_apply _⟩

/-! ### Local convexity on a face -/

include hD hT hB hsep hF ht hX in
/-- **Local convexity of the chamber map on a face.** Let a compact connected Lie group `G` act
smoothly on a symplectic manifold `(M, σ)`, with equivariant momentum map `μ`, and let `μ₊` be its
chamber map for a maximal torus `T`. Let `x ∈ M` be a point such that every root vanishing at
`μ₊ x` vanishes at `μ₊ y` for all `y` near `x`: near `x` the chamber map stays on the face of the
closed Weyl chamber through `μ₊ x`. Then `x` lies in a convexity chart of `μ₊`, read in `t`: near
`x`, the chamber map is open onto a convex set, with preconnected fibres. -/
theorem exists_isConvexChart_coe_chamberMap_of_eventually_apply_eq_zero
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) {x : M}
    (hx : ∀ᶠ y in 𝓝 x, ∀ i,
      α i ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) = 0 →
        α i ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) = 0) :
    letI : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
    letI : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
        U := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  let ch := fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)
  have hch (g : G) (y : M) : ch (g • y) = ch y :=
    congrArg Subtype.val (hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul g y)
  have hK := forall_adjointContinuousLinearMap_mem_range_ad hB hsep (ch x : GroupLieAlgebra I G)
  have hTp := le_stabilizer_coadjointRepresentation_apply hB ht (ch x)
  obtain ⟨g, hgx, -, hgS⟩ :=
    hD.exists_smul_mem_crossSection_range_ad_chamberMap hT hB hsep hF ht hX h x
  -- The chamber map is invariant, so it stays on the face of `ch x` near `g • x` as well.
  have hface : ∀ᶠ y in 𝓝 (g • x), ∀ i, α i (ch x) = 0 → α i (ch y) = 0 := by
    have hc : Tendsto (g⁻¹ • ·) (𝓝 (g • x)) (𝓝 x) := by
      simpa using (continuous_const_smul g⁻¹).tendsto (g • x)
    filter_upwards [hc.eventually hx] with y hy i hi
    rw [← hch g⁻¹ y]
    exact hy i hi
  obtain ⟨N, hzN, hNT, hNK, hNμ⟩ := hD.exists_opens_forall_apply_eq_chamberMap hT hB hsep hF ht
    hX h hσ.isNondegenerate (hD.chamberMap hT hB hsep hF ht hX μ x).property hgx hface
  obtain ⟨W, hzW, hW⟩ := hD.exists_isConvexChart_coe_crossSection_of_forall_apply_eq hT hB hsep
    hF ht hX h hσ (EmbeddedLieSubgroupData.ofIsClosed (I := I) hT.isTorus.isClosed)
    (fun τ hτ ↦ hK τ (hTp hτ)) N hNT hNK hNμ ⟨g • x, hzN, hgS⟩
  -- The cross-section over `N` is an open subset of the cross-section `Y_{ch x}`.
  let S := LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) (ch x))
  let ι : {y : M // y ∈ N ∧ μ y ∈ S.dualAnnihilator} →
      {y : M // y ∈ h.kirillovOpens S ∧ μ y ∈ S.dualAnnihilator} :=
    fun y ↦ ⟨y, hNK y.property.1, y.property.2⟩
  have hι : IsOpenMap ι := fun V hV ↦ by
    obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.mp hV
    refine isOpen_induced_iff.mpr ⟨V' ∩ N, hV'o.inter N.isOpen, Set.ext fun y ↦ ⟨?_, ?_⟩⟩
    · exact fun hy ↦ ⟨⟨y, hy.2, y.property.2⟩, hy.1, rfl⟩
    · rintro ⟨y', hy', rfl⟩
      exact ⟨hy', y'.property.1⟩
  have hV : IsConvexChart (ch ∘ Subtype.val) (ι '' W) :=
    hW.image_of_isOpenMap (π := ι) (continuous_subtypeVal.subtype_mk _) hι
  refine ⟨_, ?_,
    h.isConvexChart_univ_smul_image_coe_crossSection_range_ad hσ.isNondegenerate hB hsep _ hch hV⟩
  exact mem_univ_smul_iff.mpr ⟨g, ι _, mem_image_of_mem ι hzW, rfl⟩

/-! ### Convexity over the open star of a face -/

include hD hT hB hsep hF ht hX in
/-- If the roots vanishing at `p` vanish at every value of the chamber map in the open chamber
`W_p` of the roots not vanishing at `p`, then every point over `W_p` lies in a convexity chart of
the chamber map contained in the preimage of `W_p`. -/
private theorem exists_isConvexChart_subset_preimage_openChamber
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic) {p : t}
    (hface : ∀ y, ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
        openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X →
      ∀ i, α i p = 0 → α i ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) = 0)
    {y : M} (hy : ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
      openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X) :
    ∃ U ⊆ (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ⁻¹'
        openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X, y ∈ U ∧
      IsConvexChart (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
        U := by
  have hWo : IsOpen (openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X) :=
    isOpen_openChamber fun i ↦ LinearMap.continuous_of_finiteDimensional (α i)
  have hch := (hD.continuous_chamberMap hT hB hsep hF ht hX h.toIsMomentMap.continuous).subtypeVal
  obtain ⟨U, hyU, hU⟩ := hD.exists_isConvexChart_coe_chamberMap_of_eventually_apply_eq_zero hT hB
    hsep hF ht hX h hσ
    (hD.eventually_forall_apply_eq_zero_of_mem_openChamber hT hB hsep hF ht hX h hface hy)
  -- Read the chart with the local norm instances, definitionally the model-space norms used in
  -- the statement of `exists_isConvexChart_coe_chamberMap_of_eventually_apply_eq_zero`.
  have hU' : IsConvexChart
      (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) U := hU
  exact ⟨U ∩ _, inter_subset_right, ⟨hyU, hy⟩,
    hU'.inter_preimage hch.continuousOn hWo convex_openChamber⟩

include hD hT hB hsep hF ht hX in
/-- **Convexity over the open star of a face.** Let a compact connected Lie group `G` act smoothly
on a symplectic manifold `(M, σ)`, with equivariant momentum map `μ`, and let `μ₊` be its chamber
map for a maximal torus `T`, proper as a map into `t`, as it is for compact `M`. Let `p ∈ t`, and
let `W_p` be the open chamber of the roots not vanishing at `p`; for `p` in the closed Weyl chamber,
its trace on the chamber is the open star of the face of `p`. If the roots vanishing at `p` vanish
at every value of `μ₊` in `W_p`, then `μ₊` maps every connected component of `μ₊⁻¹(W_p)` onto a
convex subset of `t`. -/
theorem convex_image_connectedComponentIn_chamberMap_of_apply_eq_zero
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    {p : t}
    (hface : ∀ y, ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
        openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X →
      ∀ i, α i p = 0 → α i ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) = 0)
    (x₀ : M) :
    Convex ℝ ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ''
      connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) :
        t) ∈ openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X} x₀) :=
  hproper.convex_image_connectedComponentIn_of_isConvexChart
    (isOpen_openChamber (α := fun i : {i // α i p ≠ 0} ↦ α i) fun _ ↦
      LinearMap.continuous_of_finiteDimensional _) convex_openChamber
    (fun _ hy ↦ hD.exists_isConvexChart_subset_preimage_openChamber hT hB hsep hF ht hX h hσ
      hface hy) x₀

include hD hT hB hsep hF ht hX in
/-- **Preconnected fibres over the open star of a face.** Let a compact connected Lie group `G` act
smoothly on a symplectic manifold `(M, σ)`, with equivariant momentum map `μ`, and let `μ₊` be its
chamber map for a maximal torus `T`, proper as a map into `t`, as it is for compact `M`. Let
`p ∈ t`, and let `W_p` be the open chamber of the roots not vanishing at `p`. If the roots vanishing
at `p` vanish at every value of `μ₊` in `W_p`, then the fibres of `μ₊` within every connected
component of `μ₊⁻¹(W_p)` are preconnected. -/
theorem isPreconnected_connectedComponentIn_inter_preimage_chamberMap_singleton_of_apply_eq_zero
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    {p : t}
    (hface : ∀ y, ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
        openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X →
      ∀ i, α i p = 0 → α i ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) = 0)
    (x₀ : M) (q : t) :
    IsPreconnected (connectedComponentIn {y | ((hD.chamberMap hT hB hsep hF ht hX μ y :
        closedChamber α X) : t) ∈ openChamber (fun i : {i // α i p ≠ 0} ↦ α i) X} x₀ ∩
      (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ⁻¹' {q}) :=
  hproper.isPreconnected_connectedComponentIn_inter_preimage_singleton_of_isConvexChart
    (isOpen_openChamber (α := fun i : {i // α i p ≠ 0} ↦ α i) fun _ ↦
      LinearMap.continuous_of_finiteDimensional _) convex_openChamber
    (fun _ hy ↦ hD.exists_isConvexChart_subset_preimage_openChamber hT hB hsep hF ht hX h hσ
      hface hy) x₀ q

end TauCeti.IsRootPlaneDecomposition
