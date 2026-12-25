/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LocalToGlobal.Operations
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.LocalCrossSection
public import TauCeti.Topology.Algebra.GroupAction.PrincipalPoints

import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType
import TauCeti.Geometry.Lie.Subgroup.Torus.Stabilizer
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.RegularValue.Factorization
import TauCeti.Geometry.Manifold.Submersion.ConvexChart
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.PrincipalIsotropy
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Wall
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
import TauCeti.RepresentationTheory.Continuous.InvariantNeighborhood

/-!
# Kirwan convexity near a principal point

Let a compact connected Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form
`σ`, with equivariant momentum map `μ : M → 𝔤*`. Fix a maximal torus `T`, an `Ad`-invariant form `B`
with trivial left radical, a root-plane decomposition `𝔤 = t + Σ F_i` with roots `α_i`, and a
regular `X ∈ t`, with closed Weyl chamber `C`. The chamber map `μ₊ : M → C`
(`TauCeti.IsRootPlaneDecomposition.chamberMap`) sends `x` to the point of `C` whose covector lies in
the coadjoint orbit of `μ x`. This file proves that every principal point `x` of `M`, a point near
which the orbit type is constant (`TauCeti.MulAction.principalPoints`), lies in a convexity chart
(`TauCeti.IsConvexChart`) of `μ₊`, read in `t`. This is the local convexity in Lemma 3.8 of
Lerman–Meinrenken–Tolman–Woodward.

Near a principal point the chamber map need not stay on the face of its value. For the action of `G`
on `T*G` by left translations every point is principal, and near a point with `μ₊ = 0` the chamber
map takes all values of the chamber near `0`. So the charts are not those of a torus momentum map,
and they are constructed here as follows.

**The construction.** Put `p = μ₊ x`, let `𝔪` be the image of `ad p`, let `Y_p` be the symplectic
cross-section along `𝔪`, and let `G_p` be the coadjoint stabilizer of `B p`, which is connected. A
translate `z` of `x` lies in `Y_p`, with `μ z = B p`. Let `𝔥` be the isotropy algebra of `z`.

* **The isotropy algebra is constant.** Since `z` is principal, `G_p` preserves `𝔥`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.adjointContinuousLinearMap_mem_isotropy`). A point
  `y` of `Y_p` near `z` has its stabilizer in `G_p`, and that stabilizer is conjugate in `G_p` to a
  subgroup of `G_z`, so to `G_z` as `z` is principal. Hence the isotropy algebra of `y` is `𝔥`. The
  component `μ^ξ` for `ξ ∈ 𝔥` has zero derivative wherever `ξ` lies in the isotropy algebra, so
  `μ^ξ` is constant on `Y_p` near `z`.
* **The moment map of `Y_p` is a submersion onto a subspace.** Let `A ⊆ 𝔤` be the subspace of the
  elements `B`-orthogonal to `𝔪` and to `𝔥`. By the first step `μ y = B (p + f y)` for `y` in `Y_p`
  near `z`, with `f y ∈ A`. The image of the differential of `μ` at `z` is the annihilator of `𝔥`,
  so `f : Y_p → A` is a submersion at `z`, and it has small convexity charts around `z`.
* **The adjoint quotient.** As `G_p` fixes `p` and preserves `A`, small open convex neighbourhoods
  `D` of `0` in `A` can be chosen invariant under `G_p`. For `w ∈ D` the group `G_p` moves `p + w`
  to a point of the chamber, and so `w ↦ (p + w)₊` maps `D` onto the convex set of the points `q` of
  the chamber with `q - p ∈ D`. The maps `q ↦ Ad_k q - p`, for `k ∈ G_p`, are sections of it
  covering `D`, so `D` is a convexity chart (`TauCeti.IsConvexChart.of_sections`).
* **Saturation.** On `Y_p` near `z` the chamber map is the composite `y ↦ (p + f y)₊`, so it has a
  convexity chart around `z` (`TauCeti.IsConvexChart.comp`), whose saturation under `G` is a
  convexity chart around `x`.

## Main results

* `TauCeti.IsRootPlaneDecomposition.exists_isConvexChart_coe_chamberMap_of_mem_principalPoints`:
  every principal point lies in a convexity chart of the chamber map.

## References

* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Non-abelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Lemma 3.8 (arXiv:dg-ga/9603015).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Set Filter Topology MulAction TauCeti.MulAction
open scoped Manifold ContDiff Pointwise

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

open Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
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

/-! ### The cross-section near a principal point -/

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-- The symplectic cross-section `Y_p` along the image of `ad p`: the points of the Kirillov locus
of that image at which `μ` annihilates it. -/
private abbrev CrossSectionAt (h : σ.IsEquivariantMomentMap μ) (p : GroupLieAlgebra I G) :
    Type _ :=
  {x : M // x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
    μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}

include hD hT hB hsep hF ht hX in
/-- **Near a point over the chamber, the cross-section is moved into the chamber by `G_p`.** Let
`p` be a point of the closed Weyl chamber and `z` a point of the symplectic cross-section `Y_p`
with `μ z = B p`. For `y` in `Y_p` near `z`, some `k` in the coadjoint stabilizer `G_p` of `B p`
moves `y` to a point with value `B q`, for a point `q` of the chamber in the open star of `p`. -/
private theorem eventually_exists_apply_smul_eq (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) {p : t} (hp : p ∈ closedChamber α X)
    (z : CrossSectionAt h p)
    (hz : μ z = B p) :
    ∀ᶠ y : CrossSectionAt h p in 𝓝 z, ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p),
      ∃ q ∈ closedChamber α X, (∀ i, α i p ≠ 0 → α i q ≠ 0) ∧ μ (k • (y : M)) = B q := by
  let : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  have hopen := hD.isOpen_setOf_exists_mem_stabilizer_apply_smul_eq hT hB hsep hF ht hX p h (by
    -- The charts of the balanced product `G ×_{G_p} Y_p` and of `G_p` are not instances: the local
    -- diffeomorphism supplies them, as in `isOpenMap_liftRightTranslation_crossSection_range_ad`.
    apply +allowSynthFailures IsLocalHomeomorph.isLocallyInjective
    apply +allowSynthFailures IsLocalDiffeomorph.isLocalHomeomorph
    exact h.isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad hσ hB hsep p
      (EmbeddedLieSubgroupData.ofIsClosed (I := I)
        (isClosed_stabilizer_coadjointRepresentation I (B p))) rfl)
  exact hopen.mem_nhds ⟨1, one_mem _, p, hp, fun _ hi ↦ hi, by rwa [one_smul]⟩

include hD hB hsep hF in
omit [I.Boundaryless] [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] in
/-- The stabilizer of a point `y` lies in `G_p` as soon as some `k` in `G_p` moves `y` to a point
with value `B q`, for a point `q` of the open star of `p`. -/
private theorem stabilizer_le_of_apply_smul_eq (h : σ.IsEquivariantMomentMap μ) {p q : t} {k : G}
    (hk : k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p))
    (hpq : ∀ i, α i p ≠ 0 → α i q ≠ 0) {y : M} (hy : μ (k • y) = B q) :
    stabilizer G y ≤ (coadjointRepresentation ℝ I G).stabilizer (B p) := by
  intro g hg
  have hV (i : ι) : F i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)
  have hle := (hD.stabilizer_coadjointRepresentation_apply_le_iff hB hsep hV q p).2
    fun i hi ↦ not_not.mp fun hp ↦ hpq i hp hi
  -- `k g k⁻¹` fixes `k • y`, hence its value `B q`.
  have hconj : k * g * k⁻¹ ∈ (coadjointRepresentation ℝ I G).stabilizer (B q) := by
    rw [Representation.mem_stabilizer, ← hy, ← h.apply_smul, smul_smul, inv_mul_cancel_right,
      mul_smul, mem_stabilizer_iff.mp hg]
  simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hk) (hle hconj)) hk

include hD hT hB hsep hF ht hX in
/-- **The isotropy algebra is constant on the cross-section near a principal point.** Let `p` be a
point of the closed Weyl chamber and `z` a principal point of the symplectic cross-section `Y_p`
with `μ z = B p`. Then the points of `Y_p` near `z` have the isotropy algebra of `z`. -/
private theorem eventually_isotropy_eq (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) {p : t} (hp : p ∈ closedChamber α X)
    (z : CrossSectionAt h p)
    (hz : μ z = B p) (hzP : (z : M) ∈ principalPoints G M) :
    ∀ᶠ y : CrossSectionAt h p in 𝓝 z, (InfinitesimalAction.fundamental I G I' M).isotropy (y : M) =
      (InfinitesimalAction.fundamental I G I' M).isotropy (z : M) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  set K := (coadjointRepresentation ℝ I G).stabilizer (B p)
  have hKcl : IsClosed (K : Set G) := isClosed_stabilizer_coadjointRepresentation I (B p)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcl.isCompact
  have : ProperSMul K M := properSMul_of_compactSpace K M
  -- `G_p` is a compact Lie group acting smoothly on `M`.
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hKcl
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  have hsmul : ContMDiff (I.prod I') I' ∞ fun q : G × M ↦ q.1 • q.2 :=
    ContMDiffSMul.contMDiff_smul
  have : ContMDiffSMul 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I' ∞ K M :=
    ⟨hsmul.comp (d.contMDiff_subtypeVal.prodMap contMDiff_id)⟩
  obtain ⟨U, hU, hzU, -, hstab⟩ :=
    ProperSMul.exists_isOpen_forall_exists_smul_mem_stabilizer_smul_le
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) I' (G := K) (z : M)
      ((ProperSMul.mem_principalPoints_iff I I').mp hzP)
  have hstable {k : G} (hk : k ∈ K) {ξ : GroupLieAlgebra I G}
      (hξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy (z : M)) :
      adjointContinuousLinearMap (I := I) k ξ ∈
        (InfinitesimalAction.fundamental I G I' M).isotropy (z : M) :=
    h.adjointContinuousLinearMap_mem_isotropy (hσ.nondegenerate_bilinFormAt _) hzP
      (isConnected_stabilizer_coadjointRepresentation (I := I) _).isPreconnected (by rwa [hz]) hξ
  filter_upwards [hD.eventually_exists_apply_smul_eq hT hB hsep hF ht hX h hσ hp z hz,
    continuous_subtypeVal.continuousAt.preimage_mem_nhds (hU.mem_nhds hzU)]
    with y ⟨k', hk', q, _, hpq, hkq⟩ hyU
  obtain ⟨⟨k, hk⟩, hkmin, hkle⟩ := hstab y hyU
  -- The stabilizer of `k • y` lies in `G_p`, so it is contained in `G_z`, and it equals `G_z`.
  have hleK : stabilizer G (k • (y : M)) ≤ K :=
    hD.stabilizer_le_of_apply_smul_eq hB hsep hF h (mul_mem hk' (inv_mem hk)) hpq
      (by rwa [mul_smul, inv_smul_smul])
  have hle : stabilizer G (k • (y : M)) ≤ stabilizer G (z : M) := fun g hg ↦
    hkle (show (⟨g, hleK hg⟩ : K) ∈ stabilizer K ((⟨k, hk⟩ : K) • (y : M)) from hg)
  have hiso := isotropy_fundamental_eq_of_stabilizer_eq (I := I) (I' := I')
    (hle.lt_or_eq.resolve_left hkmin)
  ext ξ
  rw [← adjointContinuousLinearMap_mem_isotropy_smul_iff (g := k), hiso]
  refine ⟨fun hξ ↦ ?_, hstable hk⟩
  have hinv := adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := I) k⁻¹ ξ
  rw [inv_inv] at hinv
  exact hinv ▸ hstable (inv_mem hk) hξ

include hD hT hB hsep hF ht hX in
/-- **Near a principal point the isotropy components of `μ` are constant on the cross-section.** Let
`p` be a point of the closed Weyl chamber and `z` a principal point of the symplectic cross-section
`Y_p` with `μ z = B p`. For `y` in `Y_p` near `z`, the covectors `μ y` and `μ z` agree on the
isotropy algebra of `z`. -/
private theorem eventually_forall_apply_eq (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) {p : t} (hp : p ∈ closedChamber α X) (z : CrossSectionAt h p)
    (hz : μ z = B p) (hzP : (z : M) ∈ principalPoints G M) :
    ∀ᶠ y : CrossSectionAt h p in 𝓝 z,
      ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy (z : M), μ y ξ = μ z ξ := by
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens
    (S := LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) hσ
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E' -
    finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) = n := ⟨_, rfl⟩
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  have hval := h.contMDiff_coe_crossSection hreg hn
  have : LocallyConnectedSpace (CrossSectionAt h p) :=
    ChartedSpace.locallyConnectedSpace (Fin n → ℝ) _
  -- On a connected neighbourhood of `z` in `Y_p` all points have the isotropy algebra of `z`.
  obtain ⟨V, hV, hVo, hzV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp this z _
    (hD.eventually_isotropy_eq hT hB hsep hF ht hX h hσ hp z hz hzP)
  filter_upwards [hVo.mem_nhds hzV] with y hy ξ hξ
  -- There the component `μ^ξ`, for `ξ` in this algebra, has zero derivative.
  have hd (y : CrossSectionAt h p) (hy : y ∈ V) :
      HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (fun y : CrossSectionAt h p ↦ μ y ξ) y 0 := by
    have hyξ : ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy (y : M) :=
      (hV hy : _ = _) ▸ hξ
    have hc := (h.toIsMomentMap.hasMFDerivAt_zero_of_eq_zero
      ((InfinitesimalAction.mem_isotropy_iff _ _).mp hyξ)).comp y
        (hval.mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [ContinuousLinearMap.zero_comp] at hc
  exact MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
    (fun y hy ↦ (hd y hy).mdifferentiableAt.mdifferentiableWithinAt) hVo hVc.isPreconnected
    (fun y hy ↦ (hd y hy).mfderiv) hy hzV

-- The tangent Lie algebra is the tangent space at the identity, definitionally the model
-- space. Use its norm to read the chamber map in the normed space `t`.
private local instance : NormedAddCommGroup (GroupLieAlgebra I G) :=
  inferInstanceAs (NormedAddCommGroup E)

private local instance : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)

private local instance : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-! ### The quotient of a small invariant set by the stabilizer of a point of the chamber -/

include hD hT hB hsep hF ht hX in
omit [CompleteSpace E] in
/-- If `Ad_k q = p + w` for a point `q` of the closed Weyl chamber, then `q` is the point of the
chamber in the adjoint orbit of `p + w`. -/
private theorem coe_chamberMap_add_eq {p : t} {A : Submodule ℝ (GroupLieAlgebra I G)} {w : A}
    {q : t} (hq : q ∈ closedChamber α X) {k : G}
    (hk : adjointContinuousLinearMap (I := I) k q = p + w) :
    ((hD.chamberMap hT hB hsep hF ht hX
      (fun w : A ↦ B ((p : GroupLieAlgebra I G) + w)) w : closedChamber α X) : t) = q := by
  refine congrArg Subtype.val ((hD.chamberMap_eq_iff hT hB hsep hF ht hX (p := ⟨q, hq⟩)).mpr
    ((Representation.orbitRel_apply _).mpr ⟨k, ?_⟩))
  rw [coadjointRepresentation_apply_bilinForm hB, hk]

include hD hT hB hsep hF ht hX in
omit [CompleteSpace E] in
/-- **The adjoint quotient near a point of the chamber is a convexity chart.** Let `p ∈ t`, let `A`
be a subspace of `𝔤`, and let `D ⊆ A` be open, convex and invariant under the coadjoint stabilizer
`G_p` of `B p`. If every `p + w` with `w ∈ D` is moved by `G_p` into the closed Weyl chamber, then
`D` is a convexity chart of the map `w ↦ (p + w)₊` sending `w` to the point of the chamber in the
adjoint orbit of `p + w`. -/
private theorem isConvexChart_coe_chamberMap_add {p : t} {A : Submodule ℝ (GroupLieAlgebra I G)}
    {D : Set A} (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hDK : ∀ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p), ∀ w ∈ D, ∃ w' ∈ D,
      (w' : GroupLieAlgebra I G) = adjointContinuousLinearMap (I := I) k w)
    (hcover : ∀ w ∈ D, ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p),
      ∃ q ∈ closedChamber α X, adjointContinuousLinearMap (I := I) k (p + w) = q) :
    IsConvexChart (fun w : A ↦ ((hD.chamberMap hT hB hsep hF ht hX
      (fun w : A ↦ B ((p : GroupLieAlgebra I G) + w)) w : closedChamber α X) : t)) D := by
  have := isConnected_iff_connectedSpace.mp
    (isConnected_stabilizer_coadjointRepresentation (I := I) (B p))
  -- `G_p` fixes `p` under the adjoint action.
  have hfix (k : G) (hk : k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p)) :
      adjointContinuousLinearMap (I := I) k (p : GroupLieAlgebra I G) = p := by
    rw [stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep] at hk
    simpa only [adjointRepresentation_apply] using Representation.mem_stabilizer.mp hk
  -- A linear retraction `P` of `𝔤` onto `A`.
  obtain ⟨P, hP⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  have hPA (w : A) : P w = w := congr($hP w)
  let Q : Set t := closedChamber α X ∩ {q | ∃ w ∈ D, (w : GroupLieAlgebra I G) = q - p}
  let s (k : (coadjointRepresentation ℝ I G).stabilizer (B p)) (q : t) : A :=
    P (adjointContinuousLinearMap (I := I) (k : G) q - p)
  have hs (k : (coadjointRepresentation ℝ I G).stabilizer (B p)) {q : t} (hq : q ∈ Q) :
      s k q ∈ D ∧ adjointContinuousLinearMap (I := I) (k : G) q = p + s k q := by
    obtain ⟨-, w, hw, hwq⟩ := hq
    obtain ⟨w', hw', hkw⟩ := hDK k k.property w hw
    rw [hwq, map_sub, hfix k k.property] at hkw
    have hsk : s k q = w' := by rw [← hPA w', hkw]
    exact ⟨hsk ▸ hw', by rw [hsk, hkw, add_sub_cancel]⟩
  have hPc : Continuous P := P.continuous_of_finiteDimensional
  refine IsConvexChart.of_sections (Q := Q) (s := s) hDo ?_ (fun q _ ↦ ?_) (fun k ↦ ?_)
    (fun k q hq ↦ (hs k hq).1)
    (fun k q hq ↦ hD.coe_chamberMap_add_eq hT hB hsep hF ht hX hq.1 (hs k hq).2)
    (fun w hw ↦ ?_) fun w hw ↦ ?_
  · refine (closedChamber α X).convex.inter fun q₁ ⟨w₁, hw₁, h₁⟩ q₂ ⟨w₂, hw₂, h₂⟩ a b ha hb hab ↦
      ⟨a • w₁ + b • w₂, hDc hw₁ hw₂ ha hb hab, ?_⟩
    simp only [Submodule.coe_add, Submodule.coe_smul, h₁, h₂]
    linear_combination (norm := module) -hab • (p : GroupLieAlgebra I G)
  · exact hPc.comp (((continuous_adjointContinuousLinearMap_apply (I := I)
      (q : GroupLieAlgebra I G)).comp continuous_subtypeVal).sub continuous_const)
  · exact (hPc.comp (((adjointContinuousLinearMap (I := I) (k : G)).continuous.comp
      continuous_subtypeVal).sub continuous_const)).continuousOn
  all_goals
    obtain ⟨k, hk, q, hq, hkq⟩ := hcover w hw
    have hinv : adjointContinuousLinearMap (I := I) k⁻¹ q = p + w := by
      rw [← hkq]
      simpa using adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := I) k⁻¹
        ((p : GroupLieAlgebra I G) + w)
    have hval := hD.coe_chamberMap_add_eq hT hB hsep hF ht hX hq hinv
  · obtain ⟨w', hw', hkw⟩ := hDK k hk w hw
    rw [hval]
    exact ⟨hq, w', hw', by rw [hkw, ← hkq, map_add, hfix k hk, add_sub_cancel_left]⟩
  · refine ⟨⟨k⁻¹, inv_mem hk⟩, ?_⟩
    simp only [s, hval, hinv, add_sub_cancel_left, hPA]

/-! ### Convexity charts at the principal points -/

include hB hsep in
omit [T2Space G] [T2Space M] in
/-- Let `z` be a principal point with `μ z = B p`. The coadjoint stabilizer `G_p` of `B p` preserves
the subspace of the elements of `𝔤` which are `B`-orthogonal to the image of `ad p` and to the
isotropy algebra of `z`. -/
private theorem adjointContinuousLinearMap_mem_comap_dualAnnihilator
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate) {p : GroupLieAlgebra I G} {z : M}
    [ProperSMul G M] (hz : μ z = B p) (hzP : z ∈ principalPoints G M) {k : G}
    (hk : k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p)) {a : GroupLieAlgebra I G}
    (ha : a ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p) ⊔
    ((InfinitesimalAction.fundamental I G I' M).isotropy z).toSubmodule).dualAnnihilator.comap B) :
    adjointContinuousLinearMap (I := I) k a ∈
      (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p) ⊔
      ((InfinitesimalAction.fundamental I G I' M).isotropy z).toSubmodule).dualAnnihilator.comap B
    := by
  rw [Submodule.mem_comap] at ha ⊢
  rw [← coadjointRepresentation_apply_bilinForm hB]
  refine coadjointRepresentation_apply_mem_dualAnnihilator (fun Z hZ ↦ ?_) ha
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, rfl⟩ := Submodule.mem_sup.mp hZ
  rw [map_add]
  exact Submodule.add_mem_sup
    (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p _ (inv_mem hk) _ hZ₁)
    (h.adjointContinuousLinearMap_mem_isotropy (hσ.nondegenerate_bilinFormAt _) hzP
      (isConnected_stabilizer_coadjointRepresentation (I := I) _).isPreconnected
      (by rw [hz]; exact inv_mem hk) hZ₂)

omit [I.Boundaryless] [T2Space G] [CompactSpace G] [ConnectedSpace G] [T2Space M] in
/-- **Linear images of the moment map of a cross-section.** Let `Y` be the symplectic cross-section
of an equivariant moment map along a subspace `S` of `𝔤`, and let `z ∈ Y`. The differential at `z`
of the restriction of `μ` to `Y` has as image the covectors annihilating `S` and the isotropy
algebra of `z`. So if a linear map `L` from `𝔤*` maps these covectors onto a space `V`, then
`f = L ∘ μ - c : Y → V` is open at `z` and has arbitrarily small convexity charts around `z`. -/
private theorem crossSection_map_nhds_and_isConvexChart (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) {S : Submodule ℝ (GroupLieAlgebra I G)}
    (z : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator})
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : StrongDual ℝ E →L[ℝ] V) (c : V)
    (hL : ∀ v, ∃ ν ∈ (S ⊔ ((InfinitesimalAction.fundamental I G I' M).isotropy
      (z : M)).toSubmodule).dualAnnihilator, L (LinearMap.toContinuousLinearMap ν) = v) :
    let f : {x : M // x ∈ h.kirillovOpens S ∧ μ x ∈ S.dualAnnihilator} → V :=
      fun y ↦ L (LinearMap.toContinuousLinearMap (μ y)) - c
    Continuous f ∧ map f (𝓝 z) = 𝓝 (f z) ∧ ∀ N ∈ 𝓝 z, ∃ W ⊆ N, z ∈ W ∧ IsConvexChart f W := by
  intro f
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens (S := S) hσ
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E' - finrank ℝ S = n := ⟨_, rfl⟩
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  have hval := h.contMDiff_coe_crossSection hreg hn
  have hμ := h.toIsMomentMap.contMDiff_toContinuousLinearMap
  have hLc : ContMDiff 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, V) ∞ fun ν ↦ L ν - c :=
    (L.contDiff.sub contDiff_const).contMDiff
  have hf : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V) ∞ f := hLc.comp (hμ.comp hval)
  have hsurj : Surjective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, V) f z) := by
    intro v
    obtain ⟨ν, hν, rfl⟩ := hL v
    rw [Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf] at hν
    obtain ⟨w, hw⟩ : ν ∈ LinearMap.range (h.differential z) :=
      (h.range_differential (hσ.nondegenerate_bilinFormAt _)).ge hν.2
    obtain ⟨u, hu⟩ := (h.range_mfderiv_coe_crossSection hreg hn z).ge
      (show w ∈ S.dualAnnihilator.comap (h.differential z) by
        rw [Submodule.mem_comap, hw]
        exact hν.1)
    refine ⟨u, ?_⟩
    have hLd : HasMFDerivAt 𝓘(ℝ, StrongDual ℝ E) 𝓘(ℝ, V) (fun ν ↦ L ν - c)
        (LinearMap.toContinuousLinearMap (μ z)) L :=
      (L.hasFDerivAt.sub_const c).hasMFDerivAt
    have hd := hLd.comp z ((hμ.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (hval.mdifferentiableAt (by simp)).hasMFDerivAt)
    -- The chain rule, evaluated at `u`: `df_z u = L (dμ_z (dι_z u)) = L (dμ_z w) = L ν`.
    exact congr($hd.mfderiv u).trans <| congrArg L <| (congrArg _ hu).trans <|
      (h.toIsMomentMap.mfderiv_toContinuousLinearMap_apply _ w).trans (congrArg _ hw)
  refine ⟨hf.continuous, ?_, fun N hN ↦ ?_⟩
  · exact (isRegularPoint_iff.mpr hsurj).map_nhds_eq hf.contMDiffAt (by simp)
  · exact hf.contMDiffOn.exists_isConvexChart_subset_of_surjective_mfderiv isOpen_univ
      (mem_univ z) (by simp) hsurj hN

include hD hT hB hsep hF ht hX in
/-- **The moment map of the cross-section is a submersion onto a subspace near a principal point.**
Let `p` be a point of the closed Weyl chamber and `z` a principal point of the symplectic
cross-section `Y_p` with `μ z = B p`. There are a subspace `A` of `𝔤`, invariant under the coadjoint
stabilizer `G_p` of `B p`, and a continuous map `f : Y_p → A` with `f z = 0` and `μ y = B (p + f y)`
near `z`, which is open at `z` and has arbitrarily small convexity charts around `z`. The elements
of `A` are those `B`-orthogonal to the image of `ad p` and to the isotropy algebra of `z`. -/
private theorem exists_apply_eq_add (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) {p : t} (hp : p ∈ closedChamber α X) (z : CrossSectionAt h p)
    (hz : μ z = B p) (hzP : (z : M) ∈ principalPoints G M) :
    ∃ A : Submodule ℝ (GroupLieAlgebra I G),
      (∀ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p), ∀ a ∈ A,
        adjointContinuousLinearMap (I := I) k a ∈ A) ∧
      ∃ f : CrossSectionAt h p → A, Continuous f ∧ map f (𝓝 z) = 𝓝 0 ∧
        (∀ᶠ y : CrossSectionAt h p in 𝓝 z, μ y = B ((p : GroupLieAlgebra I G) + f y)) ∧
        ∀ N ∈ 𝓝 z, ∃ V ⊆ N, z ∈ V ∧ IsConvexChart f V := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  let S := LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)
  let R := S ⊔ ((InfinitesimalAction.fundamental I G I' M).isotropy (z : M)).toSubmodule
  let A := R.dualAnnihilator.comap B
  have hA (k : G) (hk : k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p)) (a) (ha : a ∈ A) :
      adjointContinuousLinearMap (I := I) k a ∈ A :=
    adjointContinuousLinearMap_mem_comap_dualAnnihilator hB hsep h hσ hz hzP hk ha
  obtain ⟨P, hP⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  have hPA (w : A) : P w = w := congr($hP w)
  -- The inverse `β` of `B`, and the affine map `Λ` with `Λ (B a) = P (a - p)`.
  let β := (B.toDual (.ofSeparatingLeft hsep)).symm
  have hβ (a : GroupLieAlgebra I G) : β (B a) = a :=
    (B.toDual (.ofSeparatingLeft hsep)).symm_apply_apply a
  let e : Dual ℝ (GroupLieAlgebra I G) ≃ₗ[ℝ] StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)
  let L : StrongDual ℝ E →L[ℝ] A :=
    LinearMap.toContinuousLinearMap (P ∘ₗ β.toLinearMap ∘ₗ e.symm.toLinearMap)
  have hL (ν : Dual ℝ (GroupLieAlgebra I G)) : L (e ν) = P (β ν) :=
    congrArg (fun ν ↦ P (β ν)) (e.symm_apply_apply ν)
  have hBβ (ν : Dual ℝ (GroupLieAlgebra I G)) : B (β ν) = ν :=
    (B.toDual (.ofSeparatingLeft hsep)).apply_symm_apply ν
  obtain ⟨hf, hmap, hchart⟩ := crossSection_map_nhds_and_isConvexChart h hσ z L (P p)
    fun a ↦ ⟨B a, a.property, (hL _).trans ((congrArg P (hβ _)).trans (hPA a))⟩
  refine ⟨A, hA, _, hf, ?_, ?_, hchart⟩
  · have hfz : L (e (μ z)) - P p = 0 :=
      sub_eq_zero.mpr ((hL _).trans (by rw [hz, hβ]))
    exact hfz ▸ hmap
  · -- Near `z`, `μ y - B p` annihilates the image of `ad p` and the isotropy algebra of `z`.
    filter_upwards [hD.eventually_forall_apply_eq hT hB hsep hF ht hX h hσ hp z hz hzP] with y hy
    have hmem : β (μ y) - p ∈ A := by
      rw [Submodule.mem_comap, map_sub, hBβ, ← hz, Submodule.dualAnnihilator_sup_eq]
      refine ⟨sub_mem y.property.2 z.property.2, (Submodule.mem_dualAnnihilator _).mpr
        fun ξ hξ ↦ ?_⟩
      rw [LinearMap.sub_apply, hy ξ hξ, sub_self]
    have hfy : L (e (μ y)) - P p = ⟨β (μ y) - p, hmem⟩ := by
      rw [hL, ← map_sub]
      exact hPA ⟨_, hmem⟩
    exact (hBβ _).symm.trans (congrArg B ((add_sub_cancel _ _).symm.trans
      (congrArg (fun a : A ↦ (p : GroupLieAlgebra I G) + a) hfy.symm)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [ConnectedSpace G] [CompleteSpace E] in
/-- The open convex neighbourhoods of `0` in the Lie algebra of a compact Lie group which are
invariant under the adjoint action form a basis of the neighbourhoods of `0`. -/
private theorem nhds_basis_isOpen_convex_forall_adjointContinuousLinearMap_mem :
    (𝓝 (0 : GroupLieAlgebra I G)).HasBasis (fun O ↦ IsOpen O ∧ Convex ℝ O ∧ 0 ∈ O ∧
      ∀ k : G, ∀ v ∈ O, adjointContinuousLinearMap (I := I) k v ∈ O) id := by
  let : DistribMulAction G (GroupLieAlgebra I G) :=
    DistribMulAction.compHom _ (adjointRepresentation ℝ I G)
  -- The action of `k` is `Ad_k`, by definition.
  have hsmul (k : G) (v : GroupLieAlgebra I G) :
      k • v = adjointContinuousLinearMap (I := I) k v := adjointRepresentation_apply k v
  -- The norm topology of the model space is the topology of the tangent space, by definition.
  have : @ContinuousSMul G (GroupLieAlgebra I G) _ _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    ⟨continuous_adjointRepresentation_apply⟩
  have hb := nhds_basis_isOpen_convex_forall_smul_mem (K := G) (V := GroupLieAlgebra I G) smul_zero
  simp only [hsmul] at hb
  exact hb

include hD hT hB hsep hF ht hX in
/-- **Convexity charts of the chamber map on the cross-section.** Let `p` be a point of the closed
Weyl chamber and `z` a principal point of the symplectic cross-section `Y_p` with `μ z = B p`. Then
`z` lies in a convexity chart of the restriction to `Y_p` of the chamber map, read in `t`. -/
private theorem exists_isConvexChart_coe_crossSection (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) {p : t} (hp : p ∈ closedChamber α X) (z : CrossSectionAt h p)
    (hz : μ z = B p) (hzP : (z : M) ∈ principalPoints G M) :
    ∃ W : Set (CrossSectionAt h p), z ∈ W ∧ IsConvexChart
      ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ∘
        Subtype.val) W := by
  obtain ⟨A, hA, f, hf, hmap, hμf, hchart⟩ :=
    hD.exists_apply_eq_add hT hB hsep hF ht hX h hσ hp z hz hzP
  obtain ⟨U, hUN, hzU, hU⟩ := hchart _
    (hμf.and (hD.eventually_exists_apply_smul_eq hT hB hsep hF ht hX h hσ hp z hz))
  -- A convex neighbourhood `D` of `0` in `A`, inside `f '' U`, invariant under `G_p`.
  have hfU : f '' U ∈ 𝓝 (0 : A) := hmap ▸ image_mem_map (hU.isOpen.mem_nhds hzU)
  obtain ⟨O₀, hO₀, hO₀U⟩ := mem_nhds_induced _ _ _ |>.mp hfU
  obtain ⟨O, ⟨hO, hOc, h0O, hOG⟩, hOO₀⟩ :=
    nhds_basis_isOpen_convex_forall_adjointContinuousLinearMap_mem.mem_iff.mp hO₀
  let D : Set A := Subtype.val ⁻¹' O
  have hDU : D ⊆ f '' U := (preimage_mono hOO₀).trans hO₀U
  have hDo : IsOpen D := hO.preimage continuous_subtypeVal
  have hDc : Convex ℝ D := hOc.linear_preimage A.subtype
  have himage : f '' (U ∩ f ⁻¹' D) = D := by rw [image_inter_preimage, inter_eq_right.mpr hDU]
  have hquot := hD.isConvexChart_coe_chamberMap_add hT hB hsep hF ht hX (p := p) hDo hDc
    (fun k hk w hw ↦ ⟨⟨adjointContinuousLinearMap (I := I) k w, hA k hk w w.property⟩,
      hOG k w hw, rfl⟩) fun w hw ↦ by
      obtain ⟨y, hy, rfl⟩ := hDU hw
      obtain ⟨hy₁, k, hk, q, hq, -, hkq⟩ := hUN hy
      refine ⟨k, hk, q, hq, LinearMap.ker_eq_bot.mp
        (LinearMap.separatingLeft_iff_ker_eq_bot.mp hsep) ?_⟩
      rw [← hkq, h.apply_smul, hy₁, coadjointRepresentation_apply_bilinForm hB]
  rw [← himage] at hquot
  have hcomp := IsConvexChart.comp (hU.inter_preimage hf.continuousOn hDo hDc) hquot
  refine ⟨U ∩ f ⁻¹' D, ⟨hzU, ?_⟩, hcomp.congr fun y hy ↦ congrArg Subtype.val ?_⟩
  · have hfz : f z = 0 := (tendsto_nhds_unique (hf.tendsto z) hmap.le)
    rw [mem_preimage, hfz]
    exact h0O
  · refine (hD.chamberMap_eq_iff hT hB hsep hF ht hX).mpr ?_
    rw [← (hUN hy.1).1]
    exact hD.orbitRel_chamberMap hT hB hsep hF ht hX (y : M)

include hD hT hB hsep hF ht hX in
/-- **Local convexity of the chamber map at a principal point.** Let a compact connected Lie group
`G` act smoothly on a manifold `M` with a nondegenerate two-form `σ`, for instance a symplectic
manifold, with equivariant momentum map `μ`, and let `μ₊` be its chamber map for a maximal torus
`T`. Every principal point of `M`, a point near which the orbit type is constant, lies in a
convexity chart of `μ₊`, read in `t`: near it, the chamber map is open onto a convex set, with
preconnected fibres. -/
theorem exists_isConvexChart_coe_chamberMap_of_mem_principalPoints
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate) {x : M}
    (hx : x ∈ principalPoints G M) :
    letI : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
    letI : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
        U := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  let ch := fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)
  have hch (g : G) (y : M) : ch (g • y) = ch y :=
    congrArg Subtype.val (hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul g y)
  obtain ⟨g, hg, hmem⟩ :=
    hD.exists_smul_mem_crossSection_range_ad_chamberMap hT hB hsep hF ht hX h x
  obtain ⟨W, hzW, hW⟩ := hD.exists_isConvexChart_coe_crossSection hT hB hsep hF ht hX h hσ
    (hD.chamberMap hT hB hsep hF ht hX μ x).property ⟨g • x, hmem⟩ hg
    ((smul_mem_principalPoints_iff g).mpr hx)
  exact ⟨_, mem_univ_smul_iff.mpr ⟨g, mem_image_of_mem Subtype.val hzW⟩,
    h.isConvexChart_univ_smul_image_coe_crossSection_range_ad hσ hB hsep _ hch hW⟩

end TauCeti.IsRootPlaneDecomposition
