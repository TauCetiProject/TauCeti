/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.MinimallyDegenerate
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.LocalCrossSection
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Wall
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Basic
import TauCeti.Algebra.Lie.InvariantForm.Centralizer
import TauCeti.Geometry.Lie.Subgroup.Torus.Root.Plane
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.MinimallyDegenerate
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Subgroup
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.MinimalDegeneracy.Nonabelian
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Nonabelian

/-!
# Minimal degeneracy of the norm square of a nonabelian moment map

Let a compact connected Lie group `G` act smoothly on a compact symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with coadjoint-equivariant moment map `μ : M → 𝔤*`, and let
`K : 𝔤* → 𝔤` be symmetric, positive definite and `Ad`-equivariant. Kirwan proved that the norm
square `f = ‖μ‖² = ⟨μ, K μ⟩` (`TauCeti.momentNormSq`) is *minimally degenerate*
(`TauCeti.IsMinimallyDegenerateAt`) at each of its critical points: near a critical point it
attains its minimum on a submanifold exactly along the critical set, and the tangent spaces of that
submanifold are maximal subspaces on which the Hessian is positive semidefinite
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isMinimallyDegenerateAt_momentNormSq`). This is
what the Morse–Kirwan theory of the norm-square stratification needs at every critical point.

The torus case is `TauCeti.SmoothTwoForm.IsMomentMap.isMinimallyDegenerateAt_norm_apply_sq`, and the
case of a critical value `β = μ x` fixed by the coadjoint action is
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_minimizingManifold_momentNormSq_of_adjoint_eq`.
This file reduces the general case to the latter, following Kirwan.

* **The chamber picture.** `K` is the inverse of an `Ad`-invariant inner product `B`. Over a
  maximal torus, `𝔤` has a root-plane decomposition with a regular element
  (`TauCeti.Lie.IsMaximalTorus.exists_isRootPlaneDecomposition`), so every point `x` has a chamber
  value `p = μ₊ x` in the closed Weyl chamber, and some translate `z = g • x` lies on the
  symplectic cross-section `Y_p` along the image of `ad p`, with `μ z = B p`. Minimal degeneracy
  of the invariant function `f` at `x` is minimal degeneracy of its restriction to `Y_p` at `z`
  (`TauCeti.IsRootPlaneDecomposition.exists_isMinimallyDegenerateAt_iff_coe_crossSection`).
* **The cross-section is a Hamiltonian `G_p`-space.** The stabilizer `G_p` of `B p`, with its
  closed-subgroup structure, acts on `Y_p` preserving the restricted symplectic form
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mpullback_smul_mpullback_coe_crossSection`), with
  moment map `μ_Y = μ ∘ dι`. Its Lie algebra is the centralizer of `p`, on which `B` restricts to
  an inner product with inverse `K'`, and the restriction of `f` to `Y_p` is the norm square
  `⟨μ_Y, K' μ_Y⟩` (`TauCeti.exists_comp_eq_of_range_eq_lieAnnihilator`). At `z`, the value
  `K' (μ_Y z)` is the element `p` of the Lie algebra of `G_p`, which `G_p` fixes.
* **Nearby critical points share the value `B p`.** A point of `Y_p` is critical for the
  restriction exactly when it is critical for `f`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_criticalPoints_comp_coe_crossSection_iff`).
  By Kirwan's finiteness theorem (`finite_image_mk_orbitRel_criticalPoints_momentNormSq`, in the
  namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`) the chamber map takes finitely many
  values on the critical set, so it equals `p` at the critical points near `z`. Near `z`, some
  element of `G_p` carries each point of `Y_p` over the chamber, because the action map
  `G ×_{G_p} Y_p → M` is a local diffeomorphism
  (`TauCeti.IsRootPlaneDecomposition.isOpen_setOf_exists_mem_stabilizer_apply_smul_eq`); hence
  these critical points have moment value `B p`.

The central case then applies to the Hamiltonian `G_p`-space `Y_p` at `z`.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isMinimallyDegenerateAt_momentNormSq`: on a compact
  symplectic manifold with a Hamiltonian action of a compact connected Lie group, the norm square of
  the moment map is minimally degenerate at each of its critical points.

## References

* F. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984, §§3, 4 and 10 (minimal degeneracy of the norm square of a
  moment map, and the reduction to the stabilizer of a critical value).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Set Filter Topology
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

open Lie BalancedProduct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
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
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (h : σ.IsEquivariantMomentMap μ)
  (hσ : σ.IsNondegenerate)
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

include hD hT hB hsep hF ht hX h hσ in
/-- **Near the chamber value, the cross-section lies over the chamber.** Let `p` lie in the closed
Weyl chamber and let `z` be a point of the cross-section `Y_p` along the image of `ad p` with
`μ z = B p`. Near `z`, every point `y` of `Y_p` is carried by some element `k` of the stabilizer
`G_p` of `B p` to a point with `μ (k • y) = B q` for some `q` in the closed chamber: the set `Y_p⁺`
of such points is open. -/
private theorem eventually_exists_mem_stabilizer_apply_smul_eq {p : t} (hp : p ∈ closedChamber α X)
    (z : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator})
    (hz : μ z = B p) :
    ∀ᶠ y : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator} in 𝓝 z,
      ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (B p), ∃ q ∈ closedChamber α X,
        μ (k • (y : M)) = B q := by
  let _ : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  -- The structures of `G_p` and of `Y_p` for which `G ×_{G_p} Y_p → M` is a local diffeomorphism.
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I)
    (isClosed_stabilizer_coadjointRepresentation I (B p))
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have := isClosed_stabilizer_coadjointRepresentation I (B p)
  have hKp := forall_adjointContinuousLinearMap_mem_range_ad hB hsep p
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens
    (S := LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) hσ
  let _ := h.crossSectionChartedSpace hreg rfl
  have := h.isManifold_crossSection hreg rfl
  let _ := h.crossSectionMulAction hKp (h.kirillovOpens _) (h.smul_mem_kirillovOpens hKp)
  have := h.contMDiffSMul_crossSection hKp _ (h.smul_mem_kirillovOpens hKp) hreg rfl
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I)
      (I' := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I)
        ((coadjointRepresentation ℝ I G).stabilizer (B p))).toSubmodule)) (n := ∞) _)
  let _ := rightTranslationChartedSpace ((coadjointRepresentation ℝ I G).stabilizer (B p))
    {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}
    I 𝓘(ℝ, Fin (finrank ℝ E' -
      finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p))) → ℝ)
    (lieSubalgebraOfSubgroup (I := I)
      ((coadjointRepresentation ℝ I G).stabilizer (B p))).toSubmodule
  -- `z` lies in the open set `Y_p⁺`, with `k = 1` and `q = p`.
  have hopen := hD.isOpen_setOf_exists_mem_stabilizer_apply_smul_eq hT hB hsep hF ht hX p h
    (h.isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad hσ hB hsep p d
      rfl).isLocalHomeomorph.isLocallyInjective
  exact mem_of_superset
    (hopen.mem_nhds ⟨1, one_mem _, p, hp, fun _ hi ↦ hi, by rw [one_smul]; exact hz⟩)
    fun _ ⟨k, hk, q, hq, _, hkq⟩ ↦ ⟨k, hk, q, hq, hkq⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space G] [CompactSpace G]
  [ConnectedSpace G] in
/-- The inverse `K` of an invariant form `B` is `Ad`-equivariant. -/
private theorem adjointRepresentation_apply_of_bilinForm_apply_eq
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) (hsep : B.SeparatingLeft)
    (hKB : ∀ ν, B (K ν) = ν) (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)) :
    K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν) :=
  LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 hsep) (by
    rw [hKB, ← hB.dual_apply, hKB, coadjointRepresentation_def])

include hD hT hB hsep hF ht hX h hσ in
/-- **Critical points near the chamber value share its moment value.** On a compact manifold, let
`p` lie in the closed Weyl chamber and let `z` be a point of the cross-section `Y_p` along the image
of `ad p` with `μ z = B p`. Near `z`, every point `y` of `Y_p` which is a critical point of
`‖μ‖² = ⟨μ, K μ⟩`, for the inverse `K` of `B`, has `μ y = B p`. By Kirwan's finiteness theorem the
chamber map `μ₊` takes finitely many values on the critical set, so `μ₊ y = μ₊ z = p` near `z`; and
near `z` some `k ∈ G_p` brings `y` over the chamber, where `μ (k • y) = B (μ₊ y) = B p`. -/
private theorem eventually_apply_eq_of_mem_criticalPoints_momentNormSq [CompactSpace M]
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKB : ∀ ν, B (K ν) = ν) {p : t} (hp : p ∈ closedChamber α X)
    (z : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator})
    (hz : μ z = B p) :
    ∀ᶠ y : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator} in 𝓝 z,
      (y : M) ∈ criticalPoints I' (momentNormSq μ K) → μ y = B p := by
  let _ : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  set μp := hD.chamberMap hT hB hsep hF ht hX μ
  -- By Kirwan's finiteness theorem, `μ₊` takes finitely many values on the critical set.
  have hfin : (μp '' criticalPoints I' (momentNormSq μ K)).Finite := by
    refine ((h.finite_image_mk_orbitRel_criticalPoints_momentNormSq hσ hG hK hKpos
      (adjointRepresentation_apply_of_bilinForm_apply_eq hB hsep hKB)).image
      (hD.chamberCoadjointOrbitHomeomorph hT hB hsep hF ht hX).symm).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, (hD.chamberMap_eq_chamberCoadjointOrbitHomeomorph_symm hT hB hsep hF
      ht hX y).symm⟩
  have hzp : μp z = ⟨p, hp⟩ := hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hp hz
  -- Near `z`, the only value of `μ₊` at a critical point is `p`.
  have hcont : ContinuousAt (fun y : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator} ↦
      μp y) z :=
    ((hD.continuous_chamberMap hT hB hsep hF ht hX h.continuous).comp
      continuous_subtypeVal).continuousAt
  filter_upwards [hD.eventually_exists_mem_stabilizer_apply_smul_eq hT hB hsep hF ht hX h hσ hp z
      hz,
    hcont.eventually ((hfin.sdiff (t := {μp z})).isClosed.isOpen_compl.mem_nhds
      fun h' ↦ h'.2 (mem_singleton _))] with y hy' hy hcrit
  obtain ⟨k, hk, q, hq, hkq⟩ := hy'
  -- `μ₊ y = q`, and `μ₊ y = μ₊ z = p` since `y` is critical, so `μ (k • y) = B p`.
  have hq' : μp y = ⟨q, hq⟩ := (hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul k y).symm.trans
    (hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hq hkq)
  have hyz : μp y = μp z := by
    by_contra hne
    exact hy ⟨⟨y, hcrit, rfl⟩, hne⟩
  obtain rfl : q = p := congrArg Subtype.val (hq'.symm.trans (hyz.trans hzp))
  -- Since `k` fixes `B q`, also `μ y = B q`.
  rw [h.apply_smul] at hkq
  rw [← Representation.inv_self_apply (coadjointRepresentation ℝ I G) k (μ y), hkq]
  exact Representation.mem_stabilizer.1 (inv_mem hk)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space G] [CompactSpace G]
  [ConnectedSpace G] in
/-- If a subgroup `L` of `G` fixes `p ∈ 𝔤` under the adjoint action, it fixes every element of its
own Lie algebra which its inclusion sends to `p`. -/
private theorem adjointRepresentation_apply_eq_of_groupLieAlgebraMap_eq {FL : Type*}
    [NormedAddCommGroup FL] [NormedSpace ℝ FL] {L : Subgroup G} [ChartedSpace FL L]
    [LieGroup 𝓘(ℝ, FL) ∞ L] (hL : Injective (L.subtype.groupLieAlgebraMap 𝓘(ℝ, FL) I))
    {p : GroupLieAlgebra I G} (hp : ∀ k ∈ L, adjointRepresentation ℝ I G k p = p)
    {w : GroupLieAlgebra 𝓘(ℝ, FL) L} (hw : L.subtype.groupLieAlgebraMap 𝓘(ℝ, FL) I w = p)
    (k : L) : adjointRepresentation ℝ 𝓘(ℝ, FL) L k w = w := by
  apply hL
  rw [adjointRepresentation_apply, MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap, hw,
    Subgroup.coe_subtype, ← adjointRepresentation_apply (𝕜 := ℝ)]
  exact hp k k.property

include hD hT hB hsep hF ht hX h in
/-- **Minimal degeneracy on the cross-section at the chamber value.** On a compact symplectic
manifold, let `p` lie in the closed Weyl chamber and let `z` be a critical point of
`‖μ‖² = ⟨μ, K μ⟩`, for the inverse `K` of `B`, lying on the cross-section `Y_p` along the image of
`ad p`, with `μ z = B p`. Then the restriction of `‖μ‖²` to `Y_p` is minimally degenerate at `z`:
it is the norm square of the moment map of the Hamiltonian `G_p`-space `Y_p`, whose value at `z`
is fixed by `G_p`. -/
private theorem isMinimallyDegenerateAt_momentNormSq_comp_coe_crossSection [CompactSpace M]
    (hσs : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKB : ∀ ν, B (K ν) = ν) {p : t} (hp : p ∈ closedChamber α X) {n : ℕ}
    (hn : finrank ℝ E' - finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) = n)
    {FL : Type*} [NormedAddCommGroup FL] [NormedSpace ℝ FL] [FiniteDimensional ℝ FL]
    [CompleteSpace FL] [ChartedSpace FL ((coadjointRepresentation ℝ I G).stabilizer (B p))]
    [LieGroup 𝓘(ℝ, FL) ∞ ((coadjointRepresentation ℝ I G).stabilizer (B p))]
    [CompactSpace ((coadjointRepresentation ℝ I G).stabilizer (B p))]
    (hL : ContMDiff 𝓘(ℝ, FL) I ∞
      (Subtype.val : (coadjointRepresentation ℝ I G).stabilizer (B p) → G))
    (hLinj : Injective
      (((coadjointRepresentation ℝ I G).stabilizer (B p)).subtype.groupLieAlgebraMap 𝓘(ℝ, FL) I))
    (hLrange : LinearMap.range
      (((coadjointRepresentation ℝ I G).stabilizer (B p)).subtype.groupLieAlgebraMap 𝓘(ℝ, FL)
        I).toLinearMap =
        (lieAnnihilator ℝ (GroupLieAlgebra I G) (p : GroupLieAlgebra I G)).toSubmodule)
    (z : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator})
    (hz : μ z = B p) (hcrit : (z : M) ∈ criticalPoints I' (momentNormSq μ K)) :
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσs.isNondegenerate) hn
    IsMinimallyDegenerateAt 𝓘(ℝ, Fin n → ℝ) (momentNormSq μ K ∘ Subtype.val) z := by
  -- The Hamiltonian action of the stabilizer `G_p` of `B p` on the cross-section `Y_p`.
  have hKp := forall_adjointContinuousLinearMap_mem_range_ad hB hsep p
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens
    (S := LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) hσs.isNondegenerate
  let _ := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let _ := h.crossSectionMulAction hKp (h.kirillovOpens _) (h.smul_mem_kirillovOpens hKp)
  have := h.contMDiffSMul_crossSection hKp _ (h.smul_mem_kirillovOpens hKp) hreg hn hL
  -- On `Y_p`, `‖μ‖²` is the norm square of `μ_Y` for the restriction `K'` of `K`.
  obtain ⟨K', hK', hK'pos, hK'K⟩ := exists_comp_eq_of_range_eq_lieAnnihilator
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hKB hK hKpos hLinj hLrange
  set ιp := (((coadjointRepresentation ℝ I G).stabilizer (B p)).subtype.groupLieAlgebraMap
    𝓘(ℝ, FL) I).toLinearMap
  have hfY : (momentNormSq μ K ∘ Subtype.val : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator} → ℝ) =
      momentNormSq (fun y ↦ (μ (Subtype.val y)).comp ιp) K' := by
    funext y
    rw [comp_apply, momentNormSq_apply, momentNormSq_apply, LinearMap.comp_apply,
      hK'K _ y.property.2]
  -- Critical points of the restriction are critical points of `‖μ‖²`, and conversely.
  have hcritY (y : {x : M //
      x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}) :
      mvfderiv 𝓘(ℝ, Fin n → ℝ) (momentNormSq (fun y ↦ (μ (Subtype.val y)).comp ιp) K') y = 0 ↔
        (y : M) ∈ criticalPoints I' (momentNormSq μ K) := by
    rw [← hfY, ← mem_criticalPoints]
    exact h.mem_criticalPoints_comp_coe_crossSection_iff hσs.isNondegenerate hreg hn y
      ((SmoothTwoForm.IsMomentMap.mem_kirillovOpens _).1 y.property.1)
      (h.momentNormSq_smul (adjointRepresentation_apply_of_bilinForm_apply_eq hB hsep hKB))
      ((h.toIsMomentMap.contMDiff_momentNormSq (y : M)).mdifferentiableAt (by simp))
  -- `K' (μ_Y z)` is the point `p` of the Lie algebra of `G_p`, which `G_p` fixes.
  have hpK : ιp (K' ((μ z).comp ιp)) = p := by
    rw [hK'K _ z.property.2, hz]
    exact LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 hsep) (hKB _)
  rw [hfY]
  refine isMinimallyDegenerateAt_iff.2 ⟨(hcritY z).2 hcrit,
    (h.isEquivariantMomentMap_crossSection hKp _ (h.smul_mem_kirillovOpens hKp) hreg hn
      hL).exists_minimizingManifold_momentNormSq_of_adjoint_eq
    (h.toIsMomentMap.isSymplectic_mpullback_coe_crossSection (fun x _ _ ↦ h.momentCocycle_eq_zero x)
      (fun _ hx _ ↦ (SmoothTwoForm.IsMomentMap.mem_kirillovOpens _).1 hx) hn hσs)
    (h.mpullback_smul_mpullback_coe_crossSection hKp _ _ hreg hn hL fun g _ ↦ hG g) hK' hK'pos
    ((hcritY z).2 hcrit) (adjointRepresentation_apply_eq_of_groupLieAlgebraMap_eq hLinj
      (fun _ hk ↦ Representation.mem_stabilizer.1
        (stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation hB hsep _ ▸ hk))
      hpK) ?_⟩
  -- Near `z`, the critical points of the restriction have moment value `B p`.
  filter_upwards [hD.eventually_apply_eq_of_mem_criticalPoints_momentNormSq hT hB hsep hF ht hX h
    hσs.isNondegenerate hG hK hKpos hKB hp z hz] with y hy hcy
  rw [hy ((hcritY y).1 hcy), hz]

include hD hT hB hsep hF ht hX h in
/-- **Minimal degeneracy of the norm square, in a root-plane decomposition.** The main theorem
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isMinimallyDegenerateAt_momentNormSq`, for the
inverse `K` of the invariant form `B` of a root-plane decomposition over a maximal torus. -/
private theorem isMinimallyDegenerateAt_momentNormSq [CompactSpace M] (hσs : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKB : ∀ ν, B (K ν) = ν) {x : M} (hx : x ∈ criticalPoints I' (momentNormSq μ K)) :
    IsMinimallyDegenerateAt I' (momentNormSq μ K) x := by
  have hfG := h.momentNormSq_smul (adjointRepresentation_apply_of_bilinForm_apply_eq hB hsep hKB)
  -- Some translate `z = g • x` lies on the cross-section at the chamber value `μ₊ x`, and
  -- minimal degeneracy at `x` is minimal degeneracy of the restriction at `z`.
  obtain ⟨z, ⟨g, hzg⟩, hz, hiff⟩ := hD.exists_isMinimallyDegenerateAt_iff_coe_crossSection hT hB
    hsep hF ht hX h hσs.isNondegenerate x
    ((h.toIsMomentMap.contMDiff_momentNormSq x).of_le (by simp)) hfG rfl
  rw [hiff]
  -- The stabilizer of `B (μ₊ x)`, with its closed-subgroup structure.
  have hc := isClosed_stabilizer_coadjointRepresentation I
    (B (hD.chamberMap hT hB hsep hF ht hX μ x : t))
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := I) hc
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have := isCompact_iff_compactSpace.1 hc.isCompact
  refine hD.isMinimallyDegenerateAt_momentNormSq_comp_coe_crossSection hT hB hsep hF ht hX h hσs hG
    hK hKpos hKB (hD.chamberMap hT hB hsep hF ht hX μ x).property rfl
    (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (n := ∞) _)
    d.injective_groupLieAlgebraMap_subtype
    (by rw [← lieAnnihilator_bilinForm_apply_eq_of_lieInvariant
      (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep]
        exact range_groupLieAlgebraMap_subtype_stabilizer_coadjointRepresentation d) z hz ?_
  -- `z = g • x` is critical since `x` is and `‖μ‖²` is invariant.
  have : ContMDiffConstSMul I' ∞ G M := ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := I) g⟩
  have hcomp : momentNormSq μ K ∘ Diffeomorph.constSmul I' ∞ g = momentNormSq μ K :=
    funext fun y ↦ by rw [comp_apply, Diffeomorph.constSmul_apply, hfG]
  rw [hzg, ← Diffeomorph.constSmul_apply (I := I') (n := ∞),
    ← ((Diffeomorph.constSmul I' ∞ g).isLocalDiffeomorph x).mem_criticalPoints_comp_iff (by simp),
    hcomp]
  exact hx

end TauCeti.IsRootPlaneDecomposition

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

open Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [ConnectedSpace G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-- **Kirwan's minimal degeneracy of the norm square of a moment map.** Let a compact connected Lie
group `G` act smoothly on a compact symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `K : 𝔤* → 𝔤` be symmetric, positive
definite and `Ad`-equivariant, such as the inverse of an `Ad`-invariant inner product on `𝔤`. Then
the norm square `‖μ‖² = ⟨μ, K μ⟩` is minimally degenerate (`TauCeti.IsMinimallyDegenerateAt`) at
each of its critical points. -/
theorem isMinimallyDegenerateAt_momentNormSq [CompactSpace M] (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    {x : M} (hx : x ∈ criticalPoints I' (momentNormSq μ K)) :
    IsMinimallyDegenerateAt I' (momentNormSq μ K) x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- `K` is invertible, with inverse a symmetric positive definite invariant form `B`.
  have hKinj : Injective K := fun ν ν' hνν' ↦ by_contra fun hne ↦ (hKpos (ν - ν')
    (sub_ne_zero.2 hne)).ne' (by rw [map_sub, hνν', sub_self, map_zero])
  let e := LinearEquiv.ofBijective K ⟨hKinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq).1 hKinj⟩
  set B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G) := e.symm.toLinearMap
  have hKB (ν : Dual ℝ (GroupLieAlgebra I G)) : B (K ν) = ν := e.symm_apply_apply ν
  have hBK (X : GroupLieAlgebra I G) : K (B X) = X := e.apply_symm_apply X
  have hBs : B.IsSymm := LinearMap.BilinForm.isSymm_def.2 fun X Y ↦ by
    rw [← hBK X, ← hBK Y, hKB, hKB, hK]
  have hpos (X : GroupLieAlgebra I G) (hX : X ≠ 0) : 0 < B X X := by
    simpa only [hBK] using hKpos (B X) fun h ↦ hX (by rw [← hBK X, h, map_zero])
  have hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B :=
    Representation.isInvariantForm_iff.2 fun g X Y ↦ by
      rw [← hBK X, ← hKG, hKB, hKB, coadjointRepresentation_apply, adjointRepresentation_apply,
        adjointContinuousLinearMap_inv_adjointContinuousLinearMap]
  have hsep : B.SeparatingLeft := fun X hX ↦ by
    rw [← hBK X, show B X = 0 from LinearMap.ext hX, map_zero]
  -- A maximal torus and a root-plane decomposition over it reduce to the chamber picture.
  obtain ⟨T, hT⟩ := exists_isMaximalTorus I (G := G)
  have := hT.isTorus.isMulCommutative
  obtain ⟨r, α, F, J, hD, hF, X, hX⟩ := hT.exists_isRootPlaneDecomposition hBs hpos
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) rfl
  exact hD.isMinimallyDegenerateAt_momentNormSq hT hB hsep hF rfl hX h hσ hG hK hKpos hKB hx

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
