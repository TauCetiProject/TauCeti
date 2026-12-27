/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Invariance
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.MomentMap
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LocalImage
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.LinearAction
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Principal
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal.Connected
import TauCeti.Topology.Connected.Clopen
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction

/-!
# The local cones of the Kirwan polytope

Let a compact connected Lie group `G` act smoothly on a connected symplectic manifold `(M, σ)`, with
equivariant momentum map `μ : M → 𝔤*` and proper chamber map `μ₊`. Fix a maximal torus with Lie
algebra `t`, an `Ad`-invariant form `B` with trivial left radical, and a regular `X ∈ t`. The set

`Δ = {q ∈ closed chamber of X | B q ∈ μ(M)}`

is the image of `μ₊`, and it is convex
(`TauCeti.IsRootPlaneDecomposition.convex_setOf_mem_closedChamber_apply_mem_range`). This file
computes `Δ` near each of its points `p`, including points on walls of the chamber: near `p`, it is
`p + L`, for an explicit cone `L` read off from the stabilizer and the symplectic slice at any one
point `m` with `μ m = B p`.

## The cone

The local cone (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.kirwanLocalCone`) consists of the
`q ∈ t` which satisfy the inequalities of the walls through `p`, and for which the restriction of
`Ad*_k (B q)` to the isotropy algebra `𝔤_m` lies in the image of the quadratic moment map `μ_V` of
the symplectic slice `V`, for some `k` in the stabilizer of `μ m`.

If `p` lies on no wall, the stabilizer of `μ m` is the torus, `Ad*_k (B q) = B q`, and `L` is the
set of `q` such that `B q` restricts on `𝔤_m` to a value of `μ_V`: the annihilator of `𝔤_m`, plus
the cone on the weights of `V`. This is the description of the local cone for a torus action
(`TauCeti.localCone`).

Over a wall that description can fail. Let `G = SU(2)`, and let `m` be a fixed point with nontrivial
slice `V`, for instance the fixed point of `ℂP²` for the action on `ℂ² ⊕ ℂ`. Then `μ m = 0`, the
weights of `V` under the torus come in opposite pairs, and the cone on them is the whole line `t`,
while `L` is the half-line of the chamber.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`:

* `kirwanLocalCone`: the cone; `smul_mem_kirwanLocalCone`, `isClosed_kirwanLocalCone`: it is a
  closed cone.

In the namespace `TauCeti.IsRootPlaneDecomposition`:

* `map_nhds_coe_chamberMap_eq`: `μ₊` maps the neighbourhoods of `m` onto the neighbourhoods of `p`
  in `p + L`. Here `M` need not be connected nor `μ₊` proper.
* `eventually_mem_closedChamber_and_apply_mem_range_iff`: near `p`, the set `Δ` is `p + L`.
* `mem_kirwanLocalCone_iff_exists_pos`: `q ∈ L` if and only if `p + c q ∈ Δ` for some `c > 0`.
* `kirwanLocalCone_eq_of_apply_eq`, `convex_kirwanLocalCone`: hence `L` does not depend on the point
  `m` of the fibre, and it is convex.
* `map_nhds_coe_chamberMap_eq_nhdsWithin_range`: `μ₊` is open onto its image.

## Proof

By the Marle–Guillemin–Sternberg normal form, up to the action of `G` the values of `μ` near `m` are
the `B p + l` with `l` small, zero on the complement `⁅p, 𝔤⁆` of the coadjoint stabilizer of `B p`,
and restricting to a value of `μ_V` on `𝔤_m`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.eventually_exists_smul_mem`,
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.eventually_exists_mem_apply_eq_add`). Near `m`, the
stabilizer of `B p` moves such a value into the chamber, which gives the local statement.

The global statement says that the parts of `M` far from `m` do not enlarge `Δ` near `p`. The points
of `Δ` near `p` in the open star of the principal face form a convex set `D`, dense in `Δ` near `p`.
There `μ₊` is open onto its image, because its fibres are connected and consist of points with
convexity charts. So the closed set `p + L` meets `D` in a nonempty relatively open subset, and
contains `D`.

## References

* R. Sjamaar, *Convexity properties of the moment mapping re-examined*, Adv. Math. 138 (1998),
  46–91.
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259 (arXiv:dg-ga/9603015).
* F. Kirwan, *Convexity properties of the moment mapping, III*, Invent. Math. 77 (1984), 547–552.
-/

public section

noncomputable section

open Module (Dual finrank)
open Filter Function Set MulAction
open scoped Manifold ContDiff Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

open Lie
open SmoothTwoForm.IsNondegenerate (SymplecticSliceModule)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [T2Space G]
  [ConnectedSpace G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*}

omit [I.Boundaryless] [T2Space G] [ConnectedSpace G] in
variable (t) in
/-- The covector `Ad*_k (B q)`, as a continuous functional, is jointly continuous in `q` and `k`. -/
private theorem continuous_toContinuousLinearMap_coadjointRepresentation_apply
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) :
    Continuous fun z : t × G ↦ (LinearMap.toContinuousLinearMap
      (coadjointRepresentation ℝ I G z.2 (B z.1)) : StrongDual ℝ E) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let L : t →ₗ[ℝ] StrongDual ℝ E :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap ∘ₗ B ∘ₗ t.subtype
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hA := (contMDiff_adjointContinuousLinearMap (I := I) (G := G)).continuous
  have hc : Continuous fun z : t × G ↦ (L z.1).comp
      (show E →L[ℝ] E from adjointContinuousLinearMap (I := I) z.2⁻¹) :=
    (hL.comp continuous_fst).clm_comp (hA.comp continuous_snd.inv)
  -- The curried map is `(q, k) ↦ L q ∘ Ad_{k⁻¹}`, by definition of the coadjoint action.
  exact hc.congr fun z ↦ ContinuousLinearMap.ext fun ξ ↦
    (coadjointRepresentation_apply z.2 _ ξ).symm

namespace SmoothTwoForm.IsEquivariantMomentMap

/-- **The local cone of the Kirwan polytope** at `p ∈ t`, computed at a point `m` with `μ m = B p`,
and translated to the origin. It consists of the `q ∈ t` such that
* `α i q` has the sign of `α i X` or is zero, for every root `α i` vanishing at `p`: these are the
  walls of the chamber of `X` through `p`;
* for some `k` in the coadjoint stabilizer of `μ m`, the restriction of `Ad*_k (B q)` to the
  isotropy algebra `𝔤_m` is a value of the quadratic moment map `μ_V` of the symplectic slice `V` at
  `m`.

When `m` lies over the interior of a chamber the first condition is empty. The element `k` cannot be
omitted over a wall, where the stabilizer of `μ m` is larger than the torus. -/
def kirwanLocalCone (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (α : ι → Dual ℝ t) (X p : t) (m : M) :
    Set t :=
  {q | (∀ i, α i p = 0 → 0 ≤ α i q * α i X) ∧
    ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (μ m), ∃ v,
      ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy m,
        coadjointRepresentation ℝ I G k (B q) ξ =
          hσ.isNondegenerate.symplecticSliceMomentMap
            (fun g _ ↦ h.toIsMomentMap.mpullback_smul hσ.isClosed g) v ξ}

variable {h : σ.IsEquivariantMomentMap μ} {hσ : σ.IsSymplectic}
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t} {X p q : t} {m : M}

/-- Membership in the local cone, unfolded. -/
theorem mem_kirwanLocalCone : q ∈ h.kirwanLocalCone hσ B α X p m ↔
    (∀ i, α i p = 0 → 0 ≤ α i q * α i X) ∧
      ∃ k ∈ (coadjointRepresentation ℝ I G).stabilizer (μ m), ∃ v,
        ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy m,
          coadjointRepresentation ℝ I G k (B q) ξ =
            hσ.isNondegenerate.symplecticSliceMomentMap
              (fun g _ ↦ h.toIsMomentMap.mpullback_smul hσ.isClosed g) v ξ :=
  Iff.rfl

/-- The local cone is stable under multiplication by nonnegative scalars. -/
theorem smul_mem_kirwanLocalCone {c : ℝ} (hc : 0 ≤ c) (hq : q ∈ h.kirwanLocalCone hσ B α X p m) :
    c • q ∈ h.kirwanLocalCone hσ B α X p m := by
  obtain ⟨hq, k, hk, v, hv⟩ := hq
  refine ⟨fun i hi ↦ ?_, k, hk, √c • v, fun ξ ↦ ?_⟩
  · rw [map_smul, smul_eq_mul, mul_assoc]
    exact mul_nonneg hc (hq i hi)
  · rw [Submodule.coe_smul, map_smul, map_smul, LinearMap.smul_apply, hv ξ]
    rw [IsNondegenerate.symplecticSliceMomentMap_smul, LinearMap.smul_apply, Real.sq_sqrt hc]

/-- A positive multiple of `q` lies in the local cone if and only if `q` does. -/
theorem smul_mem_kirwanLocalCone_iff {c : ℝ} (hc : 0 < c) :
    c • q ∈ h.kirwanLocalCone hσ B α X p m ↔ q ∈ h.kirwanLocalCone hσ B α X p m := by
  refine ⟨fun hq ↦ ?_, smul_mem_kirwanLocalCone hc.le⟩
  simpa [smul_smul, hc.ne'] using smul_mem_kirwanLocalCone (inv_nonneg.2 hc.le) hq

variable (h hσ B α X p m) in
/-- The local cone contains the origin. -/
@[simp]
theorem zero_mem_kirwanLocalCone : 0 ∈ h.kirwanLocalCone hσ B α X p m := by
  refine ⟨fun i _ ↦ by simp, 1, one_mem _, 0, fun ξ ↦ ?_⟩
  simp [IsNondegenerate.symplecticSliceMomentMap_apply]

/-- **The local cone is closed**, for a compact group. -/
theorem isClosed_kirwanLocalCone
    [CompactSpace G] (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (α : ι → Dual ℝ t) (X p : t) (m : M) :
    IsClosed (h.kirwanLocalCone hσ B α X p m) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have : Fact (∀ g ∈ stabilizer G m, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :=
    ⟨fun g _ ↦ h.toIsMomentMap.mpullback_smul hσ.isClosed g⟩
  -- The covector condition is the projection along the compact group of a closed condition.
  have hcl := isClosedMap_fst_of_compactSpace (X := t) (Y := G) _
    (((isClosed_stabilizer_coadjointRepresentation I (μ m)).preimage continuous_snd).inter
      ((SymplecticSliceModule.isClosed_setOf_exists_eq_symplecticSliceMomentMap
        (I := I) (G := G) (x := m) hσ.isNondegenerate
        (isClosed_singleton.preimage (continuous_id.smul continuous_const :
          Continuous fun g : G ↦ g • m)).isCompact).preimage
          (continuous_toContinuousLinearMap_coadjointRepresentation_apply t B)))
  have hroot (i : ι) : IsClosed {q : t | α i p = 0 → 0 ≤ α i q * α i X} := by
    by_cases hi : α i p = 0
    · simpa [hi] using isClosed_le continuous_const
        ((LinearMap.continuous_of_finiteDimensional (α i)).mul continuous_const)
    · simp [hi]
  convert (isClosed_iInter hroot).inter hcl using 1
  ext q
  simp only [mem_kirwanLocalCone, mem_inter_iff, mem_iInter, mem_ofPred_eq,
    mem_image, mem_preimage, Prod.exists, exists_and_right, exists_eq_right, SetLike.mem_coe]
  rfl

end SmoothTwoForm.IsEquivariantMomentMap

namespace IsRootPlaneDecomposition

variable [CompactSpace G] [Finite ι]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)

omit [I.Boundaryless] [T2Space G] [ConnectedSpace G] [CompactSpace G] [Finite ι] in
include hD hB in
/-- The covectors `B q`, for `q ∈ t`, vanish on the image of `ad p`, for `p ∈ t`. -/
private theorem apply_eq_zero_of_mem_range_ad (p q : t) {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) : B q ξ = 0 :=
  (Submodule.mem_dualAnnihilator _).1 (hD.apply_mem_dualAnnihilator_biSup
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) (s := {i | α i p ≠ 0})
      (fun i hi h0 ↦ hi (by simp [h0])) q) ξ (hD.range_ad_eq_biSup p ▸ hξ)

include hD hT hB hsep hF ht hX in
/-- Near `m` the chamber map takes values in `p` plus the local cone. -/
private theorem eventually_coe_chamberMap_sub_mem_kirwanLocalCone (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic) {p : t} (hp : p ∈ closedChamber α X) {m : M} (hm : μ m = B p) :
    ∀ᶠ y in 𝓝 m, ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) - p ∈
      h.kirwanLocalCone hσ B α X p m := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have hBL := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  have hstab : stabilizer G m ≤ (coadjointRepresentation ℝ I G).stabilizer (B p) :=
    hm ▸ h.stabilizer_le_stabilizer_coadjointRepresentation m
  have hmY := h.toIsMomentMap.mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq
    hD hBL (fun _ hi ↦ hi) hm
  -- Near `m`, the stabilizer of `B p` moves the points of the cross-section over the chamber.
  have hwall := hD.eventually_exists_mem_stabilizer_apply_smul_eq hT hB hsep hF ht hX p h
    hσ.isNondegenerate hp ⟨m, hmY⟩ hm
  rw [nhds_subtype_eq_comap, eventually_comap] at hwall
  filter_upwards [h.eventually_exists_smul_mem hσ (h.toIsMomentMap.mpullback_smul hσ.isClosed)
    (p := m) (𝔮 := rangeAdSubrepresentation hB hsep p hstab)
    (by
        rw [toSubmodule_rangeAdSubrepresentation, hm]
        exact hD.isCompl_lieAnnihilator_range_ad hBL hsep p)
    (hwall.and ((h.toIsMomentMap.kirillovOpens _).isOpen.mem_nhds hmY.1))]
    with y ⟨g, ⟨hgy, hgyK⟩, hg𝔮, v, hv⟩
  obtain ⟨k, hk, q, hq, -, hkq⟩ := hgy ⟨g • y, hgyK,
    (Submodule.mem_dualAnnihilator _).2 fun ξ hξ ↦ by
    rw [hg𝔮 ξ (mem_rangeAdSubrepresentation_iff.2 hξ), hm]
    exact hD.apply_eq_zero_of_mem_range_ad hB p p hξ⟩ rfl
  have hyq : hD.chamberMap hT hB hsep hF ht hX μ y = ⟨q, hq⟩ := by
    rw [← hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul g y,
      ← hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul k (g • y)]
    exact hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hq hkq
  rw [hyq]
  refine ⟨fun i hi ↦ ?_, k⁻¹, ?_, v, fun ξ ↦ ?_⟩
  · rw [map_sub, hi, sub_zero]
    exact mem_closedChamber.1 hq i
  · rw [hm]
    exact inv_mem hk
  · -- `Ad*_{k⁻¹} (B q - B p) = μ (g • y) - μ m`.
    have h1 : coadjointRepresentation ℝ I G k⁻¹ (B q) = μ (g • y) := by
      rw [← hkq, ← h.apply_smul, inv_smul_smul]
    have h2 : coadjointRepresentation ℝ I G k⁻¹ (B p) = B p := inv_mem hk
    rw [Submodule.coe_sub, map_sub, map_sub, h1, h2, LinearMap.sub_apply, hv ξ, hm,
      add_sub_cancel_left]

omit [I.Boundaryless] [T2Space G] [ConnectedSpace G] in
/-- For `q` near `p`, all the covectors `Ad*_k (B (q - p))`, with `k` in the compact group `G`, lie
in a given neighbourhood of zero. -/
private theorem eventually_forall_toContinuousLinearMap_coadjointRepresentation_mem
    {p : t} {W : Set (StrongDual ℝ E)} (hW : W ∈ 𝓝 0) :
    ∀ᶠ q in 𝓝 p, ∀ k : G, (LinearMap.toContinuousLinearMap
      (coadjointRepresentation ℝ I G k (B (q - p : t))) : StrongDual ℝ E) ∈ W := by
  have hc := (continuous_toContinuousLinearMap_coadjointRepresentation_apply (I := I) (G := G)
    t B).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd :
      Continuous fun z : t × G ↦ (z.1 - p, z.2))
  refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := p) (P := fun q k ↦
    (LinearMap.toContinuousLinearMap (coadjointRepresentation ℝ I G k (B (q - p : t))) :
      StrongDual ℝ E) ∈ W) fun k _ ↦ ?_).mono fun q hq k ↦ hq k (mem_univ k)
  refine (hc.tendsto' (p, k) 0 ?_).eventually_mem hW
  have h0 : coadjointRepresentation ℝ I G k (B (p - p : t)) = 0 := by
    rw [sub_self, Submodule.coe_zero, map_zero, map_zero]
  exact (congrArg (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)) h0).trans
    (map_zero _)

omit [I.Boundaryless] [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G] [CompactSpace G]
  [Finite ι] in
/-- A root not vanishing at a point `p` of the closed chamber keeps its sign near `p`. -/
private theorem eventually_mul_nonneg_of_ne_zero {p : t} (hp : p ∈ closedChamber α X) (i : ι) :
    ∀ᶠ q in 𝓝 p, α i p ≠ 0 → 0 ≤ α i q * α i X := by
  by_cases hi : α i p * α i X = 0
  · exact .of_forall fun q hip ↦ by simp [(mul_eq_zero.1 hi).resolve_left hip]
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hc : Continuous fun q : t ↦ α i q * α i X :=
    (LinearMap.continuous_of_finiteDimensional (α i)).mul continuous_const
  exact (hc.continuousAt.eventually_const_lt ((mem_closedChamber.1 hp i).lt_of_ne' hi)).mono
    fun _ hq _ ↦ hq.le

include hD hT hB hsep hF ht hX in
/-- **The local image of the chamber map, over all points of the chamber.** Let a compact connected
Lie group `G` act smoothly on a symplectic manifold `(M, σ)` with equivariant momentum map `μ`, and
let `μ m = B p` with `p` in the closed chamber, possibly on a wall. Then the chamber map sends the
neighbourhoods of `m` onto the neighbourhoods of `p` within `p + L`, for `L` the local cone at `m`.
Neither connectedness of `M` nor properness of the chamber map is needed. -/
theorem map_nhds_coe_chamberMap_eq (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic) {p : t} (hp : p ∈ closedChamber α X) {m : M} (hm : μ m = B p) :
    map (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) (𝓝 m) =
      𝓝[{q | q - p ∈ h.kirwanLocalCone hσ B α X p m}] p := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  have hBL := lieInvariant_of_isInvariantForm_adjointRepresentation hB
  have hstab : stabilizer G m ≤ (coadjointRepresentation ℝ I G).stabilizer (B p) :=
    hm ▸ h.stabilizer_le_stabilizer_coadjointRepresentation m
  let : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  have hch := (hD.continuous_chamberMap hT hB hsep hF ht hX h.toIsMomentMap.continuous).subtypeVal
  have hchm : ((hD.chamberMap hT hB hsep hF ht hX μ m : closedChamber α X) : t) = p := by
    rw [hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hp hm]
  refine le_antisymm (le_inf (hch.tendsto' m p hchm) (le_principal_iff.2
    (hD.eventually_coe_chamberMap_sub_mem_kirwanLocalCone hT hB hsep hF ht hX h hσ hp hm)))
    fun S hS ↦ ?_
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [eventually_forall_toContinuousLinearMap_coadjointRepresentation_mem
    (h.eventually_exists_mem_apply_eq_add hσ (h.toIsMomentMap.mpullback_smul hσ.isClosed) (p := m)
      (𝔮 := rangeAdSubrepresentation hB hsep p hstab)
      (by
        rw [toSubmodule_rangeAdSubrepresentation, hm]
        exact hD.isCompl_lieAnnihilator_range_ad hBL hsep p) (mem_map.1 hS)),
    eventually_all.2 (eventually_mul_nonneg_of_ne_zero hp)]
    with q hq hqp ⟨hqL, k, hk, v, hv⟩
  rw [hm] at hk
  have hann (ξ) (hξ : ξ ∈ LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) :
      coadjointRepresentation ℝ I G k (B (q - p : t)) ξ = 0 := by
    rw [coadjointRepresentation_apply]
    exact hD.apply_eq_zero_of_mem_range_ad hB p _
      (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p _ (inv_mem hk) ξ hξ)
  obtain ⟨y, hyS, hy⟩ := hq k
    (fun ξ hξ ↦ hann ξ (mem_rangeAdSubrepresentation_iff.1 hξ)) ⟨v, hv⟩
  · -- `μ y = Ad*_k (B q)`, so the chamber value of `y` is `q`.
    have hqC : q ∈ closedChamber α X := mem_closedChamber.2 fun i ↦ by
      by_cases hi : α i p = 0
      · simpa [hi] using hqL i hi
      · exact hqp i hi
    have hyq : μ (k⁻¹ • y) = B q := by
      have h1 : μ y = coadjointRepresentation ℝ I G k (B q) := by
        have h2 : coadjointRepresentation ℝ I G k (B p) = B p := hk
        rw [← sub_add_cancel (B q) (B p), map_add, h2, add_comm, ← map_sub]
        exact LinearMap.ext fun ξ ↦ (hy ξ).trans (by rw [hm]; rfl)
      rw [h.apply_smul, h1, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self]
    have := hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hqC hyq
    rw [hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul] at this
    simpa [this] using hyS

variable [ConnectedSpace M]

include hD hT hB hsep hF ht hX in
/-- The points mapped into the open star of the principal face are dense: principal points are, and
have convexity charts. -/
private theorem dense_preimage_openChamber (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic) :
    Dense ((fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ⁻¹'
      openChamber (fun i : {i | ∃ y, α i (hD.chamberMap hT hB hsep hF ht hX μ y : t) ≠ 0} ↦ α i)
        X) := by
  let : TopologicalSpace (Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : ProperSMul G M := properSMul_of_compactSpace G M
  exact hD.dense_setOf_chamberMap_mem_openChamber_of_isConvexChart hT hB hsep hF ht hX
    h.toIsMomentMap.continuous (ProperSMul.isPreconnected_principalPoints I I')
    (ProperSMul.dense_principalPoints I I') fun _ hx ↦
      hD.exists_isConvexChart_coe_chamberMap_of_mem_principalPoints hT hB hsep hF ht hX h
        hσ.isNondegenerate hx

include hD hT hB hsep hF ht hX in
/-- Over the open star of the principal face, the chamber map is open onto its image. -/
private theorem map_nhds_coe_chamberMap_eq_range (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic) {y : M}
    (hy : ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈
      openChamber (fun i : {i | ∃ y, α i (hD.chamberMap hT hB hsep hF ht hX μ y : t) ≠ 0} ↦ α i)
        X)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) :
    map (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) (𝓝 y) =
      𝓝[range fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)]
        ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) := by
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  -- A root vanishing at a point of the open star vanishes on the whole image, so the points of the
  -- fibre of `y` lie in convexity charts.
  exact hproper.map_nhds_eq_nhdsWithin_range_of_isConvexChart
    (hD.isPreconnected_preimage_coe_chamberMap_singleton hT hB hsep hF ht hX h hσ hproper _)
    fun x hx ↦ hD.exists_isConvexChart_coe_chamberMap_of_eventually_apply_eq_zero hT hB hsep hF ht
      hX h hσ (.of_forall fun y' i hi ↦ by_contra fun hy' ↦
        apply_ne_zero_of_mem_openChamber hy ⟨i, y', hy'⟩ (hx ▸ hi))

include hD hT hB hsep hF ht hX in
/-- **The Kirwan polytope near a point is the local cone.** Let a compact connected Lie group `G`
act smoothly on a connected symplectic manifold `(M, σ)` with equivariant momentum map `μ`, and let
the chamber map be proper, as it is when `M` is compact. Let `Δ` be the set of points `q` of the
closed chamber whose covectors `B q` are values of `μ`. Then near `p ∈ Δ`, possibly on a wall of the
chamber, `Δ` is `p + L`, for `L` the local cone at any point `m` with `μ m = B p`. -/
theorem eventually_mem_closedChamber_and_apply_mem_range_iff (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    {p : t} (hp : p ∈ closedChamber α X) {m : M} (hm : μ m = B p) :
    ∀ᶠ q in 𝓝 p, (q ∈ closedChamber α X ∧ B q ∈ range μ) ↔
      q - p ∈ h.kirwanLocalCone hσ B α X p m := by
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  let f := fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)
  let W := openChamber (fun i : {i | ∃ y, α i (f y) ≠ 0} ↦ α i) X
  let C := {q : t | q - p ∈ h.kirwanLocalCone hσ B α X p m}
  have hC : IsClosed C := (h.isClosed_kirwanLocalCone hσ B α X p m).preimage
    (continuous_id.sub continuous_const)
  have hdense : Dense (f ⁻¹' W) := hD.dense_preimage_openChamber hT hB hsep hF ht hX h hσ
  have hconv : Convex ℝ (range f) := hD.convex_range_chamberMap hT hB hsep hF ht hX h hσ hproper
  have hfm : f m = p := by
    simp only [f]
    rw [hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX hp hm]
  have hmap : map f (𝓝 m) = 𝓝[C] p := hD.map_nhds_coe_chamberMap_eq hT hB hsep hF ht hX h hσ hp hm
  have hrange : range f = {q : t | q ∈ closedChamber α X ∧ B q ∈ range μ} :=
    hD.range_coe_chamberMap hT hB hsep hF ht hX h.apply_smul
  -- `O` is an open neighbourhood of `m` mapped into `C`, onto the points of `C` near `p`.
  obtain ⟨O, hOC, hO, hmO⟩ := mem_nhds_iff.1
    (mem_map.1 (hmap ▸ self_mem_nhdsWithin : C ∈ map f (𝓝 m)))
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhdsWithin_iff.1 (hmap ▸ image_mem_map (hO.mem_nhds hmO))
  -- The points of the image in the open star near `p` form a convex set `D`, contained in `C`.
  let D := range f ∩ W ∩ Metric.ball p r
  have hDC : D ⊆ C := by
    obtain ⟨y, ⟨hyO, hyr⟩, hyW⟩ := mem_closure_iff_nhds.1 (hdense m) (O ∩ f ⁻¹' Metric.ball p r)
      (inter_mem (hO.mem_nhds hmO) (hproper.continuous.continuousAt
        (Metric.isOpen_ball.mem_nhds (hfm.symm ▸ Metric.mem_ball_self hr))))
    refine ((hconv.inter convex_openChamber).inter
      (convex_ball p r)).isPreconnected.subset_of_mem_nhdsWithin hC ?_
        ⟨f y, ⟨⟨mem_range_self y, hyW⟩, hyr⟩, hOC hyO⟩
    -- By openness over the open star, `C` is a neighbourhood within the image of its points in `D`.
    rintro q ⟨⟨⟨-, hqW⟩, hqr⟩, hqC⟩
    obtain ⟨y, hyO, rfl⟩ := hrO ⟨hqr, hqC⟩
    refine nhdsWithin_mono _ (inter_subset_left.trans inter_subset_left) ?_
    exact hD.map_nhds_coe_chamberMap_eq_range hT hB hsep hF ht hX h hσ hqW hproper ▸
      mem_map.2 (mem_of_superset (hO.mem_nhds hyO) hOC)
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  rw [← mem_ofPred_eq (p := fun q : t ↦ q ∈ closedChamber α X ∧ B q ∈ range μ), ← hrange]
  refine ⟨?_, fun hqC ↦ image_subset_range _ _ (hrO ⟨hq, hqC⟩)⟩
  rintro ⟨y, rfl⟩
  refine hC.closure_subset_iff.2 hDC (mem_closure_iff_nhds.2 fun N hN ↦ ?_)
  obtain ⟨y', ⟨hy'N, hy'r⟩, hy'W⟩ := mem_closure_iff_nhds.1 (hdense y) _
    (inter_mem (hproper.continuous.continuousAt hN)
      (hproper.continuous.continuousAt (Metric.isOpen_ball.mem_nhds hq)))
  exact ⟨f y', hy'N, ⟨mem_range_self y', hy'W⟩, hy'r⟩

include hD hT hB hsep hF ht hX in
/-- **The local cone is the cone of feasible directions of the Kirwan polytope.** For a proper
chamber map on a connected manifold, `q` lies in the local cone at a point `m` with `μ m = B p` if
and only if `p + c q` lies in the set `Δ` of points of the closed chamber whose covectors are values
of `μ`, for some `c > 0`. In particular `Δ` is contained in `p` plus the local cone. -/
theorem mem_kirwanLocalCone_iff_exists_pos (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    {p : t} (hp : p ∈ closedChamber α X) {m : M} (hm : μ m = B p) {q : t} :
    q ∈ h.kirwanLocalCone hσ B α X p m ↔
      ∃ c : ℝ, 0 < c ∧ p + c • q ∈ closedChamber α X ∧ B (p + c • q : t) ∈ range μ := by
  -- The points `p + c • q` with `c > 0` small lie near `p`, where the image is `p` plus the cone.
  have hlim (q : t) : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧
      ((p + c • q ∈ closedChamber α X ∧ B (p + c • q : t) ∈ range μ) ↔
        q ∈ h.kirwanLocalCone hσ B α X p m) := by
    have hc : Tendsto (fun c : ℝ ↦ p + c • q) (𝓝[>] 0) (𝓝 p) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 p
        (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hc.eventually
      (hD.eventually_mem_closedChamber_and_apply_mem_range_iff hT hB hsep hF ht hX h hσ hproper hp
        hm)] with c hc0 hcq
    exact ⟨hc0, by rw [hcq, add_sub_cancel_left,
      SmoothTwoForm.IsEquivariantMomentMap.smul_mem_kirwanLocalCone_iff hc0]⟩
  constructor
  · intro hq
    obtain ⟨c, hc, hcq⟩ := (hlim q).exists
    exact ⟨c, hc, hcq.2 hq⟩
  · rintro ⟨c, hc, hcq⟩
    -- By convexity the segment from `p` to `p + c • q` lies in the image.
    have hconv := hD.convex_setOf_mem_closedChamber_apply_mem_range hT hB hsep hF ht hX h hσ hproper
    obtain ⟨s, ⟨hs, hsq⟩, hs1⟩ := ((hlim (c • q)).and
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one))).exists
    rw [← SmoothTwoForm.IsEquivariantMomentMap.smul_mem_kirwanLocalCone_iff hc]
    exact hsq.1 (hconv.add_smul_mem ⟨hp, m, hm⟩ hcq ⟨hs.le, hs1⟩)

include hD hT hB hsep hF ht hX in
/-- **The local cone does not depend on the point of the fibre.** For a proper chamber map on a
connected manifold, the local cones computed at two points of `μ⁻¹(B p)` are equal. The stabilizers
and the symplectic slices at the two points can be different. -/
theorem kirwanLocalCone_eq_of_apply_eq (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    {p : t} (hp : p ∈ closedChamber α X) {m m' : M} (hm : μ m = B p) (hm' : μ m' = B p) :
    h.kirwanLocalCone hσ B α X p m = h.kirwanLocalCone hσ B α X p m' :=
  ext fun _ ↦ (hD.mem_kirwanLocalCone_iff_exists_pos hT hB hsep hF ht hX h hσ hproper hp hm).trans
    (hD.mem_kirwanLocalCone_iff_exists_pos hT hB hsep hF ht hX h hσ hproper hp hm').symm

include hD hT hB hsep hF ht hX in
/-- **The local cone is convex**, for a proper chamber map on a connected manifold. -/
theorem convex_kirwanLocalCone (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
    {p : t} (hp : p ∈ closedChamber α X) {m : M} (hm : μ m = B p) :
    Convex ℝ (h.kirwanLocalCone hσ B α X p m) := by
  have hconv := hD.convex_setOf_mem_closedChamber_apply_mem_range hT hB hsep hF ht hX h hσ hproper
  have hiff {q : t} := hD.mem_kirwanLocalCone_iff_exists_pos hT hB hsep hF ht hX h hσ hproper hp hm
    (q := q)
  intro x hx y hy a b ha hb hab
  obtain ⟨c, hc, hcx⟩ := hiff.1 hx
  obtain ⟨d, hd, hdy⟩ := hiff.1 hy
  -- Rescale both points by the same factor `c ⊓ d`, by convexity of the image.
  have hscale {c d : ℝ} (hd : 0 < d) (hdc : d ≤ c) {z : t} (hz : p + c • z ∈ {q : t |
      q ∈ closedChamber α X ∧ B (q : GroupLieAlgebra I G) ∈ range μ}) :
      p + d • z ∈ {q : t | q ∈ closedChamber α X ∧ B (q : GroupLieAlgebra I G) ∈ range μ} := by
    have hc : 0 < c := hd.trans_le hdc
    have := hconv.add_smul_mem ⟨hp, m, hm⟩ hz ⟨(div_pos hd hc).le, (div_le_one hc).2 hdc⟩
    rwa [smul_smul, div_mul_cancel₀ _ hc.ne'] at this
  refine hiff.2 ⟨c ⊓ d, lt_min hc hd, ?_⟩
  have heq : p + (c ⊓ d) • (a • x + b • y) =
      a • (p + (c ⊓ d) • x) + b • (p + (c ⊓ d) • y) := by
    conv_lhs => rw [← one_smul ℝ p, ← hab]
    module
  rw [heq]
  exact hconv (hscale (lt_min hc hd) inf_le_left hcx) (hscale (lt_min hc hd) inf_le_right hdy)
    ha hb hab

include hD hT hB hsep hF ht hX in
/-- **The chamber map is open onto its image.** For a proper chamber map on a connected manifold,
the image of a neighbourhood of any point `y` is a neighbourhood of `μ₊ y` within the image of
`μ₊`. -/
theorem map_nhds_coe_chamberMap_eq_nhdsWithin_range (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsSymplectic)
    (hproper : IsProperMap fun y ↦
      ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) (y : M) :
    map (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) (𝓝 y) =
      𝓝[range fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)]
        ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  -- Move `y` along its orbit to a point `g • y` with `μ (g • y)` in the chamber.
  obtain ⟨g, hg⟩ := hD.exists_apply_smul_eq_chamberMap hT hB hsep hF ht hX h.apply_smul y
  have hp := (hD.chamberMap hT hB hsep hF ht hX μ y).property
  have hsmul : (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t)) ∘
      (g • ·) = fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) :=
    funext fun y ↦ congrArg Subtype.val (hD.chamberMap_smul hT hB hsep hF ht hX h.apply_smul g y)
  have hmap : map (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
      (𝓝 y) = map (fun y ↦ ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t))
        (𝓝 (g • y)) := by
    rw [← Homeomorph.smul_apply, ← (Homeomorph.smul g).map_nhds_eq y, map_map]
    exact congrArg (map · (𝓝 y)) hsmul.symm
  refine hmap.trans <| (hD.map_nhds_coe_chamberMap_eq hT hB hsep hF ht hX h hσ hp hg).trans ?_
  refine nhdsWithin_eq_iff_eventuallyEqSet.2 ?_
  filter_upwards [hD.eventually_mem_closedChamber_and_apply_mem_range_iff hT hB hsep hF ht hX h hσ
    hproper hp hg] with q hq
  rw [hD.range_coe_chamberMap hT hB hsep hF ht hX h.apply_smul]
  exact hq.symm

end IsRootPlaneDecomposition

end TauCeti
