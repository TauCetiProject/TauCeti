/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.SymplecticSlice
public import TauCeti.Topology.Algebra.GroupAction.PrincipalPoints

import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.GroupTheory.GroupAction.Hom
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The local normal form at a principal point

Let a Lie group `G` act smoothly and properly on a finite-dimensional symplectic manifold
`(M, σ)`, preserving `σ`, with coadjoint-equivariant momentum map `μ : M → 𝔤*`. Let `p` be a
principal point (`TauCeti.MulAction.principalPoints`), near which the orbit type is constant, with
stabilizer `H = G_p` and momentum value `ν = μ(p)`. This file shows that `H` acts trivially on the
fibre `𝔪* × V` of the Marle–Guillemin–Sternberg local model `G ×_H (𝔪* × V)` at `p`, and derives
part (1) of Lemma 3.8 of Lerman, Meinrenken, Tolman and Woodward, a step towards Kirwan's convexity
theorem on the closed Weyl chamber.

* **The symplectic slice.** `H` acts trivially on the symplectic slice `V` at `p`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.smul_symplecticSliceModule_eq_self`).
* **The quotient `𝔤_ν / 𝔤_p`.** `H` acts trivially on `𝔤_ν / 𝔤_p`: `Ad_k Y - Y ∈ 𝔤_p` for
  `k ∈ H` and `Y ∈ 𝔤_ν`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.adjointRepresentation_sub_mem_isotropy`).
* **The isotropy algebra is an ideal.** `𝔤_p` is an ideal of `𝔤_ν`: `⁅Y, ξ⁆ ∈ 𝔤_p` for `Y ∈ 𝔤_ν`
  and `ξ ∈ 𝔤_p` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.lie_mem_isotropy`). This is part (1)
  of Lemma 3.8 of Lerman, Meinrenken, Tolman and Woodward.
* **The momentum map of the local model.** The fibre momentum map
  `ν + a ∘ P + μ_V(v) ∘ R` of the local model is `ν + a ∘ P`, since the quadratic momentum map
  `μ_V` of the trivial action vanishes
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.localModelMap_symplecticSlice_eq_add_comp`). So
  near the orbit of `p` the momentum map takes the values `Ad*_g (ν + a ∘ P)`.

**Proof.** The normal form
(`exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice`, in the namespace
`TauCeti.CotangentBundle`) identifies an invariant neighbourhood of `p` with an invariant open
subset of `G ×_H (𝔪* × V)`, sending `p` to `[1, 0]`. The stabilizer of `[1, z]` is the stabilizer
`H_z` of `z` in `H`. As `p` is principal, for `z` near `0` some translate of the point `[1, z]` has
stabilizer `H`, so `z` is fixed by `H`
(`TauCeti.BalancedProduct.mem_fixedPoints_of_stabilizer_mk_eq_map_conj`). The action of `H` on the
fibre is linear, so it fixes every `z`. On `𝔪*` the action is `a ↦ a ∘ Ad_k⁻¹`, so `Ad_k` fixes
`𝔪`, and `Ad_k` preserves `𝔤_p` with `𝔤_p ⊕ 𝔪 = 𝔤_ν`. For `ξ ∈ 𝔤_p` the one-parameter subgroup
`exp (t ξ)` lies in `H`, and differentiating `Ad_{exp (t ξ)} Y - Y ∈ 𝔤_p` at `t = 0` gives
`⁅ξ, Y⁆ ∈ 𝔤_p`.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `smul_symplecticSliceModule_eq_self`: the stabilizer of a principal point acts trivially on its
  symplectic slice.
* `adjointRepresentation_sub_mem_isotropy`: it acts trivially on `𝔤_{μ(p)} / 𝔤_p`.
* `lie_mem_isotropy`: the isotropy algebra of a principal point is an ideal of `𝔤_{μ(p)}`.
* `localModelMap_symplecticSlice_eq_add_comp`: the fibre momentum map of the local model at a
  principal point is `ν + a ∘ P`.

## References

* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, *Nonabelian convexity by symplectic cuts*,
  Topology 37 (1998), 245–259, Lemma 3.8 (arXiv:dg-ga/9603015).
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
-/

public section

noncomputable section

open Function Set Filter Topology MulAction Module
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open Lie (modelSubmodule modelSubmoduleEquiv adjointModelSubmodule)
open SmoothTwoForm.IsNondegenerate (SymplecticSliceModule)
open CotangentBundle (SymplecticSliceFiber)

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)} {p : M}
  [I.Boundaryless] [ProperSMul G M] [IM.Boundaryless]
  {σ : SmoothTwoForm IM M} (hμ : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
  (hσc : σ.IsClosed)
  (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)

/-! ### The stabilizer fixes the fibre of the local model -/

/-- A group acting on a real topological vector space by maps commuting with the scalars fixes
every vector if it fixes the vectors near `0`. -/
private theorem smul_eq_self_of_eventually_mem_fixedPoints {K V : Type*} [Group K]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V] [MulAction K V]
    [SMulCommClass K ℝ V] (h : ∀ᶠ w in 𝓝 (0 : V), w ∈ fixedPoints K V) (k : K) (w : V) :
    k • w = w := by
  -- Some small nonzero multiple `t • w` is fixed, and `k • (t • w) = t • (k • w)`.
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 ∧ t • w ∈ fixedPoints K V := by
    refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
    have h0 : Tendsto (fun t : ℝ ↦ t • w) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ w)
    exact h0.eventually h
  obtain ⟨t, ht, htw⟩ := hev.exists
  exact smul_right_injective V ht ((smul_comm k t w).symm.trans (htw k))

omit [I.Boundaryless] in
include I in
/-- Let `p` be a principal point, and `ψ` a map from a `G_p`-space `Z` to `M` with `ψ z → p` as
`z → z₀`. If near `z₀` the point `[1, z]` of `G ×_{G_p} Z` has the stabilizer of `ψ z`, then the
points of `Z` near `z₀` are fixed by `G_p`. -/
private theorem eventually_mem_fixedPoints_of_mem_principalPoints {Z : Type*} [TopologicalSpace Z]
    [MulAction (stabilizer G p) Z] {ψ : Z → M} {z₀ : Z} (hψ : Tendsto ψ (𝓝 z₀) (𝓝 p))
    (hst : ∀ᶠ z in 𝓝 z₀, stabilizer G
      (BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation 1) z) =
        stabilizer G (ψ z))
    (hp : p ∈ MulAction.principalPoints G M) :
    ∀ᶠ z in 𝓝 z₀, z ∈ fixedPoints (stabilizer G p) Z := by
  filter_upwards [hst, hψ.eventually (MulAction.mem_principalPoints.mp hp)] with z hz ⟨g, hg⟩
  -- The stabilizer of `g • [1, z] = [g, z]` is `G_p`.
  refine BalancedProduct.mem_fixedPoints_of_stabilizer_mk_eq_map_conj (I := I)
    (ProperSMul.isCompact_stabilizer p) (g := g * 1) (h := 1) ?_
  rw [← BalancedProduct.smul_mk_toRightTranslation, stabilizer_smul_eq_stabilizer_map_conj, hz,
    ← stabilizer_smul_eq_stabilizer_map_conj, hg]
  ext k
  simp

include hμ hσ hσc hσG in
/-- At a principal point `p`, the stabilizer `G_p` fixes every point of the fibre `𝔪* × V` of the
local model, for every choice of the data of the normal form. -/
private theorem smul_symplecticSliceFiber_eq_self
    {𝔪 𝔮 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}
    (h𝔪 : Disjoint ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule
      𝔪.toSubmodule)
    (h𝔪' : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔ 𝔪.toSubmodule =
      (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule)
    (h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule 𝔮.toSubmodule)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (stabilizer G p)]
    (hι : Injective ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I))
    (hrange : LinearMap.range ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap =
      ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule)
    [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G p)] [FiniteDimensional ℝ F]
    [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G p) G] (hp : p ∈ MulAction.principalPoints G M) :
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    letI := Lie.strongDualCoadjointAction 𝔪
    ∀ (k : stabilizer G p) (z : SymplecticSliceFiber 𝔪 hσ), k • z = z := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  let := Lie.strongDualCoadjointAction 𝔪
  have := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, F)) (𝔪 := 𝔪)
  have : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
  let := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
    (SymplecticSliceFiber 𝔪 hσ) I 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ) F
  have := BalancedProduct.isManifold_rightTranslation (K := stabilizer G p)
    (Z := SymplecticSliceFiber 𝔪 hσ) (I := I) (IZ := 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ)) (F := F)
  obtain ⟨Φ, hpΦ, hΦp, hΦG, -, -⟩ :=
    CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice
      h𝔪 h𝔪' h𝔮 hι hrange hσ hσG hμ hσc
  -- The inclusion `z ↦ [1, z]` of the fibre into the local model.
  let j : SymplecticSliceFiber 𝔪 hσ →
      BalancedProduct (stabilizer G p) (stabilizer G p).RightTranslation
        (SymplecticSliceFiber 𝔪 hσ) :=
    fun z ↦ BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation 1) z
  have hj : Continuous j :=
    BalancedProduct.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have hj0 : j 0 = Φ p := hΦp.symm
  have hpt : j 0 ∈ Φ.target := hj0 ▸ Φ.map_source hpΦ
  -- For `z` near `0`, the point `Φ⁻¹ [1, z]` is near `p`.
  have hjt : ∀ᶠ z in 𝓝 0, j z ∈ Φ.target :=
    hj.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hpt)
  have hΦs : Tendsto (fun z ↦ Φ.toPartialEquiv.symm (j z)) (𝓝 0) (𝓝 p) := by
    have hc : ContinuousOn Φ.toPartialEquiv.symm Φ.target := Φ.contMDiffOn_invFun.continuousOn
    have h := (hc.continuousAt (Φ.open_target.mem_nhds hpt)).tendsto.comp hj.continuousAt
    rw [hj0, Φ.left_inv hpΦ] at h
    exact h
  -- `Φ` preserves stabilizers, and `p` is principal, so the points `z` near `0` are fixed.
  have hst : ∀ᶠ z in 𝓝 0, stabilizer G (j z) = stabilizer G (Φ.toPartialEquiv.symm (j z)) := by
    filter_upwards [hjt] with z hzt
    have hzs : Φ.toPartialEquiv.symm (j z) ∈ Φ.source := Φ.map_target hzt
    have h := MulAction.stabilizer_eq_of_injOn Φ Φ.injOn (fun g ↦ (hΦG g _ hzs).1)
      fun g ↦ (hΦG g _ hzs).2
    rwa [Φ.right_inv hzt] at h
  have hfix := eventually_mem_fixedPoints_of_mem_principalPoints (I := I) hΦs hst hp
  -- The action is linear, so it fixes every point of the fibre.
  have : SMulCommClass (stabilizer G p) ℝ (SymplecticSliceFiber 𝔪 hσ) :=
    ⟨fun k t w ↦ Prod.ext (ContinuousLinearMap.ext fun ξ ↦ by
      simp [Lie.strongDualCoadjointAction_smul_apply]) (smul_comm k t w.2)⟩
  exact smul_eq_self_of_eventually_mem_fixedPoints hfix

/-! ### The stabilizer of a principal point -/

include hμ hσ hσc hσG in
/-- At a principal point `p` there is an invariant complement `𝔪` of `𝔤_p` in `𝔤_{μ(p)}` such
that the stabilizer fixes the fibre `𝔪* × V` of the local model. The proof picks the remaining data
of the normal form: a complement `𝔮` of `𝔤_{μ(p)}` and the Lie group structure of the
stabilizer. -/
private theorem exists_forall_smul_symplecticSliceFiber_eq_self
    (hp : p ∈ MulAction.principalPoints G M) :
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    ∃ 𝔪 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype),
      ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔ 𝔪.toSubmodule =
        (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule ∧
      letI := Lie.strongDualCoadjointAction 𝔪
      ∀ (k : stabilizer G p) (z : SymplecticSliceFiber 𝔪 hσ), k • z = z := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  obtain ⟨𝔪, 𝔮, h𝔪, h𝔪', h𝔮⟩ := hσ.exists_subrepresentation_complements (fun g _ ↦ hσG g)
    (hμ.momentCocycle_eq_zero p) (ProperSMul.isCompact_stabilizer p)
  -- The closed-subgroup theorem gives the stabilizer a Lie group structure.
  have hH : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH
  let := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (M := G) (I'' := I)
  exact ⟨𝔪, h𝔪', smul_symplecticSliceFiber_eq_self hμ hσ hσc hσG h𝔪 h𝔪' h𝔮
    d.injective_groupLieAlgebraMap_subtype (Lie.range_groupLieAlgebraMap_subtype_stabilizer d) hp⟩

include hμ hσ hσc hσG in
/-- **The stabilizer of a principal point acts trivially on its symplectic slice.** Let a Lie
group `G` act smoothly and properly on a finite-dimensional manifold `M`, preserving a
closed nondegenerate two-form `σ` with equivariant momentum map `μ`. If `p` is a principal point,
near which the orbit type is constant, then its stabilizer `G_p` fixes every vector of the
symplectic slice `V = W^σ ⧸ (W ∩ W^σ)` at `p`, where `W = 𝔤 • p`. -/
theorem smul_symplecticSliceModule_eq_self (hp : p ∈ MulAction.principalPoints G M) :
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    ∀ (k : stabilizer G p) (v : SymplecticSliceModule I G hσ p), k • v = v := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  obtain ⟨𝔪, -, h⟩ := exists_forall_smul_symplecticSliceFiber_eq_self hμ hσ hσc hσG hp
  let := Lie.strongDualCoadjointAction 𝔪
  exact fun k v ↦ congrArg Prod.snd (h k (0, v))

include hμ hσ hσc hσG in
/-- **The stabilizer of a principal point acts trivially on `𝔤_{μ(p)} / 𝔤_p`.** Let a Lie group
`G` act smoothly and properly on a finite-dimensional manifold `M`, preserving a closed
nondegenerate two-form `σ` with equivariant momentum map `μ`, and let `p` be a principal point.
Then for `k ∈ G_p` and `Y` in the coadjoint isotropy algebra `𝔤_{μ(p)}`, `Ad_k Y - Y` lies in the
isotropy algebra `𝔤_p`. -/
theorem adjointRepresentation_sub_mem_isotropy (hp : p ∈ MulAction.principalPoints G M) {k : G}
    (hk : k ∈ stabilizer G p) {Y : GroupLieAlgebra I G}
    (hY : Y ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)) :
    Lie.adjointRepresentation ℝ I G k Y - Y ∈
      (InfinitesimalAction.fundamental I G IM M).isotropy p := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  obtain ⟨𝔪, h𝔪', h⟩ := exists_forall_smul_symplecticSliceFiber_eq_self hμ hσ hσc hσG hp
  let := Lie.strongDualCoadjointAction 𝔪
  -- `Ad_k` fixes `𝔪`: it fixes every covector `a ∘ Ad_k` of `𝔪`, and covectors separate points.
  have hfix (Z : GroupLieAlgebra I G) (hZ : Z ∈ 𝔪.toSubmodule) :
      Lie.adjointContinuousLinearMap (I := I) k Z = Z := by
    let Z' : modelSubmodule (I := I) 𝔪.toSubmodule := ⟨Z, Lie.mem_modelSubmodule.2 hZ⟩
    have hZ' : adjointModelSubmodule 𝔪 ⟨k, hk⟩ Z' = Z' :=
      (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun a ↦ by
        have ha := congrArg (fun b ↦ b Z') (congrArg Prod.fst (h ⟨k, hk⟩⁻¹ (a, 0)))
        simpa [Lie.strongDualCoadjointAction_smul_apply] using ha
    exact (Lie.coe_adjointModelSubmodule_apply ⟨k, hk⟩ Z').symm.trans (congrArg Subtype.val hZ')
  have hY' : Y ∈ ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔
      𝔪.toSubmodule := by
    rw [h𝔪']
    exact hY
  obtain ⟨ξ, hξ, Z, hZ, rfl⟩ := Submodule.mem_sup.1 hY'
  rw [Lie.adjointRepresentation_apply, map_add, hfix Z hZ, add_sub_add_right_eq_sub]
  exact sub_mem (adjointContinuousLinearMap_mem_isotropy_of_mem_stabilizer hk hξ) hξ

include hμ hσ hσc hσG in
/-- **The isotropy algebra of a principal point is an ideal of `𝔤_{μ(p)}`**, Lemma 3.8 (1) of
Lerman, Meinrenken, Tolman and Woodward. Let a Lie group `G` act smoothly and properly on a
finite-dimensional manifold `M`, preserving a closed nondegenerate two-form `σ` with
equivariant momentum map `μ`, and let `p` be a principal point. Then `⁅Y, ξ⁆ ∈ 𝔤_p` for `Y` in the
coadjoint isotropy algebra `𝔤_{μ(p)}` and `ξ` in the isotropy algebra `𝔤_p`. -/
theorem lie_mem_isotropy (hp : p ∈ MulAction.principalPoints G M) {Y : GroupLieAlgebra I G}
    (hY : Y ∈ lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)) {ξ : GroupLieAlgebra I G}
    (hξ : ξ ∈ (InfinitesimalAction.fundamental I G IM M).isotropy p) :
    ⁅Y, ξ⁆ ∈ (InfinitesimalAction.fundamental I G IM M).isotropy p := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  rw [← lie_skew]
  refine neg_mem ?_
  -- Every covector `φ` vanishing on `𝔤_p` kills `⁅ξ, Y⁆`, the derivative at `0` of the curve
  -- `t ↦ Ad_{exp (t ξ)} Y`, on which `φ` is constant.
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
    ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule _).1 fun φ hφ ↦ ?_
  -- `GroupLieAlgebra I G` is the model space `E`, on which the derivative of
  -- `Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero` is stated.
  let φ' : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from φ)
  have hderiv := φ'.hasFDerivAt.comp_hasDerivAt 0
    (Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := I) (G := G) ξ Y)
  have hconst : (φ' ∘ fun t : ℝ ↦ show E from Lie.tangentAd (I := I)
      (mulInvariantExp (I := I) (G := G) (t • ξ)) Y) = fun _ ↦ φ Y := funext fun t ↦ by
    have h := (Submodule.mem_dualAnnihilator φ).1 hφ _ (adjointRepresentation_sub_mem_isotropy hμ hσ
      hσc hσG hp (mulInvariantExp_smul_mem_stabilizer ⟨ξ, hξ⟩ t) hY)
    rw [map_sub, sub_eq_zero, Lie.adjointRepresentation_apply] at h
    -- `tangentAd` is `Ad`, and `φ'` is `φ` read on `E`.
    rw [Function.comp_apply, Lie.tangentAd_apply]
    exact h
  rw [hconst] at hderiv
  simpa [φ', LieAlgebra.ad_apply] using hderiv.unique (hasDerivAt_const 0 (φ Y))

/-! ### The momentum map of the local model -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (stabilizer G p)]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G p) G]

include hμ hσ hσc hσG in
/-- **The momentum map of the local model at a principal point.** Let `p` be a principal point of
a proper Hamiltonian action, as in `smul_symplecticSliceModule_eq_self`. The fibre momentum map
`ν + a ∘ P + μ_V(v) ∘ R` of the local model `G ×_{G_p} (𝔪* × V)` at `p` is `ν + a ∘ P`: the
stabilizer acts trivially on the symplectic slice `V`, so its quadratic momentum map `μ_V`
vanishes. This applies to the momentum value `ν = μ(p)` and the projections `P` and `R` of the
normal form. -/
theorem localModelMap_symplecticSlice_eq_add_comp (hp : p ∈ MulAction.principalPoints G M)
    {𝔪 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}
    (ν : E →L[ℝ] ℝ) (P : E →L[ℝ] modelSubmodule (I := I) 𝔪.toSubmodule)
    (R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p))
    (a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule))
    (v : SymplecticSliceModule I G hσ p) :
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    CotangentBundle.localModelMap
        (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p)) ν P R (a, v) =
      ν + a.comp P := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  have hv : v ∈ fixedPoints (stabilizer G p) (SymplecticSliceModule I G hσ p) :=
    fun k ↦ smul_symplecticSliceModule_eq_self hμ hσ hσc hσG hp k v
  ext ξ
  simp [CotangentBundle.localModelMap_apply,
    SymplecticForm.linearActionMomentMap_eq_zero_of_mem_fixedPoints _ hv]

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
