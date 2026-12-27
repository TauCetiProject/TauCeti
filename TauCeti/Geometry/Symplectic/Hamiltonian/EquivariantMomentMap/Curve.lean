/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Subrepresentation
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.SymplecticSlice
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Stabilizer

/-!
# Curves realizing an affine line of moment values

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)`, preserving `σ`,
with coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `p ∈ M`. The differential of `μ` at `p`
has as image the covectors vanishing on the isotropy algebra `𝔤_p`, but the image of `μ` need not
contain a segment in such a direction: a coadjoint orbit of `SU(2)`, with its inclusion as moment
map, is a sphere. This file shows that `μ` does realize the directions `η` which vanish on `𝔤_p`
and, in addition, on a `G_p`-invariant complement `𝔮` of the coadjoint stabilizer `𝔤_{μ(p)}`: there
is a curve `s`, continuous at `0`, with `s 0 = p` and `μ (s t) = μ p + t η` for `t` near `0`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_continuousAt_apply_eq_add_smul`).

**Proof.** In the Marle–Guillemin–Sternberg normal form
(`exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice`, in the namespace
`TauCeti.CotangentBundle`) a neighbourhood of `p` is an open subset of `G ×_{G_p} (𝔪* × V)`, where
`𝔤_{μ(p)} = 𝔤_p ⊕ 𝔪` and `V` is the symplectic slice, with moment value `μ(p) + a ∘ P` at
`[1, a, 0]`. Here `P` is the projection of `𝔤` onto `𝔪` along `𝔤_p ⊕ 𝔮`. As `η` vanishes on
`𝔤_p ⊕ 𝔮`, it is `a ∘ P` for its restriction `a` to `𝔪`, and the curve is `t ↦ [1, t a, 0]`.

For a commutative group `𝔤_{μ(p)} = 𝔤` and `𝔮 = 0`, so the condition is only that `η` vanishes on
`𝔤_p`. The curves are used in `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Polytope`
to show that the moment polytope has finitely many extreme points.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_continuousAt_apply_eq_add_smul`: a curve
  through `p` along which the moment map is `t ↦ μ p + t η`.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
-/

public section

open MulAction Module
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open IsNondegenerate (SymplecticSliceModule)
open Lie (modelSubmodule modelSubmoduleEquiv)
open CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm IM M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-- **The moment map realizes an affine line of values.** Let a Lie group `G` act smoothly and
properly on a symplectic manifold `(M, σ)`, preserving `σ`, with coadjoint-equivariant moment map
`μ`. Let `𝔮` be a `G_p`-invariant complement of the coadjoint stabilizer of `μ p`, and let the
covector `η` vanish on the isotropy algebra `𝔤_p` and on `𝔮`. Then there is a curve `s` in `M`,
continuous at `0`, with `s 0 = p` and `μ (s t) = μ p + t η` for `t` near `0`. -/
theorem exists_continuousAt_apply_eq_add_smul
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {p : M}
    {𝔮 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}
    (h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule 𝔮.toSubmodule)
    {η : Dual ℝ (GroupLieAlgebra I G)}
    (hη : ∀ ξ ∈ (InfinitesimalAction.fundamental I G IM M).isotropy p, η ξ = 0)
    (hη𝔮 : ∀ ξ ∈ 𝔮.toSubmodule, η ξ = 0) :
    ∃ s : ℝ → M, ContinuousAt s 0 ∧ s 0 = p ∧ ∀ᶠ t in 𝓝 (0 : ℝ), μ (s t) = μ p + t • η := by
  -- The stabilizer is compact and closed, hence a Lie group by the closed-subgroup theorem.
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hcl : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hcl
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have hι := d.injective_groupLieAlgebraMap_subtype
  have hrange := Lie.range_groupLieAlgebraMap_subtype_stabilizer (I' := IM) (M := M) d
  -- An `Ad(G_p)`-invariant complement `𝔤_p ⊕ 𝔪 = 𝔤_{μ(p)}`, and the local normal form at `p`.
  obtain ⟨𝔪, -, h𝔪, h𝔪', -⟩ := hσ.isNondegenerate.exists_subrepresentation_complements
    (fun g _ ↦ hσG g) (h.momentCocycle_eq_zero p) (ProperSMul.isCompact_stabilizer p)
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let := Lie.strongDualCoadjointAction 𝔪
  have := Lie.contMDiffSMul_strongDualCoadjointAction
    (J := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G p)).toSubmodule)) (𝔪 := 𝔪)
  let := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
    (SymplecticSliceFiber 𝔪 hσ.isNondegenerate) I
    𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ.isNondegenerate)
    (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G p)).toSubmodule
  obtain ⟨Φ, hp, hΦp, -, -, hΦμ⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice
      h𝔪 h𝔪' h𝔮 hι hrange hσ.isNondegenerate hσG h hσ.isClosed
  -- `η` factors through the projection onto `𝔪` along `𝔤_p ⊕ 𝔮`, as `a ∘ P` for `a = η|_𝔪`.
  let a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) := LinearMap.toContinuousLinearMap
    (η ∘ₗ 𝔪.toSubmodule.subtype ∘ₗ (modelSubmoduleEquiv 𝔪.toSubmodule).toLinearMap)
  -- The curve `t ↦ [1, t a, 0]` in the fibre of the local model over the identity coset.
  let c (t : ℝ) : BalancedProduct (stabilizer G p) (stabilizer G p).RightTranslation
      (SymplecticSliceFiber 𝔪 hσ.isNondegenerate) :=
    BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation 1) (t • a, 0)
  have hc : Continuous c := BalancedProduct.continuous_mk.comp <|
    continuous_const.prodMk ((continuous_id.smul continuous_const).prodMk continuous_const)
  have hc0 : c 0 = Φ p := by rw [hΦp]; simp only [c, zero_smul, Prod.mk_zero_zero]
  let Ψ := Φ.toOpenPartialHomeomorph
  have hct : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Ψ.target :=
    hc.continuousAt.preimage_mem_nhds (Ψ.open_target.mem_nhds (hc0 ▸ Ψ.map_source hp))
  refine ⟨fun t ↦ Ψ.symm (c t), ?_, ?_, ?_⟩
  · exact ContinuousAt.comp (g := Ψ.symm) (Ψ.continuousAt_symm hct.self_of_nhds) hc.continuousAt
  · exact (congrArg Ψ.symm hc0).trans (Ψ.left_inv hp)
  filter_upwards [hct] with t ht
  rw [← hΦμ _ (Ψ.map_target ht)]
  have hr : Φ (Ψ.symm (c t)) = c t := Ψ.right_inv ht
  rw [hr, balancedProductInducedMomentMap_mk_one, localModelMap_prodMk_zero]
  -- `(μ p + (t • a) ∘ P) ξ = μ p ξ + t * η (P ξ)` only by defeq, unfolding `a`: `rw` cannot, as
  -- `μ p` is made continuous on the model space `E` of `𝔤`. Then `η (P ξ) = η ξ`.
  exact LinearMap.ext fun ξ ↦ congrArg (μ p ξ + t * ·)
    (apply_modelSubmoduleEquiv_sliceComplementProjection h𝔪 h𝔪' h𝔮 hη hη𝔮 ξ)

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
