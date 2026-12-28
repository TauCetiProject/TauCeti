/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.MomentMap
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.Module
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Subrepresentation
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Slice.LinearAction
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.SymplecticSlice

/-!
# The image of an equivariant moment map near a point

Let a Lie group `G` act properly on a symplectic manifold `(M, σ)` with equivariant moment map
`μ : M → 𝔤*`, and let `p` be a point of `M`. The Marle–Guillemin–Sternberg normal form describes `μ`
near `p` by the symplectic slice `V` at `p`: up to the action of `G`, the points near `p` are the
points `[1, a, v]` of the local model `G ×_{G_p} (𝔪* × V)`, on which `μ` is
`μ(p) + a ∘ P + μ_V(v) ∘ R`.

This file reads off the values of `μ` near `p`, in a form which mentions neither the model nor the
complement `𝔪` of `𝔤_p` in `𝔤_{μ(p)}`. Let `𝔮` be a `G_p`-invariant complement of `𝔤_{μ(p)}` in `𝔤`.
Up to the action of `G`, the values of `μ` near `p` are the covectors `μ(p) + l` with `l` small,
zero on `𝔮`, and equal on the isotropy algebra `𝔤_p` to a value of the quadratic moment map `μ_V` of
the symplectic slice. On `𝔪` there is no condition on `l`.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `exists_continuousAt_slice`: a slice through `p`, parametrised by covectors and vectors of the
  symplectic slice, along which the values of `μ` are read off.
* `eventually_exists_smul_mem`: the points near `p` have a translate, as near to `p` as desired, at
  which `μ - μ(p)` satisfies the two conditions.
* `eventually_exists_mem_apply_eq_add`: every small `l` satisfying the two conditions is a value of
  `μ - μ(p)` at a point near `p`. No smallness of the vector of `V` is asked. For this the
  stabilizer has to be compact, which it is for a proper action.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin and S. Sternberg, *A normal form for the moment map*, in: Differential geometric
  methods in mathematical physics, Reidel, 1984, 161–175.
* R. Sjamaar, *Convexity properties of the moment mapping re-examined*, Adv. Math. 138 (1998),
  46–91.
-/

public section

open MulAction Module Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open IsNondegenerate (SymplecticSliceModule)
open Lie (modelSubmodule modelSubmoduleEquiv)
open CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm IM M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-- An equivariant local homeomorphism `Ψ` from a neighbourhood of `p` to a balanced product
`G ×_K Z`, with `Ψ p = [1, 0]`, gives the slice `s z = Ψ⁻¹ [1, z]` through `p`: every point near `p`
is moved by `G` to `s z` with `z` near `0`. -/
private theorem slice_of_openPartialHomeomorph {G X Z : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : Subgroup G} [TopologicalSpace Z] [Zero Z] [MulAction K Z]
    [ContinuousSMul K Z] [TopologicalSpace X] [MulAction G X]
    (Ψ : OpenPartialHomeomorph X (BalancedProduct K K.RightTranslation Z)) {p : X}
    (hp : p ∈ Ψ.source) (hΨp : Ψ p = BalancedProduct.mk K (K.toRightTranslation 1) 0)
    (hΨ : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x) :
    ContinuousAt (fun z ↦ Ψ.symm (BalancedProduct.mk K (K.toRightTranslation 1) z)) 0 ∧
      Ψ.symm (BalancedProduct.mk K (K.toRightTranslation 1) 0) = p ∧
      (∀ᶠ z in 𝓝 0, BalancedProduct.mk K (K.toRightTranslation 1) z ∈ Ψ.target) ∧
      ∀ W ∈ 𝓝 (0 : Z), ∀ᶠ y in 𝓝 p, ∃ g : G, ∃ z ∈ W,
        g • y = Ψ.symm (BalancedProduct.mk K (K.toRightTranslation 1) z) := by
  have hc : Continuous (BalancedProduct.mk K (K.toRightTranslation 1) : Z → _) :=
    BalancedProduct.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have h0 : BalancedProduct.mk K (K.toRightTranslation 1) (0 : Z) ∈ Ψ.target :=
    hΨp ▸ Ψ.map_source hp
  refine ⟨(Ψ.continuousAt_symm h0).comp hc.continuousAt, hΨp ▸ Ψ.left_inv hp,
    hc.continuousAt.eventually_mem (Ψ.open_target.mem_nhds h0), fun W hW ↦ ?_⟩
  have h1 := (BalancedProduct.isOpenQuotientMap_mk_toRightTranslation (K := K)
    (Z := Z)).isOpenMap.image_mem_nhds (x := (1, 0)) (continuous_snd.continuousAt hW)
  rw [← hΨp] at h1
  filter_upwards [(Ψ.continuousAt hp).eventually_mem h1, Ψ.open_source.mem_nhds hp]
    with y ⟨⟨g, z⟩, hzW, hy⟩ hyΨ
  have hgy : Ψ (g⁻¹ • y) = BalancedProduct.mk K (K.toRightTranslation 1) z := by
    rw [(hΨ g⁻¹ y hyΨ).2, ← hy, BalancedProduct.smul_mk_toRightTranslation, inv_mul_cancel]
  exact ⟨g⁻¹, z, hzW, hgy ▸ (Ψ.left_inv (hΨ g⁻¹ y hyΨ).1).symm⟩

/-- The slice of the Marle–Guillemin–Sternberg normal form at `p`, for a splitting
`𝔤 = 𝔤_p ⊕ 𝔪 ⊕ 𝔮` with `𝔤_p ⊕ 𝔪 = 𝔤_{μ(p)}`. It is parametrised by `(a, v) ∈ 𝔪* × V`, and at the
point of parameter `(a, v)` the moment map is `μ(p)` on `𝔮`, `μ(p) + a` on `𝔪` and `μ(p) + μ_V(v)`
on `𝔤_p`. -/
private theorem IsEquivariantMomentMap.exists_normalForm_slice
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {p : M}
    {𝔪 𝔮 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}
    (h𝔪 : Disjoint ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule
      𝔪.toSubmodule)
    (h𝔪' : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔ 𝔪.toSubmodule =
      (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule)
    (h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule 𝔮.toSubmodule) :
    ∃ s : SymplecticSliceFiber 𝔪 hσ.isNondegenerate → M, ContinuousAt s 0 ∧ s 0 = p ∧
      (∀ᶠ z in 𝓝 0, (∀ ξ ∈ 𝔮.toSubmodule, μ (s z) ξ = μ p ξ) ∧
        (∀ m, μ (s z) (modelSubmoduleEquiv 𝔪.toSubmodule m) =
          μ p (modelSubmoduleEquiv 𝔪.toSubmodule m) + z.1 m) ∧
        ∀ ξ : (InfinitesimalAction.fundamental I G IM M).isotropy p, μ (s z) ξ = μ p ξ +
          hσ.isNondegenerate.symplecticSliceMomentMap (fun g _ ↦ hσG g)
            (SymplecticSliceModule.linearEquiv _ z.2) ξ) ∧
      ∀ W ∈ 𝓝 0, ∀ᶠ y in 𝓝 p, ∃ g : G, ∃ z ∈ W, g • y = s z := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The stabilizer, with its smooth structure as a closed subgroup, and the normal form at `p`.
  have hcl : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hcl
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have hι := d.injective_groupLieAlgebraMap_subtype
  have hrange := Lie.range_groupLieAlgebraMap_subtype_stabilizer (I' := IM) (M := M) d
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let K := (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G p)).toSubmodule
  let := Lie.strongDualCoadjointAction 𝔪
  have := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, K)) (𝔪 := 𝔪)
  let := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
    (SymplecticSliceFiber 𝔪 hσ.isNondegenerate) I 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ.isNondegenerate) K
  have := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, K)) (G := stabilizer G p)
    (I' := 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ.isNondegenerate))
    (M := SymplecticSliceFiber 𝔪 hσ.isNondegenerate) ∞
  obtain ⟨Φ, hp, hΦp, hΦG, -, hΦμ⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice
      h𝔪 h𝔪' h𝔮 hι hrange hσ.isNondegenerate hσG h hσ.isClosed
  obtain ⟨hs, hs0, hst, hsW⟩ := slice_of_openPartialHomeomorph Φ.toOpenPartialHomeomorph hp hΦp hΦG
  refine ⟨_, hs, hs0, hst.mono fun z hz ↦ ?_, hsW⟩
  -- On the slice `μ = μ(p) + a ∘ P + μ_V(v) ∘ R`, for the projections `P` to `𝔪` and `R` to `𝔤_p`.
  have hμs (ξ : GroupLieAlgebra I G) := DFunLike.congr_fun
    ((hΦμ _ (Φ.toOpenPartialHomeomorph.map_target hz)).symm.trans <|
      (congrArg _ (Φ.toOpenPartialHomeomorph.right_inv hz)).trans
        (balancedProductInducedMomentMap_mk_one ..)) ξ
  have hμs (ξ : GroupLieAlgebra I G) := (hμs ξ).trans (localModelMap_apply (E := E) _ _ _ _ _ _)
  refine ⟨fun ξ hξ ↦ (hμs ξ).trans ?_, fun m ↦ (hμs _).trans ?_, fun ξ ↦ ?_⟩
  · rw [sliceComplementProjection_apply_eq_zero_of_mem h𝔪 h𝔪' h𝔮 hξ,
      sliceIsotropyProjection_apply_eq_zero h𝔪 h𝔪' h𝔮 hι hrange (Submodule.mem_sup_right hξ),
      map_zero, map_zero, add_zero, add_zero, Lie.toContinuousLinearMap_dual_apply]
  · rw [sliceComplementProjection_modelSubmoduleEquiv, sliceIsotropyProjection_apply_eq_zero h𝔪 h𝔪'
      h𝔮 hι hrange (Submodule.mem_sup_left (Subtype.property _)), map_zero, add_zero,
      Lie.toContinuousLinearMap_dual_apply]
  · obtain ⟨κ, hκ⟩ := hrange.ge ξ.property
    obtain rfl : ⟨_, hrange.le (LinearMap.mem_range_self _ κ)⟩ = ξ := Subtype.ext hκ
    refine (hμs _).trans ?_
    rw [← SymplecticSliceModule.linearActionMomentMap_apply_eq_symplecticSliceMomentMap_apply
      hσ.isNondegenerate κ _ rfl]
    exact congrArg₂ (μ p _ + · + ·)
      ((congrArg z.1 (sliceComplementProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hrange κ)).trans
        (map_zero _))
      (congrArg _ (sliceIsotropyProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hι hrange κ))
      |>.trans (congrArg (· + _) (add_zero _))

/-- **A slice for an equivariant moment map.** Let `μ` be an equivariant moment map of a proper
symplectic action, and let `𝔮` be a `G_p`-invariant complement of the coadjoint stabilizer algebra
`𝔤_{μ(p)}`, the Lie algebra of the stabilizer of `μ(p)`. There is a map `s` from `𝔤* × V` to `M`,
with `V` the symplectic slice at `p`, continuous at the origin with `s 0 = p`, such that near the
origin
* `μ (s (l, v))` agrees with `μ(p)` on `𝔮`, and with `μ(p) + μ_V(v)` on the isotropy algebra `𝔤_p`;
* if `l` vanishes on `𝔮` and restricts to `μ_V(v)` on `𝔤_p`, then `μ (s (l, v)) = μ(p) + l`;

and every point near `p` is moved by `G` to `s z` with `z` near the origin. -/
theorem IsEquivariantMomentMap.exists_continuousAt_slice
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {p : M}
    {𝔮 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}
    (h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule 𝔮.toSubmodule) :
    ∃ s : StrongDual ℝ E × SymplecticSliceModule I G hσ.isNondegenerate p → M,
      ContinuousAt s 0 ∧ s 0 = p ∧
      (∀ᶠ z in 𝓝 0, (∀ ξ ∈ 𝔮.toSubmodule, μ (s z) ξ = μ p ξ) ∧
        (∀ ξ : (InfinitesimalAction.fundamental I G IM M).isotropy p, μ (s z) ξ = μ p ξ +
          hσ.isNondegenerate.symplecticSliceMomentMap (fun g _ ↦ hσG g)
            (SymplecticSliceModule.linearEquiv _ z.2) ξ) ∧
        ((∀ ξ ∈ 𝔮.toSubmodule, z.1 ξ = 0) →
          (∀ ξ : (InfinitesimalAction.fundamental I G IM M).isotropy p,
            z.1 (ξ : GroupLieAlgebra I G) = hσ.isNondegenerate.symplecticSliceMomentMap
              (fun g _ ↦ hσG g) (SymplecticSliceModule.linearEquiv _ z.2) ξ) →
          ∀ ξ, μ (s z) ξ = μ p ξ + z.1 ξ)) ∧
      ∀ W ∈ 𝓝 0, ∀ᶠ y in 𝓝 p, ∃ g : G, ∃ z ∈ W, g • y = s z := by
  obtain ⟨𝔪, -, h𝔪, h𝔪', -⟩ := hσ.isNondegenerate.exists_subrepresentation_complements
    (fun g _ ↦ hσG g) (h.momentCocycle_eq_zero p) (ProperSMul.isCompact_stabilizer p)
  obtain ⟨s, hs, hs0, hμs, hsW⟩ := h.exists_normalForm_slice hσ hσG h𝔪 h𝔪' h𝔮
  -- The fibre coordinate in `𝔪*` is the restriction of a covector on `𝔤`.
  let ρ : StrongDual ℝ E →L[ℝ] StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) :=
    ContinuousLinearMap.precomp ℝ (modelSubmodule (I := I) 𝔪.toSubmodule).subtypeL
  have hρ (l) (m) : ρ l m = l (modelSubmoduleEquiv 𝔪.toSubmodule m : GroupLieAlgebra I G) :=
    congrArg l (Lie.coe_modelSubmoduleEquiv_apply _ m).symm
  let r (z : StrongDual ℝ E × SymplecticSliceModule I G hσ.isNondegenerate p) :
    SymplecticSliceFiber 𝔪 hσ.isNondegenerate := (ρ z.1, z.2)
  have hr0 : r 0 = 0 := Prod.ext (map_zero ρ) rfl
  have hr : Tendsto r (𝓝 0) (𝓝 0) :=
    ((ρ.continuous.comp continuous_fst).prodMk continuous_snd).tendsto' 0 0 hr0
  refine ⟨s ∘ r, ContinuousAt.comp (hr0.symm ▸ hs) (hr.trans_eq (congrArg 𝓝 hr0.symm)),
    (congrArg s hr0).trans hs0, (hr.eventually hμs).mono fun z ⟨h𝔮z, h𝔪z, hz⟩ ↦
      ⟨h𝔮z, hz, fun h1 h2 ξ ↦ ?_⟩, fun W hW ↦ ?_⟩
  · -- Two linear forms on `𝔤 = 𝔤_p + 𝔪 + 𝔮` agree when they agree on the three summands.
    let l : Dual ℝ (GroupLieAlgebra I G) := z.1.toLinearMap
    let D : Dual ℝ (GroupLieAlgebra I G) := μ (s (r z)) - (μ p + l)
    have hD (ζ) : D ζ = μ (s (r z)) ζ - (μ p ζ + z.1 ζ) := rfl
    have hker : (⊤ : Submodule ℝ (GroupLieAlgebra I G)) ≤ LinearMap.ker D := by
      rw [← h𝔮.sup_eq_top, ← h𝔪']
      refine sup_le (sup_le (fun ζ hζ ↦ ?_) fun ζ hζ ↦ ?_) fun ζ hζ ↦ ?_ <;>
        rw [LinearMap.mem_ker, hD, sub_eq_zero]
      · exact (hz ⟨ζ, hζ⟩).trans (congrArg (μ p ζ + ·) (h2 ⟨ζ, hζ⟩).symm)
      · obtain ⟨m, hm⟩ := (modelSubmoduleEquiv 𝔪.toSubmodule).surjective ⟨ζ, hζ⟩
        obtain rfl : (modelSubmoduleEquiv 𝔪.toSubmodule m : GroupLieAlgebra I G) = ζ :=
          congrArg Subtype.val hm
        exact (h𝔪z m).trans (congrArg (μ p _ + ·) (hρ z.1 m))
      · rw [h1 ζ hζ, add_zero]
        exact h𝔮z ζ hζ
    exact sub_eq_zero.1 (hker (Submodule.mem_top (x := ξ)))
  · -- Extension of covectors from `𝔪` by the projection `P` is a continuous section of `r`.
    let e (x : SymplecticSliceFiber 𝔪 hσ.isNondegenerate) :
        StrongDual ℝ E × SymplecticSliceModule I G hσ.isNondegenerate p :=
      (x.1.comp (sliceComplementProjection h𝔪 h𝔪' h𝔮), x.2)
    have he : Continuous e := by fun_prop
    have hre (x) : r (e x) = x := Prod.ext (ContinuousLinearMap.ext fun m ↦
      (hρ _ m).trans (congrArg x.1 (sliceComplementProjection_modelSubmoduleEquiv h𝔪 h𝔪' h𝔮 m))) rfl
    exact (hsW _ (he.tendsto' 0 0 (by simp [e]) hW)).mono fun y ⟨g, x, hx, hy⟩ ↦
      ⟨g, e x, hx, hy.trans (congrArg s (hre x).symm)⟩

/-- **The image of an equivariant moment map near a point, upper bound.** Let `𝔮` be a
`G_p`-invariant complement of the coadjoint stabilizer algebra `𝔤_{μ(p)}`, the Lie algebra of the
stabilizer of `μ(p)`, and `U` a neighbourhood of `p`. Every
point near `p` has a translate `g • y` in `U` at which `μ` agrees with `μ(p)` on `𝔮`, and differs
from `μ(p)` on the isotropy algebra `𝔤_p` by a value of the quadratic moment map `μ_V` of the
symplectic slice at `p`. -/
theorem IsEquivariantMomentMap.eventually_exists_smul_mem
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {p : M}
    {𝔮 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}
    (h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule 𝔮.toSubmodule)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 p, ∃ g : G, g • y ∈ U ∧ (∀ ξ ∈ 𝔮.toSubmodule, μ (g • y) ξ = μ p ξ) ∧
      ∃ v, ∀ ξ : (InfinitesimalAction.fundamental I G IM M).isotropy p,
        μ (g • y) ξ = μ p ξ +
          hσ.isNondegenerate.symplecticSliceMomentMap (fun g _ ↦ hσG g) v ξ := by
  obtain ⟨s, hs, hs0, hμs, hW⟩ := h.exists_continuousAt_slice hσ hσG h𝔮
  filter_upwards [hW _ ((hs.eventually_mem (hs0.symm ▸ hU)).and hμs)] with y ⟨g, z, hz, hy⟩
  exact ⟨g, hy ▸ hz.1, hy ▸ hz.2.1, _, hy ▸ hz.2.2.1⟩

/-- **The image of an equivariant moment map near a point, lower bound.** Let `𝔮` be a
`G_p`-invariant complement of the coadjoint stabilizer algebra `𝔤_{μ(p)}`, the Lie algebra of the
stabilizer of `μ(p)`, and `U` a neighbourhood of `p`. If a
small covector `l` vanishes on `𝔮`, and restricts on the isotropy algebra `𝔤_p` to a value of the
quadratic moment map `μ_V` of the symplectic slice at `p`, then `μ(p) + l` is a value of `μ` on `U`.

Smallness of `l` alone suffices, since a small value of `μ_V` is attained at a small vector
(`TauCeti.SymplecticForm.exists_forall_exists_linearActionMomentMap_eq_norm_sq_le`). -/
theorem IsEquivariantMomentMap.eventually_exists_mem_apply_eq_add
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {p : M}
    {𝔮 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}
    (h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule 𝔮.toSubmodule)
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∀ᶠ l in 𝓝 (0 : StrongDual ℝ E), (∀ ξ ∈ 𝔮.toSubmodule, l ξ = 0) →
      (∃ v, ∀ ξ : (InfinitesimalAction.fundamental I G IM M).isotropy p,
        l (ξ : GroupLieAlgebra I G) =
          hσ.isNondegenerate.symplecticSliceMomentMap (fun g _ ↦ hσG g) v ξ) →
      ∃ y ∈ U, ∀ ξ, μ y ξ = μ p ξ + l ξ := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  obtain ⟨s, hs, hs0, hμs, -⟩ := h.exists_continuousAt_slice hσ hσG h𝔮
  have hs' := (hs.eventually_mem (hs0.symm ▸ hU)).and hμs
  obtain ⟨A, hA, W, hW, hAW⟩ := mem_nhds_prod_iff.1 hs'
  filter_upwards [hA, SymplecticSliceModule.eventually_forall_exists_mem_symplecticSliceMomentMap_eq
    hσ.isNondegenerate (ProperSMul.isCompact_stabilizer p) hW] with l hl hlW h1 ⟨v, hv⟩
  obtain ⟨v, rfl⟩ := (SymplecticSliceModule.linearEquiv hσ.isNondegenerate).surjective v
  obtain ⟨w, hw, hwv⟩ := hlW v hv
  obtain ⟨hsU, -, -, hμ⟩ := hAW (Set.mk_mem_prod hl hw)
  exact ⟨_, hsU, hμ h1 fun ξ ↦ (hv ξ).trans (DFunLike.congr_fun hwv ξ).symm⟩

end TauCeti.SmoothTwoForm
