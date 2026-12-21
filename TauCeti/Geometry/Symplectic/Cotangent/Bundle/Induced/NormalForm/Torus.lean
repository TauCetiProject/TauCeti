/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.SymplecticSlice
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Torus
public import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartialDiffeomorph

/-!
# The local normal form of a proper Hamiltonian torus action with the symplectic slice

Let a commutative Lie group `G`, such as a torus, act smoothly and properly on a finite-dimensional
Hausdorff symplectic manifold `(M, σ)`, preserving `σ`, with moment map `μ : M → 𝔤*`, and let
`p ∈ M` have stabilizer `K = G_p` and moment value `ν = μ(p)`. The Marle–Guillemin–Sternberg
normal form with the actual symplectic slice
(`exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice`, in the namespace
`TauCeti.CotangentBundle`, like every declaration named below without a namespace) identifies a
`G`-invariant neighbourhood of `p` with an open subset of the local model

`Y = G ×_K (𝔪* × V)`,

with `V` the symplectic slice at `p`. This file reads that normal form for a commutative group, in
the coordinates of the model and then in weight coordinates on the slice, with no hypothesis left
on the linear normal form.

* **The normal form of a commutative group.** The adjoint and coadjoint actions of `G` are
  trivial, so `K` acts trivially on `𝔪*` (`TauCeti.Lie.strongDualCoadjointAction_smul_eq_self`).
  Hence a point `x` with `Φ x = [g, a, v]` has moment value `μ(x) = ν + a ∘ P + μ_V(v) ∘ R`, without
  the factor `Ad*_g`, and stabilizer `G_x = K_v`, the stabilizer of `v` in the slice representation
  (`exists_partialDiffeomorph_localModelMap_eq_symplecticSlice_of_isMulCommutative`).
* **Weight coordinates on the slice.** The stabilizer `K` is compact, by properness, and
  commutative, so its slice representation is a rotation of complex lines: there are continuous
  characters `χⱼ : K → S¹` with real weights `βⱼ`, `χⱼ (exp ξ) = e^{i βⱼ(ξ)}`, and linear
  symplectic coordinates `L : V ≃ ℂⁿ` in which `k` acts by `zⱼ ↦ χⱼ(k) zⱼ`
  (`TauCeti.SymplecticForm.exists_continuousLinearEquiv_smul_eq_weightRotation`). In these
  coordinates the
  fibre map of the model is the slice model of the weight model,

  `ν + a ∘ P + μ_V(v) ∘ R = ν + a ∘ P - ½ Σⱼ |(L v)ⱼ|² (βⱼ ∘ R)`,

  and `k ∈ K` fixes `v` exactly when `χⱼ(k) = 1` for every coordinate `(L v)ⱼ ≠ 0`
  (`exists_weightRotation_localModelMap_symplecticSlice_eq_add_weightMomentMap`).

Together, near the orbit of `p` the moment map is `μ(x) = ν + a ∘ P - ½ Σⱼ |(L v)ⱼ|² (βⱼ ∘ R)` and
the stabilizer of `x` is `{k ∈ K | χⱼ(k) = 1 whenever (L v)ⱼ ≠ 0}`, where `Φ x = [g, a, v]`: the
local form of a torus moment map from which its local convexity and the description of its orbit
types near `p` are read off (Guillemin–Sternberg, Marle).

## The model in weight coordinates, and convexity

* **The symplectic chart onto the model in weight coordinates.** The weight coordinates
  `(a, v) ↦ (a, L v)` form a `K`-equivariant linear isomorphism of the fibre `𝔪* × V` onto
  `𝔪* × ℂⁿ`, with `K` acting on `ℂⁿ` through the characters `χⱼ`, which carries the slice form to
  the standard symplectic form of `ℂⁿ` (`mpullback_prodMap_localModelForm`) and the fibre map of
  the slice to that of `ℂⁿ` (`localModelMap_eq_add_weightMomentMap_of_continuousLinearMap`). So the
  induced diffeomorphism `[g, a, v] ↦ [g, a, L v]` of balanced products
  (`TauCeti.BalancedProduct.congrRightDiffeomorphRightTranslation`) is a `G`-equivariant
  symplectomorphism of the local models
  (`mpullback_congrRightDiffeomorphRightTranslation_balancedProductInducedForm`). Following the
  symplectomorphism `Φ` by it gives a `G`-equivariant symplectomorphism from a neighbourhood of the
  orbit of `p` onto an open subset of `G ×_K (𝔪* × ℂⁿ)` with its induced form, in which
  `μ(x) = ν + a ∘ P - ½ Σⱼ |zⱼ|² (βⱼ ∘ R)` and the stabilizer of `x` is read off the nonzero
  coordinates `zⱼ`. This is the model of
  `TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Torus`, so its convexity charts and local
  cones transport to `M`.
* **Local convexity.** For the same characters and weights, the point `p` lies in a convexity
  chart of `μ`, and `μ` maps the neighbourhoods of `p` onto the neighbourhoods of `μ(p)` within the
  local cone `{η | (η - μ(p))|_𝔨 ∈ cone{-βⱼ}}` of Hilgert, Neeb and Plank
  (`exists_partialDiffeomorph_characterRotationAction_of_isMulCommutative`).

The global convexity of moment maps of proper torus actions, read off these convexity charts, is in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity.Proper`.

## Main results

The following declarations are in the namespace `TauCeti.CotangentBundle`.

* `exists_partialDiffeomorph_localModelMap_eq_symplecticSlice_of_isMulCommutative`: the local
  normal form of a proper Hamiltonian action of a commutative Lie group with the symplectic slice.
* `exists_weightRotation_localModelMap_symplecticSlice_eq_add_weightMomentMap`: its fibre map and
  slice stabilizers in weight coordinates.
* `exists_partialDiffeomorph_characterRotationAction_of_isMulCommutative`: the equivariant
  symplectic chart onto the model `G ×_K (𝔪* × ℂⁿ)` in weight coordinates, with the moment map and
  the stabilizers in it, a convexity chart of `μ` at `p` and the local cone of `μ` at `p`.

## References

* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Lemmas 2.1–2.2 (the local form of a torus moment map) and
  Theorem 4.1 (the local cones of a torus moment map).
-/

public section

noncomputable section

open Function MulAction Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open Lie (modelSubmodule modelSubmoduleEquiv)
open SmoothTwoForm.IsNondegenerate (SymplecticSliceModule)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [hGM : ContMDiffSMul I IM ∞ G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)} {p : M}
  {𝔪 : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp (stabilizer G p).subtype)}

variable (h𝔪 : IsCompl ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule
    𝔪.toSubmodule)
include h𝔪

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F (stabilizer G p)]
  (hι : Injective ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I))
  (hrange : LinearMap.range ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap =
    ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule)

variable [LieGroup 𝓘(ℝ, F) ∞ (stabilizer G p)]

variable [I.Boundaryless] [ProperSMul G M] [IM.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ F] [ContMDiffSMul 𝓘(ℝ, F) I ∞ (stabilizer G p) G]
  {σ : SmoothTwoForm IM M} (hσ : σ.IsNondegenerate)
  (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (hμ : σ.IsEquivariantMomentMap μ)

/-- **The local normal form of a proper Hamiltonian action of a commutative Lie group.** Let a
commutative Lie group `G`, such as a torus, act smoothly and properly on a finite-dimensional
Hausdorff manifold `M`, preserving a closed nondegenerate two-form `σ` with equivariant moment map
`μ`, and let `p ∈ M` have stabilizer `K = G_p`, with a smooth structure as in
`exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice`.
Let `𝔪` be an `Ad(K)`-invariant complement of the isotropy algebra `𝔤_p` in `𝔤`. (The general
normal form takes `𝔤_p ⊕ 𝔪 = 𝔤_{μ(p)}` and a complement `𝔮` of `𝔤_{μ(p)}`; for commutative `G`,
`𝔤_{μ(p)} = 𝔤`, so `𝔮 = 0`.)

Then there is a `G`-equivariant symplectomorphism `Φ` from a `G`-invariant open neighbourhood of
`p` onto an open subset of the local model `G ×_K (𝔪* × V)`, with `V` the symplectic slice at `p`
and `Φ p = [1, 0, 0]`, such that a point `x` with `Φ x = [g, a, v]` has moment value
`μ(x) = μ(p) + a ∘ P + μ_V(v) ∘ R` and stabilizer `G_x = K_v`, the stabilizer of `v` in the slice
representation. -/
theorem exists_partialDiffeomorph_localModelMap_eq_symplecticSlice_of_isMulCommutative
    (hσc : σ.IsClosed) :
    -- The general normal form asks for `𝔤_p ⊕ 𝔪 = 𝔤_{μ(p)}` and a complement `𝔮` of `𝔤_{μ(p)}`;
    -- for commutative `G`, `𝔤_{μ(p)} = 𝔤` and `𝔮 = 0`.
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    have h𝔤 : (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule = ⊤ :=
      (LieSubalgebra.toSubmodule_eq_top _).2 (lieAnnihilator_eq_top ℝ _ (μ p))
    have h𝔪' : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔
        𝔪.toSubmodule = (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule :=
      h𝔪.sup_eq_top.trans h𝔤.symm
    have h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule
        (⊥ : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp
          (stabilizer G p).subtype)).toSubmodule :=
      h𝔤 ▸ isCompl_top_bot
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    letI := Lie.strongDualCoadjointAction 𝔪
    haveI := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, F)) (𝔪 := 𝔪)
    haveI : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
      (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
    letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
      (SymplecticSliceFiber 𝔪 hσ) I 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := stabilizer G p)
      (Z := SymplecticSliceFiber 𝔪 hσ) (I := I) (IZ := 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ)) (F := F)
    ∃ Φ : PartialDiffeomorph IM
        𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × SymplecticSliceFiber 𝔪 hσ)) M
        (BalancedProduct (stabilizer G p) (stabilizer G p).RightTranslation
          (SymplecticSliceFiber 𝔪 hσ)) ∞,
      p ∈ Φ.source ∧
      Φ p = BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation 1) 0 ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace IM x,
        (balancedProductInducedForm I G (localModelForm (modelSubmodule (I := I) 𝔪.toSubmodule)
            (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p)))
          (contDiff_localModelMap _ (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
            (sliceComplementProjection h𝔪.disjoint h𝔪' h𝔮)
            (sliceIsotropyProjection h𝔪.disjoint h𝔪' h𝔮 hι hrange)).contMDiff
          (localModelMap_smul_symplecticSlice h𝔪.disjoint h𝔪' h𝔮 hι hrange hσ hσG hμ)
          (fun k ↦ mpullback_smul_localModelForm (F := F) _ k
            (SymplecticSliceModule.symplecticForm_smul_smul hσ k))
          (isMomentMap_localModelForm _ _ _ _ (SymplecticSliceModule.symplecticForm_smul_smul hσ)
            (sliceComplementProjection_groupLieAlgebraMap h𝔪.disjoint h𝔪' h𝔮 hrange)
            (sliceIsotropyProjection_groupLieAlgebraMap h𝔪.disjoint h𝔪' h𝔮 hι hrange))).eval₂ (Φ x)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × SymplecticSliceFiber 𝔪 hσ)) Φ x v)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × SymplecticSliceFiber 𝔪 hσ)) Φ x w) =
          σ.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, ∀ (g : G) (z : SymplecticSliceFiber 𝔪 hσ),
        Φ x = BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation g) z →
          μ x = (localModelMap (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p))
              (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
              (sliceComplementProjection h𝔪.disjoint h𝔪' h𝔮)
              (sliceIsotropyProjection h𝔪.disjoint h𝔪' h𝔮 hι hrange) z : E →ₗ[ℝ] ℝ) ∧
            stabilizer G x = (stabilizer (stabilizer G p) z.2).map (stabilizer G p).subtype := by
  intro h𝔤 h𝔪' h𝔮
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let := Lie.strongDualCoadjointAction 𝔪
  obtain ⟨Φ, hp, hΦp, hΦG, hΦσ, hΦμ⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq_symplecticSlice h𝔪.disjoint h𝔪' h𝔮
      hι hrange hσ hσG hμ hσc
  refine ⟨Φ, hp, hΦp, hΦG, hΦσ, fun x hx g z hxz ↦ ⟨?_, ?_⟩⟩
  · rw [← hΦμ x hx, hxz, balancedProductInducedMomentMap_mk_of_isMulCommutative]
  · -- `Φ` is injective on its invariant source and equivariant, so it preserves stabilizers.
    rw [← stabilizer_mk_of_isMulCommutative Lie.strongDualCoadjointAction_smul_eq_self g z, ← hxz]
    exact (TauCeti.MulAction.stabilizer_eq_of_injOn Φ Φ.injOn (fun g ↦ (hΦG g x hx).1)
      fun g ↦ (hΦG g x hx).2).symm

omit h𝔪 [I.Boundaryless] [IM.Boundaryless] [T2Space M] in
/-- **The fibre of the local model of a proper torus action in weight coordinates.** Let a
commutative Lie group `G` act smoothly and properly on a manifold `M`, preserving a nondegenerate
two-form `σ`, and let `p ∈ M`, as in
`exists_partialDiffeomorph_localModelMap_eq_symplecticSlice_of_isMulCommutative`. The stabilizer
`K = G_p` is a compact commutative Lie group. There are continuous characters `χⱼ : K → S¹` with
real weights `βⱼ`, `χⱼ (exp ξ) = e^{i βⱼ(ξ)}`, and linear symplectic coordinates `L : V ≃ ℂⁿ` on
the symplectic slice `V` at `p`, in which `k ∈ K` acts by `zⱼ ↦ χⱼ(k) zⱼ`, such that:

* for all `ν`, `P` and `R`, the fibre map of the local model is the slice model of the weight
  model, `ν + a ∘ P + μ_V(v) ∘ R = ν + a ∘ P - ½ Σⱼ |(L v)ⱼ|² (βⱼ ∘ R)`; this applies to the
  moment value `ν = μ(p)` and the slice projections `P` and `R` of the normal form;
* `k ∈ K` fixes `v ∈ V` exactly when `χⱼ(k) = 1` for every coordinate `(L v)ⱼ ≠ 0`. -/
theorem exists_weightRotation_localModelMap_symplecticSlice_eq_add_weightMomentMap :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    ∃ (n : ℕ) (χ : Fin n → stabilizer G p →ₜ* Circle) (β : Fin n → StrongDual ℝ F)
      (L : SymplecticSliceModule I G hσ p ≃L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      (∀ u w, stdSymplecticForm (L u) (L w) = SymplecticSliceModule.symplecticForm hσ u w) ∧
      (∀ (k : stabilizer G p) v,
        L (k • v) = weightRotation (fun j ↦ Complex.arg (χ j k : ℂ)) (L v)) ∧
      (∀ j (ξ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p)),
        χ j (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β j ξ)) ∧
      (∀ (ν : E →L[ℝ] ℝ) (P : E →L[ℝ] modelSubmodule (I := I) 𝔪.toSubmodule)
        (R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p))
        (a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule))
        (v : SymplecticSliceModule I G hσ p),
        localModelMap (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p)) ν P R
            (a, v) =
          ν + a.comp P + weightMomentMap (fun j ↦ (β j).comp R) (L v)) ∧
      ∀ (v : SymplecticSliceModule I G hσ p) (k : stabilizer G p),
        k ∈ stabilizer (stabilizer G p) v ↔
          ∀ j, ((L v).1 j ≠ 0 ∨ (L v).2 j ≠ 0) → χ j k = 1 := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  -- The stabilizer is a compact commutative topological group acting continuously on `V`.
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := IM) ∞
  have : CompactSpace (stabilizer G p) :=
    isCompact_iff_compactSpace.mp (ProperSMul.isCompact_stabilizer p)
  have : ContinuousSMul (stabilizer G p) (SymplecticSliceModule I G hσ p) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, SymplecticSliceModule I G hσ p)) ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨n, χ, L, hL, hLχ⟩ := SymplecticForm.exists_continuousLinearEquiv_smul_eq_weightRotation
    (G := stabilizer G p) (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p))
    fun k u w ↦ SymplecticSliceModule.symplecticForm_smul_smul (I := I) hσ k u w
  choose β hβ using fun j ↦ (χ j).exists_apply_mulInvariantExp_eq_circleExp (I := 𝓘(ℝ, F))
  refine ⟨n, χ, β, L, hL, hLχ, hβ, fun ν P R a v ↦ ?_, fun v k ↦ ?_⟩
  · exact localModelMap_eq_add_weightMomentMap_of_continuousLinearMap
      (V := SymplecticSliceModule I G hσ p) ν P R L.toContinuousLinearMap hL hLχ hβ (a, v)
  · rw [mem_stabilizer_iff, ← L.injective.eq_iff, hLχ, weightRotation_arg_apply_eq_self_iff]

omit h𝔪 [I.Boundaryless] [IM.Boundaryless] [T2Space M] in
include hσ hσG in
/-- The weight coordinates `(a, v) ↦ (a, L v)` on the fibre `𝔪* × V` of the local model, with the
linear symplectic coordinates `L` of
`exists_weightRotation_localModelMap_symplecticSlice_eq_add_weightMomentMap`: a `K`-equivariant
diffeomorphism onto `𝔪* × ℂⁿ`, for the action of `K` on `ℂⁿ` through the characters `χⱼ`, which
carries the fibre map and the fibre form of the symplectic slice to those of `ℂⁿ` with its
standard symplectic form, and in which the slice stabilizers are read off the coordinates. -/
private theorem exists_diffeomorph_symplecticSliceFiber_characterRotationAction :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    letI := Lie.strongDualCoadjointAction 𝔪
    ∃ (n : ℕ) (χ : Fin n → stabilizer G p →ₜ* Circle) (β : Fin n → StrongDual ℝ F),
      (∀ j (ξ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p)),
        χ j (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β j ξ)) ∧
      letI := characterRotationAction χ
      haveI := smulCommClass_characterRotationAction χ
      haveI := contMDiffSMul_characterRotationAction χ 𝓘(ℝ, F)
      ∃ e : SymplecticSliceFiber 𝔪 hσ ≃ₘ[ℝ] (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))),
        (∀ (k : stabilizer G p) (y : SymplecticSliceFiber 𝔪 hσ), e (k • y) = k • e y) ∧
        e 0 = 0 ∧
        (∀ (ν : E →L[ℝ] ℝ) (P : E →L[ℝ] modelSubmodule (I := I) 𝔪.toSubmodule)
          (R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p)) (y : SymplecticSliceFiber 𝔪 hσ),
          localModelMap stdSymplecticForm ν P R (e y) =
            localModelMap (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p))
              ν P R y) ∧
        SmoothForm.mpullback e e.contMDiff
            (localModelForm (modelSubmodule (I := I) 𝔪.toSubmodule) stdSymplecticForm) =
          localModelForm (modelSubmodule (I := I) 𝔪.toSubmodule)
            (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p)) ∧
        ∀ (y : SymplecticSliceFiber 𝔪 hσ) (k : stabilizer G p),
          k ∈ stabilizer (stabilizer G p) y.2 ↔
            ∀ j, ((e y).2.1 j ≠ 0 ∨ (e y).2.2 j ≠ 0) → χ j k = 1 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let := Lie.strongDualCoadjointAction 𝔪
  obtain ⟨n, χ, β, L, hL, hLχ, hβ, -, hstab⟩ :=
    exists_weightRotation_localModelMap_symplecticSlice_eq_add_weightMomentMap (𝔪 := 𝔪) (F := F)
      hσ hσG
  let := characterRotationAction χ
  have := smulCommClass_characterRotationAction χ
  have := contMDiffSMul_characterRotationAction χ 𝓘(ℝ, F)
  let e := ContinuousLinearEquiv.toDiffeomorph (𝕜 := ℝ) (E := SymplecticSliceFiber 𝔪 hσ)
    (E' := (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) ((ContinuousLinearEquiv.refl ℝ
      (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule))).prodCongr L)
  have he (y : SymplecticSliceFiber 𝔪 hσ) : e y = (y.1, L y.2) := by
    rw [ContinuousLinearEquiv.coe_toDiffeomorph, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.refl_apply]
  refine ⟨n, χ, β, hβ, e, fun k y ↦ ?_, by rw [he, Prod.fst_zero, Prod.snd_zero, map_zero,
    Prod.mk_zero_zero], fun ν P R y ↦ ?_, ?_, fun y k ↦ by rw [hstab, he]⟩
  · rw [he, he, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, hLχ,
      characterRotationAction_smul_def]
  · rw [he, localModelMap_eq_add_weightMomentMap _ _ _ (characterRotationAction_smul_def χ) hβ,
      localModelMap_eq_add_weightMomentMap_of_continuousLinearMap _ _ _ L.toContinuousLinearMap
        hL hLχ hβ]
    -- The two sides differ by the projections of the pair `(y.1, L y.2)`.
    rfl
  · rw [SmoothForm.mpullback_congr _ (contDiff_id.prodMap L.contDiff).contMDiff (funext he)]
    exact mpullback_prodMap_localModelForm (𝔪 := modelSubmodule (I := I) 𝔪.toSubmodule)
      (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p))
      (ωV' := stdSymplecticForm) L.toContinuousLinearMap hL

/-! ### The local model in weight coordinates on a Hamiltonian space -/

section WeightChart

open Filter Set
open scoped Topology

include hσ hσG hμ in
/-- The chart of `exists_partialDiffeomorph_characterRotationAction_of_isMulCommutative` onto the
local model in weight coordinates, before its convexity chart and local cone are read off. -/
private theorem exists_partialDiffeomorph_characterRotationAction_aux (hσc : σ.IsClosed) :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    have h𝔤 : (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule = ⊤ :=
      (LieSubalgebra.toSubmodule_eq_top _).2 (lieAnnihilator_eq_top ℝ _ (μ p))
    have h𝔪' : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔
        𝔪.toSubmodule = (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule :=
      h𝔪.sup_eq_top.trans h𝔤.symm
    have h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule
        (⊥ : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp
          (stabilizer G p).subtype)).toSubmodule :=
      h𝔤 ▸ isCompl_top_bot
    letI := Lie.strongDualCoadjointAction 𝔪
    haveI := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, F)) (𝔪 := 𝔪)
    haveI : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
      (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
    ∃ (n : ℕ) (χ : Fin n → stabilizer G p →ₜ* Circle) (β : Fin n → StrongDual ℝ F),
      (∀ j (ξ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p)),
        χ j (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β j ξ)) ∧
      letI := characterRotationAction χ
      haveI := smulCommClass_characterRotationAction χ
      haveI := contMDiffSMul_characterRotationAction χ 𝓘(ℝ, F)
      letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
        (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) I
        𝓘(ℝ, StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) F
      haveI := BalancedProduct.isManifold_rightTranslation (K := stabilizer G p)
        (Z := StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (I := I)
        (IZ := 𝓘(ℝ, StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) (F := F)
      -- `K` acts on `ℂⁿ` by rotations, which preserve the standard symplectic form.
      have hω (k : stabilizer G p) (u w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
          stdSymplecticForm (k • u) (k • w) = stdSymplecticForm u w := by
        rw [characterRotationAction_smul_def, characterRotationAction_smul_def]
        exact stdSymplecticForm_weightRotation _ u w
      ∃ Φ : PartialDiffeomorph IM
          𝓘(ℝ, ProperSMul.QuotientModelSpace F
            (E × (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))) M
          (BalancedProduct (stabilizer G p) (stabilizer G p).RightTranslation
            (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) ∞,
        p ∈ Φ.source ∧
        Φ p = BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation 1) 0 ∧
        (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
        (∀ x ∈ Φ.source, ∀ v w : TangentSpace IM x,
          (balancedProductInducedForm I G
              (localModelForm (modelSubmodule (I := I) 𝔪.toSubmodule) stdSymplecticForm)
              (contDiff_localModelMap _ (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
                (sliceComplementProjection h𝔪.disjoint h𝔪' h𝔮)
                (sliceIsotropyProjection h𝔪.disjoint h𝔪' h𝔮 hι hrange)).contMDiff
              (localModelMap_smul_eq_comp_adjoint_of_isMulCommutative
                (fun k a ↦ by rw [Lie.strongDualCoadjointAction_smul_eq_self]) hω)
              (fun k ↦ mpullback_smul_localModelForm (F := F) _ k (hω k))
              (isMomentMap_localModelForm _ _ _ _ hω
                (sliceComplementProjection_groupLieAlgebraMap h𝔪.disjoint h𝔪' h𝔮 hrange)
                (sliceIsotropyProjection_groupLieAlgebraMap h𝔪.disjoint h𝔪' h𝔮 hι
                  hrange))).eval₂ (Φ x)
            (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F
              (E × (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))) Φ x v)
            (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F
              (E × (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))) Φ x w) =
            σ.eval₂ x v w) ∧
        (∀ x ∈ Φ.source, ∀ (g : G) (a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule))
          (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          Φ x = BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation g)
            (a, z) →
            μ x = (((LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ) +
                a.comp (sliceComplementProjection h𝔪.disjoint h𝔪' h𝔮) +
                weightMomentMap (fun j ↦ (β j).comp
                  (sliceIsotropyProjection h𝔪.disjoint h𝔪' h𝔮 hι hrange)) z :
                E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ∧
            ∀ h : G, h ∈ stabilizer G x ↔
              ∃ k : stabilizer G p, (k : G) = h ∧ ∀ j, (z.1 j ≠ 0 ∨ z.2 j ≠ 0) → χ j k = 1) := by
  intro h𝔤 h𝔪' h𝔮
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let := Lie.strongDualCoadjointAction 𝔪
  have := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, F)) (𝔪 := 𝔪)
  have : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
  let := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
    (SymplecticSliceFiber 𝔪 hσ) I 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ) F
  have := BalancedProduct.isManifold_rightTranslation (K := stabilizer G p)
    (Z := SymplecticSliceFiber 𝔪 hσ) (I := I) (IZ := 𝓘(ℝ, SymplecticSliceFiber 𝔪 hσ)) (F := F)
  obtain ⟨Φ, hp, hΦp, hΦG, hΦσ, hΦμ⟩ :=
    exists_partialDiffeomorph_localModelMap_eq_symplecticSlice_of_isMulCommutative h𝔪 hι hrange
      hσ hσG hμ hσc
  obtain ⟨n, χ, β, hβ, e, he, he0, hfe, hσe, hstab⟩ :=
    exists_diffeomorph_symplecticSliceFiber_characterRotationAction (𝔪 := 𝔪) (F := F) hσ hσG
  let := characterRotationAction χ
  have := smulCommClass_characterRotationAction χ
  have := contMDiffSMul_characterRotationAction χ 𝓘(ℝ, F)
  let := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
    (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) I
    𝓘(ℝ, StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) F
  have := BalancedProduct.isManifold_rightTranslation (K := stabilizer G p)
    (Z := StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (I := I)
    (IZ := 𝓘(ℝ, StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) (F := F)
  -- Follow `Φ` by the weight coordinates `[g, y] ↦ [g, e y]` on the fibres.
  let Ψ := BalancedProduct.congrRightDiffeomorphRightTranslation I F e he
  have hΨΦ (x : M) : Φ.trans Ψ.toPartialDiffeomorph x = Ψ (Φ x) := by
    rw [PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph, comp_apply]
  refine ⟨n, χ, β, hβ, Φ.trans Ψ.toPartialDiffeomorph, ⟨hp, by simp⟩,
    by rw [hΨΦ, hΦp, BalancedProduct.congrRightDiffeomorphRightTranslation_mk, he0],
    fun g x hx ↦ ⟨⟨(hΦG g x hx.1).1, by simp⟩, by rw [hΨΦ, hΨΦ, (hΦG g x hx.1).2,
      BalancedProduct.coe_congrRightDiffeomorphRightTranslation,
      BalancedProduct.mapRight_smul_rightTranslation]⟩, fun x hx v w ↦ ?_, fun x hx g a z hxz ↦ ?_⟩
  · -- `Ψ` pulls the induced form of the weight model back to that of the slice model, which `Φ`
    -- pulls back to `σ`.
    rw [PartialDiffeomorph.eval₂_mfderiv_trans_toPartialDiffeomorph _ _ _ hx.1,
      mpullback_congrRightDiffeomorphRightTranslation_balancedProductInducedForm e he (hfe _ _ _)
        hσe]
    exact hΦσ x hx.1 v w
  -- Back on the slice, `Φ x = [g, e⁻¹ (a, z)]`.
  obtain ⟨hμx, hstabx⟩ := hΦμ x hx.1 g (e.symm (a, z)) (by rw [← Ψ.symm_apply_apply (Φ x),
    ← hΨΦ, hxz, BalancedProduct.congrRightDiffeomorphRightTranslation_symm_mk])
  -- The values of `μ` differ only by the projections `(a, z).1 = a` and `(a, z).2 = z`.
  refine ⟨by rw [hμx, ← hfe, e.apply_symm_apply, localModelMap_eq_add_weightMomentMap _ _ _
    (characterRotationAction_smul_def χ) hβ]; rfl, fun h ↦ ?_⟩
  rw [hstabx, Subgroup.mem_map]
  exact exists_congr fun k ↦ by rw [and_comm, hstab, e.apply_symm_apply, Subgroup.coe_subtype]

include hι hrange hσ hσG hμ in
/-- **The local model of a proper Hamiltonian torus action in weight coordinates.** Let a
commutative Lie group `G`, such as a torus, act smoothly and properly on a finite-dimensional
Hausdorff manifold `M` without boundary, preserving a closed nondegenerate two-form `σ` with
equivariant moment map `μ`, and let `p ∈ M` have stabilizer `K = G_p`, with a smooth structure and
inclusion `ι : 𝔨 → 𝔤` of Lie algebras as in
`exists_partialDiffeomorph_localModelMap_eq_symplecticSlice_of_isMulCommutative`. Then there are
continuous characters `χⱼ : K → S¹` with real weights `βⱼ ∈ 𝔨*`, `χⱼ (exp ξ) = e^{i βⱼ(ξ)}`, and a
`G`-equivariant symplectomorphism `Φ` from a `G`-invariant open neighbourhood of `p` onto an open
subset of the local model `G ×_K (𝔪* × ℂⁿ)`, with `K` acting on `ℂⁿ` by `zⱼ ↦ χⱼ(k) zⱼ`
(`TauCeti.characterRotationAction`), carrying the induced form of that model for the standard
symplectic form of `ℂⁿ` to `σ`, with `Φ p = [1, 0, 0]`, such that:

* a point `x` with `Φ x = [g, a, z]` has moment value and stabilizer

  `μ(x) = μ(p) + a ∘ P - ½ Σⱼ |zⱼ|² (βⱼ ∘ R)`,  `G_x = {k ∈ K | χⱼ(k) = 1 whenever zⱼ ≠ 0}`,

  for the slice projections `P : 𝔤 → 𝔪` and `R : 𝔤 → 𝔨`;
* `p` lies in a convexity chart of `μ`, read in the continuous dual `𝔤*`;
* `μ`, read in `𝔤*`, maps the neighbourhood filter of `p` onto the neighbourhood filter of `μ(p)`
  within the local cone `{η ∈ 𝔤* | (η - μ(p)) ∘ ι ∈ cone{-βⱼ}}` of Hilgert, Neeb and Plank, for
  the same weights `βⱼ`: the image of the weight model `μ_β` is the cone spanned by the `-βⱼ`
  (`TauCeti.range_weightMomentMap`).

Neither `G` nor `M` need be compact. -/
theorem exists_partialDiffeomorph_characterRotationAction_of_isMulCommutative
    (hσc : σ.IsClosed) :
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    have h𝔤 : (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule = ⊤ :=
      (LieSubalgebra.toSubmodule_eq_top _).2 (lieAnnihilator_eq_top ℝ _ (μ p))
    have h𝔪' : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔
        𝔪.toSubmodule = (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule :=
      h𝔪.sup_eq_top.trans h𝔤.symm
    have h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule
        (⊥ : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp
          (stabilizer G p).subtype)).toSubmodule :=
      h𝔤 ▸ isCompl_top_bot
    letI := Lie.strongDualCoadjointAction 𝔪
    haveI := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, F)) (𝔪 := 𝔪)
    haveI : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
      (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
    ∃ (n : ℕ) (χ : Fin n → stabilizer G p →ₜ* Circle) (β : Fin n → StrongDual ℝ F),
      (∀ j (ξ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p)),
        χ j (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β j ξ)) ∧
      letI := characterRotationAction χ
      haveI := smulCommClass_characterRotationAction χ
      haveI := contMDiffSMul_characterRotationAction χ 𝓘(ℝ, F)
      letI := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
        (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) I
        𝓘(ℝ, StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) F
      haveI := BalancedProduct.isManifold_rightTranslation (K := stabilizer G p)
        (Z := StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (I := I)
        (IZ := 𝓘(ℝ, StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) (F := F)
      -- `K` acts on `ℂⁿ` by rotations, which preserve the standard symplectic form.
      have hω (k : stabilizer G p) (u w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
          stdSymplecticForm (k • u) (k • w) = stdSymplecticForm u w := by
        rw [characterRotationAction_smul_def, characterRotationAction_smul_def]
        exact stdSymplecticForm_weightRotation _ u w
      ∃ Φ : PartialDiffeomorph IM
          𝓘(ℝ, ProperSMul.QuotientModelSpace F
            (E × (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))) M
          (BalancedProduct (stabilizer G p) (stabilizer G p).RightTranslation
            (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) ∞,
        p ∈ Φ.source ∧
        Φ p = BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation 1) 0 ∧
        (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
        (∀ x ∈ Φ.source, ∀ v w : TangentSpace IM x,
          (balancedProductInducedForm I G
              (localModelForm (modelSubmodule (I := I) 𝔪.toSubmodule) stdSymplecticForm)
              (contDiff_localModelMap _ (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
                (sliceComplementProjection h𝔪.disjoint h𝔪' h𝔮)
                (sliceIsotropyProjection h𝔪.disjoint h𝔪' h𝔮 hι hrange)).contMDiff
              (localModelMap_smul_eq_comp_adjoint_of_isMulCommutative
                (fun k a ↦ by rw [Lie.strongDualCoadjointAction_smul_eq_self]) hω)
              (fun k ↦ mpullback_smul_localModelForm (F := F) _ k (hω k))
              (isMomentMap_localModelForm _ _ _ _ hω
                (sliceComplementProjection_groupLieAlgebraMap h𝔪.disjoint h𝔪' h𝔮 hrange)
                (sliceIsotropyProjection_groupLieAlgebraMap h𝔪.disjoint h𝔪' h𝔮 hι
                  hrange))).eval₂ (Φ x)
            (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F
              (E × (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))) Φ x v)
            (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F
              (E × (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))) Φ x w) =
            σ.eval₂ x v w) ∧
        (∀ x ∈ Φ.source, ∀ (g : G) (a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule))
          (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          Φ x = BalancedProduct.mk (stabilizer G p) ((stabilizer G p).toRightTranslation g)
            (a, z) →
            μ x = (((LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ) +
                a.comp (sliceComplementProjection h𝔪.disjoint h𝔪' h𝔮) +
                weightMomentMap (fun j ↦ (β j).comp
                  (sliceIsotropyProjection h𝔪.disjoint h𝔪' h𝔮 hι hrange)) z :
                E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ∧
            ∀ h : G, h ∈ stabilizer G x ↔
              ∃ k : stabilizer G p, (k : G) = h ∧ ∀ j, (z.1 j ≠ 0 ∨ z.2 j ≠ 0) → χ j k = 1) ∧
        (∃ U, p ∈ U ∧
          IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U) ∧
        map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 p) =
          𝓝[{η | (η - (LinearMap.toContinuousLinearMap (μ p) : StrongDual ℝ E)).comp
              ((stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I) ∈ range (weightMomentMap β)}]
            (LinearMap.toContinuousLinearMap (μ p) : StrongDual ℝ E) := by
  intro h𝔤 h𝔪' h𝔮
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨n, χ, β, hβ, Φ, hp, hΦp, hΦG, hΦσ, hΦ⟩ :=
    exists_partialDiffeomorph_characterRotationAction_aux h𝔪 hι hrange hσ hσG hμ hσc
  refine ⟨n, χ, β, hβ, Φ, hp, hΦp, hΦG, hΦσ, hΦ, ?_⟩
  -- The projections `P : 𝔤 → 𝔪` and `R : 𝔤 → 𝔨` of the splitting `𝔤 = 𝔤_p ⊕ 𝔪`, with `𝔮 = 0`.
  set P := sliceComplementProjection h𝔪.disjoint h𝔪' h𝔮
  set R := sliceIsotropyProjection h𝔪.disjoint h𝔪' h𝔮 hι hrange
  -- The model `G ×_K (𝔪* × ℂⁿ)`, with `K` acting trivially on `𝔪*` and through `χ` on `ℂⁿ`.
  let := Lie.strongDualCoadjointAction 𝔪
  have := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, F)) (𝔪 := 𝔪)
  let := characterRotationAction χ
  have := smulCommClass_characterRotationAction χ
  have := contMDiffSMul_characterRotationAction χ 𝓘(ℝ, F)
  have : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
  let := BalancedProduct.rightTranslationChartedSpace (stabilizer G p)
    (StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) I
    𝓘(ℝ, StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) F
  have hχ := characterRotationAction_smul_def χ
  have hfK := localModelMap_smul_eq_comp_adjoint_of_isMulCommutative (I := I)
    (ν := (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)) (P := P) (R := R)
    (V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (ωV := stdSymplecticForm)
    (fun k a ↦ by rw [Lie.strongDualCoadjointAction_smul_eq_self])
    (fun k u w ↦ by rw [hχ, hχ]; exact stdSymplecticForm_weightRotation _ u w)
  -- `Φ` carries `μ` to the moment map of the model.
  have hΦμ (x : M) (hx : x ∈ Φ.source) : balancedProductInducedMomentMap G hfK (Φ x) = μ x := by
    induction hΦx : Φ x using BalancedProduct.induction_on_toRightTranslation with
    | h g y => rw [balancedProductInducedMomentMap_mk_eq_add_weightMomentMap hχ hβ,
        (hΦ x hx g y.1 y.2 hΦx).1]
  -- The section `j : 𝔪 → 𝔤` of `P`, killed by `R`.
  have hj (m : modelSubmodule (I := I) 𝔪.toSubmodule) :
      P (modelSubmoduleEquiv 𝔪.toSubmodule m : GroupLieAlgebra I G) = m :=
    sliceComplementProjection_modelSubmoduleEquiv _ _ _ m
  have hRj (m : modelSubmodule (I := I) 𝔪.toSubmodule) :
      R (modelSubmoduleEquiv 𝔪.toSubmodule m : GroupLieAlgebra I G) = 0 :=
    sliceIsotropyProjection_apply_eq_zero _ _ _ _ _
      (Submodule.mem_sup_left (modelSubmoduleEquiv 𝔪.toSubmodule m).property)
  refine ⟨exists_isConvexChart_of_balancedProductInducedMomentMap_eq
    (Φ := Φ.toOpenPartialHomeomorph) hχ hβ hj hRj hΦμ hp hΦp, ?_⟩
  -- `P` vanishes exactly on `𝔤_p`, since `𝔮 = 0`.
  have hker (ξ : E) (hξ : P ξ = 0) :
      ∃ κ, (stabilizer G p).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I κ = ξ := by
    have h := (sliceComplementProjection_apply_eq_zero_iff h𝔪.disjoint h𝔪' h𝔮).1 hξ
    rw [Subrepresentation.toSubmodule_bot, sup_bot_eq, ← hrange] at h
    exact LinearMap.mem_range.1 h
  rw [map_nhds_eq_nhdsWithin_apply_vadd_of_balancedProductInducedMomentMap_eq
    (Φ := Φ.toOpenPartialHomeomorph) hχ hβ hj hRj hΦμ hp hΦp]
  congr 1
  exact vadd_range_comp_add_range_weightMomentMap hker
    (sliceComplementProjection_groupLieAlgebraMap _ _ _ hrange)
    (sliceIsotropyProjection_groupLieAlgebraMap _ _ _ hι hrange) β

end WeightChart

end TauCeti.CotangentBundle
