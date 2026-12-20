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

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `exists_partialDiffeomorph_localModelMap_eq_symplecticSlice_of_isMulCommutative`: the local
  normal form of a proper Hamiltonian action of a commutative Lie group with the symplectic slice.
* `exists_weightRotation_localModelMap_symplecticSlice_eq_add_weightMomentMap`: its fibre map and
  slice stabilizers in weight coordinates.

## References

* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Lemmas 2.1–2.2 (the local form of a torus moment map).
-/

public section

noncomputable section

open Function MulAction Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open Lie (modelSubmodule)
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
    have h𝔪' : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔
        𝔪.toSubmodule = (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule :=
      h𝔪.sup_eq_top.trans (by rw [lieAnnihilator_eq_top, LieSubalgebra.top_toSubmodule])
    have h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule
        (⊥ : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp
          (stabilizer G p).subtype)).toSubmodule := by
      rw [lieAnnihilator_eq_top, LieSubalgebra.top_toSubmodule]
      exact isCompl_top_bot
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
  intro h𝔪' h𝔮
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

omit [IM.Boundaryless] [T2Space M] in
/-- **The fibre of the local model of a proper torus action in weight coordinates.** In the setting
of `exists_partialDiffeomorph_localModelMap_eq_symplecticSlice_of_isMulCommutative`,
the stabilizer `K = G_p` is a compact commutative Lie group. There are continuous characters
`χⱼ : K → S¹` with real weights `βⱼ`, `χⱼ (exp ξ) = e^{i βⱼ(ξ)}`, and linear symplectic coordinates
`L : V ≃ ℂⁿ` on the symplectic slice `V` at `p`, in which `k ∈ K` acts by `zⱼ ↦ χⱼ(k) zⱼ`, such
that:

* the fibre map of the local model is the slice model of the weight model,
  `μ(p) + a ∘ P + μ_V(v) ∘ R = μ(p) + a ∘ P - ½ Σⱼ |(L v)ⱼ|² (βⱼ ∘ R)`;
* `k ∈ K` fixes `v ∈ V` exactly when `χⱼ(k) = 1` for every coordinate `(L v)ⱼ ≠ 0`. -/
theorem exists_weightRotation_localModelMap_symplecticSlice_eq_add_weightMomentMap :
    -- The general normal form asks for `𝔤_p ⊕ 𝔪 = 𝔤_{μ(p)}` and a complement `𝔮` of `𝔤_{μ(p)}`;
    -- for commutative `G`, `𝔤_{μ(p)} = 𝔤` and `𝔮 = 0`.
    haveI : T2Space G := I.t2Space_of_lieGroup ∞
    have h𝔪' : ((InfinitesimalAction.fundamental I G IM M).isotropy p).toSubmodule ⊔
        𝔪.toSubmodule = (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule :=
      h𝔪.sup_eq_top.trans (by rw [lieAnnihilator_eq_top, LieSubalgebra.top_toSubmodule])
    have h𝔮 : IsCompl (lieAnnihilator ℝ (GroupLieAlgebra I G) (μ p)).toSubmodule
        (⊥ : Subrepresentation ((Lie.adjointRepresentation ℝ I G).comp
          (stabilizer G p).subtype)).toSubmodule := by
      rw [lieAnnihilator_eq_top, LieSubalgebra.top_toSubmodule]
      exact isCompl_top_bot
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    ∃ (n : ℕ) (χ : Fin n → stabilizer G p →ₜ* Circle) (β : Fin n → StrongDual ℝ F)
      (L : SymplecticSliceModule I G hσ p ≃L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      (∀ u w, stdSymplecticForm (L u) (L w) = SymplecticSliceModule.symplecticForm hσ u w) ∧
      (∀ (k : stabilizer G p) v,
        L (k • v) = weightRotation (fun j ↦ Complex.arg (χ j k : ℂ)) (L v)) ∧
      (∀ j (ξ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G p)),
        χ j (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β j ξ)) ∧
      (∀ a : StrongDual ℝ (modelSubmodule (I := I) 𝔪.toSubmodule),
        ∀ v : SymplecticSliceModule I G hσ p,
        localModelMap (SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ (x := p))
            (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
            (sliceComplementProjection h𝔪.disjoint h𝔪' h𝔮)
            (sliceIsotropyProjection h𝔪.disjoint h𝔪' h𝔮 hι hrange) (a, v) =
          (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ) +
            a.comp (sliceComplementProjection h𝔪.disjoint h𝔪' h𝔮) +
            weightMomentMap
              (fun j ↦ (β j).comp (sliceIsotropyProjection h𝔪.disjoint h𝔪' h𝔮 hι hrange)) (L v)) ∧
      ∀ (v : SymplecticSliceModule I G hσ p) (k : stabilizer G p),
        k ∈ stabilizer (stabilizer G p) v ↔
          ∀ j, ((L v).1 j ≠ 0 ∨ (L v).2 j ≠ 0) → χ j k = 1 := by
  intro h𝔪' h𝔮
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
  refine ⟨n, χ, β, L, hL, hLχ, hβ, fun a v ↦ ?_, fun v k ↦ ?_⟩
  · exact localModelMap_eq_add_weightMomentMap_of_continuousLinearMap
      (V := SymplecticSliceModule I G hσ p) _ _ _ L.toContinuousLinearMap hL hLχ hβ (a, v)
  · rw [mem_stabilizer_iff, ← L.injective.eq_iff, hLχ, weightRotation_arg_apply_eq_self_iff]

end TauCeti.CotangentBundle
