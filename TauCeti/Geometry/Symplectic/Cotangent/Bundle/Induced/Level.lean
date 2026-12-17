/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Model

/-!
# The moment level of the local model at a coadjoint-fixed value

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K` and moment value `ν = μ(p)`. By the Marle–Guillemin–Sternberg
normal form (`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`)
a `G`-invariant neighbourhood of `p` is equivariantly symplectomorphic to an open subset of the
local model `Y = G ×_K (𝔪* × V)`, carrying `μ` to the moment map
`μ_Y [g, a, v] = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` of the model, where `V` is the symplectic slice
at `p` and `μ_V` its quadratic moment map.

This file computes the level of `μ_Y` at `ν`, and hence the level `μ⁻¹(ν)` near the orbit of `p`,
when `ν` is fixed by the whole coadjoint action, `Ad*_g ν = ν` for every `g ∈ G`: for instance
`ν = 0`, or any value of the moment map of a commutative group such as a torus, whose coadjoint
action is trivial (`TauCeti.Lie.coadjointRepresentation_eq_one`). Then `μ_Y [g, a, v] = ν`
exactly when the fibre map takes the value `ν` at `(a, v)`, which happens exactly when `a = 0` and
`μ_V(v) = 0` (`TauCeti.CotangentBundle.localModelMap_eq_iff`). So the level of the model is

`μ_Y⁻¹(ν) = G ×_K ({0} × μ_V⁻¹(0))`

(`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`). Near the orbit of `p` the
level `μ⁻¹(ν)` is carried onto it by the normal form, which intertwines `μ` with `μ_Y` on its
source (the last conjunct of
`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`, and of
`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap` in
the direction out of the model): rewriting it with
`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`, a point `x` near `p` lies on
`μ⁻¹(ν)` exactly when its image in the model is a class `[g, 0, v]` with `μ_V(v) = 0`. The
hypotheses of that lemma hold there: `K` acts on `V` by linear symplectomorphisms because it
preserves the fibre form (`TauCeti.CotangentBundle.mpullback_smul_localModelForm_eq_iff`), and
`P` is onto because it has the section `j`. In particular the level is in general not a
submanifold: its singularities near the orbit are those of the zero level of the quadratic moment
map `μ_V` of the slice, the cone `|z₀| = |z₁|` for the circle acting on `ℂ²` with weights `1` and
`-1` (`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OppositeWeights`). This local description
of the level is the input from which the orbit-type pieces of singular reduced spaces are built.

The coadjoint-fixed hypothesis cannot be dropped: if `Ad*_g ν ≠ ν`, the point `g • p` of the orbit
lies in every invariant neighbourhood of `p` and has image `[g, 0, 0]` in the model, but its moment
value `Ad*_g ν` is not `ν`.

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `balancedProductInducedMomentMap_mk_eq_iff`, `balancedProductInducedMomentMap_eq_iff`: the level
  of the moment map of the local model at a coadjoint-fixed value `ν` is `G ×_K ({0} × μ_V⁻¹(0))`.

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2 (the zero level of the local model).
* R. Sjamaar, E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134 (1991),
  375–422 (the local model of the zero level of a compact group action).
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  {hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}

/-! ### The level of the local model -/

variable (hμ) in
include hμ in
/-- **The level of the moment map of the local model, one class at a time.** Let `K` act on `V`
by linear symplectomorphisms, let the restriction of the fibre map `f` to `𝔨` be a moment map of
`(𝔪* × V, pr_V^* ω)`, let `P` be onto and let `g ∈ G` fix `ν`, `Ad*_g ν = ν`. Then the moment map
`[g, a, v] ↦ Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` of `G ×_K (𝔪* × V)` takes the value `ν` at
`[g, a, v]` exactly when `a = 0` and `μ_V(v) = 0`. -/
theorem balancedProductInducedMomentMap_mk_eq_iff
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (hP : Surjective P) (g : G)
    (hν : Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (z : StrongDual ℝ 𝔪 × V) :
    balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) z) =
        (ν : E →ₗ[ℝ] ℝ) ↔
      z.1 = 0 ∧ SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV z.2 = 0 := by
  rw [balancedProductInducedMomentMap_mk, ← localModelMap_eq_iff hω hμ hP z,
    ← ContinuousLinearMap.coe_inj]
  -- `Ad*_g` is injective and fixes `ν`.
  conv_lhs => rw [← hν]
  exact (Function.LeftInverse.injective
    (Representation.inv_self_apply (Lie.coadjointRepresentation ℝ I G) g)).eq_iff

variable (hμ) in
include hμ in
/-- **The level of the moment map of the local model at a coadjoint-fixed value** is
`G ×_K ({0} × μ_V⁻¹(0))`: under the hypotheses of
`TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_eq_iff`, with `ν` fixed by the whole
coadjoint action of `G`, a point of `G ×_K (𝔪* × V)` lies on the level `ν` of the moment map
exactly when it is a class `[g, 0, v]` with `μ_V(v) = 0`.
-/
theorem balancedProductInducedMomentMap_eq_iff
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (hP : Surjective P)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (y : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) :
    balancedProductInducedMomentMap G hfK y = (ν : E →ₗ[ℝ] ℝ) ↔ ∃ (g : G) (v : V),
      SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
        y = BalancedProduct.mk K (K.toRightTranslation g) (0, v) := by
  induction y using BalancedProduct.induction_on_toRightTranslation with
  | h g z =>
    rw [balancedProductInducedMomentMap_mk_eq_iff hμ hω hP g (hν g)]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨g, z.2, h₂, by rw [← h₁]⟩, fun ⟨g', v, hv, h⟩ ↦ ?_⟩
    -- The classes `[g, z]` and `[g', 0, v]` agree, so `z = k • (0, v)` for some `k ∈ K`, and
    -- `μ_V(k • v) = Ad*_k μ_V(v) = 0`.
    obtain ⟨k, -, rfl⟩ := BalancedProduct.mk_eq_mk_iff.1 h
    refine ⟨smul_zero k, ?_⟩
    rw [Prod.smul_snd, ((ωV.isEquivariantMomentMap_linearActionMomentMap
      (I := 𝓘(ℝ, F)) hω).apply_smul k v), hv, map_zero]

end TauCeti.CotangentBundle
