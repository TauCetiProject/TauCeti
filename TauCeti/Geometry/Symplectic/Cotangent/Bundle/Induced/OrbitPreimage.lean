/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Slice
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The preimage of a locally closed coadjoint orbit near an orbit

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K` and moment value `ν = μ(p)`. By the Marle–Guillemin–Sternberg
normal form (`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`)
a `G`-invariant neighbourhood of `p` is equivariantly symplectomorphic to an open subset of the
local model `Y = G ×_K (𝔪* × V)`, carrying `μ` to the moment map
`μ_Y [g, a, v] = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` of the model, for a decomposition
`𝔤 = 𝔨 ⊕ j(𝔪) ⊕ 𝔮` with `𝔨 ⊕ j(𝔪) = 𝔤_ν` and projections `P` onto `𝔪` and `R` onto `𝔨`.

When `ν` is fixed by the coadjoint action, the level of `μ_Y` at `ν` is `G ×_K ({0} × μ_V⁻¹(0))`
(`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`). In general `ν` is not fixed,
and the reduced space at `ν` is the orbit space `μ⁻¹(O) / G` of the preimage of the coadjoint orbit
`O = G · ν`, which is homeomorphic to `μ⁻¹(ν) / G_ν` when `O` is locally closed
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelOrbitRelQuotientHomeomorph`). This file
computes `μ⁻¹(O)` near the orbit of `p`, for the coadjoint orbit `O` of `ν = μ(p)`, whenever `O` is
locally closed:

* **In the model.** For `(a, v)` near `0`, the value `μ_Y [g, a, v]` lies on `O` exactly when
  `a = 0` and `μ_V(v) = 0`
  (`eventually_forall_balancedProductInducedMomentMap_mk_mem_range_orbitMap_iff`, in the namespace
  `TauCeti.CotangentBundle`). So the zero orbit has a `G`-invariant open neighbourhood in which the
  preimage of `O` is `G ×_K ({0} × μ_V⁻¹(0))`, the same set as the level at a coadjoint-fixed value
  (`exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff`, in the same
  namespace).
* **In `M`.** The normal form can be chosen so that, on its whole invariant source, `μ(x) ∈ O`
  exactly when `x` is sent to a class `[g, 0, v]` with `μ_V(v) = 0`
  (`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_mem_range_orbitMap_iff`).

The proof in the model reduces to the coadjoint orbit itself. Since `O` is invariant,
`μ_Y [g, a, v] ∈ O` exactly when the fibre value `f(a, v) = ν + a ∘ P + μ_V(v) ∘ R` lies on `O`.
If `P` and `R` vanish on `𝔮`, then `f(a, v)` agrees with `ν` on `𝔮`, and it is close to `ν` for
`(a, v)` near `0`. Since `𝔤_ν + 𝔮 = 𝔤` and `O` is locally closed, the only covector of `O` near `ν`
agreeing with `ν` on `𝔮` is `ν` itself
(`Module.Dual.eventually_eq_of_mem_range_orbitMap_of_forall_apply_eq`). So `f(a, v) = ν`, which
happens exactly when `a = 0` and `μ_V(v) = 0` (`TauCeti.CotangentBundle.localModelMap_eq_iff`).

The vanishing of `R` on `𝔮` is part of the choice of the model: `R` is the projection onto `𝔨`
along `j(𝔪) ⊕ 𝔮`, as in the local model of Bates–Lerman and Ortega–Ratiu, where `𝔪*` and `𝔨*`
are included in `𝔤*` through the decomposition of `𝔤`.

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `eventually_forall_balancedProductInducedMomentMap_mk_mem_range_orbitMap_iff`: for `(a, v)` near
  `0`, the moment map of the local model takes a value on a locally closed coadjoint orbit
  `O ∋ ν` at `[g, a, v]` exactly when `a = 0` and `μ_V(v) = 0`.
* `exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff`: on an invariant
  open neighbourhood of the zero orbit, the preimage of `O` is `G ×_K ({0} × μ_V⁻¹(0))`.
* `exists_partialDiffeomorph_apply_mem_range_orbitMap_iff`: on the source of the normal form `Φ`
  near `p`, the preimage `μ⁻¹(O)` is exactly the preimage under `Φ` of `G ×_K ({0} × μ_V⁻¹(0))`.

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, p. 8 and §2 (reduction at a locally closed coadjoint orbit, and the local
  model).
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in
  Mathematics 222, Birkhäuser, 2004, Sections 6.1 and 7.2 (orbit reduction and the local model).
-/

public section

noncomputable section

open Function Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The preimage of a coadjoint orbit in the local model -/

section Model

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
  [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)}

variable (hμ) in
include hμ in
/-- **The preimage of a locally closed coadjoint orbit in the local model.** Let `G` be
σ-compact, let the coadjoint orbit `O` of `ν` be locally closed in `𝔤*`, and let `𝔮 ⊆ 𝔤` be a
subspace with `𝔤_ν + 𝔮 = 𝔤` on which `P` and `R` vanish. Let `K` act on `V` by linear
symplectomorphisms, let the restriction of the fibre map to `𝔨` be a moment map of
`(𝔪* × V, pr_V^* ω_V)` and let `P` be onto. Then for `z = (a, v)` near `0` and every `g ∈ G`, the
moment map `[g, a, v] ↦ Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` of `G ×_K (𝔪* × V)` takes a value on `O`
exactly when `a = 0` and `μ_V(v) = 0`. -/
theorem eventually_forall_balancedProductInducedMomentMap_mk_mem_range_orbitMap_iff
    [SigmaCompactSpace G] (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    (hP : Surjective P) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0) (hR𝔮 : ∀ q ∈ 𝔮, R q = 0)
    (h𝔮 : Codisjoint (lieAnnihilator ℝ (GroupLieAlgebra I G)
      (M := Module.Dual ℝ (GroupLieAlgebra I G)) (ν : E →ₗ[ℝ] ℝ)).toSubmodule 𝔮)
    (hO : IsLocallyClosed
      (range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)))) :
    ∀ᶠ z in 𝓝 (0 : StrongDual ℝ 𝔪 × V), ∀ g : G,
      balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) z) ∈
          range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) ↔
        z.1 = 0 ∧ SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV z.2 = 0 := by
  have : IsTopologicalAddGroup (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  have : T2Space (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    ModuleTopology.t2Space (Module.finBasis ℝ _)
  -- The fibre map, read in `𝔤*`, tends to `ν` at `0`.
  let coe : (E →L[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ (GroupLieAlgebra I G) := ContinuousLinearMap.coeLM ℝ
  have hf : Tendsto (fun z ↦ coe (localModelMap ωV ν P R z)) (𝓝 0) (𝓝 (coe ν)) := by
    have h := (coe.continuous_of_finiteDimensional.comp
      (contDiff_localModelMap ωV ν P R).continuous).tendsto 0
    rwa [comp_apply, localModelMap_zero] at h
  filter_upwards [hf.eventually (Module.Dual.eventually_eq_of_mem_range_orbitMap_of_forall_apply_eq
    _ hO h𝔮)] with z hz g
  rw [balancedProductInducedMomentMap_mk]
  -- Read the fibre value through `coe`, so that it has the type `𝔤*` of the orbit.
  change Lie.coadjointRepresentation ℝ I G g (coe (localModelMap ωV ν P R z)) ∈
    range ((Lie.coadjointRepresentation ℝ I G).orbitMap (coe ν)) ↔ _
  rw [Representation.apply_mem_range_orbitMap_iff, ← localModelMap_eq_iff hω hμ hP z]
  refine ⟨fun h ↦ ContinuousLinearMap.coe_injective (hz h fun q hq ↦ ?_),
    fun h ↦ ⟨QuotientGroup.mk 1, ?_⟩⟩
  · -- The fibre value agrees with `ν` on `𝔮`, where `P` and `R` vanish.
    have key (ξ : E) (hξ : (ξ : GroupLieAlgebra I G) ∈ 𝔮) : localModelMap ωV ν P R z ξ = ν ξ := by
      simp [localModelMap_apply, hP𝔮 ξ hξ, hR𝔮 ξ hξ]
    -- The goal is `key` read through `coe = ContinuousLinearMap.coeLM ℝ`, which only forgets
    -- continuity, with `q : 𝔤` for `ξ : E`, where `𝔤 = GroupLieAlgebra I G` is a type synonym
    -- of `E`. It is not type-correct at reducible transparency, so `exact` closes it by defeq.
    exact key q hq
  · rw [h, Representation.orbitMap_mk, map_one, one_apply_eq_self]

variable (hμ) in
include hμ in
/-- **The preimage of a locally closed coadjoint orbit near the zero orbit of the local model.**
Under the hypotheses of
`eventually_forall_balancedProductInducedMomentMap_mk_mem_range_orbitMap_iff`, the zero orbit
`{[g, 0, 0]}` of `G ×_K (𝔪* × V)` has a `G`-invariant open neighbourhood `U` on which the moment
map takes a value on the coadjoint orbit `O` of `ν` exactly at the classes `[g, 0, v]` with
`μ_V(v) = 0`: the preimage of `O` in `U` is `G ×_K ({0} × μ_V⁻¹(0))`. -/
theorem exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff
    [SigmaCompactSpace G] (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    (hP : Surjective P) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0) (hR𝔮 : ∀ q ∈ 𝔮, R q = 0)
    (h𝔮 : Codisjoint (lieAnnihilator ℝ (GroupLieAlgebra I G)
      (M := Module.Dual ℝ (GroupLieAlgebra I G)) (ν : E →ₗ[ℝ] ℝ)).toSubmodule 𝔮)
    (hO : IsLocallyClosed
      (range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)))) :
    ∃ U : Set (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)), IsOpen U ∧
      (∀ g : G, BalancedProduct.mk K (K.toRightTranslation g) 0 ∈ U) ∧
      (∀ (g : G), ∀ y ∈ U, g • y ∈ U) ∧
      ∀ y ∈ U, balancedProductInducedMomentMap G hfK y ∈
          range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) ↔
        ∃ (g : G) (v : V), SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
          y = BalancedProduct.mk K (K.toRightTranslation g) (0, v) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  -- An open neighbourhood `W` of `0` on which the preimage is computed, and `U = G ×_K W`.
  obtain ⟨W, hWsub, hWo, h0W⟩ := mem_nhds_iff.1
    (eventually_forall_balancedProductInducedMomentMap_mk_mem_range_orbitMap_iff hμ hω hP hP𝔮 hR𝔮
      h𝔮 hO)
  refine ⟨(fun q : G × (StrongDual ℝ 𝔪 × V) ↦
      BalancedProduct.mk K (K.toRightTranslation q.1) q.2) '' (univ ×ˢ W),
    BalancedProduct.isOpenQuotientMap_mk_toRightTranslation.isOpenMap _ (isOpen_univ.prod hWo),
    fun g ↦ ⟨(g, 0), ⟨mem_univ _, h0W⟩, rfl⟩, ?_, ?_⟩
  · rintro g _ ⟨⟨g', z⟩, ⟨-, hz⟩, rfl⟩
    exact ⟨(g * g', z), ⟨mem_univ _, hz⟩, (BalancedProduct.smul_mk_toRightTranslation g g' z).symm⟩
  · rintro _ ⟨⟨g, z⟩, ⟨-, hz⟩, rfl⟩
    refine ⟨fun h ↦ ?_, fun ⟨g', v, hv, h⟩ ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := (hWsub hz g).1 h
      exact ⟨g, z.2, h₂, by rw [← h₁]⟩
    · -- On `[g', 0, v]` with `μ_V(v) = 0` the moment map is `Ad*_(g') ν`.
      rw [h, balancedProductInducedMomentMap_mk, (localModelMap_eq_iff hω hμ hP (0, v)).2
        ⟨rfl, hv⟩]
      exact ⟨QuotientGroup.mk g', Representation.orbitMap_mk _ _ _⟩

end Model

/-! ### The preimage of a coadjoint orbit near a point -/

section Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  {hf : ContMDiff 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (localModelMap ωV ν P R)}
  {hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV}
  {hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}
  [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]

/-- **The normal form near a point carries the preimage of a locally closed coadjoint orbit to
the model.** Let `G` be σ-compact and act properly, and let `p`, the local model
`Y = G ×_K (𝔪* × V)` and the linear normal form `e` be as in the local normal form
`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`. Suppose
that the coadjoint orbit `O` of `ν = μ(p)` is locally closed in `𝔤*`, that `𝔤_ν + 𝔮 = 𝔤`, and that
`R` vanishes on `𝔮`. Then the normal form `Φ` can be chosen so that, besides its properties there,
a point `x` of its invariant source has `μ(x) ∈ O` exactly when `Φ x` is a class `[g, 0, v]` with
`μ_V(v) = 0`: near the orbit of `p`, the preimage `μ⁻¹(O)` is the preimage under `Φ` of
`G ×_K ({0} × μ_V⁻¹(0))`. -/
theorem exists_partialDiffeomorph_apply_mem_range_orbitMap_iff [SigmaCompactSpace G]
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
    (hK : (K : Set G) = MulAction.stabilizer G p)
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0) (hR𝔮 : ∀ q ∈ 𝔮, R q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (h𝔮 : Codisjoint (lieAnnihilator ℝ (GroupLieAlgebra I G)
      (M := Module.Dual ℝ (GroupLieAlgebra I G)) (ν : E →ₗ[ℝ] ℝ)).toSubmodule 𝔮)
    (hO : IsLocallyClosed
      (range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ))))
    (e : ((𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
      ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) + ωV x.2.2 y.2.2)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    (heK : ∀ (k : K) (a : StrongDual ℝ 𝔪) (v : V),
      e ((0, ((k • a : StrongDual ℝ 𝔪) : 𝔪 →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v)))) :
    letI := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
      𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
    haveI := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
      (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
    ∃ Φ : PartialDiffeomorph IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V)))
        M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) ∞,
      p ∈ Φ.source ∧ Φ p = BalancedProduct.mk K (K.toRightTranslation 1) 0 ∧
      (∀ x, mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ p (e x) =
        localModelTangentEquiv (P := P) F hj hP𝔮 hC x) ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace IM x,
        (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂ (Φ x)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x v)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x w) =
          σ.eval₂ x v w) ∧
      (∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x) ∧
      ∀ x ∈ Φ.source,
        μ x ∈ range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) ↔
          ∃ (g : G) (v : V), SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
            Φ x = BalancedProduct.mk K (K.toRightTranslation g) (0, v) := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  obtain ⟨Φ, hp, hΦp, hΦd, hΦG, hΦσ, hΦμ⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq (hf := hf) (hfK := hfK)
      (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  -- `K` acts on `V` by linear symplectomorphisms and `P` is onto, so the model computes the
  -- preimage of `O` on an invariant open neighbourhood `U` of the zero orbit; restrict `Φ` to
  -- the preimage of `U`.
  obtain ⟨U, hUo, h0U, hUG, hU⟩ :=
    exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff (hfK := hfK) hμ
      (fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k))
      (fun m ↦ ⟨j m, hj m⟩) hP𝔮 hR𝔮 h𝔮 hO
  have hΦU : IsOpen (Φ.source ∩ Φ ⁻¹' U) :=
    Φ.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_source hUo
  refine ⟨Φ.restrOpen _ hΦU, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PartialDiffeomorph.restrOpen_source]
    refine ⟨hp, hp, ?_⟩
    rw [mem_preimage, hΦp]
    exact h0U 1
  · rw [PartialDiffeomorph.coe_restrOpen, hΦp]
  · intro x
    rw [PartialDiffeomorph.coe_restrOpen]
    exact hΦd x
  · intro g x hx
    rw [PartialDiffeomorph.restrOpen_source] at hx
    rw [PartialDiffeomorph.restrOpen_source, PartialDiffeomorph.coe_restrOpen]
    exact ⟨⟨(hΦG g x hx.1).1, (hΦG g x hx.1).1, by
      rw [mem_preimage, (hΦG g x hx.1).2]; exact hUG g _ hx.2.2⟩, (hΦG g x hx.1).2⟩
  all_goals intro x hx
  all_goals rw [PartialDiffeomorph.restrOpen_source] at hx
  all_goals rw [PartialDiffeomorph.coe_restrOpen]
  · exact hΦσ x hx.1
  · exact hΦμ x hx.1
  · rw [← hΦμ x hx.1]
    exact hU _ hx.2.2

end Manifold

end TauCeti.CotangentBundle
