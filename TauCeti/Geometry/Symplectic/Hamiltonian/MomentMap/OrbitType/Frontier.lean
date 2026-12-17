/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Level
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Linear
import TauCeti.Algebra.GroupAction.DiagonalOrbits
import TauCeti.Geometry.Lie.Subgroup.Conjugate
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# The frontier condition near an orbit of a proper Hamiltonian action

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K = G_p` and moment value `ν = μ(p)` fixed by the coadjoint action
of `G`, for instance `ν = 0`. The level `μ⁻¹(ν)` is decomposed by orbit type: the
**orbit-type piece** of a point `x₀` of the level is the set of points `y` of the level whose
stabilizer `G_y` is conjugate to `G_{x₀}`. The strata of the singular reduced space `μ⁻¹(ν) / G`
are the images of these pieces. This file proves the **frontier condition** at the orbit of `p`:
there is a `G`-invariant open neighbourhood `U` of `p` such that, for every point `x₀` of the
level in `U`, the points of the level in `U` of the orbit type of `p` lie in the closure of the
orbit-type piece of `x₀`
(`TauCeti.CotangentBundle.exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj`).
In particular `p` lies in the closure of every orbit-type piece of the level meeting `U`.

The proof transports the frontier condition of the linear model
(`SymplecticForm.fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq`,
in the namespace `TauCeti`)
along the Marle–Guillemin–Sternberg normal form
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`). This
is a `G`-equivariant partial diffeomorphism `Φ`, defined on a `G`-invariant open neighbourhood of
`p`, onto an open subset of the local model `Y = G ×_K (𝔪* × V)` built on the symplectic slice
`V`, intertwining `μ` with the moment map `μ_Y` of the model.

* **The model.** At a coadjoint-fixed value the level of `μ_Y` is `G ×_K ({0} × μ_V⁻¹(0))`, where
  `μ_V` is the quadratic moment map of the slice
  (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`), and the stabilizer of
  `[g, 0, v]` is `g K_v g⁻¹` (`TauCeti.BalancedProduct.stabilizer_mk_toRightTranslation`). For a
  vector `u` fixed by `K` and `v` with `μ_V(v) = 0`, the classes `[g, 0, u + t v]`, `t ≠ 0`, lie on
  the level and have the stabilizer of `[g, 0, v]`, because `v ↦ u + t v` preserves the orbit-type
  pieces of the zero level of `μ_V`. As `t → 0` they tend to `[g, 0, u]`
  (`mk_mem_closure_setOf_balancedProductInducedMomentMap_eq_and_stabilizer_eq`, in the namespace
  `TauCeti.CotangentBundle`).
* **Stabilizers.** Since `Φ` is injective on its invariant source and equivariant, it preserves
  stabilizers (`TauCeti.MulAction.stabilizer_eq_of_injOn`). A point `x` of the level near `p`
  goes to a class `[g, 0, u]`; if `G_x` is conjugate to `K`, then `K_u` is a subgroup of `K`
  conjugate to `K`, hence equal to `K` since `K` is compact, so `u` is fixed by `K`
  (`TauCeti.BalancedProduct.mem_fixedPoints_of_stabilizer_mk_eq_map_conj`).
* **Transport.** The inverse of `Φ` is continuous on the open target of `Φ`, so it carries the
  closure statement of the model back to `M`.

The coadjoint-fixed hypothesis is the one under which the normal form describes the level near the
whole orbit of `p` (see `TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Level`).

## Main results

* `TauCeti.BalancedProduct.mem_fixedPoints_of_stabilizer_mk_eq_map_conj`: for compact `K`, a class
  `[g, z]` whose stabilizer is conjugate to `K` has `z` fixed by `K`.

The remaining declarations are in the namespace `TauCeti.CotangentBundle`.

* `mk_mem_closure_setOf_balancedProductInducedMomentMap_eq_and_stabilizer_eq`: the frontier
  condition in the local model.
* `exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj`: the frontier condition near
  the orbit of `p` in `M`.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Corollary 14 and Theorem 15 (the frontier condition for the strata of
  the reduced space, from the local model).
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 5 (the orbit-type strata of the zero level).
-/

public section

noncomputable section

open Function MulAction Filter Topology
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Points of `G ×_K Z` of the orbit type of `K` -/

namespace TauCeti.BalancedProduct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} {Z : Type*} [MulAction K Z]

include I in
/-- **Points of `G ×_K Z` of the orbit type of `K`.** Let `K` be a compact subgroup of a Lie group
`G`. If the stabilizer of `[g, z]` in `G` is conjugate to `K`, then `z` is fixed by `K`: the
stabilizer `K_z` is a subgroup of `K` conjugate to `K`, hence equal to `K`. -/
theorem mem_fixedPoints_of_stabilizer_mk_eq_map_conj (hK : IsCompact (K : Set G)) {g h : G}
    {z : Z} (hz : stabilizer G (mk K (K.toRightTranslation g) z) =
      K.map (MulAut.conj h).toMonoidHom) :
    z ∈ fixedPoints K Z := by
  -- The stabilizer of `[1, z] = g⁻¹ • [g, z]` is `K_z`, and it is conjugate to `K`.
  have h1 : stabilizer G (mk K (K.toRightTranslation 1) z) =
      K.map (MulAut.conj (g⁻¹ * h)).toMonoidHom := by
    rw [← inv_mul_cancel g, ← smul_mk_toRightTranslation, stabilizer_smul_eq_stabilizer_map_conj,
      hz, Subgroup.map_map]
    congr 1
    ext k
    simp [mul_assoc]
  have hKz : (stabilizer K z).map K.subtype = K.map (MulAut.conj (g⁻¹ * h)).toMonoidHom := by
    rw [← h1, stabilizer_mk_toRightTranslation]
    ext k
    simp
  have hle : K.map (MulAut.conj (g⁻¹ * h)).toMonoidHom ≤ K := by
    rw [← hKz]
    exact Subgroup.map_subtype_le _
  rw [Lie.map_conj_eq_of_map_conj_le (I := I) hK _ hle] at hKz
  refine mem_fixedPoints.2 fun k ↦ ?_
  obtain ⟨k', hk', hkk'⟩ : (k : G) ∈ (stabilizer K z).map K.subtype := by
    rw [hKz]
    exact k.property
  rw [← Subtype.ext hkk']
  exact mem_stabilizer_iff.1 hk'

end TauCeti.BalancedProduct

namespace TauCeti.CotangentBundle

/-! ### The frontier condition in the local model -/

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

variable (hμ) in
include hμ in
/-- **The frontier condition in the local model.** Let `K` act on `V` by linear symplectomorphisms,
let the restriction of the fibre map to `𝔨` be a moment map of `(𝔪* × V, pr_V^* ω)`, let `P` be
onto and let `ν` be fixed by the coadjoint action of `G`. For a vector `u` fixed by `K` and a
vector `v` with `μ_V(v) = 0`, the class `[g, 0, u]` lies in the closure of the set of points `y` of
the level `μ_Y⁻¹(ν)` of the model `G ×_K (𝔪* × V)` whose stabilizer is that of `[g, 0, v]`: it is
the limit of the classes `[g, 0, u + t v]` as `t → 0`. -/
theorem mk_mem_closure_setOf_balancedProductInducedMomentMap_eq_and_stabilizer_eq
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (hP : Surjective P)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    {u v : V} (hu : u ∈ fixedPoints K V)
    (hv : SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0) (g : G) :
    BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u) ∈
      closure {y | balancedProductInducedMomentMap G hfK y = (ν : E →ₗ[ℝ] ℝ) ∧
        stabilizer G y = stabilizer G
          (BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v))} := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  have hc : Continuous fun t : ℝ ↦
      BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u + t • v) :=
    (BalancedProduct.isOpenQuotientMap_mk_toRightTranslation (K := K)
      (Z := StrongDual ℝ 𝔪 × V)).continuous.comp
      (by fun_prop : Continuous fun t : ℝ ↦ (g, ((0 : StrongDual ℝ 𝔪), u + t • v)))
  have hlim : Tendsto (fun t : ℝ ↦
      BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u + t • v)) (𝓝[≠] 0)
      (𝓝 (BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  -- `u + t v` lies on the zero level of `μ_V` and has the stabilizer of `v`.
  obtain ⟨h₁, h₂⟩ :=
    (ωV.linearActionMomentMap_add_smul_eq_zero_and_stabilizer_eq_iff hω hu ht v _).2 ⟨hv, rfl⟩
  refine ⟨(balancedProductInducedMomentMap_mk_eq_iff hμ hω hP g (hν g) _).2 ⟨rfl, h₁⟩, ?_⟩
  rw [BalancedProduct.stabilizer_mk_toRightTranslation,
    BalancedProduct.stabilizer_mk_toRightTranslation, TauCeti.MulAction.stabilizer_prod,
    TauCeti.MulAction.stabilizer_prod, h₂]

end Model

/-! ### The frontier condition near an orbit -/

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

variable
  (hf : ContMDiff 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (localModelMap ωV ν P R))
  (hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
  (hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV)
  (hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)

include hf hfK hσK hμ in
/-- **The frontier condition near an orbit of a proper Hamiltonian action.** Under the hypotheses
of the Marle–Guillemin–Sternberg normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), let the
moment value `ν = μ(p)` be fixed by the coadjoint action of `G`. Then `p` has a `G`-invariant open
neighbourhood `U` such that, for points `x₀` and `x` of the level `μ⁻¹(ν)` in `U` with `G_x`
conjugate to `G_p`, the point `x` lies in the closure of the orbit-type piece of `x₀`, the points
`y` of the level with `G_y` conjugate to `G_{x₀}`. For `x = p` this says that `p` lies in the
closure of every orbit-type piece of the level meeting `U`. -/
theorem exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : (K : Set G) = stabilizer G p)
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (e : ((𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
      ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) + ωV x.2.2 y.2.2)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    (heK : ∀ (k : K) (a : StrongDual ℝ 𝔪) (v : V),
      e ((0, ((k • a : StrongDual ℝ 𝔪) : 𝔪 →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v)))) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      ∀ x₀ ∈ U, μ x₀ = (ν : E →ₗ[ℝ] ℝ) → ∀ x ∈ U, μ x = (ν : E →ₗ[ℝ] ℝ) →
        (∃ g : G, stabilizer G x = (stabilizer G p).map (MulAut.conj g).toMonoidHom) →
        x ∈ closure {y | μ y = (ν : E →ₗ[ℝ] ℝ) ∧
          ∃ g : G, stabilizer G y = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  obtain ⟨Φ, hp, -, -, hΦG, -, hΦμ⟩ := exists_partialDiffeomorph_balancedProductInducedMomentMap_eq
    (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he he𝔪
    he𝔮 heK
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  have hP : Surjective P := fun m ↦ ⟨j m, hj m⟩
  -- Near the orbit of `p`, the level is carried onto `G ×_K ({0} × μ_V⁻¹(0))`.
  have hlev (x : M) (hx : x ∈ Φ.source) (hxν : μ x = (ν : E →ₗ[ℝ] ℝ)) :
      ∃ (g : G) (v : V), SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v) :=
    (balancedProductInducedMomentMap_eq_iff hμ hω hP hν (Φ x)).1 (by rw [hΦμ x hx, hxν])
  -- `Φ` is injective on its invariant source and equivariant, so it preserves stabilizers.
  have hstab (x : M) (hx : x ∈ Φ.source) : stabilizer G (Φ x) = stabilizer G x :=
    TauCeti.MulAction.stabilizer_eq_of_injOn Φ Φ.injOn (fun g ↦ (hΦG g x hx).1)
      fun g ↦ (hΦG g x hx).2
  have hpK : stabilizer G p = K := SetLike.coe_injective hK.symm
  refine ⟨Φ.source, Φ.open_source, hp, fun g x hx ↦ (hΦG g x hx).1,
    fun x₀ hx₀ hx₀ν x hx hxν ⟨h, hh⟩ ↦ ?_⟩
  obtain ⟨g₀, v, hv, hΦx₀⟩ := hlev x₀ hx₀ hx₀ν
  obtain ⟨g, u, -, hΦx⟩ := hlev x hx hxν
  -- The vector `u` is fixed by `K`, since `G_{[g, 0, u]} = G_x` is conjugate to `K`.
  have hu : u ∈ fixedPoints K V := by
    have h0 := BalancedProduct.mem_fixedPoints_of_stabilizer_mk_eq_map_conj (I := I)
      (hK ▸ ProperSMul.isCompact_stabilizer p) (g := g) (h := h)
      (by rw [← hΦx, hstab x hx, hh, ← hpK])
    exact mem_fixedPoints.2 fun k ↦ congrArg Prod.snd (mem_fixedPoints.1 h0 k)
  -- The frontier condition in the model, at `Φ x = [g, 0, u]`.
  have hcl := mk_mem_closure_setOf_balancedProductInducedMomentMap_eq_and_stabilizer_eq
    (𝔪 := 𝔪) (hfK := hfK) hμ hω hP hν hu hv g
  rw [← hΦx] at hcl
  have hT : Φ x ∈ Φ.target := Φ.map_source hx
  -- The inverse of `Φ` is continuous at `Φ x`, so it carries the closure back to `M`.
  have hcl' := (Φ.toOpenPartialHomeomorph.continuousAt_symm hT).continuousWithinAt.mem_closure_image
    (Φ.open_target.inter_closure ⟨hT, hcl⟩)
  -- `show`: the inverse of `Φ.toOpenPartialHomeomorph` is that of the partial equivalence `Φ` only
  -- after unfolding coercions, so `Φ.left_inv` does not match syntactically.
  rw [show Φ.toOpenPartialHomeomorph.symm (Φ x) = x from Φ.left_inv hx] at hcl'
  refine closure_mono ?_ hcl'
  rintro _ ⟨y, ⟨hyT, hyν, hys⟩, rfl⟩
  have hz : Φ.toOpenPartialHomeomorph.symm y ∈ Φ.source := Φ.map_target hyT
  have hΦz : Φ (Φ.toOpenPartialHomeomorph.symm y) = y := Φ.right_inv hyT
  refine ⟨by rw [← hΦμ _ hz, hΦz, hyν], g * g₀⁻¹, ?_⟩
  -- `[g, 0, v] = (g g₀⁻¹) • [g₀, 0, v]`, and `[g₀, 0, v] = Φ x₀`.
  rw [← hstab _ hz, hΦz, hys, ← hstab x₀ hx₀, hΦx₀, ← stabilizer_smul_eq_stabilizer_map_conj,
    BalancedProduct.smul_mk_toRightTranslation, inv_mul_cancel_right]

end Manifold

end TauCeti.CotangentBundle
