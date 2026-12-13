/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm

/-!
# The moment level near an orbit at a coadjoint-fixed value

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant moment map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K` and moment value `ν = μ(p)`. By the Marle–Guillemin–Sternberg
normal form (`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`)
a `G`-invariant neighbourhood of `p` is equivariantly symplectomorphic to an open subset of the
local model `Y = G ×_K (𝔪* × V)`, carrying `μ` to the moment map
`μ_Y [g, a, v] = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` of the model, where `V` is the symplectic slice
at `p` and `μ_V` its quadratic moment map.

This file computes the level `μ⁻¹(ν)` near the orbit of `p` when `ν` is fixed by the whole
coadjoint action, `Ad*_g ν = ν` for every `g ∈ G`: for instance `ν = 0`, or any value of the
moment map of a commutative group such as a torus, whose coadjoint action is trivial
(`TauCeti.Lie.coadjointRepresentation_eq_one`). Then `μ_Y [g, a, v] = ν` exactly when the fibre
map takes the value `ν` at `(a, v)`, which happens exactly when `a = 0` and `μ_V(v) = 0`
(`TauCeti.CotangentBundle.localModelMap_eq_iff`). So the level of the model is

`μ_Y⁻¹(ν) = G ×_K ({0} × μ_V⁻¹(0))`

(`TauCeti.CotangentBundle.balancedProductInducedMomentMap_eq_iff`), and near the orbit of `p` the
level `μ⁻¹(ν)` is carried onto it by the normal form: a point `x` near `p` lies on `μ⁻¹(ν)` exactly
when its image in the model is a class `[g, 0, v]` with `μ_V(v) = 0`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_eq_iff_exists_eq_mk`; and in the
direction out of the model,
`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_apply_eq_iff_exists_eq_mk`). In
particular the level is in general not a submanifold: its singularities near the orbit are those
of the zero level of the quadratic moment map `μ_V` of the slice, the cone `|z₀| = |z₁|` for the
circle acting on `ℂ²` with weights `1` and `-1`
(`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OppositeWeights`). This local description of
the level is the input from which the orbit-type pieces of singular reduced spaces are built.

The coadjoint-fixed hypothesis cannot be dropped: if `Ad*_g ν ≠ ν`, the point `g • p` of the orbit
lies in every invariant neighbourhood of `p` and has image `[g, 0, 0]` in the model, but its moment
value `Ad*_g ν` is not `ν`.

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `balancedProductInducedMomentMap_mk_eq_iff`, `balancedProductInducedMomentMap_eq_iff`: the level
  of the moment map of the local model at a coadjoint-fixed value `ν` is `G ×_K ({0} × μ_V⁻¹(0))`.
* `exists_partialDiffeomorph_apply_eq_iff_exists_eq_mk`: the normal form near the orbit of `p`
  carries the level `μ⁻¹(ν)` onto the level of the model.
* `exists_partialDiffeomorph_apply_apply_eq_iff_exists_eq_mk`: the same, for the normal form as a
  map out of the model.

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2 (the zero level of the local model).
* R. Sjamaar, E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. 134 (1991),
  375–422 (the local model of the zero level of a compact group action).
-/

public section

noncomputable section

open Function Set MulAction Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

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

/-! ### The level of the local model -/

omit [I.Boundaryless] [IsClosed (K : Set G)] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [FiniteDimensional ℝ 𝔪] in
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

omit [I.Boundaryless] [IsClosed (K : Set G)] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  [FiniteDimensional ℝ 𝔪] in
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

/-! ### The level near an orbit -/

/-- **The moment level near an orbit at a coadjoint-fixed value.** Under the hypotheses of the
local normal form
`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`,
let the moment value `ν = μ(p)` be fixed by the coadjoint action of `G`, as it is for `ν = 0` or a
commutative `G`. Then there is a `G`-equivariant diffeomorphism `Φ` from a `G`-invariant open
neighbourhood of `p` onto an open subset of the local model `Y = G ×_K (𝔪* × V)`, sending `p` to
`[1, 0, 0]` and pulling the model form back to `σ`, which carries the level `μ⁻¹(ν)` onto the level
`G ×_K ({0} × μ_V⁻¹(0))` of the model: a point `x` of its source satisfies `μ x = ν` exactly when
`Φ x = [g, 0, v]` for some `g ∈ G` and some `v` in the zero level of the quadratic moment map `μ_V`
of the slice. -/
theorem exists_partialDiffeomorph_apply_eq_iff_exists_eq_mk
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
    (e : ((𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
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
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace IM x,
        (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂ (Φ x)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x v)
          (mfderiv IM 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) Φ x w) =
          σ.eval₂ x v w) ∧
      ∀ x ∈ Φ.source, (μ x = (ν : E →ₗ[ℝ] ℝ) ↔ ∃ (g : G) (v : V),
        SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
          Φ x = BalancedProduct.mk K (K.toRightTranslation g) (0, v)) := by
  obtain ⟨Φ, hp, hΦp, hΦG, hΦσ, hΦμ⟩ := exists_partialDiffeomorph_balancedProductInducedMomentMap_eq
    (hf := hf) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he
    he𝔪 he𝔮 heK
  -- `K` acts on `V` by linear symplectomorphisms, since it preserves the fibre form.
  have hω k := (mpullback_smul_localModelForm_eq_iff (F := F) (𝔪 := 𝔪) ωV k).1 (hσK k)
  refine ⟨Φ, hp, hΦp, hΦG, hΦσ, fun x hx ↦ ?_⟩
  rw [← hΦμ x hx, balancedProductInducedMomentMap_eq_iff hμ hω (fun m ↦ ⟨j m, hj m⟩) hν]

/-- **The moment level near an orbit at a coadjoint-fixed value, out of the local model.** Under
the hypotheses of the local normal form
`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap`, let
the moment value `ν = μ(p)` be fixed by the coadjoint action of `G`. Then there is a
`G`-equivariant partial diffeomorphism `Φ` from the local model `Y = G ×_K (𝔪* × V)` into `M`, with
`G`-invariant source containing the zero orbit and `Φ [g, 0, 0] = g • p`, which pulls `σ` back to
the model form, and whose source meets the preimage of the level `μ⁻¹(ν)` exactly in the level
`G ×_K ({0} × μ_V⁻¹(0))` of the model: for `y` in its source, `μ (Φ y) = ν` exactly when
`y = [g, 0, v]` for some `g ∈ G` and some `v` with `μ_V(v) = 0`. -/
theorem exists_partialDiffeomorph_apply_apply_eq_iff_exists_eq_mk {σ : SmoothTwoForm IM M}
    (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {μM : M → Dual ℝ (GroupLieAlgebra I G)} (hμM : σ.IsEquivariantMomentMap μM)
    (hμp : μM p = (ν : E →ₗ[ℝ] ℝ)) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : (K : Set G) = stabilizer G p)
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (e : ((𝔪 × Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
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
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM
        (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) M ∞,
      (∀ g : G, BalancedProduct.mk K (K.toRightTranslation g) (0 : StrongDual ℝ 𝔪 × V) ∈
        Φ.source) ∧
      (∀ g : G, Φ (BalancedProduct.mk K (K.toRightTranslation g) 0) = g • p) ∧
      (∀ (g : G), ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y) ∧
      (∀ y ∈ Φ.source, ∀ X Y : TangentSpace
          𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) y,
        σ.eval₂ (Φ y)
            (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ y X)
            (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (StrongDual ℝ 𝔪 × V))) IM Φ y Y) =
          (balancedProductInducedForm I G (localModelForm 𝔪 ωV) hf hfK hσK hμ).eval₂ y X Y) ∧
      ∀ y ∈ Φ.source, (μM (Φ y) = (ν : E →ₗ[ℝ] ℝ) ↔ ∃ (g : G) (v : V),
        SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 ∧
          y = BalancedProduct.mk K (K.toRightTranslation g) (0, v)) := by
  obtain ⟨Φ, hΦ0, hΦ0', hΦG, hΦσ, hΦμ⟩ :=
    exists_partialDiffeomorph_apply_eq_balancedProductInducedMomentMap (hf := hf) (hfK := hfK)
      (hσK := hσK) (hμ := hμ) hσc hσ hμM hμp hnd hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  -- `K` acts on `V` by linear symplectomorphisms, since it preserves the fibre form.
  have hω k := (mpullback_smul_localModelForm_eq_iff (F := F) (𝔪 := 𝔪) ωV k).1 (hσK k)
  refine ⟨Φ, hΦ0, hΦ0', hΦG, hΦσ, fun y hy ↦ ?_⟩
  rw [hΦμ y hy, balancedProductInducedMomentMap_eq_iff hμ hω (fun m ↦ ⟨j m, hj m⟩) hν]

end TauCeti.CotangentBundle
