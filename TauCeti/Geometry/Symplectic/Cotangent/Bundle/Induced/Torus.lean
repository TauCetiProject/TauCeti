/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.CharacterAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import TauCeti.Analysis.Convex.LocalToGlobal.Operations
import TauCeti.Analysis.LocallyConvex.Transpose
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The local model of a proper Hamiltonian action of a torus

Let a commutative Lie group `G`, such as a torus, act smoothly and properly on a manifold `M`,
preserving a closed two-form `σ` with moment map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which
`σ` is nondegenerate, with stabilizer `K = G_p` and moment value `ν = μ(p)`. This file specializes
the Marle–Guillemin–Sternberg local model

`Y = G ×_K (𝔪* × V)`,  `μ_Y [g, a, v] = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)`

(`TauCeti.CotangentBundle.balancedProductInducedMomentMap` for the fibre map
`TauCeti.CotangentBundle.localModelMap`) and its local normal form
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`) to such
actions, in coordinates adapted to a splitting `𝔤 = 𝔨 ⊕ j(𝔪)` of the Lie algebra. Here `V` is the
symplectic slice at `p`, `μ_V` the quadratic moment map of its linear `K`-action
(`TauCeti.SymplecticForm.linearActionMomentMap`), `P : 𝔤 → 𝔪` the projection along `𝔨` with
section `j`, and `R : 𝔤 → 𝔨` a projection onto `𝔨`.

The adjoint and coadjoint actions of a commutative group are trivial
(`TauCeti.Lie.adjointContinuousLinearMap_eq_id`, `TauCeti.Lie.coadjointRepresentation_eq_one`), and
so is its Lie bracket. This removes the coadjoint orbit directions from the model:

* **The fibre map is invariant.** When `K` acts trivially on `𝔪*`, as its coadjoint action does,
  `f(k • (a, v)) = f(a, v)` (`TauCeti.CotangentBundle.localModelMap_smul_of_isMulCommutative`),
  since `μ_V` is coadjoint-equivariant.
* **The moment map of the model is read off the fibre.** At every class,
  `μ_Y [g, a, v] = ν + a ∘ P + μ_V(v) ∘ R`, without the factor `Ad*_g`
  (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_of_isMulCommutative`, which holds
  for every induced space `G ×_K N` of a commutative group), so `μ_Y` is `G`-invariant
  (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_smul_of_isMulCommutative`).
* **Its image.** The image of `μ_Y` is that of the fibre map
  (`TauCeti.CotangentBundle.range_balancedProductInducedMomentMap_of_isMulCommutative`), the set
  of covectors `c` whose restriction to `𝔨` lies in `ν|_𝔨 + μ_V(V)`
  (`TauCeti.CotangentBundle.range_localModelMap`): the directions annihilating `𝔨` are free,
  through the coordinate `a ∈ 𝔪* ≅ 𝔨°`, and the directions of `𝔨*` are those of the slice moment
  map, a cone for a torus.
* **Its stabilizers.** The stabilizer of `[g, a, v]` is the stabilizer `K_v` of `v` in the slice
  representation (`TauCeti.CotangentBundle.stabilizer_mk_of_isMulCommutative`): conjugation is
  trivial (`TauCeti.BalancedProduct.stabilizer_mk_toRightTranslation_of_isMulCommutative`), and `K`
  fixes the coordinate `a`.

The local normal form then reads as follows
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_localModelMap_eq_of_isMulCommutative`). Given a
linear normal form `e : (𝔪 × 𝔪*) × V ≃ T_p M` of `σ_p`, carrying the canonical form of `𝔪 × 𝔪*`
plus the slice form to `σ_p`, sending `(m, 0, 0)` to the orbit direction `(j m)_M(p)` and
`K`-equivariant on `V`,
there is a `G`-equivariant symplectomorphism `Φ` from a `G`-invariant open neighbourhood of `p` onto
an open subset of `Y`, with `Φ p = [1, 0, 0]`, such that a point `x` with `Φ x = [g, a, v]` has

`μ(x) = ν + a ∘ P + μ_V(v) ∘ R`  and  `G_x = K_v`.

The general normal form is stated for a splitting `𝔤 = 𝔨 ⊕ j(𝔪) ⊕ 𝔮`, where `𝔮` carries the
Kirillov form of `ν` and the linear normal form must be compatible with `ν ⁅j m, ζ⁆ = 0`; for a
commutative group the coadjoint orbit of `ν` is a point, so `𝔮 = 0` and the bracket condition holds
automatically. The linear normal form `e` is a hypothesis. It comes from the equivariant linear
normal form at `p`
(`exists_equivariant_isSymplectomorphism_cotangent_prod_kirillov_prod_symplecticSlice`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), which gives a linear normal form on
`(𝔪 × 𝔪*) × (𝔮 × V₀)` with `V₀` the symplectic slice as an algebraic representation of `K`, once
`V₀` is given as a normed smooth `K`-representation and the zero summand `𝔮` is removed.
A compact torus acts properly on every Hausdorff manifold (`TauCeti.properSMul_of_compactSpace`), so
this includes the local model of a compact torus action, the local model for the convexity and
classification of torus actions.

## Weight coordinates

Read in the coordinates of the weight model (`TauCeti.weightMomentMap`), the model of a
commutative group becomes a slice model of the weight model:

* **The fibre map.** The stabilizer `K` of a point of a Hamiltonian space of a compact
  commutative group acts on the symplectic slice by rotations of complex lines
  (`TauCeti.SymplecticForm.exists_continuousLinearEquiv_weightRotation`), so take `V = ℂ^ι` with
  `K` acting through continuous characters `χⱼ : K → S¹` with weights `βⱼ ∈ 𝔨*`,
  `χⱼ (exp ξ) = e^{i βⱼ(ξ)}`. Then the fibre map is the slice model of the weight model,

  `f (a, z) = ν + a ∘ P - ½ Σⱼ |zⱼ|² (βⱼ ∘ R)`

  (`TauCeti.CotangentBundle.localModelMap_eq_add_weightMomentMap`), so that
  `μ_Y [g, a, z] = ν + a ∘ P + μ_{β ∘ R}(z)`, and the stabilizer of `[g, a, z]`, when `K` acts
  trivially on `𝔪*`, is the set of `k ∈ K` with `χⱼ(k) = 1` for every coordinate `zⱼ ≠ 0`
  (`TauCeti.CotangentBundle.mem_stabilizer_mk_iff_of_isMulCommutative`).
* **Convexity charts and local cones.** Let `j : 𝔪 → 𝔤` satisfy `P ∘ j = id` and `R ∘ j = 0`, as
  for complements `𝔤 = 𝔨 ⊕ j(𝔪)`. Then the annihilator-type subspace `A = {a ∘ P}` of `𝔤*` meets
  the span of the weights `βⱼ ∘ R` trivially, and the model is the slice model of
  `TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice` on the space of representatives
  `G × (𝔪* × ℂ^ι)`. Pushed forward along the open quotient map onto `Y`, every point `[g, a, 0]`
  of the zero section lies in arbitrarily small convexity charts of `μ_Y`
  (`TauCeti.CotangentBundle.exists_isConvexChart_balancedProductInducedMomentMap`), and at every
  point `[g, a, z]` of `Y`, `μ_Y` maps its neighbourhood filter onto that of its value within the
  local cone `ν + A + cone{-βⱼ ∘ R}`
  (`TauCeti.CotangentBundle.map_nhds_eq_nhdsWithin_vadd_balancedProductInducedMomentMap`).
* **Transport to a Hamiltonian space.** Through an equivariant chart `Φ` from a `G`-space `M` onto
  an open subset of `Y` carrying the moment map `μ` of `M` to `μ_Y`, as provided by the local
  normal form
  `TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`, these
  descriptions hold on `M`: on the whole invariant source of `Φ`, `μ` and the stabilizers read in
  weight coordinates
  (`TauCeti.CotangentBundle.apply_eq_add_weightMomentMap_of_balancedProductInducedMomentMap_eq`,
  `TauCeti.CotangentBundle.mem_stabilizer_iff_of_eq_balancedProduct_mk`), and the germ of the
  image of `μ` is that of the local cone
  (`TauCeti.CotangentBundle.map_nhds_eq_nhdsWithin_vadd_of_balancedProductInducedMomentMap_eq`).
  The points sent to the zero section, among them the orbit of `p`, lie in convexity charts of `μ`
  (`TauCeti.CotangentBundle.exists_isConvexChart_of_balancedProductInducedMomentMap_eq`), and
  there the local cone has vertex `μ x`:
  `TauCeti.CotangentBundle.map_nhds_eq_nhdsWithin_apply_vadd_of_balancedProductInducedMomentMap_eq`.
  These need neither compactness of `G` nor of `M`, only the chart.

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `localModelMap_smul_of_isMulCommutative`: the fibre map of the model is invariant under a
  commutative stabilizer.
* `stabilizer_mk_of_isMulCommutative`: the stabilizers of the model are those of the slice.
* `exists_partialDiffeomorph_localModelMap_eq_of_isMulCommutative`: the local normal form of a
  proper Hamiltonian action of a commutative Lie group in adapted coordinates.
* `localModelMap_eq_add_weightMomentMap`: the fibre map in weight coordinates.
* `mem_stabilizer_mk_iff_of_isMulCommutative`: stabilizers of the model.
* `exists_isConvexChart_balancedProductInducedMomentMap`,
  `map_nhds_eq_nhdsWithin_vadd_balancedProductInducedMomentMap`: convexity charts of the model
  along its zero section, and its local cones.
* `apply_eq_add_weightMomentMap_of_balancedProductInducedMomentMap_eq`,
  `mem_stabilizer_iff_of_eq_balancedProduct_mk`,
  `exists_isConvexChart_of_balancedProductInducedMomentMap_eq`,
  `map_nhds_eq_nhdsWithin_vadd_of_balancedProductInducedMomentMap_eq`,
  `map_nhds_eq_nhdsWithin_apply_vadd_of_balancedProductInducedMomentMap_eq`:
  the same on a Hamiltonian space, through an equivariant chart onto the model.

## References

* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* J. Hilgert, K.-H. Neeb and W. Plank, *Symplectic convexity theorems and coadjoint orbits*,
  Compositio Math. 94 (1994), 129–180, Theorem 4.1 (the local cones of a torus moment map, read
  on the local normal form near an orbit).
-/

public section

noncomputable section

open Function MulAction Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The local model of a commutative group -/

section Model

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsMulCommutative G] {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}

omit [IsMulCommutative G] in
/-- **The fibre map of the local model is invariant under a commutative stabilizer.** If `K` is
commutative and acts on `V` by linear symplectomorphisms and trivially on `𝔪*`, then
`f(k • (a, v)) = f(a, v)` for the fibre map `f(a, v) = ν + a ∘ P + μ_V(v) ∘ R`: the quadratic moment
map `μ_V` is coadjoint-equivariant, and the coadjoint action of `K` is trivial. When `G` is
commutative its adjoint action is trivial too, so this is the equivariance
`f(k • z) = f(z) ∘ Ad_{k⁻¹}` required by symplectic induction. -/
theorem localModelMap_smul_of_isMulCommutative [IsMulCommutative K]
    (h𝔪K : ∀ (k : K) (a : StrongDual ℝ 𝔪), k • a = a)
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w) (k : K) (z : StrongDual ℝ 𝔪 × V) :
    localModelMap ωV ν P R (k • z) = localModelMap ωV ν P R z := by
  have hμ := (ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F)) hω).apply_smul k z.2
  rw [Lie.coadjointRepresentation_eq_one, one_apply_eq_self] at hμ
  ext ξ
  simp [h𝔪K, hμ]

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K]
  [FiniteDimensional ℝ V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [TopologicalSpace G] [NormedSpace ℝ V] in
/-- **The stabilizers of the local model of a commutative group.** If `K` acts trivially on `𝔪*`,
the stabilizer in `G` of the class `[g, a, v]` of `G ×_K (𝔪* × V)` is the stabilizer `K_v` of `v`
in the slice representation. -/
theorem stabilizer_mk_of_isMulCommutative (h𝔪K : ∀ (k : K) (a : StrongDual ℝ 𝔪), k • a = a)
    (g : G) (z : StrongDual ℝ 𝔪 × V) :
    stabilizer G (BalancedProduct.mk K (K.toRightTranslation g) z) =
      (stabilizer K z.2).map K.subtype := by
  have hz : stabilizer K z = stabilizer K z.2 := by
    ext k
    simp [mem_stabilizer_iff, Prod.ext_iff, h𝔪K]
  rw [BalancedProduct.stabilizer_mk_toRightTranslation_of_isMulCommutative, hz]

end Model

/-! ### The local normal form of a proper Hamiltonian action of a commutative group -/

section NormalForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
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
  {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}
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

/-- **The local normal form of a proper Hamiltonian action of a commutative Lie group.** Let a
commutative Lie group `G`, such as a torus, act smoothly and properly on `M`, with Hamiltonian
torus data `(σ, μ)` for a closed two-form `σ` nondegenerate at `p`, and let `K = G_p` and
`ν = μ(p)`. Let `𝔤 = 𝔨 ⊕ j(𝔪)`, where `P` is the projection onto `𝔪` with section `j`, let `K` act
trivially on `𝔪*`, and let `e : (𝔪 × 𝔪*) × V ≃ T_p M` carry the canonical form of `𝔪 × 𝔪*` plus
the slice form `ω_V` to `σ_p`, send `(m, 0, 0)` to the orbit direction `(j m)_M(p)` and intertwine
the action of `K` on `V` with its tangent representation at `p`.

Then there is a `G`-equivariant symplectomorphism `Φ` from a `G`-invariant open neighbourhood of
`p` onto an open subset of the local model `G ×_K (𝔪* × V)` with `Φ p = [1, 0, 0]`, such that a
point `x` with `Φ x = [g, a, v]` has moment value `μ(x) = ν + a ∘ P + μ_V(v) ∘ R` and stabilizer
`G_x = K_v`, the stabilizer of `v` in the slice representation. -/
theorem exists_partialDiffeomorph_localModelMap_eq_of_isMulCommutative
    {σ : SmoothTwoForm IM M} {μ : M → Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hμM : σ.HamiltonianTorusData μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ)) (hK : (K : Set G) = stabilizer G p)
    (hj : ∀ m, P (j m) = m)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range j))
    (h𝔪K : ∀ (k : K) (a : StrongDual ℝ 𝔪), k • a = a)
    (e : ((𝔪 × Dual ℝ 𝔪) × V) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 + ωV x.2 y.2)
    (he𝔪 : ∀ m, e ((m, 0), 0) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (heK : ∀ (k : K) (a : Dual ℝ 𝔪) (v : V),
      e ((0, a), k • v) = mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, a), v))) :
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
      ∀ x ∈ Φ.source, ∀ (g : G) (z : StrongDual ℝ 𝔪 × V),
        Φ x = BalancedProduct.mk K (K.toRightTranslation g) z →
          μ x = (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∧
            stabilizer G x = (stabilizer K z.2).map K.subtype := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  -- The general normal form is stated for a splitting `𝔤 = 𝔨 ⊕ j(𝔪) ⊕ 𝔮`; here `𝔮 = 0`, and the
  -- Lie bracket of the commutative group `G` vanishes.
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have hP𝔮 : ∀ q ∈ (⊥ : Submodule ℝ (GroupLieAlgebra I G)), P q = 0 := by
    rintro q hq
    rw [(Submodule.mem_bot ℝ).1 hq]
    -- `P` is defined on the model space `E`, to which `GroupLieAlgebra I G` unfolds, so `map_zero`
    -- matches the zero of the Lie algebra only up to this unfolding.
    exact map_zero P
  have hC' : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod (⊥ : Submodule ℝ (GroupLieAlgebra I G)).subtype)) := by
    rwa [LinearMap.range_coprod, Submodule.range_subtype, sup_bot_eq]
  have hν (ζ ζ' : GroupLieAlgebra I G) : ν (⁅ζ, ζ'⁆ : GroupLieAlgebra I G) = 0 := by
    rw [trivial_lie_zero]
    -- As for `P`, `ν` is defined on `E`, to which `GroupLieAlgebra I G` unfolds.
    exact map_zero ν
  -- The linear normal form with the zero summand `𝔮 = 0` inserted.
  let e' : ((𝔪 × Dual ℝ 𝔪) × ((⊥ : Submodule ℝ (GroupLieAlgebra I G)) × V)) ≃ₗ[ℝ]
      TangentSpace IM p :=
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) LinearEquiv.uniqueProd).trans e
  obtain ⟨Φ, hp, hΦp, -, hΦG, hΦσ, hΦμ⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq (hf := hf) (hfK := hfK)
      (hσK := hσK) (hμ := hμ) (𝔮 := ⊥) hσc hμM.mpullback_smul hμM.toIsEquivariantMomentMap hnd
      hνp hK hj hP𝔮 hC' (fun m ζ ↦ hν (j m) ζ) e'
      (fun x y ↦ by
        simp only [e', LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
          LinearEquiv.refl_apply, LinearEquiv.uniqueProd_apply]
        rw [he, hν, add_zero])
      (fun m ↦ by simpa [e'] using he𝔪 m)
      (fun q ↦ by simp [e', Subsingleton.elim q 0])
      (fun k a v ↦ by simpa [e', h𝔪K] using heK k a v)
  refine ⟨Φ, hp, hΦp, hΦG, hΦσ, fun x hx g z hxz ↦ ⟨?_, ?_⟩⟩
  · rw [← hΦμ x hx, hxz, balancedProductInducedMomentMap_mk_of_isMulCommutative]
  · -- `Φ` is injective on its invariant source and equivariant, so it preserves stabilizers.
    rw [← stabilizer_mk_of_isMulCommutative h𝔪K g z, ← hxz]
    exact (TauCeti.MulAction.stabilizer_eq_of_injOn Φ Φ.injOn (fun g ↦ (hΦG g x hx).1)
      fun g ↦ (hΦG g x hx).2).symm

end NormalForm

open Filter Set
open scoped Pointwise Topology

/-! ### Coordinates on the space of representatives -/

section Coordinates

variable {E 𝔪 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup 𝔪]
  [NormedSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪] {ι : Type*} {P : E →L[ℝ] 𝔪} {j : 𝔪 → E}

/-- The coordinates `(g, a, z) ↦ (g, a ∘ P, z)` of the space of representatives `G × (𝔪* × ℂ^ι)`
of the local model, in which its moment map is the slice model. -/
private noncomputable def representativeChart (G : Type*) [TopologicalSpace G]
    (hj : ∀ m, P (j m) = m) :
    G × (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ≃ₜ
      G × ((ContinuousLinearMap.precomp ℝ P : StrongDual ℝ 𝔪 →L[ℝ] StrongDual ℝ E).range ×
        (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
  -- Elaborated without an expected type: against `≃L[ℝ]` with the submodule's own instances the
  -- unifier does not identify the semiring instances of `ℝ`.
  let e := (LinearEquiv.ofInjective
    (ContinuousLinearMap.precomp ℝ P : StrongDual ℝ 𝔪 →L[ℝ] StrongDual ℝ E).toLinearMap
    (ContinuousLinearMap.injective_precomp_of_denseRange
      (HasRightInverse.surjective ⟨j, hj⟩).denseRange)).toContinuousLinearEquiv
  (Homeomorph.refl G).prodCongr (e.toHomeomorph.prodCongr (Homeomorph.refl _))

private theorem representativeChart_apply {G : Type*} [TopologicalSpace G]
    (hj : ∀ m, P (j m) = m) (x : G × (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) :
    (representativeChart G hj x).1 = x.1 ∧
      ((representativeChart G hj x).2.1 : StrongDual ℝ E) = x.2.1.comp P ∧
      (representativeChart G hj x).2.2 = x.2.2 :=
  ⟨rfl, rfl, rfl⟩

end Coordinates

/-! ### The local model in weight coordinates -/

section Weight

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsMulCommutative G] {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {ι : Type*} [Fintype ι]
  [DistribMulAction K (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [SMulCommClass K ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ∞ K
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)]
  {C : Type*} [FunLike C K Circle] {χ : ι → C}
  {β : ι → StrongDual ℝ (GroupLieAlgebra 𝓘(ℝ, F) K)}
  {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪} {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}

omit [IsMulCommutative G] in
variable (ν P R) in
/-- **The fibre map of the local model in weight coordinates.** Let `K` act on `ℂ^ι` through
characters `χⱼ` with real weights `βⱼ`, `χⱼ (exp ξ) = e^{i βⱼ(ξ)}`. Then the fibre map
`f (a, z) = ν + a ∘ P + μ_V(z) ∘ R` of the local model `G ×_K (𝔪* × ℂ^ι)`, for the standard
symplectic form of `ℂ^ι`, is the slice model `ν + a ∘ P - ½ Σⱼ |zⱼ|² (βⱼ ∘ R)`. -/
theorem localModelMap_eq_add_weightMomentMap
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z)
    (hβ : ∀ i (ξ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ i (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β i ξ))
    (p : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    localModelMap stdSymplecticForm ν P R p =
      ν + p.1.comp P + weightMomentMap (fun i ↦ (β i).comp R) p.2 := by
  ext ξ
  rw [localModelMap_apply, linearActionMomentMap_apply_eq_weightMomentMap_apply hχ hβ]
  exact congrArg (ν ξ + p.1 (P ξ) + ·)
    (DFunLike.congr_fun (weightMomentMap_comp (𝔱 := F) β R p.2) ξ)

variable [DistribMulAction K (StrongDual ℝ 𝔪)]

omit [TopologicalSpace G] [T2Space G]
  [SMulCommClass K ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)] in
/-- **Stabilizers in the local model of a commutative group.** Let `G` be commutative, let `K` act
trivially on `𝔪*` and on `ℂ^ι` through characters `χⱼ`. Then `h ∈ G` fixes `[g, a, z]` exactly
when `h` lies in `K` and `χⱼ(h) = 1` for every coordinate `zⱼ ≠ 0`. -/
theorem mem_stabilizer_mk_iff_of_isMulCommutative (hKa : ∀ (k : K) (a : StrongDual ℝ 𝔪), k • a = a)
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z) (g : G)
    (a : StrongDual ℝ 𝔪) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (h : G) :
    h ∈ stabilizer G (BalancedProduct.mk K (K.toRightTranslation g) (a, z)) ↔
      ∃ k : K, (k : G) = h ∧ ∀ i, (z.1 i ≠ 0 ∨ z.2 i ≠ 0) → χ i k = 1 := by
  rw [BalancedProduct.stabilizer_mk_toRightTranslation_of_isMulCommutative, Subgroup.mem_map]
  refine exists_congr fun k ↦ ?_
  rw [and_comm, mem_stabilizer_iff, Prod.smul_mk, hKa, hχ, Prod.mk.injEq,
    weightRotation_arg_apply_eq_self_iff]
  simp

variable {hfK : ∀ (k : K) (p : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)),
    localModelMap stdSymplecticForm ν P R (k • p) =
      localModelMap stdSymplecticForm ν P R p ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}

/-! ### Through an equivariant chart onto the local model -/

section Chart

variable {M : Type*} [TopologicalSpace M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {Φ : OpenPartialHomeomorph M (BalancedProduct K K.RightTranslation
    (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))}

/-- **The moment map in weight coordinates near an orbit.** Let `Φ` carry the moment map `μ` of a
`G`-space to the moment map of the local model `G ×_K (𝔪* × ℂ^ι)` of a commutative group, with `K`
acting on `ℂ^ι` through characters with real weights `βⱼ`. At a point `x` of the source of `Φ`
with `Φ x = [g, a, z]`, the moment map is `μ x = ν + a ∘ P - ½ Σⱼ |zⱼ|² (βⱼ ∘ R)`. -/
theorem apply_eq_add_weightMomentMap_of_balancedProductInducedMomentMap_eq
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z)
    (hβ : ∀ i (ξ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ i (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β i ξ))
    (hΦμ : ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x) {x : M}
    (hx : x ∈ Φ.source) {g : G} {a : StrongDual ℝ 𝔪} {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hΦx : Φ x = BalancedProduct.mk K (K.toRightTranslation g) (a, z)) :
    μ x = ((ν + a.comp P + weightMomentMap (fun i ↦ (β i).comp R) z : E →L[ℝ] ℝ) :
      E →ₗ[ℝ] ℝ) := by
  rw [← hΦμ x hx, hΦx, balancedProductInducedMomentMap_mk_of_isMulCommutative,
    localModelMap_eq_add_weightMomentMap ν P R hχ hβ]

omit [T2Space G]
  [SMulCommClass K ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)] in
/-- **Stabilizers near an orbit in weight coordinates.** Let `Φ` be a `G`-equivariant chart, with
invariant source, from a `G`-space onto an open subset of the local model `G ×_K (𝔪* × ℂ^ι)` of a
commutative group, with `K` acting trivially on `𝔪*` and on `ℂ^ι` through characters `χⱼ`. At a
point `x` of the source with `Φ x = [g, a, z]`, the stabilizer of `x` consists of the `k ∈ K` with
`χⱼ(k) = 1` for every coordinate `zⱼ ≠ 0`. -/
theorem mem_stabilizer_iff_of_eq_balancedProduct_mk [MulAction G M]
    (hKa : ∀ (k : K) (a : StrongDual ℝ 𝔪), k • a = a)
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z)
    (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) {x : M}
    (hx : x ∈ Φ.source) {g : G} {a : StrongDual ℝ 𝔪} {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hΦx : Φ x = BalancedProduct.mk K (K.toRightTranslation g) (a, z)) (h : G) :
    h ∈ stabilizer G x ↔ ∃ k : K, (k : G) = h ∧ ∀ i, (z.1 i ≠ 0 ∨ z.2 i ≠ 0) → χ i k = 1 := by
  rw [← TauCeti.MulAction.stabilizer_eq_of_injOn Φ Φ.injOn (fun g ↦ (hΦG g x hx).1)
    fun g ↦ (hΦG g x hx).2, hΦx, mem_stabilizer_mk_iff_of_isMulCommutative hKa hχ]

end Chart

variable [FiniteDimensional ℝ 𝔪]

/-- On the space of representatives, read in `representativeChart`, the moment map of the local
model is the slice model `ν + a ∘ P + μ_{β ∘ R}(z)`. -/
private theorem toContinuousLinearMap_balancedProductInducedMomentMap_mk
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z)
    (hβ : ∀ i (ξ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ i (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β i ξ))
    {j : 𝔪 → E} (hj : ∀ m, P (j m) = m)
    (x : G × (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) :
    (LinearMap.toContinuousLinearMap (balancedProductInducedMomentMap G hfK
      (BalancedProduct.mk K (K.toRightTranslation x.1) x.2)) : StrongDual ℝ E) =
      ν + (((representativeChart G hj x).2.1 : StrongDual ℝ E) +
        weightMomentMap (fun i ↦ (β i).comp R) (representativeChart G hj x).2.2) := by
  obtain ⟨-, h₁, h₂⟩ := representativeChart_apply (G := G) hj x
  rw [balancedProductInducedMomentMap_mk_of_isMulCommutative,
    localModelMap_eq_add_weightMomentMap ν P R hχ hβ, h₁, h₂, ← add_assoc,
    LinearMap.toContinuousLinearMap_coe]

variable [ContMDiffSMul 𝓘(ℝ, F)
    𝓘(ℝ, StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ∞
    K (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))]

/-- **The local cone of the local model of a commutative group.** Let `K` act on `ℂ^ι` through
characters with real weights `βⱼ`, and let `j : 𝔪 → 𝔤` satisfy `P ∘ j = id` and `R ∘ j = 0`.
Then the moment map of `G ×_K (𝔪* × ℂ^ι)`, read in `𝔤*`, maps the neighbourhood filter of every
point `[g, a, z]` onto the neighbourhood filter of its value `ν + a ∘ P - ½ Σⱼ |zⱼ|² (βⱼ ∘ R)`
within the local cone `ν + {b ∘ P} + cone{-βⱼ ∘ R}`. -/
theorem map_nhds_eq_nhdsWithin_vadd_balancedProductInducedMomentMap
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z)
    (hβ : ∀ i (ξ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ i (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β i ξ))
    {j : 𝔪 → E} (hj : ∀ m, P (j m) = m) (hRj : ∀ m, R (j m) = 0) (g : G)
    (a : StrongDual ℝ 𝔪) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    map (fun y ↦ (LinearMap.toContinuousLinearMap (balancedProductInducedMomentMap G hfK y) :
        StrongDual ℝ E)) (𝓝 (BalancedProduct.mk K (K.toRightTranslation g) (a, z))) =
      𝓝[ν +ᵥ ((range fun b : StrongDual ℝ 𝔪 ↦ b.comp P) +
          range (weightMomentMap fun i ↦ (β i).comp R))]
        (ν + a.comp P + weightMomentMap (fun i ↦ (β i).comp R) z) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F))
      (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) ∞
  have hπ := BalancedProduct.isOpenQuotientMap_mk_toRightTranslation (K := K)
    (Z := StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
  have hf := fun x (_ : x ∈ (representativeChart G hj).toOpenPartialHomeomorph.source) ↦
    toContinuousLinearMap_balancedProductInducedMomentMap_mk (hfK := hfK) hχ hβ hj x
  have h := map_nhds_eq_nhdsWithin_vadd_add_range_weightMomentMap
    (ContinuousLinearMap.disjoint_range_precomp_span hj (s := range fun i ↦ (β i).comp R)
      (by rintro _ ⟨i, rfl⟩ m; simp [hRj])) hf (x := (g, (a, z))) (mem_univ _)
  obtain ⟨-, h₁, h₂⟩ := representativeChart_apply (G := G) hj (g, (a, z))
  beta_reduce at h
  rw [ContinuousLinearMap.coe_range_precomp, hf _ (mem_univ _), h₁, h₂, ← add_assoc] at h
  rw [← hπ.map_nhds_eq (g, (a, z)), map_map]
  exact h

variable [I.Boundaryless]

/-- **Convexity charts of the local model of a commutative group.** Let `K` act on `ℂ^ι` through
characters with real weights `βⱼ`, and let `j : 𝔪 → 𝔤` satisfy `P ∘ j = id` and `R ∘ j = 0`.
Then every point `[g, a, 0]` of the zero section of `G ×_K (𝔪* × ℂ^ι)` lies in a convexity chart of
the moment map of the model, read in `𝔤*`, inside any given neighbourhood. -/
theorem exists_isConvexChart_balancedProductInducedMomentMap
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z)
    (hβ : ∀ i (ξ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ i (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β i ξ))
    {j : 𝔪 → E} (hj : ∀ m, P (j m) = m) (hRj : ∀ m, R (j m) = 0) (g : G)
    (a : StrongDual ℝ 𝔪)
    {O : Set (BalancedProduct K K.RightTranslation
      (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))}
    (hO : O ∈ 𝓝 (BalancedProduct.mk K (K.toRightTranslation g) (a, 0))) :
    ∃ U ⊆ O, BalancedProduct.mk K (K.toRightTranslation g) (a, 0) ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap
        (balancedProductInducedMomentMap G hfK y) : StrongDual ℝ E)) U := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F))
      (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) ∞
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace H G
  have hπ := BalancedProduct.isOpenQuotientMap_mk_toRightTranslation (K := K)
    (Z := StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
  obtain ⟨O', hO'O, hO'o, hO'⟩ := mem_nhds_iff.1 hO
  -- The chart `(g, a, z) ↦ (g, a ∘ P, z)`, restricted to the representatives of points of `O'`.
  set e := (representativeChart G hj).toOpenPartialHomeomorph.restrOpen _
    (hO'o.preimage hπ.continuous)
  obtain ⟨U, hUe, hxU, hU⟩ := exists_isConvexChart_of_eqOn_add_weightMomentMap (P := G) (e := e)
    (f := (fun y ↦ (LinearMap.toContinuousLinearMap (balancedProductInducedMomentMap G hfK y) :
      StrongDual ℝ E)) ∘ fun x ↦ BalancedProduct.mk K (K.toRightTranslation x.1) x.2)
    (ContinuousLinearMap.disjoint_range_precomp_span hj (s := range fun i ↦ (β i).comp R)
      (by rintro _ ⟨i, rfl⟩ m; simp [hRj]))
    (fun x _ ↦ toContinuousLinearMap_balancedProductInducedMomentMap_mk hχ hβ hj x)
    (x := (g, (a, 0))) ⟨mem_univ _, hO'⟩ rfl
  refine ⟨_ '' U, ?_, mem_image_of_mem _ hxU, hU.image_of_isOpenMap hπ.continuous hπ.isOpenMap⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hO'O (hUe hu).2

/-! ### Convexity through an equivariant chart onto the local model -/

section ChartConvexity

variable {M : Type*} [TopologicalSpace M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {Φ : OpenPartialHomeomorph M (BalancedProduct K K.RightTranslation
    (StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))}

/-- **Convexity charts near an orbit.** Let `Φ` carry the moment map `μ` of a `G`-space to the
moment map of the local model `G ×_K (𝔪* × ℂ^ι)` of a commutative group, with `K` acting on `ℂ^ι`
through characters with real weights `βⱼ`, and let `j : 𝔪 → 𝔤` satisfy `P ∘ j = id` and
`R ∘ j = 0`. Then every point `x` of the source of `Φ` sent to the zero section, such as a point of
the orbit modelled by `Φ`, lies in a convexity chart of `μ`, read in `𝔤*`. -/
theorem exists_isConvexChart_of_balancedProductInducedMomentMap_eq
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z)
    (hβ : ∀ i (ξ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ i (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β i ξ))
    {j : 𝔪 → E} (hj : ∀ m, P (j m) = m) (hRj : ∀ m, R (j m) = 0)
    (hΦμ : ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x) {x : M}
    (hx : x ∈ Φ.source) {g : G} {a : StrongDual ℝ 𝔪}
    (hΦx : Φ x = BalancedProduct.mk K (K.toRightTranslation g) (a, 0)) :
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U := by
  obtain ⟨B, hBt, hxB, hB⟩ := exists_isConvexChart_balancedProductInducedMomentMap (hfK := hfK)
    hχ hβ hj hRj g a (hΦx ▸ Φ.open_target.mem_nhds (Φ.map_source hx))
  exact ⟨Φ.source ∩ Φ ⁻¹' B, ⟨hx, by rwa [mem_preimage, hΦx]⟩,
    hB.source_inter_preimage hBt fun y hy ↦ by rw [comp_apply, hΦμ y hy]⟩

omit [I.Boundaryless] in
/-- **The local cone near an orbit.** Let `Φ` carry the moment map `μ` of a `G`-space to the moment
map of the local model `G ×_K (𝔪* × ℂ^ι)` of a commutative group, with `K` acting on `ℂ^ι` through
characters with real weights `βⱼ`, and let `j : 𝔪 → 𝔤` satisfy `P ∘ j = id` and `R ∘ j = 0`. Then
at every point `x` of the source of `Φ`, `μ`, read in `𝔤*`, maps the neighbourhood filter of `x`
onto the neighbourhood filter of `μ x` within the local cone `ν + {b ∘ P} + cone{-βⱼ ∘ R}`. -/
theorem map_nhds_eq_nhdsWithin_vadd_of_balancedProductInducedMomentMap_eq
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z)
    (hβ : ∀ i (ξ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ i (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β i ξ))
    {j : 𝔪 → E} (hj : ∀ m, P (j m) = m) (hRj : ∀ m, R (j m) = 0)
    (hΦμ : ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x) {x : M}
    (hx : x ∈ Φ.source) :
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[ν +ᵥ ((range fun b : StrongDual ℝ 𝔪 ↦ b.comp P) +
            range (weightMomentMap fun i ↦ (β i).comp R))]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) := by
  obtain ⟨g, ⟨a, z⟩, hΦx⟩ : ∃ (g : G)
      (n : StrongDual ℝ 𝔪 × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)),
      Φ x = BalancedProduct.mk K (K.toRightTranslation g) n :=
    BalancedProduct.induction_on_toRightTranslation (Φ x) fun g n ↦ ⟨g, n, rfl⟩
  have hμx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) =
      ν + a.comp P + weightMomentMap (fun i ↦ (β i).comp R) z := by
    rw [apply_eq_add_weightMomentMap_of_balancedProductInducedMomentMap_eq hχ hβ hΦμ hx hΦx,
      LinearMap.toContinuousLinearMap_coe]
  -- Near `x`, `μ` is the moment map of the model composed with `Φ`.
  have heq : (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) =ᶠ[𝓝 x]
      (fun y ↦ (LinearMap.toContinuousLinearMap (balancedProductInducedMomentMap G hfK y) :
        StrongDual ℝ E)) ∘ Φ :=
    eventually_of_mem (Φ.open_source.mem_nhds hx) fun y hy ↦ by rw [comp_apply, hΦμ y hy]
  rw [map_congr heq, ← map_map, Φ.map_nhds_eq hx, hΦx, hμx,
    map_nhds_eq_nhdsWithin_vadd_balancedProductInducedMomentMap hχ hβ hj hRj]

omit [I.Boundaryless] in
/-- **The local cone at a point of the orbit.** Let `Φ` carry the moment map `μ` of a `G`-space to
the moment map of the local model `G ×_K (𝔪* × ℂ^ι)` of a commutative group, with `K` acting on
`ℂ^ι` through characters with real weights `βⱼ`, and let `j : 𝔪 → 𝔤` satisfy `P ∘ j = id` and
`R ∘ j = 0`. Then at every point `x` of the source of `Φ` sent to the zero section, `μ`, read in
`𝔤*`, maps the neighbourhood filter of `x` onto the neighbourhood filter of `μ x` within the local
cone `μ x + {b ∘ P} + cone{-βⱼ ∘ R}` with vertex `μ x`. -/
theorem map_nhds_eq_nhdsWithin_apply_vadd_of_balancedProductInducedMomentMap_eq
    (hχ : ∀ (k : K) z, k • z = weightRotation (fun i ↦ Complex.arg (χ i k : ℂ)) z)
    (hβ : ∀ i (ξ : GroupLieAlgebra 𝓘(ℝ, F) K),
      χ i (mulInvariantExp (I := 𝓘(ℝ, F)) ξ) = Circle.exp (β i ξ))
    {j : 𝔪 → E} (hj : ∀ m, P (j m) = m) (hRj : ∀ m, R (j m) = 0)
    (hΦμ : ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x) {x : M}
    (hx : x ∈ Φ.source) {g : G} {a : StrongDual ℝ 𝔪}
    (hΦx : Φ x = BalancedProduct.mk K (K.toRightTranslation g) (a, 0)) :
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ
          ((range fun b : StrongDual ℝ 𝔪 ↦ b.comp P) +
            range (weightMomentMap fun i ↦ (β i).comp R))]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) := by
  have hμx : (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) = ν + a.comp P := by
    rw [apply_eq_add_weightMomentMap_of_balancedProductInducedMomentMap_eq hχ hβ hΦμ hx hΦx,
      weightMomentMap_zero, add_zero, LinearMap.toContinuousLinearMap_coe]
  -- Translating by `a ∘ P ∈ {b ∘ P}` does not move `{b ∘ P} + cone{-βⱼ ∘ R}`.
  rw [map_nhds_eq_nhdsWithin_vadd_of_balancedProductInducedMomentMap_eq hχ hβ hj hRj hΦμ hx, hμx,
    add_vadd, ← vadd_add_assoc (a.comp P), ← ContinuousLinearMap.coe_range_precomp,
    vadd_coe_set (⟨a, rfl⟩ : a.comp P ∈
      (ContinuousLinearMap.precomp ℝ P : StrongDual ℝ 𝔪 →L[ℝ] StrongDual ℝ E).range)]

end ChartConvexity

end Weight

end TauCeti.CotangentBundle
