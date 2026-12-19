/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.GroupTheory.GroupAction.Hom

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
  (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_of_isMulCommutative`), so `μ_Y` is
  `G`-invariant.
* **Its image.** The image of `μ_Y` is that of the fibre map
  (`TauCeti.CotangentBundle.range_balancedProductInducedMomentMap_of_isMulCommutative`), the set
  of covectors `c` whose restriction to `𝔨` lies in `ν|_𝔨 + μ_V(V)`
  (`TauCeti.CotangentBundle.range_localModelMap`): the directions annihilating `𝔨` are free,
  through the coordinate `a ∈ 𝔪* ≅ 𝔨°`, and the directions of `𝔨*` are those of the slice moment
  map, a cone for a torus.
* **Its stabilizers.** The stabilizer of `[g, a, v]` is the stabilizer `K_v` of `v` in the slice
  representation (`TauCeti.CotangentBundle.stabilizer_mk_of_isMulCommutative`): conjugation is
  trivial, and `K` fixes the coordinate `a`.

The local normal form then reads as follows
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_apply_eq_localModelMap`). Given a linear normal
form `e : (𝔪 × 𝔪*) × V ≃ T_p M` of `σ_p`, carrying the canonical form of `𝔪 × 𝔪*` plus the slice
form to `σ_p`, sending `(m, 0, 0)` to the orbit direction `(j m)_M(p)` and `K`-equivariant on `V`,
there is a `G`-equivariant symplectomorphism `Φ` from a `G`-invariant open neighbourhood of `p` onto
an open subset of `Y`, with `Φ p = [1, 0, 0]`, such that a point `x` with `Φ x = [g, a, v]` has

`μ(x) = ν + a ∘ P + μ_V(v) ∘ R`  and  `G_x = K_v`.

The general normal form is stated for a splitting `𝔤 = 𝔨 ⊕ j(𝔪) ⊕ 𝔮`, where `𝔮` carries the
Kirillov form of `ν` and the linear normal form must be compatible with `ν ⁅j m, ζ⁆ = 0`; for a
commutative group the coadjoint orbit of `ν` is a point, so `𝔮 = 0` and the bracket condition holds
automatically. Linear normal forms of this shape come from the equivariant linear normal form at
`p` (`exists_equivariant_isSymplectomorphism_cotangent_prod_kirillov_prod_symplecticSlice`, in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`), which produces one for any `K`-invariant
complement `𝔪`, with `V` the symplectic slice as an algebraic representation of `K`.
A compact torus acts properly on every Hausdorff manifold (`TauCeti.properSMul_of_compactSpace`), so
this includes the local model of a compact torus action used in the convexity and classification
theorems for torus actions.

## Main results

All declarations are in the namespace `TauCeti.CotangentBundle`.

* `localModelMap_smul_of_isMulCommutative`: the fibre map of the model is invariant under a
  commutative stabilizer.
* `balancedProductInducedMomentMap_mk_of_isMulCommutative`,
  `balancedProductInducedMomentMap_smul_of_isMulCommutative`: the moment map of the model is the
  fibre map on every class, and is invariant.
* `range_balancedProductInducedMomentMap_of_isMulCommutative`: the image of the moment map of the
  model is that of the fibre map.
* `stabilizer_mk_of_isMulCommutative`: the stabilizers of the model are those of the slice.
* `exists_partialDiffeomorph_apply_eq_localModelMap`: the local normal form of a proper Hamiltonian
  action of a commutative Lie group in adapted coordinates.

## References

* V. Guillemin, S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics*, Mathematical Physics Studies 6, Reidel, 1984, 161–175.
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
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

variable {hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
  localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K] in
/-- **The moment map of the local model of a commutative group** is the fibre map on every class:
`μ_Y [g, a, v] = ν + a ∘ P + μ_V(v) ∘ R`, since the coadjoint action of `G` is trivial. -/
theorem balancedProductInducedMomentMap_mk_of_isMulCommutative (g : G)
    (z : StrongDual ℝ 𝔪 × V) :
    balancedProductInducedMomentMap G hfK (BalancedProduct.mk K (K.toRightTranslation g) z) =
      (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) := by
  rw [balancedProductInducedMomentMap_mk, Lie.coadjointRepresentation_eq_one]
  exact one_apply_eq_self _

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K] in
/-- **The moment map of the local model of a commutative group is invariant**:
`μ_Y (g • y) = μ_Y y`. -/
@[simp]
theorem balancedProductInducedMomentMap_smul_of_isMulCommutative (g : G)
    (y : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) :
    balancedProductInducedMomentMap G hfK (g • y) = balancedProductInducedMomentMap G hfK y := by
  induction y using BalancedProduct.induction_on_toRightTranslation with
  | h g' z =>
    rw [BalancedProduct.smul_mk_toRightTranslation,
      balancedProductInducedMomentMap_mk_of_isMulCommutative,
      balancedProductInducedMomentMap_mk_of_isMulCommutative]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K] in
/-- **The image of the moment map of the local model of a commutative group** is that of the fibre
map: `μ_Y` takes the values `ν + a ∘ P + μ_V(v) ∘ R`, read in `𝔤*`. -/
theorem range_balancedProductInducedMomentMap_of_isMulCommutative :
    Set.range (balancedProductInducedMomentMap G hfK) =
      Set.range fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) := by
  ext c
  constructor
  · rintro ⟨y, rfl⟩
    induction y using BalancedProduct.induction_on_toRightTranslation with
    | h g z => exact ⟨z, (balancedProductInducedMomentMap_mk_of_isMulCommutative g z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, balancedProductInducedMomentMap_mk_of_isMulCommutative 1 z⟩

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
  have hconj : (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
    ext h
    simp [mul_comm' g h]
  have hz : stabilizer K z = stabilizer K z.2 := by
    ext k
    simp [mem_stabilizer_iff, Prod.ext_iff, h𝔪K]
  rw [BalancedProduct.stabilizer_mk_toRightTranslation, hconj, Subgroup.map_id, hz]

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

Then a `G`-equivariant symplectomorphism `Φ` from a `G`-invariant open neighbourhood of `p` onto an
open subset of the local model `G ×_K (𝔪* × V)` sends `p` to `[1, 0, 0]`, and a point `x` with
`Φ x = [g, a, v]` has moment value `μ(x) = ν + a ∘ P + μ_V(v) ∘ R` and stabilizer `G_x = K_v`, the
stabilizer of `v` in the slice representation. -/
theorem exists_partialDiffeomorph_apply_eq_localModelMap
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

end TauCeti.CotangentBundle
