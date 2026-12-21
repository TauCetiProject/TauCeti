/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Level
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Linear
public import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.Algebra.GroupAction.DiagonalOrbits
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.LocallyClosed
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.BalancedProduct.OrbitType
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Stabilizer.DistribMulAction
import TauCeti.GroupTheory.GroupAction.Stabilizer.GroupWithZero
import TauCeti.Topology.Algebra.ConstMulAction.Prod
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.ProperAction.Orbit
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# The frontier condition near an orbit of a proper Hamiltonian action

Let a Lie group `G` act smoothly and properly on a manifold `M`, preserving a closed two-form `σ`
with a coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `p ∈ M` be a point at which `σ` is
nondegenerate, with stabilizer `K = G_p` and momentum value `ν = μ(p)`. Let `O` be the coadjoint
orbit of `ν`, and assume that it is embedded: its orbit map `G ⧸ G_ν → 𝔤*` is a topological
embedding. This holds when `O` is locally closed and `G` is σ-compact, and when `ν` is fixed by
the coadjoint action, `O = {ν}`, for instance `ν = 0`. The preimage `μ⁻¹(O)` is decomposed by orbit
type: the **orbit-type piece** of a point `x₀` of `μ⁻¹(O)` is the set of points `y` of `μ⁻¹(O)`
whose stabilizer `G_y` is conjugate to `G_{x₀}`. The strata of the singular reduced space
`μ⁻¹(O) / G` are the images of these pieces. This file proves the **frontier condition** at the
orbit of `p`: there is a `G`-invariant open neighbourhood `U` of `p` such that, for every point
`x₀` of `μ⁻¹(O)` in `U`, the points of `μ⁻¹(O)` in `U` of the orbit type of `p` lie in the
closure of the orbit-type piece of `x₀`
(`exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding`, in the namespace
`TauCeti.CotangentBundle`).
In particular `p` lies in the closure of every orbit-type piece of `μ⁻¹(O)` meeting `U`.

The proof transports the frontier condition of the linear model
(`SymplecticForm.fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq`,
in the namespace `TauCeti`)
along the Marle–Guillemin–Sternberg normal form
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`). This
is a `G`-equivariant partial diffeomorphism `Φ`, defined on a `G`-invariant open neighbourhood of
`p`, onto an open subset of the local model `Y = G ×_K (𝔪* × V)` built on the symplectic slice
`V`, intertwining `μ` with the momentum map `μ_Y` of the model. It works directly with the normal
form at `p`, rather than through the shifting construction, which reduces `M × O⁻` at `0` and would
need the normal form at a point of the product.

* **The model.** Near the zero section, the model meets `μ_Y⁻¹(O)` along
  `G ×_K ({0} × μ_V⁻¹(0))`, where `μ_V` is the quadratic momentum map of the slice
  (`exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff_of_isEmbedding`,
  in the namespace `TauCeti.CotangentBundle`; this uses that `O` is embedded), and the stabilizer
  of `[g, 0, v]` is `g K_v g⁻¹` (`TauCeti.BalancedProduct.stabilizer_mk_toRightTranslation`). The
  continuous map `w ↦ [g, 0, w]` carries the zero level of `μ_V` into the points where
  `μ_Y = Ad*_g ν`, and the orbit-type piece of `v` into the points with the stabilizer of
  `[g, 0, v]`; it therefore pushes the frontier condition of the linear model forward: for `u`
  fixed by `K` and `v` with `μ_V(v) = 0`, the class `[g, 0, u]` lies in the closure of the points
  `y` with `μ_Y y = Ad*_g ν ∈ O` and the stabilizer of `[g, 0, v]`
  (`mk_mem_closure_setOf_balancedProductInducedMomentMap_eq_and_stabilizer_eq`).
* **Stabilizers.** Since `Φ` is injective on its invariant source and equivariant, it preserves
  stabilizers (`TauCeti.MulAction.stabilizer_eq_of_injOn`). A point `x` of `μ⁻¹(O)` near `p`
  goes to a class `[g, 0, u]`; if `G_x` is conjugate to `K`, then `K_u` is a subgroup of `K`
  conjugate to `K`, hence equal to `K` since `K` is compact, so `u` is fixed by `K`
  (`TauCeti.BalancedProduct.mem_fixedPoints_of_stabilizer_mk_eq_map_conj`).
* **Transport.** The inverse of `Φ` is continuous on the open target of `Φ`, so it carries the
  closure statement of the model back to `M`; this works inside any equivariant chart onto the
  model that carries `μ` to `μ_Y` (`mem_closure_setOf_apply_eq_and_stabilizer_eq_map_conj`).

At a coadjoint-fixed value `μ⁻¹(O)` is the level `μ⁻¹(ν)`, and the normal form describes it near
the whole orbit of `p` (see `TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.Level`).

## At a coadjoint orbit

For a value `ν` that is not fixed by the coadjoint action, the reduced space at `ν` is
`μ⁻¹(O) / G` for the coadjoint orbit `O` of `ν`, and its strata are the images of the orbit-type
pieces of `μ⁻¹(O)`. In the local model the classes `[g, 0, w]` with `μ_V(w) = 0` have moment value
`Ad*_g ν ∈ O`, with no hypothesis on `ν`. So the push-forward above proves the frontier condition
in the model for the preimage of any set `S ⊆ 𝔤*` containing `Ad*_g ν`
(`mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_and_stabilizer_eq`, in the namespace
`TauCeti.CotangentBundle`), and in particular for the preimage of `O`
(`mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_range_orbitMap_and_stabilizer_eq`); the
case `S = {Ad*_g ν}` is the model statement above. The stabilizer and transport
steps above do not depend on the set of moment values considered either; they are stated once, for
the preimage of an arbitrary set `S ⊆ 𝔤*` of moment values
(`TauCeti.CotangentBundle.mem_closure_setOf_apply_mem_and_stabilizer_eq_map_conj`), and give the
frontier condition at the coadjoint-fixed value `ν` for `S = {ν}`. For `S = O` they need, near the
orbit of `p`, a normal form carrying `μ⁻¹(O)` into `G ×_K ({0} × μ_V⁻¹(0))`, which the model
provides when `O` is embedded, as in the proof above.

## The most singular piece, under weaker hypotheses

At a coadjoint-fixed value `ν`, write `S = μ⁻¹(ν)` and
`S_(L) = {x ∈ S | G_(g • x) = L for some g ∈ G}` for its piece of type `(L)`. Near `p` the most
singular piece is the one of type `(K)`, and the frontier condition at that piece is also proved
with fewer hypotheses
(`exists_isOpen_forall_setOf_apply_eq_and_exists_stabilizer_smul_eq_subset_closure`): the
smoothness of the fibre map, the closedness of `K` and the vanishing of `ν` on brackets follow
from the other hypotheses. Here the argument works directly in the model, for an arbitrary point
`[g₀, a₀, v₀]` of the level, rather than through the description of the level.

* At a class `[g, z]` the moment map `μ_Y [g, a, v] = Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` takes the
  value `ν` exactly when the fibre map does
  (`TauCeti.CotangentBundle.balancedProductInducedMomentMap_mk_eq_iff_apply_eq`), and since `K`
  is compact the stabilizer `g K_z g⁻¹` of `[g, z]` is conjugate to `K` exactly when `z` is fixed
  by `K` (`TauCeti.BalancedProduct.exists_stabilizer_smul_eq_iff`). So the piece of type `(K)` of
  the level of the model is `G ×_K ({0} × V^K)`
  (`balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_iff`).
* This piece lies in the closure of every piece of the level of the model
  (`setOf_balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_subset_closure`).
  Let `[g, a, u]` lie in it and `[g₀, a₀, v₀]` on the level. For `t ≠ 0` the classes
  `[g, a + t² a₀, u + t v₀]` lie on the level, because `μ_V(u + t v₀) = t² μ_V(v₀)` for the fixed
  vector `u`, so that the level equation `a₀ ∘ P + μ_V(v₀) ∘ R = 0` of `(a₀, v₀)` scales by `t²`;
  and their stabilizer `g (K_(a₀) ∩ K_(v₀)) g⁻¹` is conjugate to that of `[g₀, a₀, v₀]`, because
  `(a, u)` is fixed and `K` acts linearly. As `t` tends to `0` they tend to `[g, a, u]`. This
  needs `K` to act on `V` by symplectomorphisms, but neither that the restriction of the fibre map
  to `𝔨` be a moment map nor that `P` be onto.
* The statement is carried to `M` inside any equivariant chart onto the model that carries `μ` to
  `μ_Y` (`setOf_mem_source_and_apply_eq_and_exists_stabilizer_smul_eq_subset_closure`).

## Main results

The declarations are in the namespace `TauCeti.CotangentBundle`.

* `mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_and_stabilizer_eq`: the frontier
  condition in the local model, for the preimage of a set of moment values containing `Ad*_g ν`.
* `mk_mem_closure_setOf_balancedProductInducedMomentMap_eq_and_stabilizer_eq`: the frontier
  condition in the local model.
* `mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_range_orbitMap_and_stabilizer_eq`: the
  frontier condition in the local model for the preimage of the coadjoint orbit of `ν`.
* `mem_closure_setOf_apply_eq_and_stabilizer_eq_map_conj`: the frontier condition at the value
  `Ad*_g ν` in `M`, inside an equivariant chart onto the local model that carries `μ` to `μ_Y`.
* `mem_closure_setOf_apply_mem_and_stabilizer_eq_map_conj`: the transport of a frontier condition
  in the local model, for the preimage of any set of moment values, to `M`, through an equivariant
  chart carrying `μ` to `μ_Y`.
* `exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding`: the frontier
  condition near the orbit of `p` in `M`, for `μ⁻¹(O)` with `O` embedded;
  `exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isLocallyClosed`: the same for
  `O` locally closed and `G` σ-compact.
* `exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj`: the frontier condition for the
  level `μ⁻¹(ν)` at a coadjoint-fixed value `ν`.
* `balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_iff`: the piece of type `(K)`
  of the level of the local model is `G ×_K ({0} × V^K)`.
* `setOf_balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_subset_closure`: the
  frontier condition at that piece, in the local model.
* `setOf_mem_source_and_apply_eq_and_exists_stabilizer_smul_eq_subset_closure`: the same in `M`,
  inside an equivariant chart onto the local model that carries `μ` to `μ_Y`.
* `exists_isOpen_forall_setOf_apply_eq_and_exists_stabilizer_smul_eq_subset_closure`: the frontier
  condition at the piece of type `(G_p)` of `μ⁻¹(ν)`, near `p`, through the normal form.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, p. 8 (locally closed coadjoint orbits), Proposition 13, Corollary 14
  and Theorem 15 (the frontier condition for the strata of the reduced space, from the local
  model).
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 5 (the orbit-type strata of the zero level).
-/

public section

noncomputable section

open Function MulAction Topology
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.CotangentBundle

/-! ### The frontier condition in the local model -/

section Model

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  {hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}

/-- **The frontier condition in the local model, for a set of moment values.** Let `K` act on `V`
by linear symplectomorphisms and let `S ⊆ 𝔤*` contain `Ad*_g ν`. For a vector `u` fixed by `K` and
a vector `v` with `μ_V(v) = 0`, the class `[g, 0, u]` lies in the closure of the set of points `y`
of the preimage `μ_Y⁻¹(S)` in the model `G ×_K (𝔪* × V)` whose stabilizer is that of `[g, 0, v]`.
This is the frontier condition of the slice
(`SymplecticForm.fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq`,
in the namespace `TauCeti`) pushed forward along the continuous map `w ↦ [g, 0, w]`, which carries
the zero level of `μ_V` into the points where `μ_Y = Ad*_g ν`. -/
theorem mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_and_stabilizer_eq
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    {u v : V} (hu : u ∈ fixedPoints K V)
    (hv : SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0) (g : G)
    {S : Set (Module.Dual ℝ (GroupLieAlgebra I G))}
    (hS : Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) ∈ S) :
    BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u) ∈
      closure {y | balancedProductInducedMomentMap G hfK y ∈ S ∧
        stabilizer G y = stabilizer G
          (BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v))} := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  -- Push the frontier condition of the slice forward along `w ↦ [g, 0, w]`.
  refine map_mem_closure (f := fun w : V ↦
      BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), w))
    ((BalancedProduct.isOpenQuotientMap_mk_toRightTranslation (K := K)
      (Z := StrongDual ℝ 𝔪 × V)).continuous.comp
      (by fun_prop : Continuous fun w : V ↦ (g, ((0 : StrongDual ℝ 𝔪), w))))
    (ωV.fixedPoints_subset_closure_setOf_linearActionMomentMap_eq_zero_and_stabilizer_eq hω hv hu)
    fun w ⟨hw, hs⟩ ↦ ⟨?_, ?_⟩
  · -- The fibre map takes the value `f (0, w) = ν + μ_V(w) ∘ R = ν`.
    rw [balancedProductInducedMomentMap_mk,
      show localModelMap ωV ν P R ((0 : StrongDual ℝ 𝔪), w) = ν from
        ContinuousLinearMap.ext fun ξ ↦ by simp [hw]]
    exact hS
  · rw [BalancedProduct.stabilizer_mk_toRightTranslation,
      BalancedProduct.stabilizer_mk_toRightTranslation, TauCeti.MulAction.stabilizer_prod,
      TauCeti.MulAction.stabilizer_prod, hs]

/-- **The frontier condition in the local model.** Let `K` act on `V` by linear symplectomorphisms.
For a vector `u` fixed by `K`, a vector `v` with `μ_V(v) = 0` and `g ∈ G`, the class `[g, 0, u]`
lies in the closure of the set of points `y` of the model `G ×_K (𝔪* × V)` with `μ_Y y = Ad*_g ν`
whose stabilizer is that of `[g, 0, v]`. This is the case `S = {Ad*_g ν}` of
`mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_and_stabilizer_eq`, in the namespace
`TauCeti.CotangentBundle`. -/
theorem mk_mem_closure_setOf_balancedProductInducedMomentMap_eq_and_stabilizer_eq
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    {u v : V} (hu : u ∈ fixedPoints K V)
    (hv : SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0) (g : G) :
    BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u) ∈
      closure {y | balancedProductInducedMomentMap G hfK y =
          Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) ∧
        stabilizer G y = stabilizer G
          (BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v))} :=
  mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_and_stabilizer_eq hω hu hv g
    (S := {Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ)}) rfl

/-- **The frontier condition in the local model, at a coadjoint orbit.** Let `K` act on `V` by
linear symplectomorphisms, with `ν` not necessarily fixed by the coadjoint action. For a vector `u`
fixed by `K` and a vector `v` with `μ_V(v) = 0`, the class `[g, 0, u]` lies in the closure of the
set of points `y` of the preimage `μ_Y⁻¹(O)` of the coadjoint orbit `O` of `ν` whose stabilizer is
that of `[g, 0, v]`. -/
theorem mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_range_orbitMap_and_stabilizer_eq
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    {u v : V} (hu : u ∈ fixedPoints K V)
    (hv : SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0) (g : G) :
    BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u) ∈
      closure {y | balancedProductInducedMomentMap G hfK y ∈
          Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) ∧
        stabilizer G y = stabilizer G
          (BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v))} :=
  mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_and_stabilizer_eq hω hu hv g
    ⟨(g : G ⧸ _), Representation.orbitMap_mk _ _ g⟩

variable {M : Type*} [TopologicalSpace M] [MulAction G M]

/-- **The frontier condition in a chart onto the local model.** Let `K` act on `V` by linear
symplectomorphisms, and let `Φ` be an open partial homeomorphism from a `G`-space `M` to
`G ×_K (𝔪* × V)` whose source is `G`-invariant, which is `G`-equivariant there and carries
`μ : M → 𝔤*` to the momentum map `μ_Y` of the model. Let `x₀` and `x` be points of the source with
`Φ x₀ = [g₀, 0, v]`, where `μ_V(v) = 0`, and `Φ x = [g, 0, u]`, where `u` is fixed by `K`. Then `x`
lies in the closure of the points `y` with `μ y = Ad*_g ν` whose stabilizer is conjugate to
`G_{x₀}`: `Φ` preserves stabilizers, and its inverse carries the frontier condition of the model
(`mk_mem_closure_setOf_balancedProductInducedMomentMap_eq_and_stabilizer_eq`) back to `M`. -/
theorem mem_closure_setOf_apply_eq_and_stabilizer_eq_map_conj
    (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (Φ : OpenPartialHomeomorph M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)))
    (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)
    (hΦμ : ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x)
    {x₀ x : M} (hx₀ : x₀ ∈ Φ.source) (hx : x ∈ Φ.source) {g₀ g : G} {u v : V}
    (hu : u ∈ fixedPoints K V) (hv : SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0)
    (hΦx₀ : Φ x₀ = BalancedProduct.mk K (K.toRightTranslation g₀) ((0 : StrongDual ℝ 𝔪), v))
    (hΦx : Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u)) :
    x ∈ closure {y | μ y = Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) ∧
      ∃ h : G, stabilizer G y = (stabilizer G x₀).map (MulAut.conj h).toMonoidHom} := by
  -- `Φ` is injective on its invariant source and equivariant, so it preserves stabilizers.
  have hstab (y : M) (hy : y ∈ Φ.source) : stabilizer G (Φ y) = stabilizer G y :=
    TauCeti.MulAction.stabilizer_eq_of_injOn Φ Φ.injOn (fun g ↦ (hΦG g y hy).1)
      fun g ↦ (hΦG g y hy).2
  -- The frontier condition in the model, at `Φ x = [g, 0, u]`.
  have hcl := mk_mem_closure_setOf_balancedProductInducedMomentMap_eq_and_stabilizer_eq
    (𝔪 := 𝔪) (hfK := hfK) hω hu hv g
  rw [← hΦx] at hcl
  -- The inverse of `Φ` is continuous at `Φ x`, so it carries the closure back to `M`.
  rw [← Φ.left_inv hx]
  refine closure_mono ?_ (mem_closure_image (Φ.continuousAt_symm (Φ.map_source hx))
    (Φ.open_target.inter_closure ⟨Φ.map_source hx, hcl⟩))
  rintro _ ⟨y, ⟨hyt, hyν, hys⟩, rfl⟩
  have hy := Φ.map_target hyt
  refine ⟨(hΦμ _ hy).symm.trans (by rw [Φ.right_inv hyt]; exact hyν), g * g₀⁻¹, ?_⟩
  -- `[g, 0, v] = (g g₀⁻¹) • [g₀, 0, v]`, and `[g₀, 0, v] = Φ x₀`.
  rw [← hstab _ hy, Φ.right_inv hyt, hys, ← hstab x₀ hx₀, hΦx₀,
    ← stabilizer_smul_eq_stabilizer_map_conj, BalancedProduct.smul_mk_toRightTranslation,
    inv_mul_cancel_right]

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

omit [I.Boundaryless] [IsClosed (K : Set G)] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [FiniteDimensional ℝ 𝔪] [FiniteDimensional ℝ V]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)] in
/-- **Transporting a frontier condition from the local model.** Let `S ⊆ 𝔤*` be a set of covectors,
for instance a value `{ν}` fixed by the coadjoint action or a coadjoint orbit `O`, such that the
frontier condition holds in the local model `Y = G ×_K (𝔪* × V)` for the preimage of `S`: for `u`
fixed by `K` and `v` with `μ_V(v) = 0`, the class `[g, 0, u]` lies in the closure of the points of
`μ_Y⁻¹(S)` with the stabilizer of `[g, 0, v]`. Let `Φ` be a `G`-equivariant partial homeomorphism
from `M` to `Y` carrying `μ` to `μ_Y` on its source, and `K = G_p`, with `G` acting properly. If
`Φ x₀ = [g₀, 0, v]` with `μ_V(v) = 0`, `Φ x = [g, 0, u]` and `G_x` is conjugate to `G_p`, then `x`
lies in the closure of the points `y` of `μ⁻¹(S)` with `G_y` conjugate to `G_{x₀}`.

For `S = {ν}` with `ν` fixed by the coadjoint action, the hypothesis on the model is
`mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_and_stabilizer_eq`, and for the
coadjoint orbit `O` of `ν` it is
`mk_mem_closure_setOf_balancedProductInducedMomentMap_mem_range_orbitMap_and_stabilizer_eq`, in
the namespace `TauCeti.CotangentBundle`. -/
theorem mem_closure_setOf_apply_mem_and_stabilizer_eq_map_conj
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {S : Set (Module.Dual ℝ (GroupLieAlgebra I G))}
    (Φ : OpenPartialHomeomorph M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)))
    (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)
    (hΦμ : ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x)
    (hK : (K : Set G) = stabilizer G p)
    (hcl : ∀ (g : G) (u v : V), u ∈ fixedPoints K V →
      SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0 →
      BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u) ∈
        closure {y | balancedProductInducedMomentMap G hfK y ∈ S ∧ stabilizer G y = stabilizer G
          (BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), v))})
    {x₀ x : M} (hx₀ : x₀ ∈ Φ.source) (hx : x ∈ Φ.source) {g₀ g : G} {v u : V}
    (hv : SymplecticForm.linearActionMomentMap 𝓘(ℝ, F) K ωV v = 0)
    (hΦx₀ : Φ x₀ = BalancedProduct.mk K (K.toRightTranslation g₀) ((0 : StrongDual ℝ 𝔪), v))
    (hΦx : Φ x = BalancedProduct.mk K (K.toRightTranslation g) ((0 : StrongDual ℝ 𝔪), u))
    (hconj : ∃ h : G, stabilizer G x = (stabilizer G p).map (MulAut.conj h).toMonoidHom) :
    x ∈ closure {y | μ y ∈ S ∧
      ∃ g : G, stabilizer G y = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} := by
  obtain ⟨h, hh⟩ := hconj
  -- `Φ` is injective on its invariant source and equivariant, so it preserves stabilizers.
  have hstab (x : M) (hx : x ∈ Φ.source) : stabilizer G (Φ x) = stabilizer G x :=
    TauCeti.MulAction.stabilizer_eq_of_injOn Φ Φ.injOn (fun g ↦ (hΦG g x hx).1)
      fun g ↦ (hΦG g x hx).2
  have hpK : stabilizer G p = K := SetLike.coe_injective hK.symm
  -- The vector `u` is fixed by `K`, since `G_{[g, 0, u]} = G_x` is conjugate to `K`.
  have hu : u ∈ fixedPoints K V := by
    have h0 := BalancedProduct.mem_fixedPoints_of_stabilizer_mk_eq_map_conj (I := I)
      (hK ▸ ProperSMul.isCompact_stabilizer p) (g := g) (h := h)
      (by rw [← hΦx, hstab x hx, hh, ← hpK])
    exact mem_fixedPoints.2 fun k ↦ congrArg Prod.snd (mem_fixedPoints.1 h0 k)
  -- The frontier condition in the model, at `Φ x = [g, 0, u]`.
  have hcl := hcl g u v hu hv
  rw [← hΦx] at hcl
  have hT : Φ x ∈ Φ.target := Φ.map_source hx
  -- The inverse of `Φ` is continuous at `Φ x`, so it carries the closure back to `M`.
  have hcl' := (Φ.continuousAt_symm hT).continuousWithinAt.mem_closure_image
    (Φ.open_target.inter_closure ⟨hT, hcl⟩)
  rw [Φ.left_inv hx] at hcl'
  refine closure_mono ?_ hcl'
  rintro _ ⟨y, ⟨hyT, hyS, hys⟩, rfl⟩
  have hz : Φ.symm y ∈ Φ.source := Φ.map_target hyT
  have hΦz : Φ (Φ.symm y) = y := Φ.right_inv hyT
  refine ⟨by rw [← hΦμ _ hz, hΦz]; exact hyS, g * g₀⁻¹, ?_⟩
  -- `[g, 0, v] = (g g₀⁻¹) • [g₀, 0, v]`, and `[g₀, 0, v] = Φ x₀`.
  rw [← hstab _ hz, hΦz, hys, ← hstab x₀ hx₀, hΦx₀, ← stabilizer_smul_eq_stabilizer_map_conj,
    BalancedProduct.smul_mk_toRightTranslation, inv_mul_cancel_right]

include hf hfK hσK hμ in
/-- **The frontier condition near an orbit of a proper Hamiltonian action, at a value in an
embedded coadjoint orbit.** Under the hypotheses of the Marle–Guillemin–Sternberg normal form at
`p` (`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), let
`O` be the coadjoint orbit of the momentum value `ν = μ(p)`, and let its orbit map
`[g] ↦ Ad*_g ν`, read in a basis `b` of `𝔤`, be a topological embedding. Then `p` has a
`G`-invariant open neighbourhood `U` such that, for points `x₀` and `x` of `μ⁻¹(O)` in `U` with
`G_x` conjugate to `G_p`, the point `x` lies in the closure of the orbit-type piece of `x₀`, the
points `y` of `μ⁻¹(O)` with `G_y` conjugate to `G_{x₀}`. For `x = p` this says that `p` lies in
the closure of every orbit-type piece of `μ⁻¹(O)` meeting `U`. -/
theorem exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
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
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v))))
    {κ : Type*} (b : Module.Basis κ ℝ (GroupLieAlgebra I G))
    (hO : IsEmbedding fun o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer
        (ν : E →ₗ[ℝ] ℝ) ↦
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ) o (b i)) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      ∀ x₀ ∈ U, μ x₀ ∈ Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) →
        ∀ x ∈ U, μ x ∈ Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) →
        (∃ g : G, stabilizer G x = (stabilizer G p).map (MulAut.conj g).toMonoidHom) →
        x ∈ closure {y | μ y ∈ Set.range
            ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) ∧
          ∃ g : G, stabilizer G y = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} := by
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  obtain ⟨Φ, hp, hΦp, -, hΦG, -, hΦμ⟩ :=
    exists_partialDiffeomorph_balancedProductInducedMomentMap_eq (hf := hf) (hfK := hfK)
      (hσK := hσK) (hμ := hμ) hσc hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  have hω (k : K) : ∀ u w : V, ωV (k • u) (k • w) = ωV u w :=
    (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
  -- Near the zero section, on an invariant open set `T`, the model meets the preimage of `O`
  -- along `G ×_K ({0} × μ_V⁻¹(0))`; take `U = Φ⁻¹(T)`.
  obtain ⟨T, hTo, hT1, hTG, hTO⟩ :=
    exists_isOpen_forall_balancedProductInducedMomentMap_mem_range_orbitMap_iff_of_isEmbedding hμ b
      hO hω hj hjν
  refine ⟨Φ.source ∩ Φ ⁻¹' T,
    Φ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Φ.open_source hTo,
    ⟨hp, by rw [Set.mem_preimage, hΦp]; exact hT1⟩,
    fun g x ⟨hx, hxT⟩ ↦
      ⟨(hΦG g x hx).1, by rw [Set.mem_preimage, (hΦG g x hx).2]; exact hTG g _ hxT⟩,
    fun x₀ ⟨hx₀, hx₀T⟩ hx₀O x ⟨hx, hxT⟩ hxO ⟨h, hh⟩ ↦ ?_⟩
  obtain ⟨g₀, v, hv, hΦx₀⟩ := (hTO _ hx₀T).1 (by rw [hΦμ x₀ hx₀]; exact hx₀O)
  obtain ⟨g, u, -, hΦx⟩ := (hTO _ hxT).1 (by rw [hΦμ x hx]; exact hxO)
  -- The vector `u` is fixed by `K`, since `G_{[g, 0, u]} = G_x` is conjugate to `K`, as `Φ` is
  -- injective on its invariant source and equivariant.
  have hu : u ∈ fixedPoints K V := by
    have hstab : stabilizer G (Φ x) = stabilizer G x :=
      TauCeti.MulAction.stabilizer_eq_of_injOn Φ Φ.injOn (fun g ↦ (hΦG g x hx).1)
        fun g ↦ (hΦG g x hx).2
    have h0 := BalancedProduct.mem_fixedPoints_of_stabilizer_mk_eq_map_conj (I := I)
      (hK ▸ ProperSMul.isCompact_stabilizer p) (g := g) (h := h)
      (by rw [← hΦx, hstab, hh, ← SetLike.coe_injective hK.symm])
    exact mem_fixedPoints.2 fun k ↦ congrArg Prod.snd (mem_fixedPoints.1 h0 k)
  -- The frontier condition in the chart `Φ`; the value `Ad*_g ν` lies on `O`.
  refine closure_mono ?_ (mem_closure_setOf_apply_eq_and_stabilizer_eq_map_conj hω
    Φ.toOpenPartialHomeomorph hΦG hΦμ hx₀ hx hu hv hΦx₀ hΦx)
  rintro y ⟨hy, hys⟩
  exact ⟨⟨(g : G ⧸ _), (Representation.orbitMap_mk _ _ g).trans hy.symm⟩, hys⟩

include hf hfK hσK hμ in
/-- **The frontier condition near an orbit of a proper Hamiltonian action, at a value in a locally
closed coadjoint orbit.** For a σ-compact group `G`, the conclusion of
`exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding` holds when the
coadjoint orbit `O` of the momentum value `ν = μ(p)`, read in a basis `b` of `𝔤`, is locally
closed: its orbit map is then a topological embedding
(`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff`). -/
theorem exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isLocallyClosed
    [SigmaCompactSpace G]
    {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσc : σ.IsClosed)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hnd : (σ.bilinFormAt p).Nondegenerate)
    (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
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
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v))))
    {κ : Type*} (b : Module.Basis κ ℝ (GroupLieAlgebra I G))
    (hO : IsLocallyClosed (Set.range fun o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer
        (ν : E →ₗ[ℝ] ℝ) ↦
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ) o (b i))) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      ∀ x₀ ∈ U, μ x₀ ∈ Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) →
        ∀ x ∈ U, μ x ∈ Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) →
        (∃ g : G, stabilizer G x = (stabilizer G p).map (MulAut.conj g).toMonoidHom) →
        x ∈ closure {y | μ y ∈ Set.range
            ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) ∧
          ∃ g : G, stabilizer G y = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} := by
  classical
  have : Fintype κ := @Fintype.ofFinite κ (Module.Finite.finite_basis b)
  -- Read `𝔤*` with its module topology, through the coordinates `λ ↦ (λ (b i))ᵢ`.
  let _ : TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  let c := ModuleTopology.equivFunHomeomorph b.dualBasis
  have hc : (fun o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer (ν : E →ₗ[ℝ] ℝ) ↦
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ) o (b i)) =
        c ∘ (Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ) :=
    funext fun o ↦ funext fun i ↦ by simp [c, ModuleTopology.equivFunHomeomorph_apply]
  rw [hc] at hO
  exact exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding hf hfK hσK hμ
    hσc hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK b
    (hc ▸ (Module.Dual.isEmbedding_homeomorph_comp_orbitMap_coadjointRepresentation_iff c _).2 hO)

include hf hfK hσK hμ in
/-- **The frontier condition near an orbit of a proper Hamiltonian action, at a coadjoint-fixed
value.** Under the hypotheses of the Marle–Guillemin–Sternberg normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), let the
momentum value `ν = μ(p)` be fixed by the coadjoint action of `G`. Then `p` has a `G`-invariant
open neighbourhood `U` such that, for points `x₀` and `x` of the level `μ⁻¹(ν)` in `U` with `G_x`
conjugate to `G_p`, the point `x` lies in the closure of the orbit-type piece of `x₀`, the points
`y` of the level with `G_y` conjugate to `G_{x₀}`. This is the case `O = {ν}` of
`exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding`. -/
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
  -- The coadjoint orbit of `ν` is the point `ν`, and its orbit map is trivially an embedding.
  have hO (α : Module.Dual ℝ (GroupLieAlgebra I G)) :
      α ∈ Set.range ((Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ)) ↔
        α = (ν : E →ₗ[ℝ] ℝ) := by
    refine ⟨fun ⟨o, ho⟩ ↦ ?_, fun h ↦
      ⟨((1 : G) : G ⧸ _), (Representation.orbitMap_mk _ _ 1).trans ((hν 1).trans h.symm)⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective o
    exact ho.symm.trans ((Representation.orbitMap_mk _ _ g).trans (hν g))
  have : Subsingleton (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer (ν : E →ₗ[ℝ] ℝ)) :=
    Module.Dual.subsingleton_quotient_stabilizer_coadjointRepresentation_of_mem_invariants
      ((Representation.mem_invariants _ _).2 hν)
  obtain ⟨U, hU, hpU, hUG, hUcl⟩ :=
    exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding hf hfK hσK hμ
      hσc hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
      (Module.finBasis ℝ (GroupLieAlgebra I G)) (.of_subsingleton _)
  refine ⟨U, hU, hpU, hUG, fun x₀ hx₀ hx₀ν x hx hxν hxp ↦ ?_⟩
  simpa only [hO] using hUcl x₀ hx₀ ((hO _).2 hx₀ν) x hx ((hO _).2 hxν) hxp

end Manifold

/-! ### The most singular piece of the level -/

section MostSingular

open Set Filter
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F K]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  {hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹}

/-! ### The local model -/

omit [FiniteDimensional ℝ V] in
/-- **The most singular piece of the level of the local model.** Let `K` be a compact subgroup of
`G`, let `P` be onto and let `ν` be fixed by the coadjoint action of `G`. Then the points of the
level `ν` of the momentum map `[g, a, v] ↦ Ad*_g (ν + a ∘ P + μ_V(v) ∘ R)` of `G ×_K (𝔪* × V)`
whose stabilizer is conjugate to `K` are the classes `[g, 0, u]` with `u` fixed by `K`. -/
theorem balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_iff
    (hP : Surjective P)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : IsCompact (K : Set G)) (y : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)) :
    (balancedProductInducedMomentMap G hfK y = (ν : E →ₗ[ℝ] ℝ) ∧
        ∃ h : G, stabilizer G (h • y) = K) ↔
      ∃ (g : G) (u : V), u ∈ fixedPoints K V ∧
        y = BalancedProduct.mk K (K.toRightTranslation g) (0, u) := by
  rw [and_comm, BalancedProduct.exists_stabilizer_smul_eq_iff (I := I) hK]
  constructor
  · rintro ⟨⟨g, z, hz, rfl⟩, hy⟩
    -- `z = (a, u)` is fixed by `K`, so `μ_V(u) = 0`, and the level reads `a ∘ P = 0`: `a = 0`.
    have hu : z.2 ∈ fixedPoints K V := fun k ↦ by simpa using congrArg Prod.snd (hz k)
    rw [balancedProductInducedMomentMap_mk_eq_iff_apply_eq g (hν g)] at hy
    have ha : z.1 = 0 := by
      ext m
      obtain ⟨ξ, rfl⟩ := hP m
      simpa [ωV.linearActionMomentMap_eq_zero_of_mem_fixedPoints (I := 𝓘(ℝ, F)) hu] using
        DFunLike.congr_fun hy ξ
    exact ⟨g, z.2, hu, by rw [← ha]⟩
  · rintro ⟨g, u, hu, rfl⟩
    refine ⟨⟨g, (0, u), fun k ↦ by rw [Prod.smul_mk, smul_zero, hu k], rfl⟩, ?_⟩
    rw [balancedProductInducedMomentMap_mk_eq_iff_apply_eq g (hν g)]
    ext ξ
    simp [ωV.linearActionMomentMap_eq_zero_of_mem_fixedPoints (I := 𝓘(ℝ, F)) hu]

/-- **The frontier condition at the most singular piece of the level of the local model.** Let `K`
be a compact subgroup of `G`, acting on `V` by linear symplectomorphisms, and let `ν` be fixed by
the coadjoint action of `G`. Then the points of the level `ν` of the momentum map of
`G ×_K (𝔪* × V)` whose stabilizer is conjugate to `K` lie in the closure of every orbit-type piece
of that level: of the points of the level whose stabilizer is conjugate to that of a given point
`y₀` of the level. -/
theorem setOf_balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_subset_closure
    [SMulCommClass K ℝ (StrongDual ℝ 𝔪)] (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : IsCompact (K : Set G)) {y₀ : BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)}
    (hy₀ : balancedProductInducedMomentMap G hfK y₀ = (ν : E →ₗ[ℝ] ℝ)) :
    {y | balancedProductInducedMomentMap G hfK y = (ν : E →ₗ[ℝ] ℝ) ∧
        ∃ h : G, stabilizer G (h • y) = K} ⊆
      closure {y | balancedProductInducedMomentMap G hfK y = (ν : E →ₗ[ℝ] ℝ) ∧
        ∃ h : G, stabilizer G (h • y) = stabilizer G y₀} := by
  rintro y ⟨hy, hyK⟩
  obtain ⟨g, z, hz, rfl⟩ := (BalancedProduct.exists_stabilizer_smul_eq_iff (I := I) hK y).1 hyK
  induction y₀ using BalancedProduct.induction_on_toRightTranslation with
  | h g₀ z₀ =>
  obtain ⟨a₀, v₀⟩ := z₀
  rw [balancedProductInducedMomentMap_mk_eq_iff_apply_eq g (hν g)] at hy
  rw [balancedProductInducedMomentMap_mk_eq_iff_apply_eq g₀ (hν g₀)] at hy₀
  have hu : z.2 ∈ fixedPoints K V := fun k ↦ by simpa using congrArg Prod.snd (hz k)
  -- The classes `[g, z + (t² a₀, t v₀)]` tend to `[g, z]` as `t → 0`.
  set c : ℝ → StrongDual ℝ 𝔪 × V := fun t ↦ z + ((t ^ 2) • a₀, t • v₀)
  have hlim : Tendsto (fun t ↦ BalancedProduct.mk K (K.toRightTranslation g) (c t)) (𝓝[≠] 0)
      (𝓝 (BalancedProduct.mk K (K.toRightTranslation g) z)) := by
    have hc : Continuous fun t ↦ BalancedProduct.mk K (K.toRightTranslation g) (c t) :=
      continuous_quotient_mk'.comp (by fun_prop)
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa [c, Prod.mk_zero_zero] using hc.tendsto 0
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦
    ⟨(balancedProductInducedMomentMap_mk_eq_iff_apply_eq g (hν g) _).2 ?_, g₀ * g⁻¹, ?_⟩)
  · -- `μ_V(u + t v₀) = t² μ_V(v₀)` for the fixed `u = z.2`, so the level equation of `(a₀, v₀)`
    -- scales by `t²`.
    have hμu := ωV.linearActionMomentMap_eq_zero_of_mem_fixedPoints (I := 𝓘(ℝ, F)) hu
    ext ξ
    have h₀ := DFunLike.congr_fun hy₀ ξ
    have h₁ := DFunLike.congr_fun hy ξ
    simp only [c, localModelMap_apply, Prod.fst_add, Prod.snd_add,
      ωV.linearActionMomentMap_add_smul_of_mem_fixedPoints (I := 𝓘(ℝ, F)) hω hu, hμu,
      SymplecticForm.linearActionMomentMap_apply, LinearMap.zero_apply, LinearMap.smul_apply,
      add_apply, smul_apply, smul_eq_mul, add_zero, add_eq_left] at h₀ h₁ ⊢
    linear_combination h₁ + t ^ 2 * h₀
  · -- `K_(z + (t² a₀, t v₀)) = K_(t² a₀) ∩ K_(t v₀) = K_(a₀) ∩ K_(v₀)`, as `z` is fixed.
    have ht₀ : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    have hc : stabilizer K (c t) = stabilizer K (a₀, v₀) := by
      simp only [c, stabilizer_add_eq_right_of_mem_fixedPoints hz,
        TauCeti.MulAction.stabilizer_prod, stabilizer_smul_eq_right₀ ht₀,
        stabilizer_smul_eq_right₀ (pow_ne_zero 2 ht₀)]
    simp only [BalancedProduct.smul_mk_toRightTranslation, inv_mul_cancel_right,
      BalancedProduct.stabilizer_mk_toRightTranslation, MulEquiv.toMonoidHom_eq_coe, hc]

/-! ### Through a chart onto the local model -/

section Chart

variable {M : Type*} [TopologicalSpace M] [MulAction G M]

/-- **The frontier condition in a chart onto the local model.** Let `K` be a compact subgroup of
`G`, acting on `V` by linear symplectomorphisms, and let `ν` be fixed by the coadjoint action of
`G`. Let `Φ` be an open partial homeomorphism from a `G`-space `M` to `G ×_K (𝔪* × V)` whose source
is `G`-invariant, which is `G`-equivariant there and carries `μ : M → 𝔤*` to the momentum map
`μ_Y` of the model. Then the points of the source on the level `μ⁻¹(ν)` whose stabilizer is
conjugate to `K` lie in the closure of every orbit-type piece of `μ⁻¹(ν)` through a point `x` of
the source: of the points of the level whose stabilizer is conjugate to `G_x`. -/
theorem setOf_mem_source_and_apply_eq_and_exists_stabilizer_smul_eq_subset_closure
    [SMulCommClass K ℝ (StrongDual ℝ 𝔪)] (hω : ∀ (k : K) (u w : V), ωV (k • u) (k • w) = ωV u w)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (ν : E →ₗ[ℝ] ℝ) = (ν : E →ₗ[ℝ] ℝ))
    (hK : IsCompact (K : Set G)) {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
    (Φ : OpenPartialHomeomorph M (BalancedProduct K K.RightTranslation (StrongDual ℝ 𝔪 × V)))
    (hΦG : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x)
    (hΦμ : ∀ x ∈ Φ.source, balancedProductInducedMomentMap G hfK (Φ x) = μ x)
    {x : M} (hx : x ∈ Φ.source) (hμx : μ x = (ν : E →ₗ[ℝ] ℝ)) :
    {y | y ∈ Φ.source ∧ μ y = (ν : E →ₗ[ℝ] ℝ) ∧ ∃ g : G, stabilizer G (g • y) = K} ⊆
      closure {z | μ z = (ν : E →ₗ[ℝ] ℝ) ∧ ∃ g : G, stabilizer G (g • z) = stabilizer G x} := by
  -- `Φ` is equivariant and injective on its invariant source, so it preserves stabilizers.
  have hstab (y : M) (hy : y ∈ Φ.source) (g : G) :
      stabilizer G (g • Φ y) = stabilizer G (g • y) := by
    obtain ⟨hgy, hΦgy⟩ := hΦG g y hy
    rw [← hΦgy]
    ext h
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← (hΦG h _ hgy).2]
    exact Φ.injOn.eq_iff (hΦG h _ hgy).1 hgy
  rintro y ⟨hyU, hμy, g, hg⟩
  -- `Φ y` lies in the most singular piece of the level of the model, so in the closure of the
  -- piece of `Φ x`.
  have hΦy := setOf_balancedProductInducedMomentMap_eq_and_exists_stabilizer_smul_eq_subset_closure
    hω hν hK (y₀ := Φ x) ((hΦμ x hx).trans hμx)
    ⟨(hΦμ y hyU).trans hμy, g, by rw [hstab y hyU, hg]⟩
  -- The inverse of `Φ` is continuous on the open target and carries that piece, near `Φ y`, into
  -- the piece of `x`.
  rw [← Φ.left_inv hyU]
  refine closure_mono ?_ (mem_closure_image (Φ.continuousAt_symm (Φ.map_source hyU))
    (Φ.open_target.inter_closure ⟨Φ.map_source hyU, hΦy⟩))
  rintro _ ⟨z, ⟨hzt, hμz, h, hh⟩, rfl⟩
  have hzs := Φ.map_target hzt
  refine ⟨(hΦμ _ hzs).symm.trans (by rw [Φ.right_inv hzt]; exact hμz), h, ?_⟩
  rw [← hstab _ hzs, Φ.right_inv hzt, hh]
  simpa using hstab x hx 1

end Chart

/-! ### Near a point of a proper Hamiltonian space -/

variable [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K] [I.Boundaryless]
  [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] [FiniteDimensional ℝ 𝔪]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap}
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}
  {hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV}

variable (hfK hσK hμ) in
include hfK hσK hμ in
/-- **The frontier condition near a point, at its orbit type.** Let `p` be a point as in the local
normal form `TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`,
for a proper action, with momentum value `ν = μ(p)` fixed by the coadjoint action of `G`. Then `p`
has a `G`-invariant open neighbourhood `U` such that the points of `U` on the level `μ⁻¹(ν)` whose
stabilizer is conjugate to `G_p` lie in the closure of every orbit-type piece of `μ⁻¹(ν)` through
a point `x ∈ U`: of the points of the level whose stabilizer is conjugate to `G_x`. -/
theorem exists_isOpen_forall_setOf_apply_eq_and_exists_stabilizer_smul_eq_subset_closure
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
    (e : ((𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
      ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) + ωV x.2.2 y.2.2)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    (heK : ∀ (k : K) (a : StrongDual ℝ 𝔪) (v : V),
      e ((0, ((k • a : StrongDual ℝ 𝔪) : 𝔪 →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v)))) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      ∀ x ∈ U, μ x = (ν : E →ₗ[ℝ] ℝ) →
        {y | y ∈ U ∧ μ y = (ν : E →ₗ[ℝ] ℝ) ∧ ∃ g : G, stabilizer G (g • y) = stabilizer G p} ⊆
          closure {z | μ z = (ν : E →ₗ[ℝ] ℝ) ∧ ∃ g : G, stabilizer G (g • z) = stabilizer G x} := by
  -- `K` is compact as the stabilizer of a proper action, hence closed.
  have hKc : IsCompact (K : Set G) := hK ▸ ProperSMul.isCompact_stabilizer p
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsClosed (K : Set G) := hKc.isClosed
  let _ := BalancedProduct.rightTranslationChartedSpace K (StrongDual ℝ 𝔪 × V) I
    𝓘(ℝ, StrongDual ℝ 𝔪 × V) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := StrongDual ℝ 𝔪 × V)
    (I := I) (IZ := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) (F := F)
  -- `ν` is fixed by `Ad*`, so it vanishes on brackets.
  have hjν (m : 𝔪) (ζ : GroupLieAlgebra I G) : ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0 :=
    apply_lie_eq_zero_of_lieAnnihilator_eq_top
      (Module.Dual.lieAnnihilator_eq_top_of_mem_invariants hν) (j m) ζ
  obtain ⟨Φ, hp, -, -, hΦG, -, hΦμ⟩ := exists_partialDiffeomorph_balancedProductInducedMomentMap_eq
    (hf := (contDiff_localModelMap ωV ν P R).contMDiff) (hfK := hfK) (hσK := hσK) (hμ := hμ) hσc
    hσ hμM hnd hνp hK hj hP𝔮 hC hjν e he he𝔪 he𝔮 heK
  -- `K` acts continuously on `𝔪*`, as on the first factor of `𝔪* × V`, hence `ℝ`-linearly.
  have : ContinuousSMul K (StrongDual ℝ 𝔪 × V) :=
    ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, StrongDual ℝ 𝔪 × V)) ∞
  have : ContinuousConstSMul K (StrongDual ℝ 𝔪) := continuousConstSMul_of_prod_fst (Y := V)
  have := ContinuousConstSMul.smulCommClass_real K (StrongDual ℝ 𝔪)
  -- `K` acts on `V` by symplectomorphisms since it preserves the fibre form.
  refine ⟨Φ.source, Φ.open_source, hp, fun g x hx ↦ (hΦG g x hx).1, fun x hx hμx ↦ ?_⟩
  rw [← SetLike.coe_injective hK]
  exact setOf_mem_source_and_apply_eq_and_exists_stabilizer_smul_eq_subset_closure
    (fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)) hν hKc
    Φ.toOpenPartialHomeomorph hΦG hΦμ hx hμx

end MostSingular

end TauCeti.CotangentBundle
