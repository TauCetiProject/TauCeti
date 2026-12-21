/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.SymplecticSlice
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Frontier
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.LocallyClosed
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Connected.Clopen

/-!
# The frontier condition for the orbit-type pieces of a level

Let a Lie group `G` act smoothly and properly on a finite-dimensional manifold `M`,
preserving a closed nondegenerate two-form `σ`, with coadjoint-equivariant moment map
`μ : M → 𝔤*`, and let `O ⊆ 𝔤*` be a coadjoint orbit. The preimage `μ⁻¹(O)` is decomposed by orbit
type: the **orbit-type piece** of a point `x₀` is the set

`P(x₀) = {y ∈ μ⁻¹(O) | G_y is conjugate to G_{x₀}}`.

The strata of the singular reduced space `μ⁻¹(O) / G` are built from the images of these pieces
and their connected components. This file proves, on all of `M`, the frontier condition between
the connected components of the pieces and the pieces themselves: if a connected component `S` of
the piece of a point `y` meets the closure of the piece `P(x₀)`, then it lies in that closure,

`y ∈ closure P(x₀) → connectedComponentIn P(y) y ⊆ closure P(x₀)`.

It holds when `O` is locally closed in `𝔤*` and `G` is σ-compact
(`connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj_of_isLocallyClosed`, in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), and, with no hypothesis on `G`, at a
value `ν` fixed by the coadjoint action, for instance `ν = 0`, where `O = {ν}` and `μ⁻¹(O)` is the
level `μ⁻¹(ν)` (`connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj`). Local
closedness of `O` is the hypothesis of Bates–Lerman: it makes the orbit map `G ⧸ G_ν → 𝔤*` a
topological embedding (`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff`).

**The local condition without model data.** The frontier condition near the orbit of a point `p`
of `μ⁻¹(O)` (`exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding`, in
the namespace `TauCeti.CotangentBundle`) takes the data of the Marle–Guillemin–Sternberg local
model at `p` as hypotheses: complements `𝔪` and `𝔮` in the Lie algebra, a smooth structure on the
stabilizer `G_p`, and a linear normal form of `σ_p`. All of these exist, for every point `p`: the
closed-subgroup theorem gives the smooth structure
(`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`), compactness of `G_p` gives the invariant
complements (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_subrepresentation_complements`), and
the symplectic slice gives the linear normal form
(`TauCeti.CotangentBundle.exists_linearEquiv_symplecticSlice`).
So if the orbit map of `μ(p)` is an embedding, `p` has a `G`-invariant open neighbourhood `U` such
that, for points `x₀, x ∈ μ⁻¹(O) ∩ U` with `G_x` conjugate to `G_p`, the point `x` lies in the
closure of `P(x₀)` (`exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding`,
in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). At a coadjoint-fixed value the
orbit is a point, whose orbit map is trivially an embedding
(`exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj`).

**Globalization.** Let `y` lie in the closure of `P(x₀)`, and let `z` be a point of `P(y)` in that
closure, with neighbourhood `U` as above; the coadjoint orbit of `μ(z)` is `O` itself. Since `z`
lies in the closure of `P(x₀)`, some point `x₁` of `P(x₀)` lies in `U`, and `P(x₁) = P(x₀)`. Every
point `x` of `P(y)` in `U` has `G_x` conjugate to `G_z`, so it lies in the closure of `P(x₁)`.
Hence the points of `P(y)` in the closure of `P(x₀)` form a subset of `P(y)` which is closed, and
open in `P(y)`; it contains the whole connected component of `y` in `P(y)`
(`IsClosed.connectedComponentIn_subset_of_mem_nhdsWithin`).

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding`: the frontier
  condition near the orbit of any point `p` of `μ⁻¹(O)` whose coadjoint orbit `O` is embedded, with
  no hypotheses on a local model.
* `exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj`: the same for a level at a
  coadjoint-fixed value.
* `connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj_of_isLocallyClosed`: a
  connected component of an orbit-type piece of the preimage of a locally closed coadjoint orbit
  that meets the closure of another piece lies in that closure.
* `connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj`: the same for the orbit-type
  pieces of a level at a coadjoint-fixed value.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, p. 8 (locally closed coadjoint orbits), Corollary 14 and Theorem 15
  (the frontier condition for the strata of the reduced space, from the local model).
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 5 (the orbit-type strata of the zero level).
-/

public section

noncomputable section

open Set MulAction Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open IsNondegenerate (SymplecticSliceModule)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The frontier condition near an orbit of a proper Hamiltonian action, at a value in an
embedded coadjoint orbit.** Let `G` act smoothly and properly on `M`, preserving a closed
nondegenerate two-form `σ`, with coadjoint-equivariant moment map `μ`, and let the orbit map
`[g] ↦ Ad*_g μ(p)` of `G ⧸ G_{μ(p)}` be a topological embedding into `𝔤*` with its module topology.
Then `p` has a `G`-invariant open neighbourhood `U` such that, for points `x₀` and `x` of the
preimage `μ⁻¹(O)` of the coadjoint orbit `O` of `μ(p)` in `U` with `G_x` conjugate to `G_p`, the
point `x` lies in the closure of the orbit-type piece of `x₀`, the points `y` of `μ⁻¹(O)` with
`G_y` conjugate to `G_{x₀}`. -/
theorem exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding
    [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
    (h : σ.IsEquivariantMomentMap μ) (hσc : σ.IsClosed) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {p : M}
    (hO : IsEmbedding ((Lie.coadjointRepresentation ℝ I G).orbitMap (μ p))) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      ∀ x₀ ∈ U, μ x₀ ∈ range ((Lie.coadjointRepresentation ℝ I G).orbitMap (μ p)) →
        ∀ x ∈ U, μ x ∈ range ((Lie.coadjointRepresentation ℝ I G).orbitMap (μ p)) →
        (∃ g : G, stabilizer G x = (stabilizer G p).map (MulAut.conj g).toMonoidHom) →
        x ∈ closure {y | μ y ∈ range ((Lie.coadjointRepresentation ℝ I G).orbitMap (μ p)) ∧
          ∃ g : G, stabilizer G y = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} := by
  -- The stabilizer is closed, hence a Lie group by the closed-subgroup theorem.
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hcl : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hcl
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have hι := d.injective_groupLieAlgebraMap_subtype
  have hrange := Lie.range_groupLieAlgebraMap_subtype_stabilizer (I' := IM) (M := M) d
  -- `Ad(G_p)`-invariant complements `𝔤_p ⊕ 𝔪 = 𝔤_{μ(p)}` and `𝔤_{μ(p)} ⊕ 𝔮 = 𝔤`.
  obtain ⟨𝔪, 𝔮, h𝔪, h𝔪', h𝔮⟩ := hσ.exists_subrepresentation_complements (fun g _ ↦ hσG g)
    (h.momentCocycle_eq_zero p) (ProperSMul.isCompact_stabilizer p)
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let := Lie.strongDualCoadjointAction 𝔪
  have := Lie.contMDiffSMul_strongDualCoadjointAction
    (J := 𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G p)).toSubmodule)) (𝔪 := 𝔪)
  -- The linear normal form of `σ_p` in the coordinates of the local model.
  obtain ⟨e, he, he𝔪, he𝔮, heK⟩ :=
    CotangentBundle.exists_linearEquiv_symplecticSlice h𝔪 h𝔪' h𝔮 hσ hσG h
  -- The orbit map read in the coordinates of a basis `b` of `𝔤` is still an embedding.
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  have hOb : IsEmbedding fun o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer (μ p) ↦
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap (μ p) o (b i) := by
    have hc : (fun o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer (μ p) ↦
        fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap (μ p) o (b i)) =
          ModuleTopology.equivFunHomeomorph b.dualBasis ∘
            (Lie.coadjointRepresentation ℝ I G).orbitMap (μ p) :=
      funext fun o ↦ funext fun i ↦ by simp
    exact hc ▸ (ModuleTopology.equivFunHomeomorph b.dualBasis).isEmbedding.comp hO
  -- The normal form is taken at the value `ν = μ(p)`, read as a continuous linear form on `𝔤`;
  -- its underlying linear form is `μ(p)` by definition, which `rfl` and `exact` use.
  exact CotangentBundle.exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding
    (𝔮 := 𝔮.toSubmodule) (𝔪 := Lie.modelSubmodule (I := I) 𝔪.toSubmodule)
    (j := 𝔪.toSubmodule.subtype ∘ₗ (Lie.modelSubmoduleEquiv 𝔪.toSubmodule).toLinearMap)
    (hf := (CotangentBundle.contDiff_localModelMap _
      (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
      (CotangentBundle.sliceComplementProjection h𝔪 h𝔪' h𝔮)
      (CotangentBundle.sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange)).contMDiff)
    (hfK := CotangentBundle.localModelMap_smul_symplecticSlice h𝔪 h𝔪' h𝔮 hι hrange hσ hσG h)
    (hσK := fun k ↦ CotangentBundle.mpullback_smul_localModelForm
      (F := (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G p)).toSubmodule) _ k
      (SymplecticSliceModule.symplecticForm_smul_smul hσ k))
    (hμ := CotangentBundle.isMomentMap_localModelForm _ _ _ _
      (SymplecticSliceModule.symplecticForm_smul_smul hσ)
      (CotangentBundle.sliceComplementProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hrange)
      (CotangentBundle.sliceIsotropyProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hι hrange))
    hσc hσG h (hσ.nondegenerate_bilinFormAt p) rfl rfl
    (CotangentBundle.sliceComplementProjection_modelSubmoduleEquiv h𝔪 h𝔪' h𝔮)
    (fun _ ↦ CotangentBundle.sliceComplementProjection_apply_eq_zero_of_mem h𝔪 h𝔪' h𝔮)
    (CotangentBundle.isCompl_range_groupLieAlgebraMap_range_coprod h𝔪 h𝔪' h𝔮 hrange)
    (CotangentBundle.apply_lie_modelSubmoduleEquiv_eq_zero h𝔪')
    e he he𝔪 he𝔮 heK b hOb

/-- **The frontier condition near an orbit of a proper Hamiltonian action, at a coadjoint-fixed
value.** Let `G` act smoothly and properly on `M`, preserving a closed nondegenerate two-form `σ`,
with coadjoint-equivariant moment map `μ`, and let the moment value `μ(p)` be fixed by the
coadjoint action. Then `p` has a `G`-invariant open neighbourhood `U` such that, for points `x₀`
and `x` of the level `μ⁻¹(μ(p))` in `U` with `G_x` conjugate to `G_p`, the point `x` lies in the
closure of the orbit-type piece of `x₀`, the points `y` of the level with `G_y` conjugate to
`G_{x₀}`. This is the case `O = {μ(p)}` of
`exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding`. -/
theorem exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj
    (h : σ.IsEquivariantMomentMap μ) (hσc : σ.IsClosed) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {p : M}
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g (μ p) = μ p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      ∀ x₀ ∈ U, μ x₀ = μ p → ∀ x ∈ U, μ x = μ p →
        (∃ g : G, stabilizer G x = (stabilizer G p).map (MulAut.conj g).toMonoidHom) →
        x ∈ closure {y | μ y = μ p ∧
          ∃ g : G, stabilizer G y = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} := by
  let _ : TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  -- The coadjoint orbit of `μ(p)` is the point `μ(p)`, and its orbit map is an embedding.
  have : Subsingleton (G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer (μ p)) :=
    Representation.subsingleton_quotient_stabilizer_of_forall hν
  have hO (α : Module.Dual ℝ (GroupLieAlgebra I G)) :
      α ∈ range ((Lie.coadjointRepresentation ℝ I G).orbitMap (μ p)) ↔ α = μ p := by
    refine ⟨fun ⟨o, ho⟩ ↦ ho ▸ Representation.orbitMap_eq_self_of_forall hν o, fun hα ↦
      ⟨((1 : G) : G ⧸ _), (Representation.orbitMap_eq_self_of_forall hν _).trans hα.symm⟩⟩
  obtain ⟨U, hU, hpU, hUG, hUcl⟩ :=
    h.exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding hσc hσ hσG
      (p := p) (.of_subsingleton _)
  refine ⟨U, hU, hpU, hUG, fun x₀ hx₀ hx₀ν x hx hxν hxp ↦ ?_⟩
  simpa only [hO] using hUcl x₀ hx₀ ((hO _).2 hx₀ν) x hx ((hO _).2 hxν) hxp

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] [FiniteDimensional ℝ EM]
  [IM.Boundaryless] [IsManifold IM ∞ M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M] in
/-- **Globalization of the frontier condition.** For a set `S` of moment values, suppose that
every point `z` of `μ⁻¹(S)` has an open neighbourhood `U` in which, for points `x₀` and `x` of
`μ⁻¹(S)` with `G_x` conjugate to `G_z`, the point `x` lies in the closure of the orbit-type piece
of `x₀` in `μ⁻¹(S)`. Then a connected component of an orbit-type piece of `μ⁻¹(S)` that meets the
closure of another piece lies in that closure. -/
private theorem connectedComponentIn_subset_closure_of_forall_exists_isOpen
    {S : Set (Module.Dual ℝ (GroupLieAlgebra I G))}
    (hS : ∀ z, μ z ∈ S → ∃ U : Set M, IsOpen U ∧ z ∈ U ∧
      ∀ x₀ ∈ U, μ x₀ ∈ S → ∀ x ∈ U, μ x ∈ S →
        (∃ g : G, stabilizer G x = (stabilizer G z).map (MulAut.conj g).toMonoidHom) →
        x ∈ closure {y | μ y ∈ S ∧
          ∃ g : G, stabilizer G y = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom})
    {x₀ y : M} (hy : y ∈ closure {z | μ z ∈ S ∧
      ∃ g : G, stabilizer G z = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom}) :
    connectedComponentIn {z | μ z ∈ S ∧
        ∃ g : G, stabilizer G z = (stabilizer G y).map (MulAut.conj g).toMonoidHom} y ⊆
      closure {z | μ z ∈ S ∧
        ∃ g : G, stabilizer G z = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} := by
  refine isClosed_closure.connectedComponentIn_subset_of_mem_nhdsWithin
    (fun z ⟨⟨hzS, g₁, hg₁⟩, hz⟩ ↦ ?_) hy
  obtain ⟨U, hU, hzU, hUcl⟩ := hS z hzS
  -- Some point `x₁` of the piece of `x₀` lies in `U`; its piece is that of `x₀`.
  obtain ⟨x₁, hx₁U, hx₁S, g₂, hg₂⟩ := mem_closure_iff.1 hz U hU hzU
  refine mem_nhdsWithin.2 ⟨U, hU, hzU, fun x ⟨hxU, hxS, g, hg⟩ ↦ ?_⟩
  -- `G_x = g G_y g⁻¹` and `G_z = g₁ G_y g₁⁻¹`, so `G_x` is conjugate to `G_z`.
  have hxz : stabilizer G x = (stabilizer G z).map (MulAut.conj (g * g₁⁻¹)).toMonoidHom := by
    rw [hg₁, Subgroup.map_conj_map_conj, mul_assoc, inv_mul_cancel, mul_one, hg]
  refine closure_mono ?_ (hUcl x₁ hx₁U hx₁S x hxU hxS ⟨_, hxz⟩)
  rintro w ⟨hwS, k, hk⟩
  exact ⟨hwS, k * g₂, by rw [hk, hg₂, Subgroup.map_conj_map_conj]⟩

/-- **The frontier condition for the orbit-type pieces of a level.** Let `G` act smoothly and
properly on `M`, preserving a closed nondegenerate two-form `σ`, with coadjoint-equivariant moment
map `μ`, and let `ν` be fixed by the coadjoint action. If a point `y` lies in the closure of the
orbit-type piece of `x₀` in the level `μ⁻¹(ν)`, the points `z` of the level with `G_z` conjugate to
`G_{x₀}`, then so does the whole connected component of `y` in its own orbit-type piece. -/
theorem connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj
    (h : σ.IsEquivariantMomentMap μ) (hσc : σ.IsClosed) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {ν : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ I G g ν = ν) {x₀ y : M}
    (hy : y ∈ closure {z | μ z = ν ∧
      ∃ g : G, stabilizer G z = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom}) :
    connectedComponentIn {z | μ z = ν ∧
        ∃ g : G, stabilizer G z = (stabilizer G y).map (MulAut.conj g).toMonoidHom} y ⊆
      closure {z | μ z = ν ∧
        ∃ g : G, stabilizer G z = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} := by
  have key := connectedComponentIn_subset_closure_of_forall_exists_isOpen (μ := μ) (S := {ν})
    (fun z hz ↦ ?_) (x₀ := x₀) (y := y) (by simpa only [mem_singleton_iff] using hy)
  · simpa only [mem_singleton_iff] using key
  -- The frontier condition near the orbit of `z`, where `μ(z) = ν` is coadjoint-fixed.
  rw [mem_singleton_iff] at hz
  obtain ⟨U, hU, hzU, -, hUcl⟩ :=
    h.exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj hσc hσ hσG (p := z)
      (by rw [hz]; exact hν)
  exact ⟨U, hU, hzU, by simpa only [mem_singleton_iff, hz] using hUcl⟩

/-- **The frontier condition for the orbit-type pieces of the preimage of a locally closed
coadjoint orbit.** Let a σ-compact Lie group `G` act smoothly and properly on `M`, preserving a
closed nondegenerate two-form `σ`, with coadjoint-equivariant moment map `μ`, and let the coadjoint
orbit `O` of `c` be locally closed in `𝔤*`. If a point `y` lies in the closure of the orbit-type
piece of `x₀` in `μ⁻¹(O)`, the points `z` of `μ⁻¹(O)` with `G_z` conjugate to `G_{x₀}`, then so
does the whole connected component of `y` in its own orbit-type piece. For `c` fixed by the
coadjoint action, `μ⁻¹(O)` is the level `μ⁻¹(c)`, as in
`connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj`. -/
theorem connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj_of_isLocallyClosed
    [SigmaCompactSpace G] [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
    (h : σ.IsEquivariantMomentMap μ) (hσc : σ.IsClosed) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) {x₀ y : M}
    (hy : y ∈ closure {z | μ z ∈ range ((Lie.coadjointRepresentation ℝ I G).orbitMap c) ∧
      ∃ g : G, stabilizer G z = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom}) :
    connectedComponentIn {z | μ z ∈ range ((Lie.coadjointRepresentation ℝ I G).orbitMap c) ∧
        ∃ g : G, stabilizer G z = (stabilizer G y).map (MulAut.conj g).toMonoidHom} y ⊆
      closure {z | μ z ∈ range ((Lie.coadjointRepresentation ℝ I G).orbitMap c) ∧
        ∃ g : G, stabilizer G z = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} :=
  connectedComponentIn_subset_closure_of_forall_exists_isOpen (fun z hz ↦ by
    -- The coadjoint orbit of `μ(z) = Ad*_g c` is `O`, so its orbit map is an embedding, and the
    -- frontier condition holds near the orbit of `z`.
    have hzO : range ((Lie.coadjointRepresentation ℝ I G).orbitMap (μ z)) =
        range ((Lie.coadjointRepresentation ℝ I G).orbitMap c) := by
      obtain ⟨o, ho⟩ := hz
      induction o using QuotientGroup.induction_on with | H g =>
      rw [← ho, Representation.orbitMap_mk, Representation.range_orbitMap,
        Representation.range_orbitMap, ← (Equiv.mulRight g).surjective.range_comp
          fun k ↦ Lie.coadjointRepresentation ℝ I G k c]
      simp only [Function.comp_def, Equiv.coe_mulRight, map_mul, mul_apply_eq_comp]
    obtain ⟨U, hU, hzU, -, hUcl⟩ :=
      h.exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj_of_isEmbedding hσc hσ hσG
        (p := z) ((Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff _).2
          (hzO ▸ hO))
    exact ⟨U, hU, hzU, by simpa only [hzO] using hUcl⟩) hy

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
