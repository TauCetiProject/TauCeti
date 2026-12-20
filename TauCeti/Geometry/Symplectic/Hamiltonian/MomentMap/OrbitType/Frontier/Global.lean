/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.SymplecticSlice
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Frontier
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Topology.Connected.Clopen

/-!
# The frontier condition for the orbit-type pieces of a level

Let a Lie group `G` act smoothly and properly on a finite-dimensional manifold `M`,
preserving a closed nondegenerate two-form `σ`, with coadjoint-equivariant moment map
`μ : M → 𝔤*`, and let `ν ∈ 𝔤*` be fixed by the coadjoint action, for instance `ν = 0`. The level
`μ⁻¹(ν)` is decomposed by orbit type: the **orbit-type piece** of a point `x₀` is the set

`P(x₀) = {y ∈ μ⁻¹(ν) | G_y is conjugate to G_{x₀}}`.

The strata of the singular reduced space `μ⁻¹(ν) / G` are built from the images of these pieces
and their connected components. This file proves, on all of `M`, the frontier condition between
the connected components of the pieces and the pieces themselves
(`connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`): if a connected component `S` of the piece of a
point `y` meets the closure of the piece `P(x₀)`, then it lies in that closure,

`y ∈ closure P(x₀) → connectedComponentIn P(y) y ⊆ closure P(x₀)`.

**The local condition without model data.** The frontier condition near the orbit of a point `p`
of the level (`exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj`, in the namespace
`TauCeti.CotangentBundle`) takes the data of the Marle–Guillemin–Sternberg local model at `p` as
hypotheses: complements `𝔪` and `𝔮` in the Lie algebra, a smooth structure on the stabilizer
`G_p`, and a linear normal form of `σ_p`. All of these exist: the closed-subgroup theorem gives
the smooth structure (`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`), compactness of `G_p` gives
the invariant complements
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_subrepresentation_complements`), and the symplectic
slice gives the linear normal form (`TauCeti.CotangentBundle.exists_linearEquiv_symplecticSlice`).
So every point `p` of the level has a `G`-invariant open neighbourhood `U` such that, for points
`x₀, x ∈ μ⁻¹(ν) ∩ U` with `G_x` conjugate to `G_p`, the point `x` lies in the closure of `P(x₀)`
(`exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).

**Globalization.** Let `y` lie in the closure of `P(x₀)`, and let `z` be a point of `P(y)` in that
closure, with neighbourhood `U` as above. Since `z` lies in the closure of `P(x₀)`, some point `x₁`
of `P(x₀)` lies in `U`, and `P(x₁) = P(x₀)`. Every point `x` of `P(y)` in `U` has `G_x` conjugate to
`G_z`, so it lies in the closure of `P(x₁)`. Hence the points of `P(y)` in the closure of `P(x₀)`
form a subset of `P(y)` which is closed, and open in `P(y)`; it contains the whole connected
component of `y` in `P(y)` (`IsClosed.connectedComponentIn_subset_of_mem_nhdsWithin`).

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj`: the frontier condition near the
  orbit of any point of a level at a coadjoint-fixed value, with no hypotheses on a local model.
* `connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj`: a connected component of an
  orbit-type piece of the level that meets the closure of another piece lies in that closure.

## References

* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Corollary 14 and Theorem 15 (the frontier condition for the strata of
  the reduced space, from the local model).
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

/-- **The frontier condition near an orbit of a proper Hamiltonian action.** Let `G` act smoothly
and properly on `M`, preserving a closed nondegenerate two-form `σ`, with coadjoint-equivariant
moment map `μ`, and let the moment value `μ(p)` be fixed by the coadjoint action. Then `p` has a
`G`-invariant open neighbourhood `U` such that, for points `x₀` and `x` of the level `μ⁻¹(μ(p))` in
`U` with `G_x` conjugate to `G_p`, the point `x` lies in the closure of the orbit-type piece of
`x₀`, the points `y` of the level with `G_y` conjugate to `G_{x₀}`. -/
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
  exact CotangentBundle.exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj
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
    hσc hσG h (hσ.nondegenerate_bilinFormAt p) rfl hν rfl
    (CotangentBundle.sliceComplementProjection_modelSubmoduleEquiv h𝔪 h𝔪' h𝔮)
    (fun _ ↦ CotangentBundle.sliceComplementProjection_apply_eq_zero_of_mem h𝔪 h𝔪' h𝔮)
    (CotangentBundle.isCompl_range_groupLieAlgebraMap_range_coprod h𝔪 h𝔪' h𝔮 hrange)
    (fun m ζ ↦ (Module.Dual.kirillovForm_apply _ _ _).symm.trans
      ((μ p).kirillovForm_apply_eq_zero_of_mem_lieAnnihilator_left
        ((LieSubalgebra.mem_toSubmodule _).1
          (h𝔪' ▸ Submodule.mem_sup_right (Lie.modelSubmoduleEquiv 𝔪.toSubmodule m).property)) ζ))
    e he he𝔪 he𝔮 heK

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
  refine isClosed_closure.connectedComponentIn_subset_of_mem_nhdsWithin
    (fun z ⟨⟨hzν, g₁, hg₁⟩, hz⟩ ↦ ?_) hy
  -- The frontier condition near the orbit of `z`.
  obtain ⟨U, hU, hzU, -, hUcl⟩ :=
    h.exists_isOpen_forall_mem_closure_setOf_stabilizer_eq_map_conj hσc hσ hσG (p := z)
      (by rw [hzν]; exact hν)
  -- Some point `x₁` of the piece of `x₀` lies in `U`; its piece is that of `x₀`.
  obtain ⟨x₁, hx₁U, hx₁ν, g₂, hg₂⟩ := mem_closure_iff.1 hz U hU hzU
  refine mem_nhdsWithin.2 ⟨U, hU, hzU, fun x ⟨hxU, hxν, g, hg⟩ ↦ ?_⟩
  -- `G_x = g G_y g⁻¹` and `G_z = g₁ G_y g₁⁻¹`, so `G_x` is conjugate to `G_z`.
  have hxz : stabilizer G x = (stabilizer G z).map (MulAut.conj (g * g₁⁻¹)).toMonoidHom := by
    rw [hg₁, Subgroup.map_conj_map_conj, mul_assoc, inv_mul_cancel, mul_one, hg]
  refine closure_mono ?_ (hUcl x₁ hx₁U (hx₁ν.trans hzν.symm) x hxU (hxν.trans hzν.symm)
    ⟨_, hxz⟩)
  rintro w ⟨hwν, k, hk⟩
  exact ⟨hwν.trans hzν, k * g₂, by rw [hk, hg₂, Subgroup.map_conj_map_conj]⟩

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
