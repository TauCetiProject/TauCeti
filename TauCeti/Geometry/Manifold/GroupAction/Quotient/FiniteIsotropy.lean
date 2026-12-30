/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.NormalQuotient
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice
public import TauCeti.Geometry.Manifold.Instances.Sigma
public import TauCeti.Topology.Algebra.GroupAction.Effective
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.Slice.Cover
import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy

/-!
# Orbit spaces of proper actions with finite effective isotropy

Let a Lie group `G` act smoothly and properly on a manifold `M`, let `K` be the kernel of the
action, a closed normal subgroup of `G`, and let `𝔨` be its Lie algebra. The Lie group `G ⧸ K` acts
smoothly, properly and faithfully on `M` with the same orbits. This file treats the points `x` at
which the stabilizer of `G ⧸ K`, that is `G_x / K`, is finite. The group `K` may have positive
dimension, so the stabilizers `G_x` need not be finite.

* **Orbifold charts.** There are a linear representation of the finite group `F = G_x / K` on a
  space `V` of dimension `dim M - dim G + dim 𝔨`, an open `F`-invariant neighbourhood `U` of `0`
  in `V`, and a smooth slice `σ : U → M` with `σ 0 = x`, immersive, transverse to the orbits of `G`
  and equivariant for `F`, such that
  `U → M ⧸ G`, `v ↦ [σ v]`, is an open map and an element `q` of `G ⧸ K` carries `σ v` to `σ w`
  exactly when it lies in `F` and carries `v` to `w`
  (`ProperSMul.exists_slice_quotientKerToPermHom`). So `U / F` is homeomorphic to an open
  neighbourhood of the orbit of `x`, and the isotropy group in `F` of a point `v` of `U` is
  the isotropy group `G_(σ v) / K`.
* **The global presentation.** If `G` and `M` are second countable and all these stabilizers are
  finite, countably many slices, immersive and transverse to the orbits, sweep out `M`, and the
  pullback of the action groupoid of `G ⧸ K` to them is a proper étale Lie groupoid with coarse
  space `M ⧸ G` (`ProperSMul.exists_slicePresentation_quotientKerToPermHom`).

If all the stabilizers of `G ⧸ K` are trivial, the orbit space is a manifold; see
`TauCeti.Geometry.Manifold.GroupAction.Quotient.Effective`. The proofs apply the slice theorems for
locally free actions of `TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy` and
`TauCeti.Geometry.Manifold.GroupAction.Slice.Cover` to the action of `G ⧸ K`.

## Main results

* `ProperSMul.exists_slice_quotientKerToPermHom`: a linear slice at a point with finite
  effective stabilizer.
* `ProperSMul.exists_slicePresentation_quotientKerToPermHom`: the presentation of the orbit space
  by a proper étale Lie groupoid.

## References

* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Section 1.6 (locally free actions and orbifold charts).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
-/

public section

noncomputable section

open CategoryTheory Function Manifold Module Set TauCeti TopologicalSpace _root_.MulAction
open scoped ContDiff Manifold

namespace ProperSMul

universe u

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

variable (I I') in
/-- **A linear slice at a point with finite effective stabilizer.** Let `G` act smoothly and
properly on `M` with kernel `K`, and let the stabilizer `F` of `x` in `G ⧸ K` be finite. Then there
are a representation `ρ` of `F` on a subspace `V` of the tangent space at `x`, the restriction of
its action by derivatives, with `dim V + dim G = dim M + dim K`, an `F`-invariant open neighbourhood
`U` of `0` in `V`, and an `F`-equivariant slice `σ : U → M` with `σ 0 = x`, smooth, immersive and
transverse to the orbits, so that `T_(σ v) M` is the direct sum of the orbit tangent space
`𝔤 · σ v` and the image of the derivative of `σ` at `v`, such that `v ↦ [σ v]` is an open map from
`U` to the orbit space `M ⧸ G`, and `q ∈ G ⧸ K` carries `σ v` to `σ w`, for `v` and `w` in `U`,
exactly when `q ∈ F` and `ρ q v = w`. -/
theorem exists_slice_quotientKerToPermHom (x : M)
    [Finite (stabilizer (G ⧸ (toPermHom G M).ker) x)] :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    ∃ (V : Submodule ℝ E')
      (ρ : ContRepresentation ℝ (stabilizer (G ⧸ (toPermHom G M).ker) x) V)
      (σ : V → M) (U : Set V),
      finrank ℝ V + finrank ℝ E = finrank ℝ E' +
        finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (toPermHom G M).ker).toSubmodule ∧
      (∀ q v, (ρ q v : E') =
        mfderiv I' I' (fun y : M ↦ (q : G ⧸ (toPermHom G M).ker) • y) x (v : E')) ∧
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = x ∧ ContMDiffOn 𝓘(ℝ, V) I' ∞ σ U ∧
      (∀ v ∈ U, Injective (mfderiv 𝓘(ℝ, V) I' σ v) ∧
        IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent (σ v))
          (LinearMap.range (mfderiv 𝓘(ℝ, V) I' σ v).toLinearMap)) ∧
      (∀ q, ∀ v ∈ U, ρ q v ∈ U ∧ σ (ρ q v) = (q : G ⧸ (toPermHom G M).ker) • σ v) ∧
      IsOpenMap (fun v : U ↦ Quotient.mk (orbitRel G M) (σ v)) ∧
      ∀ q : G ⧸ (toPermHom G M).ker, ∀ v ∈ U, ∀ w ∈ U,
        q • σ v = σ w ↔ ∃ hq : q ∈ stabilizer (G ⧸ (toPermHom G M).ker) x, ρ ⟨q, hq⟩ v = w := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hK : IsClosed ((toPermHom G M).ker : Set G) := isClosed_ker_toPermHom_of_properSMul G M
  let := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  have := contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') hK
  have hx0 := (Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (G := G ⧸ (toPermHom G M).ker)
    (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)) (I' := I') (x := x)).1
      inferInstance
  obtain ⟨V, ρ, σ, U, hV, hρ, hU, h0, hσ0, -, hσ, hloc, hinv, hiff⟩ :=
    exists_slice_of_isotropy_eq_bot 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker) hx0
  refine ⟨V, ρ, σ, U, ?_, hρ, hU, h0, hσ0, hσ, fun v hv ↦ ?_, hinv, ?_, hiff⟩
  · set 𝓐 := InfinitesimalAction.fundamental 𝓘(ℝ, Subgroup.QuotientModelSpace I
      (toPermHom G M).ker) (G ⧸ (toPermHom G M).ker) I' M
    have h₁ : finrank ℝ (𝓐.orbitTangent x) =
        finrank ℝ (Subgroup.QuotientModelSpace I (toPermHom G M).ker) :=
      𝓐.finrank_orbitTangent_of_isotropy_eq_bot x hx0
    have h₂ : finrank ℝ (𝓐.orbitTangent x) + finrank ℝ V = finrank ℝ E' :=
      Submodule.finrank_add_eq_of_isCompl hV
    have h₃ := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I _ hK
    omega
  · -- The orbit directions of `G` and of `G ⧸ K` agree.
    rw [← orbitTangent_fundamental_quotientKerToPermHom hK]
    exact ((isLocalDiffeomorphAt_smul_slice_iff hσ hU hv).1 (hloc ⟨(1, v), mem_univ _, hv⟩)).2
  · have h := (effectiveOrbitHomeomorph G M).symm.isOpenMap.comp
      (TauCeti.MulAction.isOpenMap_quotientMk_slice hU hloc.isLocalHomeomorphOn)
    simpa only [comp_def, effectiveOrbitHomeomorph_symm_mk] using h

variable (I') in
/-- **The orbit space of an action with finite effective stabilizers is presented by a proper étale
Lie groupoid.** Let `G` act smoothly and properly on `M` with kernel `K`, both second countable, and
let all stabilizers of `G ⧸ K` be finite. For a model space `F` in the universe of `M` with
`dim F + dim G = dim M + dim K` there are countably many slices `σ : Σ z : S, U z → M`, modelled on
open subsets of `F`, smooth, immersive and transverse to the orbits, whose slice map
`(q, z) ↦ q • σ z` is a local homeomorphism
`(G ⧸ K) × (Σ z : S, U z) → M`, such that the pullback of the action groupoid `(G ⧸ K) ⋉ M` along
`σ`, with the charts of the objects pulled back to its arrows along the source, is a proper étale
Lie groupoid, and has coarse space homeomorphic to the orbit space `M ⧸ G` by the map sending the
class of `z` to the orbit of `σ z`. Its isotropy group at `z` is the stabilizer of `σ z` in
`G ⧸ K`. -/
theorem exists_slicePresentation_quotientKerToPermHom [SecondCountableTopology G]
    [SecondCountableTopology M]
    [∀ x : M, Finite (stabilizer (G ⧸ (toPermHom G M).ker) x)]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : letI : T2Space G := I.t2Space_of_lieGroup ∞
      finrank ℝ F + finrank ℝ E = finrank ℝ E' +
        finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (toPermHom G M).ker).toSubmodule) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ (S : Set M) (_ : S.Countable) (U : S → Opens F) (σ : (Σ z : S, U z) → M)
      (_ : ContMDiff 𝓘(ℝ, F) I' ∞ σ)
      (_ : ∀ z, Injective (mfderiv 𝓘(ℝ, F) I' σ z) ∧
        IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent (σ z))
          (LinearMap.range (mfderiv 𝓘(ℝ, F) I' σ z).toLinearMap))
      (h : IsLocalHomeomorph fun p : (G ⧸ (toPermHom G M).ker) × (Σ z : S, U z) ↦ p.1 • σ p.2)
      (e : _root_.Quotient (isIsomorphicSetoid (InducedCategory
        (ActionCategory (G ⧸ (toPermHom G M).ker) M)
          fun z : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ M (σ z))) ≃ₜ orbitRel.Quotient G M),
      (∀ z, e (_root_.Quotient.mk _ z) = _root_.Quotient.mk _ (σ z)) ∧
      letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul h
        ).chartedSpaceComap (H := F)
      haveI : IsManifold 𝓘(ℝ, F) ∞ (Quiver.Total (InducedCategory
          (ActionCategory (G ⧸ (toPermHom G M).ker) M)
            fun z : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ M (σ z))) :=
        (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul h
          ).isManifold_chartedSpaceComap
      IsProperEtaleGroupoid 𝓘(ℝ, F) 𝓘(ℝ, F) (InducedCategory
        (ActionCategory (G ⧸ (toPermHom G M).ker) M)
          fun z : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ M (σ z)) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hK : IsClosed ((toPermHom G M).ker : Set G) := isClosed_ker_toPermHom_of_properSMul G M
  let := Subgroup.quotientChartedSpaceOfIsClosed I hK
  have := Subgroup.lieGroup_quotientOfIsClosed (I := I) hK
  have := contMDiffSMul_quotientKerToPermHom (I := I) (I' := I') hK
  have hdim := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup I _ hK
  have hiso (x : M) : (InfinitesimalAction.fundamental 𝓘(ℝ, Subgroup.QuotientModelSpace I
      (toPermHom G M).ker) (G ⧸ (toPermHom G M).ker) I' M).isotropy x = ⊥ :=
    Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot.1 inferInstance
  obtain ⟨S, hS, U, σ, hσ, hsurj⟩ := exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot
    (F := F) hiso (by omega)
  have := hS.to_subtype
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  obtain ⟨e, he⟩ := InducedCategory.exists_homeomorph_isomorphismClasses_orbitRel
    hσ.isLocalHomeomorph hsurj
  have hσs : ContMDiff 𝓘(ℝ, F) I' ∞ σ := contMDiff_of_contMDiff_smul_slice
    (I := 𝓘(ℝ, Subgroup.QuotientModelSpace I (toPermHom G M).ker)) hσ.contMDiff
  exact ⟨S, hS, U, σ, hσs, fun z ↦ by
      rw [← orbitTangent_fundamental_quotientKerToPermHom hK]
      exact ((isLocalDiffeomorphAt_smul_slice_iff hσs.contMDiffOn isOpen_univ (mem_univ z)).1
        (hσ (1, z))).2,
    hσ.isLocalHomeomorph,
    e.trans (effectiveOrbitHomeomorph G M).symm, fun z ↦ by
      rw [Homeomorph.trans_apply, he, effectiveOrbitHomeomorph_symm_mk],
    InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hσ⟩

end ProperSMul
