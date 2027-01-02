/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Induced.NormalForm.SymplecticSlice
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Chart.Germ
import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.LocallyClosed
import TauCeti.Geometry.Lie.Subgroup.Stabilizer

/-!
# Poisson charts of a singular reduced space at every point

Let a Lie group `G` act smoothly and properly on a finite-dimensional symplectic manifold `(M, σ)`
by symplectomorphisms, with coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `O ⊆ 𝔤*` be the
coadjoint orbit of `c`. The singular reduced space `X = μ⁻¹(O) / G` is in general not a manifold,
but it has a Poisson algebra of smooth functions. This file shows that near every one of its points
it is isomorphic, with this Poisson structure, to the reduced space at zero of a linear symplectic
action of a compact group, when `O` is embedded in `𝔤*`.

Let `p ∈ μ⁻¹(O)`, with compact stabilizer `K = G_p`, and let `(V, ω_V)` be the symplectic slice at
`p` (`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule`), on which `K` acts by linear
symplectomorphisms with quadratic momentum map `μ_V`. Then there is a homeomorphism `χ` from an open
neighbourhood of `G · p` in `X` onto an open subset of `X_V = μ_V⁻¹(0) / K`, with
`χ (G · p) = K · 0`, which preserves orbit types, and composition with `χ` is an isomorphism of
Poisson algebras from the germs of smooth functions on `X_V` at `χ q` onto the germs of smooth
functions on `X` at `q`, for every `q` in the source of `χ`.

All charts are charts of the same space `X`: the base value `c` of the orbit is fixed, and the
momentum value `μ(p)` is any point of its orbit.

**The orbit.** The hypothesis on `O` is that the orbit map `[g] ↦ Ad*_g c` of `G ⧸ G_c` is a
topological embedding into `𝔤*`. It holds when `c` is fixed by the coadjoint action, where `G ⧸ G_c`
is a point (`Representation.subsingleton_quotient_stabilizer_of_forall`) and `X = μ⁻¹(c) / G`. For a
σ-compact group it holds exactly when `O` is locally closed
(`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff`), the hypothesis of Bates and
Lerman.

**The stabilizer.** The reduced space `X_V` and its Poisson bracket are those of a Hamiltonian
action of the Lie group `K`, so the statement needs a smooth structure on `K`. It is given by
`TauCeti.Lie.EmbeddedLieSubgroupData`, which exists since `K` is closed
(`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`); the theorem holds for any choice of it.

The proof supplies the data of the Marle–Guillemin–Sternberg local model at `p` to the chart theorem
of `TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Chart.Germ`. Compactness of
`K` gives `Ad(K)`-invariant complements `𝔤_p ⊕ 𝔪 = 𝔤_{μ(p)}` and `𝔤_{μ(p)} ⊕ 𝔮 = 𝔤`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_subrepresentation_complements`), and the symplectic
slice gives the linear normal form of `σ_p`
(`TauCeti.CotangentBundle.exists_linearEquiv_symplecticSlice`).

## Main results

* `exists_openPartialHomeomorph_forall_exists_algEquiv_reducedSmoothGerms`, in the namespace
  `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`: the chart of `μ⁻¹(O) / G` at the orbit of any
  point `p ∈ μ⁻¹(O)`, and the isomorphisms of Poisson algebras of germs which it induces.

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, p. 8 (reduction at a locally closed coadjoint orbit) and Theorem 15 with its
  proof.
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Sections 2 and 3 (the local model and the Poisson algebra of smooth functions).
-/

public section

noncomputable section

open Filter MulAction Set Topology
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

/-- **A singular reduced space is locally the reduced space of the symplectic slice, as a Poisson
space** (Bates–Lerman, Theorem 15). Let `G` act smoothly and properly on a symplectic manifold
`(M, σ)` by symplectomorphisms, with coadjoint-equivariant momentum map `μ`, and let the orbit map
`[g] ↦ Ad*_g c` of the coadjoint orbit `O` of `c` be a topological embedding, for instance because
`O` is locally closed and `G` is σ-compact, or because `c` is fixed by the coadjoint action. Let
`p ∈ μ⁻¹(O)`, let `V` be the symplectic slice at `p` with quadratic momentum map `μ_V` of the linear
action of the stabilizer `K = G_p`, and let `d` be a structure of embedded Lie subgroup on `K`. Then
there is a homeomorphism `χ` from an open neighbourhood of `G · p` in the reduced space
`X = μ⁻¹(O) / G` onto an open subset of `X_V = μ_V⁻¹(0) / K`, sending `G · p` to `K · 0`, such that:
* for every orbit `q` in the source of `χ`, composition with `χ` is an isomorphism of algebras from
  the germs at `χ q` of smooth functions on `X_V` onto the germs at `q` of smooth functions on `X`,
  which is a Poisson homomorphism from the bracket for `ω_V` to the bracket for `σ`;
* whenever `χ` sends `G · x` to `K · v`, the stabilizer `G_x` is conjugate in `G` to `K_v`. -/
theorem exists_openPartialHomeomorph_forall_exists_algEquiv_reducedSmoothGerms
    [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
    (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hO : IsEmbedding ((Lie.coadjointRepresentation ℝ I G).orbitMap c)) {p : M}
    (hp : p ∈ h.orbitPreimageSubMulAction c) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : Lie.EmbeddedLieSubgroupData I (stabilizer G p) F) :
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I) (M := G)
    let ωV := SymplecticSliceModule.symplecticForm (I := I) (G := G) hσ.isNondegenerate (x := p)
    have hωV := SymplecticSliceModule.symplecticForm_smul_smul (I := I) (G := G)
      hσ.isNondegenerate (x := p)
    let hμV := ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F)) hωV
    ∃ χ : OpenPartialHomeomorph (orbitRel.Quotient G (h.orbitPreimageSubMulAction c))
        (orbitRel.Quotient (stabilizer G p) (hμV.orbitPreimageSubMulAction 0)),
      (∀ h0 : 0 ∈ hμV.orbitPreimageSubMulAction 0,
        Quotient.mk _ ⟨p, hp⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hp⟩) = Quotient.mk _ ⟨0, h0⟩) ∧
      (∀ (q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)) (hq : q ∈ χ.source),
        ∃ ε : hμV.reducedSmoothGerms 0 (χ q) ≃ₐ[ℝ] h.reducedSmoothGerms c q,
          (∀ φ, (ε φ : Germ (𝓝 q) ℝ) =
            (φ : Germ (𝓝 (χ q)) ℝ).compTendsto χ (χ.continuousAt hq).tendsto) ∧
          PoissonBracket.IsPoissonHom
            (hμV.reducedSmoothGermsPoissonBracket 0 (χ q) ωV.isSymplectic_constSmooth
              fun k ↦ ωV.mpullback_smul_constSmooth 𝓘(ℝ, F) (hωV k))
            (h.reducedSmoothGermsPoissonBracket c q hσ hσG) ε.toAlgHom) ∧
      ∀ (x : h.orbitPreimageSubMulAction c) (v : hμV.orbitPreimageSubMulAction 0),
        Quotient.mk _ x ∈ χ.source → χ (Quotient.mk _ x) = Quotient.mk _ v →
          ∃ g : G, stabilizer G (x : M) =
            ((stabilizer (stabilizer G p) (v : SymplecticSliceModule I G hσ.isNondegenerate p)).map
              (stabilizer G p).subtype).map (MulAut.conj g).toMonoidHom := by
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  intro ωV hωV hμV
  have hσn := hσ.isNondegenerate
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have : IsClosed ((stabilizer G p : Subgroup G) : Set G) := d.isClosed
  have hι := d.injective_groupLieAlgebraMap_subtype
  have hrange := Lie.range_groupLieAlgebraMap_subtype_stabilizer (I' := IM) (M := M) d
  -- `Ad(G_p)`-invariant complements `𝔤_p ⊕ 𝔪 = 𝔤_{μ(p)}` and `𝔤_{μ(p)} ⊕ 𝔮 = 𝔤`.
  obtain ⟨𝔪, 𝔮, h𝔪, h𝔪', h𝔮⟩ := hσn.exists_subrepresentation_complements (fun g _ ↦ hσG g)
    (h.momentCocycle_eq_zero p) (ProperSMul.isCompact_stabilizer p)
  let := Lie.strongDualCoadjointAction 𝔪
  have := Lie.contMDiffSMul_strongDualCoadjointAction (J := 𝓘(ℝ, F)) (𝔪 := 𝔪)
  -- The linear normal form of `σ_p` in the coordinates of the local model.
  obtain ⟨e, he, he𝔪, he𝔮, heK⟩ :=
    CotangentBundle.exists_linearEquiv_symplecticSlice h𝔪 h𝔪' h𝔮 hσn hσG h
  -- The orbit map of `μ(p)`, a point of the orbit of `c`, is an embedding in the coordinates of a
  -- basis of `𝔤`.
  have hOp := (Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_apply_basis_iff
    (Module.finBasis ℝ (GroupLieAlgebra I G)) (μ p)).2 <|
      Representation.isEmbedding_orbitMap_of_mem_range
        ((Set.ext_iff.1 h.coe_orbitPreimageSubMulAction p).1 hp) hO
  -- The normal form is taken at the value `ν = μ(p)`, read as a continuous linear form on `𝔤`;
  -- its underlying linear form is `μ(p)` by definition, which `rfl` and `hOp` use.
  obtain ⟨χ, hχp, hχ⟩ :=
    CotangentBundle.exists_openPartialHomeomorph_forall_exists_algEquiv_reducedSmoothGerms
      (𝔮 := 𝔮.toSubmodule) (𝔪 := Lie.modelSubmodule (I := I) 𝔪.toSubmodule)
      (j := 𝔪.toSubmodule.subtype ∘ₗ (Lie.modelSubmoduleEquiv 𝔪.toSubmodule).toLinearMap)
      (hf := (CotangentBundle.contDiff_localModelMap _
        (LinearMap.toContinuousLinearMap (μ p) : E →L[ℝ] ℝ)
        (CotangentBundle.sliceComplementProjection h𝔪 h𝔪' h𝔮)
        (CotangentBundle.sliceIsotropyProjection h𝔪 h𝔪' h𝔮 hι hrange)).contMDiff)
      (hfK := CotangentBundle.localModelMap_smul_symplecticSlice h𝔪 h𝔪' h𝔮 hι hrange hσn hσG h)
      (hσK := fun k ↦ CotangentBundle.mpullback_smul_localModelForm (F := F) _ k (hωV k))
      (hμ := CotangentBundle.isMomentMap_localModelForm _ _ _ _ hωV
        (CotangentBundle.sliceComplementProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hrange)
        (CotangentBundle.sliceIsotropyProjection_groupLieAlgebraMap h𝔪 h𝔪' h𝔮 hι hrange))
      hσ hσG h rfl hp rfl
      (CotangentBundle.sliceComplementProjection_modelSubmoduleEquiv h𝔪 h𝔪' h𝔮)
      (fun _ ↦ CotangentBundle.sliceComplementProjection_apply_eq_zero_of_mem h𝔪 h𝔪' h𝔮)
      (CotangentBundle.isCompl_range_groupLieAlgebraMap_range_coprod h𝔪 h𝔪' h𝔮 hrange)
      (CotangentBundle.apply_lie_modelSubmoduleEquiv_eq_zero h𝔪') e he he𝔪 he𝔮 heK _ hOp
  exact ⟨χ, hχp, hχ⟩

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
