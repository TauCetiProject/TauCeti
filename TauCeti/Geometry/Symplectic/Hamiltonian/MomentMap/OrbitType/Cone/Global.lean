/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Cone.Chart
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Chart.Global

/-!
# Conical charts of a singular reduced space at every point

Let a Lie group `G` act smoothly and properly on a finite-dimensional manifold `M`, preserving a
closed nondegenerate two-form `σ`, with coadjoint-equivariant moment map `μ : M → 𝔤*`, and let
`O ⊆ 𝔤*` be a coadjoint orbit whose orbit map `G ⧸ G_c → 𝔤*` is a topological embedding, for
instance a coadjoint-fixed value such as `0`, or, for σ-compact `G`, a locally closed orbit
(`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff`), such as any coadjoint orbit of a
compact group. The singular reduced space `μ⁻¹(O) / G` is in general not a manifold. This file
proves that it is cone-like at every point, with the local model read off the action itself
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.`
`exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone`).

Let `p ∈ μ⁻¹(O)`, with compact stabilizer `H = G_p`, and let `V` be the symplectic slice at `p`
(`TauCeti.SmoothTwoForm.IsNondegenerate.SymplecticSliceModule`), with the fixed vectors `V^H`
of its linear symplectic action. Then a neighbourhood of `G · p` in `μ⁻¹(O) / G` is homeomorphic to
an open subset of `V^H × C(L)`, the product of the vector space `V^H` with the open cone over a
compact space `L`, by a homeomorphism `χ` with `χ (G · p) = (0, apex)`. For `G · x` in its source,
`χ (G · x)` lies over the apex exactly when the stabilizer `G_x` is conjugate to `H`: `χ` carries
the orbit-type stratum of `p` onto the part of its image in `V^H × {apex}`. Off the apex, the orbit
type of `x` depends only on the point of the link `L` under `χ (G · x)`: it is pulled back along
`χ` from a function on `L`, constant along the rays of the cone and in the `V^H` direction. The
theorem only asserts that some compact space `L` exists. The proof takes for `L` the orbit space
under `H` of the link of the zero level of the normal representation of `H`, cut out by the largest
norm along orbits (`TauCeti.SymplecticForm.isConeGauge_orbitSupNorm_normalZeroLevel`); a reader who
needs this identification should use the model-data version
`TauCeti.CotangentBundle.exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone`, whose
statement names `OpenCone (orbitRel.Quotient K hρ.link)` explicitly.

The proof composes the chart of `μ⁻¹(O) / G` at `G · p` with values in the reduced space
`μ_V⁻¹(0) / H` of the symplectic slice
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.`
`exists_openPartialHomeomorph_forall_exists_algEquiv_reducedSmoothGerms`), for the smooth structure
on `H` given by the closed-subgroup theorem (`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`), with
the homeomorphism `μ_V⁻¹(0) / H ≃ₜ V^H × C(L)`
(`TauCeti.CotangentBundle.exists_openPartialHomeomorph_prod_openCone_of_openPartialHomeomorph`).

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.`
  `exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone`: the reduced space `μ⁻¹(O) / G`
  at an embedded coadjoint orbit `O` is locally homeomorphic, near the orbit of any point `p` of
  `μ⁻¹(O)`, to `V^H × C(L)` with `L` compact, the orbit-type stratum of `p` going to
  `V^H × {apex}`.

## References

* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Sections 1 and 2 (cone-like stratified spaces and the local model).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, p. 8 (reduction at a locally closed coadjoint orbit) and Theorem 15.
-/

public section

noncomputable section

open Set MulAction Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open IsNondegenerate (SymplecticSliceModule)

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type u} {HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [MulAction G M] [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm IM M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The singular reduced space at an embedded coadjoint orbit is cone-like at every point**
(Sjamaar–Lerman, Bates–Lerman). Let a Lie group `G` act smoothly and properly on `M`, preserving a
closed nondegenerate two-form `σ`, with coadjoint-equivariant moment map `μ`, and let the orbit map
`[g] ↦ Ad*_g c` of the coadjoint orbit `O` of `c` be a topological embedding, for instance because
`O` is locally closed and `G` is σ-compact, or because `c` is fixed by the coadjoint action. Let
`p ∈ μ⁻¹(O)`, and let `V` be the symplectic slice at `p`, with the fixed vectors `V^H` of the
stabilizer `H = G_p`. Then there are a compact space `L` and a homeomorphism `χ` from an open
neighbourhood of `G · p` in the reduced space `μ⁻¹(O) / G` onto an open subset of `V^H × C(L)`,
with `χ (G · p) = (0, apex)`. For `G · x` in its source, `χ (G · x)` lies over the apex exactly
when `G_x` is conjugate to `H`. Off the apex the orbit type is constant along the rays of the cone:
there are subgroups `S l` of `G`, for `l ∈ L`, such that `G_x` is conjugate to `S l` whenever
`χ (G · x) = (u, (t, l))` with `t > 0`. -/
theorem exists_openPartialHomeomorph_orbitRelQuotient_prod_openCone
    [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]
    (h : σ.IsEquivariantMomentMap μ) (hσc : σ.IsClosed) (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {c : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hO : IsEmbedding ((Lie.coadjointRepresentation ℝ I G).orbitMap c)) {p : M}
    (hp : p ∈ h.orbitPreimageSubMulAction c) :
    haveI := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
    ∃ (L : Type u) (_ : TopologicalSpace L), CompactSpace L ∧
      ∃ χ : OpenPartialHomeomorph (orbitRel.Quotient G (h.orbitPreimageSubMulAction c))
          ((Representation.ofDistribMulAction ℝ (stabilizer G p)
            (SymplecticSliceModule I G hσ p)).invariants × OpenCone L),
        (Quotient.mk _ ⟨p, hp⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hp⟩) = (0, OpenCone.apex L)) ∧
        ∃ S : L → Subgroup G, ∀ (x : M) (hx : x ∈ h.orbitPreimageSubMulAction c),
          Quotient.mk _ ⟨x, hx⟩ ∈ χ.source →
            ((χ (Quotient.mk _ ⟨x, hx⟩)).2 = OpenCone.apex L ↔
              ∃ g : G, stabilizer G x = (stabilizer G p).map (MulAut.conj g).toMonoidHom) ∧
            ∀ (l : L) (t : NNReal), 0 < t → (χ (Quotient.mk _ ⟨x, hx⟩)).2 = OpenCone.mk l t →
              ∃ g : G, stabilizer G x = (S l).map (MulAut.conj g).toMonoidHom := by
  -- The stabilizer is compact and closed, hence a Lie group by the closed-subgroup theorem.
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  have hcl : IsClosed ((stabilizer G p : Subgroup G) : Set G) := isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := I) (I' := IM) (n := ∞) p).continuous
  let d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hcl
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have : CompactSpace (stabilizer G p) :=
    isCompact_iff_compactSpace.mp (ProperSMul.isCompact_stabilizer p)
  have := SymplecticSliceModule.fact_mpullback_smul_stabilizer (I := I) (x := p) hσG
  -- The largest norm along orbits is a cone gauge on the zero level of the normal representation
  -- on the symplectic slice, and its link has compact orbit space.
  have hω := SymplecticSliceModule.symplecticForm_smul_smul (I := I) (G := G) hσ (x := p)
  have hρ := SymplecticForm.isConeGauge_orbitSupNorm_normalZeroLevel
    𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (stabilizer G p)).toSubmodule) hω
  -- Compose the chart with values in the reduced space of the slice with
  -- `μ_V⁻¹(0) / H ≃ₜ V^H × C(L)`.
  obtain ⟨χ₀, hχ₀p, -, hχ₀⟩ :=
    h.exists_openPartialHomeomorph_forall_exists_algEquiv_reducedSmoothGerms ⟨hσc, hσ⟩ hσG hO hp d
  obtain ⟨χ, hχp, hχ⟩ :=
    CotangentBundle.exists_openPartialHomeomorph_prod_openCone_of_openPartialHomeomorph (I := I)
      hω (ProperSMul.isCompact_stabilizer p) hρ χ₀ (fun _ ↦ hχ₀p)
      fun x hx v hv ↦ hχ₀ ⟨x, hx⟩ ⟨v, hv⟩
  exact ⟨_, _, hρ.compactSpace_orbitRelQuotient_link
    (SymplecticForm.isClosed_normalZeroLevel _ hω), χ, hχp hp,
    fun l ↦ (stabilizer (stabilizer G p) (l.out : SymplecticSliceModule I G hσ p)).map
      (stabilizer G p).subtype, fun x hx hxχ ↦ ⟨(hχ x hx hxχ).1, fun l t ht hl ↦
        (hχ x hx hxχ).2 l.out t ht (hl.trans (by rw [Quotient.out_eq]))⟩⟩

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
