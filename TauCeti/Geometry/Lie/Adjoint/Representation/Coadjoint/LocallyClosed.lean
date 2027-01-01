/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.OrbitSpace
public import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.GroupAction.LocallyClosedOrbit

/-!
# Locally closed coadjoint orbits are embedded

Let `G` be a σ-compact real Lie group with Lie algebra `𝔤 = GroupLieAlgebra I G`, and give the
dual `𝔤*` its module topology, its unique Hausdorff vector-space topology. The orbit map
`ι_ν : G ⧸ G_ν → 𝔤*`, `[g] ↦ Ad*_g ν` (`Representation.orbitMap`), is a continuous injection onto
the coadjoint orbit of `ν`, but for a noncompact group it need not be a topological embedding: a
coadjoint orbit need not even be locally closed in `𝔤*`. This file shows that local closedness is
the only obstruction:

`ι_ν` is a topological embedding exactly when its image, the coadjoint orbit of `ν`, is locally
closed in `𝔤*` (`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff`). The same holds
for the orbit read through any homeomorphism out of `𝔤*`, such as coordinates in a basis or the
identification with the continuous dual
(`Module.Dual.isEmbedding_homeomorph_comp_orbitMap_coadjointRepresentation_iff`). In the
coordinates dual to a finite basis `b` of `𝔤`, the orbit map is `[g] ↦ (Ad*_g ν (b i))ᵢ`
(`Module.Dual.equivFunHomeomorph_dualBasis_comp_orbitMap_coadjointRepresentation`), and it is an
embedding exactly when `ι_ν` is
(`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_apply_basis_iff`). Whether `ι_ν` is an
embedding depends only on the orbit of `ν` (`Representation.isEmbedding_orbitMap_of_mem_range`).

The coadjoint action is jointly continuous (`TauCeti.Lie.continuous_coadjointRepresentation_apply`)
and `𝔤*` is locally compact, so this is the open mapping theorem for orbits of σ-compact groups
(`TauCeti.isEmbedding_iff_isLocallyClosed_range`). For a compact group every coadjoint orbit is
compact, hence closed
(`Module.Dual.isClosed_range_orbitMap_coadjointRepresentation_of_compactSpace`). A noncompact
group can have orbits that are locally closed but not closed: the coadjoint orbit of a nonzero
nilpotent element of `𝔰𝔩(2, ℝ)` is one half of the punctured nilpotent cone, which is open in its
closure, so its orbit map is an embedding
(`Matrix.SpecialLinearGroup.isEmbedding_orbitMap_coadjointRepresentation_tracePairing_single`).

## References

* J. Glimm, *Locally compact transformation groups*, Transactions of the American Mathematical
  Society 101 (1961), 124–138, Theorem 1.
* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

noncomputable section

open Function Module Topology TauCeti TauCeti.Lie
open scoped Manifold ContDiff

/-- **Embeddedness of an orbit map depends only on the orbit.** Let a group `G` with continuous
multiplication act linearly on a topological module through `ρ`. If the orbit map `[g] ↦ ρ g v` of
`G ⧸ G_v` is a topological embedding, then so is the orbit map of every point `w` of the orbit of
`v`: for `w = ρ g v` the two differ by the homeomorphism `[x] ↦ [x g]` from `G ⧸ G_w` to
`G ⧸ G_v`. -/
theorem Representation.isEmbedding_orbitMap_of_mem_range {k G V : Type*} [Semiring k] [Group G]
    [TopologicalSpace G] [ContinuousMul G] [AddCommMonoid V] [Module k V] [TopologicalSpace V]
    {ρ : Representation k G V} {v w : V} (hw : w ∈ Set.range (ρ.orbitMap v))
    (hv : IsEmbedding (ρ.orbitMap v)) : IsEmbedding (ρ.orbitMap w) := by
  obtain ⟨x, rfl⟩ := hw
  induction x using QuotientGroup.induction_on with | H g =>
  rw [orbitMap_mk]
  let φ : G ⧸ ρ.stabilizer (ρ g v) ≃ₜ G ⧸ ρ.stabilizer v :=
    { toFun := Quotient.map' (· * g) fun a b hab ↦ by
        rw [QuotientGroup.leftRel_apply, mem_stabilizer] at hab ⊢
        simpa [mul_assoc] using congrArg (ρ g⁻¹) hab
      invFun := Quotient.map' (· * g⁻¹) fun a b hab ↦ by
        rw [QuotientGroup.leftRel_apply, mem_stabilizer] at hab ⊢
        simpa [mul_assoc] using congrArg (ρ g) hab
      left_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with | H a => simp [Quotient.map'_mk'']
      right_inv := fun q ↦ by
        induction q using QuotientGroup.induction_on with | H a => simp [Quotient.map'_mk'']
      continuous_toFun := (continuous_mul_const g).quotient_map' _
      continuous_invFun := (continuous_mul_const g⁻¹).quotient_map' _ }
  convert hv.comp φ.isEmbedding using 1
  ext q
  induction q using QuotientGroup.induction_on with | H a =>
  simp [φ, Quotient.map'_mk'']

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]

/-- **A coadjoint orbit is embedded exactly when it is locally closed.** For a σ-compact real Lie
group `G` and the module topology on `𝔤*`, the orbit map `[g] ↦ Ad*_g ν` of `G ⧸ G_ν` is a
topological embedding if and only if its image, the coadjoint orbit of `ν`, is locally closed. -/
theorem isEmbedding_orbitMap_coadjointRepresentation_iff [SigmaCompactSpace G]
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsEmbedding ((coadjointRepresentation ℝ I G).orbitMap ν) ↔
      IsLocallyClosed (Set.range ((coadjointRepresentation ℝ I G).orbitMap ν)) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  -- `𝔤*` is locally compact and Hausdorff, as a finite-dimensional space with its module topology.
  have : LocallyCompactSpace (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    ModuleTopology.locallyCompactSpace (Module.finBasis ℝ _)
  have : T2Space (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    ModuleTopology.t2Space (Module.finBasis ℝ _)
  -- The coadjoint representation as a continuous action on `𝔤*`, with `g • μ = Ad*_g μ`
  -- (`MulAction.compHom_smul_def` and `Module.End.smul_def`).
  let : MulAction G (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    MulAction.compHom _ (coadjointRepresentation ℝ I G)
  have : ContinuousSMul G (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    ⟨by simpa only [MulAction.compHom_smul_def, Module.End.smul_def] using
      continuous_coadjointRepresentation_apply⟩
  exact isEmbedding_iff_isLocallyClosed_range ((coadjointRepresentation ℝ I G).orbitMap_injective ν)
    fun g q ↦ by
      rw [MulAction.compHom_smul_def, Module.End.smul_def]
      exact (coadjointRepresentation ℝ I G).orbitMap_smul ν g q

/-- **A coadjoint orbit read through a homeomorphism is embedded exactly when it is locally
closed.** For a σ-compact real Lie group `G`, the module topology on `𝔤*` and a homeomorphism
`e : 𝔤* ≃ₜ F`, such as coordinates in a basis or the identification with the continuous dual, the
map `[g] ↦ e (Ad*_g ν)` of `G ⧸ G_ν` is a topological embedding if and only if its image is
locally closed in `F`. -/
theorem isEmbedding_homeomorph_comp_orbitMap_coadjointRepresentation_iff [SigmaCompactSpace G]
    {F : Type*} [TopologicalSpace F] (e : Module.Dual ℝ (GroupLieAlgebra I G) ≃ₜ F)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsEmbedding (e ∘ (coadjointRepresentation ℝ I G).orbitMap ν) ↔
      IsLocallyClosed (Set.range (e ∘ (coadjointRepresentation ℝ I G).orbitMap ν)) := by
  rw [e.comp_isEmbedding_iff, isEmbedding_orbitMap_coadjointRepresentation_iff, Set.range_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [← e.preimage_symm] using h.preimage e.symm.continuous
  · simpa only [e.preimage_image] using h.preimage e.continuous

omit [FiniteDimensional ℝ E] in
/-- **A coadjoint orbit in coordinates.** In the coordinates dual to a finite basis `b` of `𝔤`,
for the module topology on `𝔤*`, the orbit map `[g] ↦ Ad*_g ν` is `[g] ↦ (Ad*_g ν (b i))ᵢ`. -/
theorem equivFunHomeomorph_dualBasis_comp_orbitMap_coadjointRepresentation {κ : Type*}
    [Finite κ] [DecidableEq κ] (b : Basis κ ℝ (GroupLieAlgebra I G))
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    ModuleTopology.equivFunHomeomorph b.dualBasis ∘ (coadjointRepresentation ℝ I G).orbitMap ν =
      fun o i ↦ (coadjointRepresentation ℝ I G).orbitMap ν o (b i) :=
  funext fun o ↦ funext fun i ↦ by simp

omit [FiniteDimensional ℝ E] in
/-- **Embedded coadjoint orbits in coordinates.** For a finite basis `b` of `𝔤` and the module
topology on `𝔤*`, the orbit map `[g] ↦ Ad*_g ν` is a topological embedding if and only if it is
one in the coordinates dual to `b`, that is, `[g] ↦ (Ad*_g ν (b i))ᵢ` is one. -/
theorem isEmbedding_orbitMap_coadjointRepresentation_apply_basis_iff {κ : Type*} [Finite κ]
    (b : Basis κ ℝ (GroupLieAlgebra I G)) (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsEmbedding (fun o i ↦ (coadjointRepresentation ℝ I G).orbitMap ν o (b i)) ↔
      IsEmbedding ((coadjointRepresentation ℝ I G).orbitMap ν) := by
  classical
  rw [← equivFunHomeomorph_dualBasis_comp_orbitMap_coadjointRepresentation b ν,
    Homeomorph.comp_isEmbedding_iff]

/-- **The coadjoint orbits of a compact group are closed.** For a compact real Lie group `G` and
the module topology on `𝔤*`, the coadjoint orbit of `ν`, the image of the orbit map
`[g] ↦ Ad*_g ν`, is compact, hence closed. -/
theorem isClosed_range_orbitMap_coadjointRepresentation_of_compactSpace [CompactSpace G]
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsClosed (Set.range ((coadjointRepresentation ℝ I G).orbitMap ν)) := by
  have : T2Space (Module.Dual ℝ (GroupLieAlgebra I G)) :=
    ModuleTopology.t2Space (Module.finBasis ℝ _)
  rw [Representation.range_orbitMap]
  exact (isCompact_range (continuous_coadjointRepresentation_apply.comp
    (continuous_id.prodMk continuous_const))).isClosed

end Module.Dual
