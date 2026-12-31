/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Manifold.GroupAction.Quotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ReducedForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Submanifold

import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Descent
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Submersion
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.Instances.PUnit
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# The Marsden–Weinstein–Meyer reduced space

Let a Lie group `G` act smoothly and properly by symplectomorphisms on a symplectic manifold
`(M, σ)`, with coadjoint-equivariant moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). Write `G_c` for the coadjoint stabilizer of
`c ∈ 𝔤*`, with Lie algebra `𝔤_c = {ξ | ⁅ξ, c⁆ = 0}`, and let `c` be a regular value of `μ` such
that `G_c` acts freely on the level `Z = μ⁻¹(c)`. The **Marsden–Weinstein–Meyer theorem** says
that the reduced space `Z / G_c` is a smooth manifold, of dimension `dim M - dim 𝔤 - dim 𝔤_c` when
`Z` is nonempty, carrying a unique symplectic form `ω_red` with

`π^* ω_red = i^* σ`,

for the orbit projection `π : Z → Z / G_c` and the inclusion `i : Z → M`. This file assembles it:

* If `G` acts freely at every point of `Z`, then `c` is a regular value
  (`forall_differential_surjective_of_stabilizer_eq_bot`) and `G_c` acts freely on `Z`
  (`isCancelSMul_levelSubMulAction`).
* As `c` is a regular value, `Z` is an embedded submanifold of `M` with tangent spaces `ker dμ`.
  Its regular-level atlas (`TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`) is carried to
  the `G_c`-space `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulActionChartedSpace`).
* Give `G_c` an embedded Lie subgroup structure `d`, for instance that of the closed-subgroup
  theorem (`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed` with
  `TauCeti.Lie.isClosed_stabilizer_coadjointRepresentation`). Then `G_c` acts smoothly, properly and
  freely on `Z`, and the quotient manifold theorem (`ProperSMul.instIsManifoldOrbitRelQuotient`)
  makes `Z / G_c` a smooth manifold
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isManifold_orbitRelQuotient`) for which `π` is a
  submersion
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isSubmersion_quotientMk_levelSubMulAction`).
* The kernel of `dπ_z` is the orbit tangent space of `G_c` at `z`. The inclusion is
  `G_c`-equivariant and the differential of `G_c → G` maps `Lie(G_c)` onto `𝔤_c`, so the
  inclusion carries this orbit tangent space injectively onto `𝔤_c · z`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.map_mfderiv_coe_orbitTangent_levelSubMulAction`).
  So **the vertical vectors of `π` are those that `di` sends into `𝔤_c · z`**
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.ker_mfderiv_quotientMk_levelSubMulAction`).

These are the level data of `existsUnique_isSymplectic_mpullback_eq_mpullback`
(`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ReducedForm`), which descends `i^* σ` to the
reduced symplectic form.

## Main results

All declarations except the last two are in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `levelSubMulActionChartedSpace`, `isManifold_levelSubMulAction`,
  `isSmoothEmbedding_coe_levelSubMulAction`, `range_mfderiv_coe_levelSubMulAction`: the regular
  level `μ⁻¹(c)`, as a `G_c`-space, is an embedded submanifold with tangent spaces `ker dμ`.
* `contMDiff_levelSubMulActionSubtype`: its `G_c`-equivariant inclusion into `M` is smooth.
* `isSubmersion_levelSubMulAction_punit`: the map from the regular level to the point is a
  submersion.
* `orbitRelQuotientChartedSpace`, `isManifold_orbitRelQuotient`,
  `isSubmersion_quotientMk_levelSubMulAction`: the reduced space `μ⁻¹(c) / G_c` is a smooth
  manifold and the orbit projection is a submersion.
* `diffeomorphOfOrbitSubmersion`, `diffeomorphOfOrbitSubmersion_mk`: a surjective submersion out
  of the level whose fibres are the `G_c`-orbits descends to a diffeomorphism of the reduced space.
* `map_mfderiv_coe_orbitTangent_levelSubMulAction`: the inclusion carries the orbit directions
  of `G_c` on the level onto `𝔤_c · z`.
* `ker_bilinFormAt_mpullback_coe_levelSubMulAction`: where `σ` is nondegenerate, the null
  directions of the level form are the orbit directions of `G_c`.
* `mpullback_coe_levelSubMulAction_apply_eq_zero_of_mem_orbitTangent`,
  `mpullback_smul_mpullback_coe_levelSubMulAction`: the level form vanishes on the orbit directions
  of `G_c`, for any `σ`, and is invariant under `G_c` when `G` preserves `σ`.
* `mpullback_mpullback_eq_of_eventually_smul_eq`: maps into the level related by a varying element
  of `G_c`, such as the transitions between slices, pull the level form back to the same form.
* `ker_mfderiv_quotientMk_levelSubMulAction`: the vertical directions of the orbit projection.
* `contMDiffSMul_orbitRelQuotient`, `contMDiffConstSMul_orbitRelQuotient`: a smooth action on the
  level commuting with `G_c`, or an action by smooth maps commuting with it, descends to one on the
  reduced space.
* `existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`: **the Marsden–Weinstein–Meyer
  theorem**, the unique reduced symplectic form.
* `mpullback_quotientMk_comp_eq`: a map into the level, read in the reduced space, pulls a
  two-form `τ` with `π^* τ = i^* σ`, such as the reduced form, back to the pullback of `σ`.
* `finrank_quotientModelSpace_add_finrank_add_finrank_lieAnnihilator`: when the level is nonempty,
  the reduced space has dimension `dim M - dim 𝔤 - dim 𝔤_c`.
* `TauCeti.SmoothTwoForm.IsMomentMap.mpullback_apply_eq_zero_of_mem_orbitTangent`: more generally,
  for the whole group `G` and a moment map `μ` that need not be equivariant, the pullback of `σ`
  along any smooth `G`-equivariant map into a level vanishes on the orbit directions.
* `TauCeti.SmoothTwoForm.IsMomentMap.ker_bilinFormAt_mpullback_eq_orbitTangent`: if moreover the map
  is an immersion with tangent image `ker dμ` and `σ` is nondegenerate, the orbit directions are
  exactly the null directions of the pullback.

## References

* J. Marsden, A. Weinstein, *Reduction of symplectic manifolds with symmetry*, Reports on
  Mathematical Physics 5 (1974), 121–130.
* K. Meyer, *Symmetries and integrals in mechanics*, in *Dynamical Systems* (M. Peixoto, ed.),
  Academic Press, 1973, 259–273.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the proof of the Marsden–Weinstein–Meyer theorem).
-/

public section

noncomputable section

universe u

open Module
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {n : ℕ}

/-! ### The level as a manifold -/

/-- The points of the `G_c`-space `μ⁻¹(c)` are those of the subtype `{x // μ x = c}`. -/
private def levelSubMulActionHomeomorph (h : σ.IsEquivariantMomentMap μ) :
    h.levelSubMulAction c ≃ₜ {x : M // μ x = c} :=
  (Homeomorph.refl M).subtype fun _ ↦ h.mem_levelSubMulAction

omit [I'.Boundaryless] in
private theorem coe_levelSubMulActionHomeomorph (h : σ.IsEquivariantMomentMap μ)
    (z : h.levelSubMulAction c) : (levelSubMulActionHomeomorph h z : M) = z :=
  (rfl)

variable (c) in
/-- **The atlas of the level `μ⁻¹(c)` as a `G_c`-space.** The regular-level atlas
`TauCeti.SmoothTwoForm.IsMomentMap.levelChartedSpace`, modelled on `Fin n → ℝ` for
`n = dim M - dim 𝔤`, carried to the `G_c`-space
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction` along the identity of points. -/
@[instance_reducible]
def levelSubMulActionChartedSpace (h : σ.IsEquivariantMomentMap μ)
    (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
    (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n) :
    ChartedSpace (Fin n → ℝ) (h.levelSubMulAction c) :=
  letI := h.toIsMomentMap.levelChartedSpace hreg hn
  (levelSubMulActionHomeomorph h).pullbackChartedSpace

variable (h : σ.IsEquivariantMomentMap μ)

section Level

variable (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)

/-- The two atlases of the level are identified by the identity of points. -/
private def levelSubMulActionDiffeomorph :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.toIsMomentMap.levelChartedSpace hreg hn
    h.levelSubMulAction c ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ {x : M // μ x = c} :=
  letI := h.toIsMomentMap.levelChartedSpace hreg hn
  (levelSubMulActionHomeomorph h).pullbackDiffeomorph _ _

private theorem coe_comp_levelSubMulActionDiffeomorph :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.toIsMomentMap.levelChartedSpace hreg hn
    Subtype.val ∘ h.levelSubMulActionDiffeomorph hreg hn =
      (Subtype.val : h.levelSubMulAction c → M) := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.toIsMomentMap.levelChartedSpace hreg hn
  funext z
  rw [Function.comp_apply, levelSubMulActionDiffeomorph, Homeomorph.coe_pullbackDiffeomorph,
    coe_levelSubMulActionHomeomorph]

/-- **A regular level is a smooth manifold**, as a `G_c`-space, for the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulActionChartedSpace`. -/
theorem isManifold_levelSubMulAction :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (h.levelSubMulAction c) :=
  letI := h.toIsMomentMap.levelChartedSpace hreg hn
  letI := h.toIsMomentMap.isManifold_level hreg hn
  (levelSubMulActionHomeomorph h).pullback_isManifold _ _

/-- **A regular level is an embedded submanifold**, as a `G_c`-space: its inclusion into `M` is a
smooth embedding. -/
theorem isSmoothEmbedding_coe_levelSubMulAction :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) I' ∞
      (Subtype.val : h.levelSubMulAction c → M) := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.toIsMomentMap.levelChartedSpace hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  rw [← h.coe_comp_levelSubMulActionDiffeomorph hreg hn]
  exact isSmoothEmbedding_comp_diffeomorph _
    (h.toIsMomentMap.isSmoothEmbedding_coe_level hreg hn)

/-- **The inclusion of a regular level is smooth**, as the `G_c`-equivariant map
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulActionSubtype`. -/
theorem contMDiff_levelSubMulActionSubtype :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    ContMDiff 𝓘(ℝ, Fin n → ℝ) I' ∞ (h.levelSubMulActionSubtype c) := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  rw [coe_levelSubMulActionSubtype]
  exact (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff

/-- **The tangent space of a regular level is the kernel of `dμ`**, for the level as a
`G_c`-space: at `z`, the differential of the inclusion has range `ker dμ_z`. -/
theorem range_mfderiv_coe_levelSubMulAction (z : h.levelSubMulAction c) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    LinearMap.range
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) z).toLinearMap =
      LinearMap.ker (h.differential z) := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.toIsMomentMap.levelChartedSpace hreg hn
  rw [← h.coe_comp_levelSubMulActionDiffeomorph hreg hn,
    ((h.levelSubMulActionDiffeomorph hreg hn).isLocalDiffeomorph _).range_mfderiv_comp (by simp)]
  exact h.toIsMomentMap.range_mfderiv_coe_level hreg hn _

/-- **The map from a regular level to the point is a submersion**, for the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulActionChartedSpace`. When the level is a
single orbit, this map presents the reduced space as a point. -/
theorem isSubmersion_levelSubMulAction_punit :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, PUnit.{u + 1}) ∞
      fun _ : h.levelSubMulAction c ↦ PUnit.unit :=
  letI := h.levelSubMulActionChartedSpace c hreg hn
  haveI := h.isManifold_levelSubMulAction hreg hn
  Manifold.isSubmersion_punit _

end Level

/-! ### The reduced space -/

section Quotient

variable [ProperSMul G M]
  (hreg : ∀ x, μ x = c → Function.Surjective (h.differential x))
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)]
  (hn : finrank ℝ E' - finrank ℝ (GroupLieAlgebra I G) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData I ((Lie.coadjointRepresentation ℝ I G).stabilizer c) F)

omit [FiniteDimensional ℝ F]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- The hypotheses of the quotient manifold theorem for the action of `G_c`, with the Lie group
structure `d`, on the regular level `μ⁻¹(c)`, other than freeness. -/
private theorem quotient_hypotheses :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    LieGroup 𝓘(ℝ, F) ∞ ((Lie.coadjointRepresentation ℝ I G).stabilizer c) ∧
      IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (h.levelSubMulAction c) ∧
      ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ) ∞
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) ∧
      ProperSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) :=
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  ⟨d.lieGroup, h.isManifold_levelSubMulAction hreg hn,
    h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn),
    h.properSMul_levelSubMulAction⟩

variable (c) in
/-- **The atlas of the reduced space** `μ⁻¹(c) / G_c`: the slice charts of the quotient manifold
theorem `ProperSMul.orbitRelQuotientChartedSpace`, for the free and proper action of the coadjoint
stabilizer `G_c`, with the Lie group structure `d`, on the regular level `μ⁻¹(c)`. If `G` acts
freely on the level, then `c` is a regular value
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_of_stabilizer_eq_bot`)
and `G_c` acts freely on the level
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_levelSubMulAction`). -/
@[instance_reducible]
def orbitRelQuotientChartedSpace :
    ChartedSpace (ProperSMul.QuotientModelSpace F (Fin n → ℝ))
      (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c)) :=
  letI := d.chartedSpace
  letI := h.levelSubMulActionChartedSpace c hreg hn
  haveI := (h.quotient_hypotheses hreg hn d).1
  haveI := (h.quotient_hypotheses hreg hn d).2.1
  haveI := (h.quotient_hypotheses hreg hn d).2.2.1
  haveI := (h.quotient_hypotheses hreg hn d).2.2.2
  ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F)
    ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ) (h.levelSubMulAction c)

/-- **The reduced space is a smooth manifold** `μ⁻¹(c) / G_c`, for the atlas
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitRelQuotientChartedSpace`. -/
theorem isManifold_orbitRelQuotient :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    IsManifold 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞
      (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c)) := by
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  obtain ⟨_, _, _, _⟩ := h.quotient_hypotheses hreg hn d
  exact ProperSMul.instIsManifoldOrbitRelQuotient

/-- **Commuting actions descend smoothly to the reduced space.** A smooth action of `L` on the
regular level `μ⁻¹(c)` commuting with that of `G_c` induces a smooth action `l • [z] = [l • z]` on
the reduced space `μ⁻¹(c) / G_c`. -/
theorem contMDiffSMul_orbitRelQuotient {EL HL L : Type*} [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace L] [ChartedSpace HL L]
    [SMul L (h.levelSubMulAction c)]
    [SMulCommClass L ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    ContMDiffSMul IL 𝓘(ℝ, Fin n → ℝ) ∞ L (h.levelSubMulAction c) →
      ContMDiffSMul IL 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞ L
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)) := by
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  obtain ⟨_, _, _, _⟩ := h.quotient_hypotheses hreg hn d
  intro
  exact ProperSMul.contMDiffSMul_orbitRelQuotient le_rfl

/-- **Commuting actions by smooth maps descend to the reduced space.** An action of `L` on the
regular level `μ⁻¹(c)` by smooth maps commuting with that of `G_c` induces an action
`l • [z] = [l • z]` on the reduced space `μ⁻¹(c) / G_c` by smooth maps. -/
theorem contMDiffConstSMul_orbitRelQuotient {L : Type*} [SMul L (h.levelSubMulAction c)]
    [SMulCommClass L ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    ContMDiffConstSMul 𝓘(ℝ, Fin n → ℝ) ∞ L (h.levelSubMulAction c) →
      ContMDiffConstSMul 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞ L
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)) := by
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  obtain ⟨_, _, _, _⟩ := h.quotient_hypotheses hreg hn d
  intro
  exact ProperSMul.contMDiffConstSMul_orbitRelQuotient le_rfl

/-- **The orbit projection onto the reduced space is a smooth submersion.** -/
theorem isSubmersion_quotientMk_levelSubMulAction :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)) ∞
      (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c))) := by
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  obtain ⟨_, _, _, _⟩ := h.quotient_hypotheses hreg hn d
  exact ProperSMul.isSubmersion_quotientMk

variable (c) in
/-- **The reduced space is the target of any orbit submersion.** If `p : μ⁻¹(c) → Q` is a
surjective smooth submersion whose fibres are the orbits of the coadjoint stabilizer `G_c`, then `p`
descends to a diffeomorphism `μ⁻¹(c) / G_c ≃ Q` sending `[z]` to `p z`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.diffeomorphOfOrbitSubmersion_mk`): this is
`ProperSMul.diffeomorphOfOrbitSubmersion` for the reduced space. -/
def diffeomorphOfOrbitSubmersion
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (p : h.levelSubMulAction c → Q)
    (hp : letI := h.levelSubMulActionChartedSpace c hreg hn
      Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ) JQ ∞ p)
    (hp_surj : Function.Surjective p)
    (hfib : ∀ z z', p z = p z' ↔ ∃ k : (Lie.coadjointRepresentation ℝ I G).stabilizer c,
      k • z' = z) :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c) ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)), JQ⟯ Q :=
  letI := d.chartedSpace
  letI := h.levelSubMulActionChartedSpace c hreg hn
  haveI := (h.quotient_hypotheses hreg hn d).1
  haveI := (h.quotient_hypotheses hreg hn d).2.1
  haveI := (h.quotient_hypotheses hreg hn d).2.2.1
  haveI := (h.quotient_hypotheses hreg hn d).2.2.2
  letI := h.orbitRelQuotientChartedSpace c hreg hn d
  ProperSMul.diffeomorphOfOrbitSubmersion 𝓘(ℝ, F) le_rfl p hp hp_surj hfib

/-- The diffeomorphism of the reduced space induced by an orbit submersion `p` sends the orbit
`[z]` to `p z`. -/
@[simp]
theorem diffeomorphOfOrbitSubmersion_mk
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (p : h.levelSubMulAction c → Q)
    (hp : letI := h.levelSubMulActionChartedSpace c hreg hn
      Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ) JQ ∞ p)
    (hp_surj : Function.Surjective p)
    (hfib : ∀ z z', p z = p z' ↔ ∃ k : (Lie.coadjointRepresentation ℝ I G).stabilizer c,
      k • z' = z)
    (z : h.levelSubMulAction c) :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    h.diffeomorphOfOrbitSubmersion c hreg hn d p hp hp_surj hfib (Quotient.mk _ z) = p z := by
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  obtain ⟨_, _, _, _⟩ := h.quotient_hypotheses hreg hn d
  exact ProperSMul.diffeomorphOfOrbitSubmersion_mk 𝓘(ℝ, F) le_rfl p hp hp_surj hfib z

/-- Composing the diffeomorphism of the reduced space induced by an orbit submersion `p` with the
orbit projection recovers `p`. -/
@[simp]
theorem diffeomorphOfOrbitSubmersion_comp_mk
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (p : h.levelSubMulAction c → Q)
    (hp : letI := h.levelSubMulActionChartedSpace c hreg hn
      Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ) JQ ∞ p)
    (hp_surj : Function.Surjective p)
    (hfib : ∀ z z', p z = p z' ↔ ∃ k : (Lie.coadjointRepresentation ℝ I G).stabilizer c,
      k • z' = z) :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    ⇑(h.diffeomorphOfOrbitSubmersion c hreg hn d p hp hp_surj hfib) ∘
      Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c)) = p := by
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  obtain ⟨_, _, _, _⟩ := h.quotient_hypotheses hreg hn d
  exact ProperSMul.diffeomorphOfOrbitSubmersion_comp_mk 𝓘(ℝ, F) le_rfl p hp hp_surj hfib

/-- The inverse of the diffeomorphism of the reduced space induced by an orbit submersion `p`
sends `p z` back to the orbit `[z]`. -/
@[simp]
theorem diffeomorphOfOrbitSubmersion_symm_apply
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {JQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    (p : h.levelSubMulAction c → Q)
    (hp : letI := h.levelSubMulActionChartedSpace c hreg hn
      Manifold.IsSubmersion 𝓘(ℝ, Fin n → ℝ) JQ ∞ p)
    (hp_surj : Function.Surjective p)
    (hfib : ∀ z z', p z = p z' ↔ ∃ k : (Lie.coadjointRepresentation ℝ I G).stabilizer c,
      k • z' = z)
    (z : h.levelSubMulAction c) :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    (h.diffeomorphOfOrbitSubmersion c hreg hn d p hp hp_surj hfib).symm (p z) =
      Quotient.mk _ z := by
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  obtain ⟨_, _, _, _⟩ := h.quotient_hypotheses hreg hn d
  exact ProperSMul.diffeomorphOfOrbitSubmersion_symm_apply 𝓘(ℝ, F) le_rfl p hp hp_surj hfib z

omit [ProperSMul G M] [FiniteDimensional ℝ F]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- **The orbit directions of the stabilizer on the level.** At a point `z` of the level
`μ⁻¹(c)`, the differential of the inclusion `i` of the level carries the orbit tangent space of
the coadjoint stabilizer `G_c`, with the Lie group structure `d`, onto `𝔤_c · z`: the inclusion
is `G_c`-equivariant, and the differential of `G_c → G` maps `Lie(G_c)` onto `𝔤_c`. -/
theorem map_mfderiv_coe_orbitTangent_levelSubMulAction (z : h.levelSubMulAction c) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    ((InfinitesimalAction.fundamental 𝓘(ℝ, F)
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
        (h.levelSubMulAction c)).orbitTangent z).map
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) z).toLinearMap =
      (lieAnnihilator ℝ (GroupLieAlgebra I G) c).toSubmodule.map
        ((InfinitesimalAction.fundamental I G I' M).eval z) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  set φ := ((Lie.coadjointRepresentation ℝ I G).stabilizer c).subtype.groupLieAlgebraMap
    𝓘(ℝ, F) I
  -- The differential of `G_c → G` maps `Lie(G_c)` onto `𝔤_c`.
  have hφ : φ.range = (lieAnnihilator ℝ (GroupLieAlgebra I G) c).toSubmodule :=
    Lie.range_groupLieAlgebraMap_subtype_stabilizer_coadjointRepresentation d
  -- The inclusion carries the generator of `ξ ∈ Lie(G_c)` to the generator of `φ ξ ∈ 𝔤`.
  have hcomm := fun ξ ↦ mfderiv_fundamentalVectorField_of_map_smul_monoidHom (I := 𝓘(ℝ, F))
    (IR := I) ((Lie.coadjointRepresentation ℝ I G).stabilizer c).subtype
    (hemb.contMDiff.mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)
      z).mdifferentiableAt (by simp))
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞)
      (z : M)).mdifferentiableAt (by simp))
    (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun g ↦ SubMulAction.val_smul g z) ξ
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ _).1 hu
    refine ⟨φ ξ, hφ ▸ ⟨ξ, rfl⟩, ?_⟩
    rw [InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply,
      InfinitesimalAction.fundamental_apply]
    exact (hcomm ξ).symm
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨ξ, rfl⟩ := (hφ ▸ hη : η ∈ φ.range)
    refine ⟨_, InfinitesimalAction.mem_orbitTangent _ _ ξ, ?_⟩
    rw [InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply,
      InfinitesimalAction.fundamental_apply]
    exact hcomm ξ

omit [ProperSMul G M] [FiniteDimensional ℝ F]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- **The null directions of the level form are the stabilizer orbit directions.** At a point
`z` of the regular level `μ⁻¹(c)` where `σ` is nondegenerate, the kernel of the level form
`i^* σ` at `z` is the orbit tangent space of the coadjoint stabilizer `G_c`, with the Lie group
structure `d`. Here `i` is the inclusion of the level. -/
theorem ker_bilinFormAt_mpullback_coe_levelSubMulAction (z : h.levelSubMulAction c)
    (hσz : (σ.bilinFormAt (z : M)).Nondegenerate) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    LinearMap.ker ((SmoothForm.mpullback (Subtype.val : h.levelSubMulAction c → M)
        (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ).bilinFormAt z) =
      (InfinitesimalAction.fundamental 𝓘(ℝ, F)
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
        (h.levelSubMulAction c)).orbitTangent z := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  have hdi := hemb.isImmersion.mfderiv_injective (by simp) z
  -- The kernel of `i^* σ` at `z` is the preimage of `𝔤_c · z`, which is `Lie(G_c) · z`.
  rw [h.toIsMomentMap.ker_bilinFormAt_mpullback hemb.contMDiff hσz
    (h.momentCocycle_eq_zero z) (h.range_mfderiv_coe_levelSubMulAction hreg hn z),
    h.mem_levelSubMulAction.1 z.property,
    ← h.map_mfderiv_coe_orbitTangent_levelSubMulAction hreg hn d z,
    Submodule.comap_map_eq_of_injective hdi]

omit [ProperSMul G M] [FiniteDimensional ℝ F]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- **The level form vanishes on the stabilizer orbit directions.** At a point `z` of the regular
level `μ⁻¹(c)`, the level form `i^* σ` vanishes as soon as one of its arguments lies in the orbit
tangent space of the coadjoint stabilizer `G_c`, with the Lie group structure `d`: the inclusion
`i` carries such a vector to `ξ_M(z)` with `ξ ∈ 𝔤_c`, and `σ(ξ_M, di w) = ⟨dμ (di w), ξ⟩ = 0`
since `di w` is tangent to the level. Unlike
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.ker_bilinFormAt_mpullback_coe_levelSubMulAction`,
this needs no nondegeneracy of `σ`. -/
theorem mpullback_coe_levelSubMulAction_apply_eq_zero_of_mem_orbitTangent
    (z : h.levelSubMulAction c) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    ∀ (v : Fin 2 → TangentSpace 𝓘(ℝ, Fin n → ℝ) z) (j : Fin 2),
      v j ∈ (InfinitesimalAction.fundamental 𝓘(ℝ, F)
          ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
          (h.levelSubMulAction c)).orbitTangent z →
        (SmoothForm.mpullback (Subtype.val : h.levelSubMulAction c → M)
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ).val z v = 0 := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  -- `σ(di u, di w) = 0` for an orbit direction `u` of `G_c`.
  have key (u w : TangentSpace 𝓘(ℝ, Fin n → ℝ) z) (hu : u ∈ (InfinitesimalAction.fundamental
      𝓘(ℝ, F) ((Lie.coadjointRepresentation ℝ I G).stabilizer c) 𝓘(ℝ, Fin n → ℝ)
      (h.levelSubMulAction c)).orbitTangent z) :
      SmoothBundleForm.eval₂ (SmoothForm.mpullback _ hemb.contMDiff σ) z u w = 0 := by
    obtain ⟨ξ, -, hξ⟩ :=
      (h.map_mfderiv_coe_orbitTangent_levelSubMulAction hreg hn d z).le ⟨u, hu, rfl⟩
    rw [SmoothForm.eval₂_mpullback, ← ContinuousLinearMap.coe_coe, ← hξ,
      InfinitesimalAction.eval_apply, ← h.differential_apply_eq_eval₂]
    exact LinearMap.congr_fun
      ((h.range_mfderiv_coe_levelSubMulAction hreg hn z).le ⟨w, rfl⟩) ξ
  -- So the orbit tangent space of `G_c` lies in the null space of `i^* σ` at `z`.
  exact fun v j hj ↦ SmoothTwoForm.apply_eq_zero_of_le_ker_bilinFormAt
    (fun u hu ↦ SmoothForm.mem_ker_bilinFormAt_iff.2 fun w ↦ by
      rw [← SmoothBundleForm.eval₂_apply, key u w hu]) v hj

omit [ProperSMul G M] [FiniteDimensional ℝ F]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- **The level form is invariant under the stabilizer.** If `G` preserves `σ`, then every element
`k` of the coadjoint stabilizer `G_c`, with the Lie group structure `d`, preserves the level form
`i^* σ` on `μ⁻¹(c)`, since the inclusion `i` intertwines the actions of `k`. -/
theorem mpullback_smul_mpullback_coe_levelSubMulAction
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (k : (Lie.coadjointRepresentation ℝ I G).stabilizer c) :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    haveI := d.finiteDimensional
    haveI := d.lieGroup
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal
      (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn)
    SmoothForm.mpullback (fun z : h.levelSubMulAction c ↦ k • z)
        (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k)
        (SmoothForm.mpullback (Subtype.val : h.levelSubMulAction c → M)
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ) =
      SmoothForm.mpullback (Subtype.val : h.levelSubMulAction c → M)
        (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  rw [SmoothForm.mpullback_mpullback_of_comp_eq _ hemb.contMDiff hemb.contMDiff
    (ContMDiffSMul.contMDiff_const_smul (I := I) ((k : _) : G)) (funext fun z ↦ ?_), hG]
  simp only [Function.comp_apply]
  rw [SubMulAction.val_smul, Subgroup.smul_def]

omit [ProperSMul G M] [FiniteDimensional ℝ F]
  [IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c)] in
/-- **The slice forms agree along the transitions between slices.** Let `s₁ : P → μ⁻¹(c)` and
`s₂ : S → μ⁻¹(c)` be maps into the regular level, such as two slices, and let a map `γ` to the
coadjoint stabilizer `G_c` and a map `φ : P → S` satisfy `γ v • s₁ v = s₂ (φ v)` for `v` near
`v₁`, with `γ`, `s₁` and `φ` differentiable at `v₁` and `s₂` differentiable at `φ v₁`. Then `φ`
pulls the form `(i ∘ s₂)^* σ` back to `(i ∘ s₁)^* σ` at `v₁`, for the inclusion `i` of the level:
the level form is `G_c`-invariant and vanishes on the orbit directions of `G_c`, so the varying
group element `γ v` is invisible to it. The group `G` only has to preserve `σ`; no nondegeneracy
is needed. -/
theorem mpullback_mpullback_eq_of_eventually_smul_eq
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {J : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {JS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    {s₁ : P → h.levelSubMulAction c} {s₂ : S → h.levelSubMulAction c}
    {γ : P → (Lie.coadjointRepresentation ℝ I G).stabilizer c} {φ : P → S} {v₁ : P} :
    letI := d.chartedSpace
    letI := h.levelSubMulActionChartedSpace c hreg hn
    MDifferentiableAt J 𝓘(ℝ, F) γ v₁ → MDifferentiableAt J 𝓘(ℝ, Fin n → ℝ) s₁ v₁ →
      MDifferentiableAt J JS φ v₁ → MDifferentiableAt JS 𝓘(ℝ, Fin n → ℝ) s₂ (φ v₁) →
      (∀ᶠ v in 𝓝 v₁, γ v • s₁ v = s₂ (φ v)) →
      TauCeti.mpullback J JS φ (TauCeti.mpullback JS I' (fun w ↦ (s₂ w : M)) σ.val) v₁ =
        TauCeti.mpullback J I' (fun v ↦ (s₁ v : M)) σ.val v₁ := by
  let := d.chartedSpace
  have := d.finiteDimensional
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  intro hγ hs₁ hφ hs₂ hrel
  have hi (z : h.levelSubMulAction c) :
      MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) z :=
    hemb.contMDiff.mdifferentiableAt (by simp)
  -- `s₁` and `s₂ ∘ φ` are related by `γ`, so they pull the level form `i^* σ`, which is
  -- `G_c`-invariant and vanishes on the orbit directions, back to the same form at `v₁`.
  have hinv (k : (Lie.coadjointRepresentation ℝ I G).stabilizer c) :
      TauCeti.mpullback 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (fun z : h.levelSubMulAction c ↦ k • z)
        (SmoothForm.mpullback (Subtype.val : h.levelSubMulAction c → M) hemb.contMDiff σ).val =
        (SmoothForm.mpullback (Subtype.val : h.levelSubMulAction c → M) hemb.contMDiff σ).val := by
    rw [← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k),
      h.mpullback_smul_mpullback_coe_levelSubMulAction hreg hn d hG k]
  have hβ := RoughForm.mpullback_eq_of_eventually_smul_eq (I := 𝓘(ℝ, F))
    (congrFun (hinv (γ v₁)) (s₁ v₁))
    (h.mpullback_coe_levelSubMulAction_apply_eq_zero_of_mem_orbitTangent hreg hn d _) hγ hs₁
    (f₂ := s₂ ∘ φ) hrel
  rw [SmoothForm.coe_mpullback] at hβ
  -- Both sides are these pullbacks, by the chain rule through the inclusion `i`; the maps
  -- `fun w ↦ (s₂ w : M)` of the statement are the composites `Subtype.val ∘ s₂` by definition.
  calc TauCeti.mpullback J JS φ (TauCeti.mpullback JS I' (Subtype.val ∘ s₂) σ.val) v₁
      = TauCeti.mpullback J JS φ (TauCeti.mpullback JS 𝓘(ℝ, Fin n → ℝ) s₂
          (TauCeti.mpullback 𝓘(ℝ, Fin n → ℝ) I' Subtype.val σ.val)) v₁ :=
        mpullback_apply_congr (mpullback_comp_at hs₂ (hi _) σ.val)
    _ = TauCeti.mpullback J 𝓘(ℝ, Fin n → ℝ) (s₂ ∘ φ)
          (TauCeti.mpullback 𝓘(ℝ, Fin n → ℝ) I' Subtype.val σ.val) v₁ :=
        (mpullback_comp_at hφ hs₂ _).symm
    _ = TauCeti.mpullback J 𝓘(ℝ, Fin n → ℝ) s₁
          (TauCeti.mpullback 𝓘(ℝ, Fin n → ℝ) I' Subtype.val σ.val) v₁ := hβ
    _ = TauCeti.mpullback J I' (Subtype.val ∘ s₁) σ.val v₁ := (mpullback_comp_at hs₁ (hi _) _).symm

/-- **The vertical directions of the reduced space are the stabilizer orbit directions.** At a
point `z` of the level, a tangent vector is in the kernel of the differential of the orbit
projection `μ⁻¹(c) → μ⁻¹(c) / G_c` exactly when the differential of the inclusion `i` sends it
into `𝔤_c · z`. -/
theorem ker_mfderiv_quotientMk_levelSubMulAction (z : h.levelSubMulAction c) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c))) z).ker =
      ((lieAnnihilator ℝ (GroupLieAlgebra I G) c).toSubmodule.map
        ((InfinitesimalAction.fundamental I G I' M).eval z)).comap
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I' (Subtype.val : h.levelSubMulAction c → M) z).toLinearMap := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  obtain ⟨_, _, _, _⟩ := h.quotient_hypotheses hreg hn d
  have hdi := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).isImmersion.mfderiv_injective
    (by simp) z
  rw [ProperSMul.ker_mfderiv_quotientMk,
    ← h.map_mfderiv_coe_orbitTangent_levelSubMulAction hreg hn d z,
    Submodule.comap_map_eq_of_injective hdi]

/-- **The Marsden–Weinstein–Meyer theorem.** Let a Lie group `G` act smoothly and properly by
symplectomorphisms on a symplectic manifold `(M, σ)`, with coadjoint-equivariant moment map `μ`,
let `c` be a regular value of `μ`, and let the coadjoint stabilizer `G_c` act freely on the level
`μ⁻¹(c)`. Then the reduced space `μ⁻¹(c) / G_c`, the orbit space of `G_c` acting on the level,
carries a unique symplectic form `ω_red` with `π^* ω_red = i^* σ`, for the orbit projection
`π : μ⁻¹(c) → μ⁻¹(c) / G_c` and the inclusion `i : μ⁻¹(c) → M`. -/
theorem existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    letI := h.levelSubMulActionChartedSpace c hreg hn
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∃! η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)),
      η.IsSymplectic ∧
        SmoothForm.mpullback _
            (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let := d.chartedSpace
  have := d.lieGroup
  let := h.levelSubMulActionChartedSpace c hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have := h.contMDiffSMul_levelSubMulAction d.contMDiff_subtypeVal hemb
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  exact h.existsUnique_isSymplectic_mpullback_eq_mpullback hσ hG hemb.contMDiff
    (fun z ↦ h.mem_levelSubMulAction.1 z.property) (h.range_mfderiv_coe_levelSubMulAction hreg hn)
    (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d) Quotient.mk_surjective
    (h.ker_mfderiv_quotientMk_levelSubMulAction hreg hn d)
    (fun k ↦ ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k)
    (fun k z ↦ Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit z k)))
    (fun z z' hzz' ↦
      MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hzz'.symm)))
    Subtype.val fun k z ↦ SubMulAction.val_smul k z

/-- **Maps into the level, read in the reduced space.** Let `τ` be a two-form on the reduced
space `μ⁻¹(c) / G_c` with `π^* τ = i^* σ`, such as the reduced symplectic form. For a map `t` from
a manifold `X` into the level `μ⁻¹(c)`, smooth at `x` as a map into `M`, the map `π ∘ t` into the
reduced space pulls `τ` back to the pullback of `σ` along `i ∘ t` at `x`. -/
theorem mpullback_quotientMk_comp_eq
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    (τ : letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.levelSubMulAction c)))
    (hτ : letI := h.levelSubMulActionChartedSpace c hreg hn
      letI := h.orbitRelQuotientChartedSpace c hreg hn d
      haveI := h.isManifold_levelSubMulAction hreg hn
      haveI := h.isManifold_orbitRelQuotient hreg hn d
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff τ =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff σ)
    {t : X → h.levelSubMulAction c} {x : X}
    (ht : ContMDiffAt IX I' ∞ (Subtype.val ∘ t) x) :
    letI := h.orbitRelQuotientChartedSpace c hreg hn d
    TauCeti.mpullback IX 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (Quotient.mk _ ∘ t) τ.val x =
      TauCeti.mpullback IX I' (Subtype.val ∘ t) σ.val x := by
  let := h.levelSubMulActionChartedSpace c hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have := h.isManifold_levelSubMulAction hreg hn
  have := h.isManifold_orbitRelQuotient hreg hn d
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  have hπ := (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
  -- `t` is smooth into the level, since the level is embedded.
  have htZ : MDifferentiableAt IX 𝓘(ℝ, Fin n → ℝ) t x :=
    (hemb.contMDiffAt_iff_comp.2 ht).mdifferentiableAt (by simp)
  have hτ' := congrArg Subtype.val hτ
  simp only [SmoothForm.coe_mpullback] at hτ'
  rw [mpullback_comp_at htZ ((hπ _).mdifferentiableAt (by simp)), hτ',
    ← mpullback_comp_at htZ ((hemb.contMDiff _).mdifferentiableAt (by simp))]

include hreg hn d in
/-- **The dimension of the reduced space.** If the form is nondegenerate and the level `μ⁻¹(c)` is
nonempty, the reduced space `μ⁻¹(c) / G_c` has dimension `dim M - dim 𝔤 - dim 𝔤_c`: its model
space `ProperSMul.QuotientModelSpace F (Fin n → ℝ)` satisfies
`dim (μ⁻¹(c) / G_c) + dim 𝔤 + dim 𝔤_c = dim M`. -/
theorem finrank_quotientModelSpace_add_finrank_add_finrank_lieAnnihilator
    (hσ : σ.IsNondegenerate) (z : h.levelSubMulAction c) :
    finrank ℝ (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) + finrank ℝ (GroupLieAlgebra I G) +
      finrank ℝ (lieAnnihilator ℝ (GroupLieAlgebra I G) c) = finrank ℝ E' := by
  let := d.chartedSpace
  let := h.levelSubMulActionChartedSpace c hreg hn
  have hemb := h.isSmoothEmbedding_coe_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace c hreg hn d
  have hz : μ z = c := h.mem_levelSubMulAction.1 z.property
  exact h.toIsMomentMap.finrank_add_finrank_add_finrank_lieAnnihilator
    (hσ.nondegenerate_bilinFormAt z) hz (h.momentCocycle_eq_zero z)
    (h.range_mfderiv_coe_levelSubMulAction hreg hn z)
    (hemb.isImmersion.mfderiv_injective (by simp) z)
    ((h.toIsMomentMap.differential_surjective_iff (hσ.nondegenerate_bilinFormAt z)).1
      (hreg z hz))
    ((h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).surjective_mfderiv (by simp) z)
    (h.ker_mfderiv_quotientMk_levelSubMulAction hreg hn d z)

end Quotient

end IsEquivariantMomentMap

/-! ### Equivariant maps into a level -/

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
  [MulAction G P] [ContMDiffSMul I I' ∞ G P]
  {σ : SmoothTwoForm J M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {f : P → M}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **A form pulled back into a level vanishes on the orbit directions.** Let `μ` be a moment map
for the fundamental vector fields of `G` on `M`, and let `f : P → M` be a smooth `G`-equivariant
map into the level `μ⁻¹(c)`, such as the inclusion of a level. Then `f^* σ` vanishes at `z` as soon
as one of its arguments lies in the orbit tangent space `𝔤 · z` of `P`: `df` carries `ξ_P(z)` to
`ξ_M(f z)`, and `σ(ξ_M, df w) = d μ_ξ (df w)` is the derivative of the constant `μ_ξ ∘ f`. -/
theorem mpullback_apply_eq_zero_of_mem_orbitTangent
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hf : ContMDiff I' J ∞ f)
    (hfG : ∀ (g : G) (z : P), f (g • z) = g • f z) (hμf : ∀ z, μ (f z) = c) (z : P)
    (v : Fin 2 → TangentSpace I' z) (j : Fin 2)
    (hj : v j ∈ (InfinitesimalAction.fundamental I G I' P).orbitTangent z) :
    (SmoothForm.mpullback f hf σ).val z v = 0 := by
  -- `σ(df ξ_P, df w) = σ(ξ_M, df w) = d μ_ξ (df w) = d (μ_ξ ∘ f) w = 0`.
  have key (u w : TangentSpace I' z)
      (hu : u ∈ (InfinitesimalAction.fundamental I G I' P).orbitTangent z) :
      SmoothBundleForm.eval₂ (SmoothForm.mpullback f hf σ) z u w = 0 := by
    obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ z).1 hu
    have hfz : MDifferentiableAt I' J f z := hf.mdifferentiableAt (by simp)
    -- `df` carries the fundamental vector field of `P` to that of `M`.
    have hdf : mfderiv I' J f z (InfinitesimalAction.fundamental I G I' P ξ z) =
        InfinitesimalAction.fundamental I G J M ξ (f z) := by
      simpa only [InfinitesimalAction.fundamental_apply] using
        mfderiv_fundamentalVectorField_of_map_smul hfz
          ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) z).mdifferentiableAt
            (by simp)) (hfG · z) ξ
    -- `μ_ξ ∘ f` is constant on `P`, so its derivative vanishes.
    have hconst : mvfderiv I' ((fun y ↦ μ y ξ) ∘ f) z = 0 := by
      have : (fun y ↦ μ y ξ) ∘ f = fun _ ↦ c ξ := funext fun y ↦ by
        simp only [Function.comp_apply, hμf]
      rw [this, mvfderiv_const]
    rw [SmoothForm.eval₂_mpullback, hdf, h.eval₂_apply,
      ← mvfderiv_comp_apply z (h.mdifferentiableAt ξ (f z)) hfz, hconst]
    simp
  -- So the orbit tangent space lies in the null space of `f^* σ` at `z`.
  exact SmoothTwoForm.apply_eq_zero_of_le_ker_bilinFormAt
    (fun u hu ↦ SmoothForm.mem_ker_bilinFormAt_iff.2 fun w ↦ by
      rw [← SmoothBundleForm.eval₂_apply, key u w hu]) v hj

/-- **The null directions of the level form are the orbit directions.** Let `μ` be a moment map of
the action of a Lie group `G` on a finite-dimensional manifold, and let `f : P → M` be a smooth map
that is `G`-equivariant along the orbit of `z`, with injective differential at `z` whose image is
the kernel of `dμ`. Where `σ` is nondegenerate, the kernel of `f^* σ` at `z` is the tangent space of
the orbit of `z`. The action need not be free, or even locally free, `G` need not preserve `σ`, and
`μ` need not be equivariant. For an equivariant `μ`, the hypotheses on `f` make the value of `μ` at
`f z` fixed by the coadjoint action of `𝔤`; this is automatic for commutative `G`, and holds on the
zero level. -/
theorem ker_bilinFormAt_mpullback_eq_orbitTangent [FiniteDimensional ℝ F]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ) (hf : ContMDiff I' J ∞ f)
    {z : P} (hinj : Function.Injective (mfderiv I' J f z)) (hfG : ∀ g : G, f (g • z) = g • f z)
    (hσz : (σ.bilinFormAt (f z)).Nondegenerate)
    (hrange : LinearMap.range (mfderiv I' J f z).toLinearMap =
      LinearMap.ker (h.differential (f z))) :
    LinearMap.ker ((SmoothForm.mpullback f hf σ).bilinFormAt z) =
      (InfinitesimalAction.fundamental I G I' P).orbitTangent z := by
  rw [h.ker_bilinFormAt_mpullback_eq_comap_orbitTangent hf hσz hrange,
    orbitTangent_fundamental_eq_comap_of_map_smul hfG hinj]

end IsMomentMap

end SmoothTwoForm

end TauCeti
