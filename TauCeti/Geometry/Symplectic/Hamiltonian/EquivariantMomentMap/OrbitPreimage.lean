/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.LocallyClosed
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
public import TauCeti.Topology.Algebra.GroupAction.Orbit.Fiber

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.OrbitSpace

/-!
# The reduced space at a value as the orbit space of the preimage of its coadjoint orbit

Let a Lie group `G` act smoothly on a manifold `M` with a coadjoint-equivariant moment map
`μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), fix `c ∈ 𝔤*` with coadjoint
stabilizer `G_c` and coadjoint orbit `O = G · c`. The reduced space at `c` is the orbit space
`μ⁻¹(c) / G_c` of the level (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`).
The preimage `μ⁻¹(O)` is a `G`-invariant subset of `M`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitPreimageSubMulAction`), and every `G`-orbit in
it meets the level in exactly one `G_c`-orbit, so as sets

`μ⁻¹(c) / G_c = μ⁻¹(O) / G`.

No regularity of `c` and no properness or freeness of the action is assumed, so this applies to
the singular reduced spaces, which are not manifolds. This file shows that the identification is a
homeomorphism for the quotient topologies whenever the orbit `O` is locally closed in `𝔤*` and `G`
is σ-compact (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelOrbitRelQuotientHomeomorph`), and
that then `μ⁻¹(c) / G_c → M / G` is a topological embedding
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isEmbedding_orbitRelQuotientMap_levelSubMulAction`).
This holds in particular for a compact group, whose coadjoint orbits are compact, hence closed
(`isEmbedding_orbitRelQuotientMap_levelSubMulAction_of_compactSpace`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).

The orbit space `μ⁻¹(O) / G` is σ-compact when `M` is, since it is a continuous image of the closed
level `μ⁻¹(c)`. If `O` is locally closed and `M` is finite-dimensional, it is also locally compact,
since `μ⁻¹(O)` is then a locally closed subset of `M`
(`sigmaCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction` and
`locallyCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). With Hausdorffness, which holds for a proper
action, this makes the singular reduced space paracompact.

Local closedness of `O` is what makes the orbit map `G / G_c → O` a homeomorphism
(`Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff`), and the identification is then
the general statement for the fibre of an equivariant map over an embedded orbit
(`SubMulAction.fiberOrbitRelQuotientHomeomorph`). Thus the topology of the singular reduced space
at `c`, and of its pieces, may be computed either on the level `μ⁻¹(c)` with the group `G_c` or on
`μ⁻¹(O)` with the whole group `G`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitPreimageSubMulAction`: the preimage `μ⁻¹(O)`
  of the coadjoint orbit of `c`, as a `G`-invariant subset of `M`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelOrbitRelQuotientHomeomorph`: for a locally
  closed orbit, the homeomorphism `μ⁻¹(c) / G_c ≃ₜ μ⁻¹(O) / G`.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitPreimageSubMulAction_apply_eq_of_mem`: the
  preimage `μ⁻¹(O)` is the preimage of the coadjoint orbit of the value of any of its points.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isEmbedding_orbitRelQuotientMap_levelSubMulAction`:
  for a locally closed orbit, `μ⁻¹(c) / G_c → M / G` is a topological embedding.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelOrbitRelQuotientHomeomorph_symm_mk`: the
  inverse homeomorphism sends the `G`-orbit of `x` with `μ x = Ad*_g c` to the `G_c`-orbit of
  `g⁻¹ • x`.
* `sigmaCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction`: for a σ-compact `M`, the orbit
  space `μ⁻¹(O) / G` is σ-compact.
* `locallyCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction`: for a locally closed orbit and
  a finite-dimensional `M`, the orbit space `μ⁻¹(O) / G` is locally compact.

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific Journal
  of Mathematics 181 (1997), 201–229, p. 8 (reduction at a locally closed coadjoint orbit).
* J.-P. Ortega, T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in Mathematics
  222, Birkhäuser, 2004, Section 6.1 (point and orbit reduction).
-/

public section

noncomputable section

open MulAction Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The preimage of a coadjoint orbit -/

variable (c) in
/-- **The preimage of a coadjoint orbit as a `G`-space.** The preimage `μ⁻¹(O)` of the coadjoint
orbit `O = G · c` under an equivariant moment map, as a `G`-invariant subset of `M`. -/
def orbitPreimageSubMulAction (h : σ.IsEquivariantMomentMap μ) : SubMulAction G M where
  carrier := μ ⁻¹' range ((Lie.coadjointRepresentation ℝ I G).orbitMap c)
  smul_mem' g x := by
    rintro ⟨q, hq⟩
    exact ⟨g • q, by rw [h.apply_smul, Representation.orbitMap_smul, hq]⟩

/-- The underlying set of `orbitPreimageSubMulAction` is the preimage of the coadjoint orbit. -/
@[simp]
theorem coe_orbitPreimageSubMulAction (h : σ.IsEquivariantMomentMap μ) :
    (h.orbitPreimageSubMulAction c : Set M) =
      μ ⁻¹' range ((Lie.coadjointRepresentation ℝ I G).orbitMap c) :=
  (rfl)

/-- A point lies in the preimage of the coadjoint orbit of `c` exactly when its value is
`Ad*_g c` for some `g`. -/
@[simp]
theorem mem_orbitPreimageSubMulAction (h : σ.IsEquivariantMomentMap μ) {x : M} :
    x ∈ h.orbitPreimageSubMulAction c ↔ ∃ g : G, Lie.coadjointRepresentation ℝ I G g c = μ x := by
  rw [← SetLike.mem_coe, coe_orbitPreimageSubMulAction, mem_preimage,
    Representation.range_orbitMap, mem_range]

/-- The level `μ⁻¹(c)` lies in the preimage `μ⁻¹(O)` of the coadjoint orbit of `c`. -/
theorem mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction (h : σ.IsEquivariantMomentMap μ)
    {x : M} (hx : x ∈ h.levelSubMulAction c) : x ∈ h.orbitPreimageSubMulAction c :=
  h.mem_orbitPreimageSubMulAction.2
    ⟨1, by rw [map_one, one_apply_eq_self, h.mem_levelSubMulAction.1 hx]⟩

/-- A point whose value is `ι_O(o)` for a point `o` of the coadjoint orbit `O = G ⧸ G_c`, read
through the orbit map `ι_O`, lies in the preimage `μ⁻¹(O)`. -/
theorem mem_orbitPreimageSubMulAction_of_apply_eq_orbitMap (h : σ.IsEquivariantMomentMap μ)
    {x : M} {o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c}
    (hx : μ x = (Lie.coadjointRepresentation ℝ I G).orbitMap c o) :
    x ∈ h.orbitPreimageSubMulAction c := by
  rw [← SetLike.mem_coe, coe_orbitPreimageSubMulAction]
  exact ⟨o, hx.symm⟩

/-- The preimage `μ⁻¹(O)` of the coadjoint orbit `O` of `c` is the preimage of the coadjoint orbit
of `μ(p)`, for every point `p` of `μ⁻¹(O)`. -/
theorem orbitPreimageSubMulAction_apply_eq_of_mem (h : σ.IsEquivariantMomentMap μ) {p : M}
    (hp : p ∈ h.orbitPreimageSubMulAction c) :
    h.orbitPreimageSubMulAction (μ p) = h.orbitPreimageSubMulAction c := by
  have hpO : μ p ∈ range ((Lie.coadjointRepresentation ℝ I G).orbitMap c) :=
    mem_preimage.1 ((Set.ext_iff.1 h.coe_orbitPreimageSubMulAction p).1 hp)
  refine SetLike.coe_injective ?_
  rw [coe_orbitPreimageSubMulAction, coe_orbitPreimageSubMulAction,
    Representation.range_orbitMap_eq_of_mem_range hpO]

/-- At a value `c` fixed by the coadjoint action, the coadjoint orbit of `c` is `{c}`, so a point
lies in its preimage exactly when it lies on the level `μ = c`. -/
theorem mem_orbitPreimageSubMulAction_iff_of_forall_eq (h : σ.IsEquivariantMomentMap μ)
    (hc : ∀ g : G, Lie.coadjointRepresentation ℝ I G g c = c) {x : M} :
    x ∈ h.orbitPreimageSubMulAction c ↔ μ x = c :=
  h.mem_orbitPreimageSubMulAction.trans
    ⟨fun ⟨g, hg⟩ ↦ hg.symm.trans (hc g), fun hx ↦ ⟨1, (hc 1).trans hx.symm⟩⟩

/-- The coadjoint orbit of `0` is `{0}`, so its preimage is the zero level `μ⁻¹(0)`.

The priority is high so that simp uses this form, `μ x = 0`, before the general
`mem_orbitPreimageSubMulAction` turns membership into `0 = μ x`. -/
@[simp high]
theorem mem_orbitPreimageSubMulAction_zero (h : σ.IsEquivariantMomentMap μ) {x : M} :
    x ∈ h.orbitPreimageSubMulAction 0 ↔ μ x = 0 :=
  h.mem_orbitPreimageSubMulAction_iff_of_forall_eq fun _ ↦ map_zero _

/-! ### The level as the fibre over an embedded orbit -/

/-- The moment map is equivariant along the orbit map of `c`. -/
private theorem apply_smul_eq_orbitMap_smul (h : σ.IsEquivariantMomentMap μ) (g : G) (x : M)
    (q : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c)
    (hx : μ x = (Lie.coadjointRepresentation ℝ I G).orbitMap c q) :
    μ (g • x) = (Lie.coadjointRepresentation ℝ I G).orbitMap c (g • q) := by
  rw [h.apply_smul, hx, Representation.orbitMap_smul]

/-- The level is the fibre of the moment map over the base point of the coadjoint orbit. -/
private theorem mem_levelSubMulAction_iff_eq_orbitMap (h : σ.IsEquivariantMomentMap μ) (x : M) :
    x ∈ h.levelSubMulAction c ↔
      μ x = (Lie.coadjointRepresentation ℝ I G).orbitMap c
        ((1 : G) : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer c) := by
  rw [mem_levelSubMulAction, Representation.orbitMap_mk, map_one, one_apply_eq_self]

section LocallyClosed

variable [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))] [SigmaCompactSpace G]

/-- **The reduced space at a locally closed coadjoint orbit embeds in the orbit space.** Let `G`
be a σ-compact Lie group acting smoothly on `M` with an equivariant moment map `μ`. If the
coadjoint orbit of `c` is locally closed in `𝔤*`, the map `μ⁻¹(c) / G_c → M / G` sending the
`G_c`-orbit of a point of the level to its `G`-orbit is a topological embedding. The value `c`
need not be regular. -/
theorem isEmbedding_orbitRelQuotientMap_levelSubMulAction (h : σ.IsEquivariantMomentMap μ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) :
    IsEmbedding (h.levelSubMulAction c).orbitRelQuotientMap := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  exact (h.levelSubMulAction c).isEmbedding_orbitRelQuotientMap_of_isEmbedding
    h.toIsMomentMap.continuous
    ((Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff c).2 hO)
    h.apply_smul_eq_orbitMap_smul h.mem_levelSubMulAction_iff_eq_orbitMap

variable (c) in
/-- **The reduced space at a locally closed coadjoint orbit.** Let `G` be a σ-compact Lie group
acting smoothly on `M` with an equivariant moment map `μ`, and let the coadjoint orbit `O` of `c`
be locally closed in `𝔤*`. Then sending the `G_c`-orbit of a point of the level `μ⁻¹(c)` to its
`G`-orbit is a homeomorphism `μ⁻¹(c) / G_c ≃ₜ μ⁻¹(O) / G`. The value `c` need not be regular. -/
def levelOrbitRelQuotientHomeomorph (h : σ.IsEquivariantMomentMap μ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) :
    orbitRel.Quotient ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) ≃ₜ
      orbitRel.Quotient G (h.orbitPreimageSubMulAction c) :=
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  (h.levelSubMulAction c).fiberOrbitRelQuotientHomeomorph (h.orbitPreimageSubMulAction c)
    h.toIsMomentMap.continuous
    ((Module.Dual.isEmbedding_orbitMap_coadjointRepresentation_iff c).2 hO)
    h.apply_smul_eq_orbitMap_smul h.mem_levelSubMulAction_iff_eq_orbitMap fun _ ↦ Iff.rfl

/-- The homeomorphism `μ⁻¹(c) / G_c ≃ₜ μ⁻¹(O) / G` sends the `G_c`-orbit of a point `z` of the
level to the `G`-orbit of `z`. -/
@[simp]
theorem levelOrbitRelQuotientHomeomorph_mk (h : σ.IsEquivariantMomentMap μ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c)))
    (z : h.levelSubMulAction c) :
    h.levelOrbitRelQuotientHomeomorph c hO (Quotient.mk _ z) =
      Quotient.mk _
        ⟨(z : M), h.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction z.property⟩ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  exact SubMulAction.fiberOrbitRelQuotientHomeomorph_mk _ _ _ _ _ _ _ z

/-- The inverse of the homeomorphism `μ⁻¹(c) / G_c ≃ₜ μ⁻¹(O) / G` sends the `G`-orbit of a point
`x` with `μ x = Ad*_g c` to the `G_c`-orbit of the point `g⁻¹ • x` of the level. -/
theorem levelOrbitRelQuotientHomeomorph_symm_mk (h : σ.IsEquivariantMomentMap μ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c)))
    (x : h.orbitPreimageSubMulAction c) {g : G}
    (hg : Lie.coadjointRepresentation ℝ I G g c = μ x) :
    (h.levelOrbitRelQuotientHomeomorph c hO).symm (Quotient.mk _ x) =
      Quotient.mk _ ⟨g⁻¹ • (x : M), h.mem_levelSubMulAction.2 (by
        rw [h.apply_smul, ← hg, Representation.inv_self_apply])⟩ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  exact SubMulAction.fiberOrbitRelQuotientHomeomorph_symm_mk _ _ _ _ _ _ _ x
    (by rw [Representation.orbitMap_mk, hg])

end LocallyClosed

/-- **The reduced space is σ-compact.** Let a Lie group `G` act smoothly on a σ-compact manifold
`M` with an equivariant moment map `μ`. Then the orbit space `μ⁻¹(O) / G` of the preimage of the
coadjoint orbit `O` of `c` is σ-compact: every `G`-orbit in `μ⁻¹(O)` meets the level `μ⁻¹(c)`,
which is closed in `M`, so `μ⁻¹(O) / G` is a continuous image of the σ-compact space `μ⁻¹(c)`. -/
theorem sigmaCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction [SigmaCompactSpace M]
    (h : σ.IsEquivariantMomentMap μ) :
    SigmaCompactSpace (orbitRel.Quotient G (h.orbitPreimageSubMulAction c)) := by
  have hc : IsClosed (h.levelSubMulAction c : Set M) := by
    rw [coe_levelSubMulAction]
    exact h.toIsMomentMap.isClosed_preimage_singleton c
  have : SigmaCompactSpace (h.levelSubMulAction c) := hc.sigmaCompactSpace
  -- Send a point of the level to its `G`-orbit in `μ⁻¹(O)`.
  let f (z : h.levelSubMulAction c) : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) :=
    Quotient.mk _ ⟨z, h.mem_orbitPreimageSubMulAction_of_mem_levelSubMulAction z.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨x⟩
    obtain ⟨g, hg⟩ := h.mem_orbitPreimageSubMulAction.1 x.property
    refine ⟨⟨g⁻¹ • (x : M), h.mem_levelSubMulAction.2 ?_⟩, Quotient.sound ⟨g⁻¹, rfl⟩⟩
    rw [h.apply_smul, ← hg, Representation.inv_self_apply]
  rw [← isSigmaCompact_univ_iff, ← hf.range_eq]
  exact isSigmaCompact_range (continuous_quotient_mk'.comp (continuous_subtypeVal.subtype_mk _))

section LocallyCompact

variable [FiniteDimensional ℝ E'] [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]

/-- **The reduced space at a locally closed coadjoint orbit is locally compact.** Let a Lie group
`G` act smoothly on a finite-dimensional manifold `M` with an equivariant moment map `μ`. If the
coadjoint orbit `O` of `c` is locally closed in `𝔤*`, then the orbit space `μ⁻¹(O) / G` is locally
compact: `μ⁻¹(O)` is a locally closed subset of the locally compact space `M`, and the quotient map
by a group action is open. -/
theorem locallyCompactSpace_orbitRelQuotient_orbitPreimageSubMulAction
    (h : σ.IsEquivariantMomentMap μ)
    (hO : IsLocallyClosed (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) :
    LocallyCompactSpace (orbitRel.Quotient G (h.orbitPreimageSubMulAction c)) := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I'
  have : LocallyCompactSpace (h.orbitPreimageSubMulAction c) :=
    (hO.preimage h.toIsMomentMap.continuous).locallyCompactSpace
  exact MulAction.isOpenQuotientMap_quotientMk.locallyCompactSpace

end LocallyCompact

/-- **The reduced space for a compact group embeds in the orbit space.** For a compact Lie group
acting smoothly on `M` with an equivariant moment map `μ`, the map `μ⁻¹(c) / G_c → M / G` is a
topological embedding for every value `c`: the coadjoint orbit of `c` is compact, hence closed. -/
theorem isEmbedding_orbitRelQuotientMap_levelSubMulAction_of_compactSpace [CompactSpace G]
    (h : σ.IsEquivariantMomentMap μ) : IsEmbedding (h.levelSubMulAction c).orbitRelQuotientMap := by
  -- The statement does not involve a topology on `𝔤*`; use its module topology.
  let := moduleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))
  have : IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G)) := ⟨rfl⟩
  exact h.isEmbedding_orbitRelQuotientMap_levelSubMulAction
    (Module.Dual.isClosed_range_orbitMap_coadjointRepresentation_of_compactSpace c).isLocallyClosed

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
