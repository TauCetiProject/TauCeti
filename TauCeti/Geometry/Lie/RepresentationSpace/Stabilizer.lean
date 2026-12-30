/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RepresentationSpace.RegularLocus
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TauCeti.GroupTheory.GroupAction.Effective
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.FiniteIndex
import TauCeti.GroupTheory.GroupAction.ConjAct.HomCentralizer
import TauCeti.GroupTheory.GroupAction.ConjAct.HomStabilizer
import TauCeti.RepresentationTheory.Invariants
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Conjugation on the regular locus of a space of representations

Let `G` be a Lie group with Lie algebra `𝔤` and `Γ` a group. The stabilizer of a homomorphism
`ρ : Γ →* G` under conjugation by `G` is the centralizer `C(ρ)` of `ρ(Γ)`, whose Lie algebra is the
space of the vectors fixed by `Ad ∘ ρ`. So `ρ` is in the regular locus
(`TauCeti.Lie.homRegularLocus`) exactly when the Lie algebra of `C(ρ)` is central
(`TauCeti.Lie.mem_homRegularLocus_iff_lieSubalgebraOfSubgroup_centralizer_le`).

If `G` is compact and connected, this means that the residual group `C(ρ) / Z(G)` is finite
(`TauCeti.Lie.finite_centralizer_quotient_center_iff`). In that case the elements of `G` acting
trivially on a nonempty regular locus are exactly the central ones
(`TauCeti.Lie.ker_toPermHom_homRegularLocus`): they form a normal subgroup of `G` which is finite
modulo `Z(G)`, and `G` is connected. The action is that of the conjugation copy `ConjAct G`, which
has the group law and the charts of `G`. So the group acting faithfully on the regular locus is
`G ⧸ Z(G)`, and its stabilizer at `ρ` is the finite group `C(ρ) / Z(G)`
(`TauCeti.Lie.homRegularLocusStabilizerEquiv`).

The group `C(ρ) / Z(G)` can be nontrivial. For `G = SO(3)`, with trivial centre, and `ρ` with image
the diagonal matrices of `SO(3)`, a Klein four-group, it is that Klein four-group.

## Main definitions

* `TauCeti.Lie.homRegularLocusToConjugacyClass`: the map from the orbit space of the regular locus
  under conjugation to the space of all conjugacy classes of homomorphisms.
* `TauCeti.Lie.homRegularLocusStabilizerEquiv`: the stabilizer of `ρ` in the group acting
  faithfully is `C(ρ) / Z(G)`.

## Main results

* `TauCeti.Lie.finite_centralizer_quotient_center_iff`: for a compact connected group, `ρ` is in
  the regular locus exactly when `C(ρ) / Z(G)` is finite.
* `TauCeti.Lie.isOpenEmbedding_homRegularLocusToConjugacyClass`: the orbit space of the regular
  locus is open in the space of all conjugacy classes.
* `TauCeti.Lie.ker_toPermHom_homRegularLocus`: the kernel of the action is the centre.
* `TauCeti.Lie.finrank_lieSubalgebraOfSubgroup_ker_toPermHom_homRegularLocus`: the dimension of the
  kernel is that of the centre of the Lie algebra.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.3.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open LieAlgebra Module MulAction Set Topology
open scoped ContDiff Manifold TauCeti.PointwiseTopology

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Γ : Type*} [Group Γ] {ρ : Γ →* G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The centralizer of a representation -/

/-- **The regular locus in terms of the centralizer**: `ρ` is in the regular locus exactly when the
Lie algebra of the centralizer of its image is central, since that Lie algebra consists of the
vectors fixed by `Ad ∘ ρ`. -/
theorem mem_homRegularLocus_iff_lieSubalgebraOfSubgroup_centralizer_le [T2Space G] :
    ρ ∈ homRegularLocus I G Γ ↔
      lieSubalgebraOfSubgroup (I := I) (Subgroup.centralizer (range ρ)) ≤
        (center ℝ (LeftInvariantDerivation I G) :
          LieSubalgebra ℝ (LeftInvariantDerivation I G)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  -- A derivation is in the Lie algebra of the centralizer exactly when its value at `1` is fixed.
  have hmem (X : LeftInvariantDerivation I G) :
      X ∈ lieSubalgebraOfSubgroup (I := I) (Subgroup.centralizer (range ρ)) ↔
        e X ∈ Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) := by
    rw [← MonoidHom.subtype_comp_rangeRestrict ρ, ← MonoidHom.comp_assoc,
      Representation.invariants_comp_of_surjective _ _ ρ.rangeRestrict_surjective,
      mem_invariants_adjointRepresentation_comp_subtype_iff,
      mem_lieSubalgebraOfSubgroup (Set.isClosed_centralizer _),
      MonoidHom.subtype_comp_rangeRestrict, MonoidHom.coe_range]
    exact forall_congr' fun t ↦ by
      rw [lieExp_eq_mulInvariantExp, map_smul, leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  rw [mem_homRegularLocus_iff]
  refine ⟨fun h X hX ↦ ?_, fun h Y hY ↦ ?_⟩
  · exact (LieEquiv.apply_mem_center_iff e).1 (h ((hmem X).1 hX))
  · rw [← e.apply_symm_apply Y] at hY ⊢
    exact (LieEquiv.apply_mem_center_iff e).2 (h ((hmem _).2 hY))

/-- **For a compact connected group the regular locus consists of the `ρ` with finite residual
group** `C(ρ) / Z(G)`, where `C(ρ)` is the centralizer of the image of `ρ`. -/
theorem finite_centralizer_quotient_center_iff [CompactSpace G] [PreconnectedSpace G] :
    Finite (Subgroup.centralizer (range ρ) ⧸
        (Subgroup.center G).subgroupOf (Subgroup.centralizer (range ρ))) ↔
      ρ ∈ homRegularLocus I G Γ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  rw [mem_homRegularLocus_iff_lieSubalgebraOfSubgroup_centralizer_le,
    ← lieSubalgebraOfSubgroup_center]
  exact finite_quotient_subgroupOf_iff_lieSubalgebraOfSubgroup_le Subgroup.isClosed_center
    (Set.isClosed_centralizer _).isCompact

/-! ### The action by conjugation -/

variable (I G Γ) in
/-- The map from the orbit space of the regular locus under conjugation to the space of conjugacy
classes of homomorphisms `Γ →* G`. -/
def homRegularLocusToConjugacyClass :
    orbitRel.Quotient (ConjAct G) (homRegularLocus I G Γ) → MonoidHom.ConjugacyClass Γ G :=
  (homRegularLocus I G Γ).subtype.orbitRelQuotientMap

/-- The map to the conjugacy classes sends the orbit of `ρ` to the conjugacy class of `ρ`. -/
@[simp]
theorem homRegularLocusToConjugacyClass_mk (ρ : homRegularLocus I G Γ) :
    homRegularLocusToConjugacyClass I G Γ (Quotient.mk _ ρ) = ρ.val.conjugacyClass :=
  ((homRegularLocus I G Γ).subtype.orbitRelQuotientMap_mk ρ).trans
    (MonoidHom.quotient_mk_eq_conjugacyClass _)

/-- The map from the orbit space of the regular locus to the space of conjugacy classes is
injective. It is an open embedding, by
`TauCeti.Lie.isOpenEmbedding_homRegularLocusToConjugacyClass`. -/
theorem homRegularLocusToConjugacyClass_injective :
    Function.Injective (homRegularLocusToConjugacyClass I G Γ) :=
  (homRegularLocus I G Γ).subtype.orbitRelQuotientMap_injective Subtype.val_injective
    Function.surjective_id

/-- **The orbit space of the regular locus is open in the space of all conjugacy classes** of
homomorphisms. -/
theorem isOpenEmbedding_homRegularLocusToConjugacyClass :
    IsOpenEmbedding (homRegularLocusToConjugacyClass I G Γ) := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul I ∞
  refine ⟨(homRegularLocus I G Γ).subtype.isEmbedding_orbitRelQuotientMap .subtypeVal
    Function.surjective_id, ?_⟩
  have h : range (homRegularLocusToConjugacyClass I G Γ) =
      Quotient.mk (orbitRel (ConjAct G) (Γ →* G)) '' (homRegularLocus I G Γ : Set (Γ →* G)) :=
    (homRegularLocus I G Γ).subtype.range_orbitRelQuotientMap.trans
      (congrArg _ Subtype.range_coe)
  rw [h]
  exact isOpenMap_quotient_mk'_mul (Γ := ConjAct G) _ (isOpen_homRegularLocus I G Γ)

/-- The conjugacy class of `ρ` comes from the regular locus exactly when `ρ` is in it. The simp
priority is above that of `Set.mem_range`, which would leave an existential statement. -/
@[simp high]
theorem conjugacyClass_mem_range_homRegularLocusToConjugacyClass_iff :
    ρ.conjugacyClass ∈ range (homRegularLocusToConjugacyClass I G Γ) ↔
      ρ ∈ homRegularLocus I G Γ := by
  refine ⟨?_, fun h ↦ ⟨Quotient.mk _ ⟨ρ, h⟩, homRegularLocusToConjugacyClass_mk _⟩⟩
  rintro ⟨c, hσ⟩
  induction c using Quotient.ind with | _ σ =>
  rw [homRegularLocusToConjugacyClass_mk] at hσ
  obtain ⟨k, hk⟩ := MonoidHom.conjugacyClass_eq_iff.1 hσ.symm
  rw [hk, ← ConjAct.ofConjAct_toConjAct k, ← MonoidHom.conjAct_smul_def]
  exact (homRegularLocus I G Γ).smul_mem _ σ.property

/-- Read in the conjugation copy `ConjAct G`, the residual group `C(ρ) / Z(G)` is the stabilizer of
`ρ` modulo the centre. -/
private def residualEquivStabilizerQuotient (ρ : homRegularLocus I G Γ) :
    Subgroup.centralizer (range ρ.val) ⧸
        (Subgroup.center G).subgroupOf (Subgroup.centralizer (range ρ.val)) ≃*
      stabilizer (ConjAct G) ρ ⧸
        (Subgroup.center (ConjAct G)).subgroupOf (stabilizer (ConjAct G) ρ) :=
  QuotientGroup.congr _ _ (((ConjAct.toConjAct (G := G)).subgroupMap _).trans
      (MulEquiv.subgroupCongr (ρ.val.map_toConjAct_centralizer_range.trans
        (SubMulAction.stabilizer_of_subMul ρ).symm))) (by
    ext k
    rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf, ConjAct.mem_center_iff]
    simp only [MulEquiv.symm_trans_apply, MulEquiv.subgroupMap_symm_apply,
      MulEquiv.subgroupCongr_symm_apply, ConjAct.to_mul_symm_eq])

/-- **Only the centre acts trivially on the regular locus**, for a compact connected group and a
nonempty regular locus. -/
theorem ker_toPermHom_homRegularLocus [CompactSpace G] [PreconnectedSpace G]
    [Nonempty (homRegularLocus I G Γ)] :
    (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker = Subgroup.center (ConjAct G) := by
  -- `ConjAct G` has the topology of `G`.
  have : PreconnectedSpace (ConjAct G) := inferInstanceAs (PreconnectedSpace G)
  obtain ⟨ρ⟩ := ‹Nonempty (homRegularLocus I G Γ)›
  refine le_antisymm ?_ fun k hk ↦ mem_ker_toPermHom_iff.2 fun σ ↦ Subtype.ext <|
    mem_stabilizer_iff.1 (σ.val.center_le_stabilizer_conjAct hk)
  -- The kernel lies in the stabilizer of `ρ`, so it is finite modulo the centre.
  have hle : (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker ≤ stabilizer (ConjAct G) ρ :=
    fun k hk ↦ mem_ker_toPermHom_iff.1 hk ρ
  have := (finite_centralizer_quotient_center_iff (I := I)).2 ρ.property
  have := Finite.of_equiv _ (residualEquivStabilizerQuotient ρ).toEquiv
  have : Finite ((toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker ⧸
      (Subgroup.center (ConjAct G)).subgroupOf
        (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) :=
    .of_injective _ (Subgroup.quotientSubgroupOfEmbeddingOfLE _ hle).injective
  exact le_center_of_finite_quotient_center_subgroupOf I

variable (I G Γ) in
/-- The kernel of the action on a nonempty regular locus has the dimension of the centre `𝔷` of the
Lie algebra. -/
theorem finrank_lieSubalgebraOfSubgroup_ker_toPermHom_homRegularLocus
    [CompactSpace G] [PreconnectedSpace G] [Nonempty (homRegularLocus I G Γ)] :
    haveI : T2Space (ConjAct G) := I.t2Space_of_lieGroup ∞
    finrank ℝ (lieSubalgebraOfSubgroup (I := I)
        (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker).toSubmodule =
      finrank ℝ (LieSubmodule.toSubmodule (center ℝ (GroupLieAlgebra I G))) := by
  have : T2Space (ConjAct G) := I.t2Space_of_lieGroup ∞
  -- `ConjAct G` has the topology of `G`.
  have : PreconnectedSpace (ConjAct G) := inferInstanceAs (PreconnectedSpace G)
  rw [ker_toPermHom_homRegularLocus, lieSubalgebraOfSubgroup_center]
  exact finrank_center_conjAct

/-- The class of `k` in the group acting faithfully on the regular locus fixes `ρ` exactly when `k`
centralizes the image of `ρ`. -/
theorem mk_mem_stabilizer_homRegularLocus_iff {ρ : homRegularLocus I G Γ} {k : ConjAct G} :
    (QuotientGroup.mk k : ConjAct G ⧸ (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) ∈
      stabilizer (ConjAct G ⧸ (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) ρ ↔
        ConjAct.ofConjAct k ∈ Subgroup.centralizer (range ρ.val) := by
  rw [← MonoidHom.mem_stabilizer_conjAct_iff, ← SubMulAction.stabilizer_of_subMul,
    mem_stabilizer_iff, mem_stabilizer_iff, quotientKerToPermHom_mk_smul]

variable [CompactSpace G] [PreconnectedSpace G]

/-- **The effective stabilizer is the residual group**: for a compact connected `G`, the stabilizer
of `ρ` in the quotient of `G` acting faithfully on the regular locus is `C(ρ) / Z(G)`, with
`C(ρ)` the centralizer of the image of `ρ`. -/
def homRegularLocusStabilizerEquiv (ρ : homRegularLocus I G Γ) :
    Subgroup.centralizer (range ρ.val) ⧸
        (Subgroup.center G).subgroupOf (Subgroup.centralizer (range ρ.val)) ≃*
      stabilizer (ConjAct G ⧸ (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) ρ :=
  haveI : Nonempty (homRegularLocus I G Γ) := ⟨ρ⟩
  (residualEquivStabilizerQuotient ρ).trans <| (QuotientGroup.quotientMulEquivOfEq
    (by rw [ker_toPermHom_homRegularLocus])).trans (effectiveStabilizerEquiv (ConjAct G) _ ρ)

/-- The class of an element `k` of the centralizer corresponds to the class of `k`. -/
@[simp]
theorem coe_homRegularLocusStabilizerEquiv_mk (ρ : homRegularLocus I G Γ)
    (k : Subgroup.centralizer (range ρ.val)) :
    (homRegularLocusStabilizerEquiv ρ (QuotientGroup.mk k) :
      ConjAct G ⧸ (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) =
        QuotientGroup.mk (ConjAct.toConjAct (k : G)) := by
  rw [homRegularLocusStabilizerEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    residualEquivStabilizerQuotient, QuotientGroup.congr_mk,
    QuotientGroup.quotientMulEquivOfEq_mk, effectiveStabilizerEquiv_mk,
    effectiveStabilizerMap_apply, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply]

/-- **The effective stabilizers of the regular locus are finite**, for a compact connected group. -/
theorem finite_stabilizer_quotientKerToPermHom_homRegularLocus (ρ : homRegularLocus I G Γ) :
    Finite (stabilizer (ConjAct G ⧸ (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) ρ) :=
  have := (finite_centralizer_quotient_center_iff (I := I)).2 ρ.property
  .of_equiv _ (homRegularLocusStabilizerEquiv ρ).toEquiv

end TauCeti.Lie
