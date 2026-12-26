/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Unimodular
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.InvariantVolume
public import TauCeti.MeasureTheory.Group.HomogeneousSpace
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Lattices in `PU(1, q)` and the volume of the ball

Let `G = PU(1, q)` over `ℂ`, let `B` be the open unit ball of `EuclideanSpace ℂ q`, and let
`p : G → B`, `γ ↦ γ • 0`, be the orbit map of the centre. The invariant volume
`TauCeti.Matrix.ballVolume q` of the ball is the image under `p` of a unique Haar measure on `G`,
called `ballHaar` here.

A discrete subgroup `Γ` of `G` has a measurable fundamental domain `F` in `B`, because the points
of `B` with nontrivial stabilizer form a null set. The preimage `p ⁻¹' F` is a fundamental domain
for `Γ` acting on `G` by left multiplication, and the covolume of `Γ` for `ballHaar` is the volume
of `F`. So `Γ` is a lattice exactly when some, or every, fundamental domain in `B` has finite
volume. It is a uniform lattice exactly when the orbit space `Γ \ B` is compact.

## Main definitions

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.ballHaar`: the Haar measure of `PU(1, q)` whose
  image under the orbit map of the centre is the invariant volume of the ball.

## Main results

All declarations are in the namespace `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup`.

* `exists_isFundamentalDomain_ball`: a discrete subgroup has a measurable fundamental domain in the
  ball, with pairwise disjoint translates.
* `isFundamentalDomain_preimage_smul_origin`: its preimage under the orbit map is a fundamental
  domain for left multiplication.
* `covolume_op_ballHaar`: the covolume for `ballHaar` is the volume of the quotient of the ball.
* `isLattice_iff_covolume_ball_lt_top`: the criterion for lattices by the covolume on the ball.
* `isLattice_iff_ballVolume_lt_top`: the criterion by the volume of any fundamental domain.
* `isLattice_iff_exists_isFundamentalDomain`: the description of lattices by fundamental domains
  for left multiplication.
* `isUniformLattice_iff_compactSpace_orbitRelQuotient_ball`: a subgroup is a uniform lattice exactly
  when it is discrete and the orbit space of the ball is compact.

## References

* D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, §4.1.
* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open MeasureTheory Metric MulAction Set
open scoped ENNReal Pointwise

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open indefiniteUnitaryGroup

variable {q : Type*} [Fintype q] [DecidableEq q]
  (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ))

/-! ### Fundamental domains in the ball -/

/-- For a countable subgroup of `PU(1, q)`, the points of the ball with nontrivial stabilizer form a
null set. -/
theorem ballVolume_compl_freeLocus [Countable Γ] :
    ballVolume q (freeLocus Γ (ball (0 : EuclideanSpace ℂ q) 1) :
      Set (ball (0 : EuclideanSpace ℂ q) 1))ᶜ = 0 := by
  rw [compl_freeLocus_eq_iUnion_fixedBy, measure_iUnion_null_iff]
  -- the action of an element of `Γ` is by definition the action of its image in `PU(1, q)`
  exact fun γ ↦ ballVolume_fixedBy_eq_zero fun h ↦ γ.property (Subtype.ext h)

/-- **Existence of fundamental domains.** A discrete subgroup of `PU(1, q)` has a measurable
fundamental domain in the ball whose translates by distinct elements are disjoint. -/
theorem exists_isFundamentalDomain_ball [DiscreteTopology Γ] :
    ∃ F : Set (ball (0 : EuclideanSpace ℂ q) 1), MeasurableSet F ∧
      (Pairwise fun γ δ : Γ ↦ Disjoint (γ • F) (δ • F)) ∧
        IsFundamentalDomain Γ F (ballVolume q) :=
  have : Countable Γ := countable_of_Lindelof_of_discrete
  (ballVolume q).exists_isFundamentalDomain_of_properlyDiscontinuousSMul
    (ballVolume_compl_freeLocus Γ)

/-- A discrete subgroup of `PU(1, q)` has a fundamental domain in the ball, so its covolume on the
ball is the volume of any of its fundamental domains. -/
instance hasFundamentalDomain_ball [DiscreteTopology Γ] :
    HasFundamentalDomain Γ (ball (0 : EuclideanSpace ℂ q) 1) (ballVolume q) :=
  let ⟨_, _, _, hF⟩ := exists_isFundamentalDomain_ball Γ
  hF.hasFundamentalDomain _

/-- The covolume on the ball of a discrete subgroup of `PU(1, q)` is positive. -/
theorem covolume_ball_pos [DiscreteTopology Γ] :
    0 < covolume Γ (ball (0 : EuclideanSpace ℂ q) 1) (ballVolume q) :=
  have : Countable Γ := countable_of_Lindelof_of_discrete
  MeasureTheory.covolume_pos (NeZero.ne _)

/-! ### The Haar measure -/

variable [MeasurableSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]
  [BorelSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)]

/-- **The invariant volume of the ball is the image of a unique Haar measure on `PU(1, q)`** under
the orbit map of the centre. -/
theorem existsUnique_isHaarMeasure_map_smul_origin_eq_ballVolume :
    ∃! μ : Measure (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ), μ.IsHaarMeasure ∧
      μ.map (fun γ ↦ γ • (origin : ball (0 : EuclideanSpace ℂ q) 1)) = ballVolume q :=
  Measure.existsUnique_isHaarMeasure_map_smul_const_eq isProperMap_smul_origin
    (QuotientGroup.continuous_mk.comp continuous_ballSection).measurable mk_ballSection_smul_origin
      (ballVolume q)

variable (q) in
/-- **The Haar measure of `PU(1, q)` attached to the volume of the ball**: the Haar measure whose
image under the orbit map `γ ↦ γ • 0` of the centre is the invariant volume of the ball. -/
noncomputable def ballHaar : Measure (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) :=
  existsUnique_isHaarMeasure_map_smul_origin_eq_ballVolume.choose

/-- `ballHaar` is a Haar measure. -/
instance isHaarMeasure_ballHaar : (ballHaar q).IsHaarMeasure :=
  existsUnique_isHaarMeasure_map_smul_origin_eq_ballVolume.choose_spec.1.1

/-- The orbit map of the centre carries `ballHaar` to the invariant volume. -/
theorem measurePreserving_smul_origin_ballHaar :
    MeasurePreserving (fun γ ↦ γ • (origin : ball (0 : EuclideanSpace ℂ q) 1)) (ballHaar q)
      (ballVolume q) :=
  ⟨isProperMap_smul_origin.continuous.measurable,
    existsUnique_isHaarMeasure_map_smul_origin_eq_ballVolume.choose_spec.1.2⟩

/-- `ballHaar` is the only Haar measure whose image under the orbit map of the centre is the
invariant volume of the ball. -/
theorem eq_ballHaar_iff {μ : Measure (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)}
    [μ.IsHaarMeasure] : μ = ballHaar q ↔
      μ.map (fun γ ↦ γ • (origin : ball (0 : EuclideanSpace ℂ q) 1)) = ballVolume q :=
  ⟨fun h ↦ h ▸ measurePreserving_smul_origin_ballHaar.map_eq, fun h ↦
    Measure.eq_of_map_smul_const_eq isProperMap_smul_origin _ _
      (h.trans measurePreserving_smul_origin_ballHaar.map_eq.symm)⟩

/-! ### Lattices -/

variable {Γ}

/-- **Fundamental domains in the ball and in the group**: the preimage under the orbit map
`γ ↦ γ • 0` of a fundamental domain for `Γ` in the ball is a fundamental domain for the action of
`Γ` on `PU(1, q)` by left multiplication. -/
theorem isFundamentalDomain_preimage_smul_origin {F : Set (ball (0 : EuclideanSpace ℂ q) 1)}
    (hF : IsFundamentalDomain Γ F (ballVolume q)) :
    IsFundamentalDomain Γ
      ((fun γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ ↦
        γ • (origin : ball (0 : EuclideanSpace ℂ q) 1)) ⁻¹' F) (ballHaar q) :=
  hF.preimage_smul_const measurePreserving_smul_origin_ballHaar.quasiMeasurePreserving

/-- **The covolume is the volume of the quotient of the ball**, for the action of a discrete
subgroup `Γ` on `PU(1, q)` by left multiplication and for the Haar measure `ballHaar`. -/
theorem covolume_ballHaar [DiscreteTopology Γ] :
    covolume Γ (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) (ballHaar q) =
      covolume Γ (ball (0 : EuclideanSpace ℂ q) 1) (ballVolume q) :=
  have : Countable Γ := countable_of_Lindelof_of_discrete
  Subgroup.covolume_eq_covolume_of_measurePreserving_smul_const
    measurePreserving_smul_origin_ballHaar (hasFundamentalDomain_ball Γ)

/-- **The covolume is the volume of the quotient of the ball**, for the action `g ↦ g γ` of a
discrete subgroup `Γ` on `PU(1, q)`, which is the one used to define lattices, and for the Haar
measure `ballHaar`. -/
theorem covolume_op_ballHaar [DiscreteTopology Γ] :
    covolume Γ.op (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) (ballHaar q) =
      covolume Γ (ball (0 : EuclideanSpace ℂ q) 1) (ballVolume q) :=
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have := Measure.isInvInvariant_of_isMulRightInvariant (ballHaar q)
  Subgroup.covolume_op_eq_covolume_of_measurePreserving_smul_const
    measurePreserving_smul_origin_ballHaar (hasFundamentalDomain_ball Γ)

variable {μ : Measure (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)} [μ.IsHaarMeasure]

/-- **Lattices and the volume of the quotient of the ball**: a subgroup of `PU(1, q)` is a lattice
exactly when it is discrete and its covolume on the ball is finite. -/
theorem isLattice_iff_covolume_ball_lt_top :
    Γ.IsLattice μ ↔ DiscreteTopology Γ ∧
      covolume Γ (ball (0 : EuclideanSpace ℂ q) 1) (ballVolume q) < ∞ := by
  have h : Γ.IsLattice μ ↔ Γ.IsLattice (ballHaar q) :=
    ⟨fun h ↦ h.of_isHaarMeasure, fun h ↦ h.of_isHaarMeasure⟩
  exact h.trans <| Subgroup.isLattice_iff_covolume_lt_top_of_measurePreserving_smul_const
    measurePreserving_smul_origin_ballHaar fun _ ↦ hasFundamentalDomain_ball Γ

/-- **The criterion for lattices by fundamental domains in the ball**: a discrete subgroup of
`PU(1, q)` is a lattice exactly when a given fundamental domain in the ball has finite volume. -/
theorem isLattice_iff_ballVolume_lt_top [DiscreteTopology Γ]
    {F : Set (ball (0 : EuclideanSpace ℂ q) 1)} (hF : IsFundamentalDomain Γ F (ballVolume q)) :
    Γ.IsLattice μ ↔ ballVolume q F < ∞ := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  rw [isLattice_iff_covolume_ball_lt_top, and_iff_right ‹_›, hF.covolume_eq_volume]

/-- **Lattices by left multiplication**: a subgroup of `PU(1, q)` is a lattice exactly when it is
discrete and its action on `PU(1, q)` by left multiplication has a fundamental domain of finite
measure. -/
theorem isLattice_iff_exists_isFundamentalDomain :
    Γ.IsLattice μ ↔ DiscreteTopology Γ ∧
      ∃ s : Set (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ),
        IsFundamentalDomain Γ s μ ∧ μ s < ∞ := by
  have := Measure.isInvInvariant_of_isMulRightInvariant μ
  refine ⟨fun h ↦ ⟨h.discreteTopology, ?_⟩, fun ⟨_, s, hs, hμs⟩ ↦
    Subgroup.isLattice_of_isFundamentalDomain_measure_lt_top hs hμs⟩
  have := h.discreteTopology
  have : Countable Γ := countable_of_Lindelof_of_discrete
  obtain ⟨F, -, -, hF⟩ := exists_isFundamentalDomain_ball Γ
  have hs := (isFundamentalDomain_preimage_smul_origin hF).mono
    (Measure.absolutelyContinuous_isHaarMeasure μ (ballHaar q))
  refine ⟨_, hs, ?_⟩
  rw [← hs.covolume_eq_volume, ← Subgroup.covolume_op_eq_covolume (hs.hasFundamentalDomain _)]
  exact h.covolume_lt_top

/-- **Uniform lattices and compact quotients of the ball**: a subgroup of `PU(1, q)` is a uniform
lattice exactly when it is discrete and the orbit space of its action on the ball is compact. -/
theorem isUniformLattice_iff_compactSpace_orbitRelQuotient_ball :
    Γ.IsUniformLattice μ ↔ DiscreteTopology Γ ∧
      CompactSpace (orbitRel.Quotient Γ (ball (0 : EuclideanSpace ℂ q) 1)) := by
  rw [Subgroup.isUniformLattice_iff_discreteTopology_and_compactSpace,
    compactSpace_quotient_iff_compactSpace_orbitRelQuotient_ball]

/-- A discrete subgroup of `PU(1, q)` with compact orbit space in the ball is a lattice. -/
theorem isLattice_of_compactSpace_orbitRelQuotient_ball [DiscreteTopology Γ]
    [CompactSpace (orbitRel.Quotient Γ (ball (0 : EuclideanSpace ℂ q) 1))] : Γ.IsLattice μ :=
  (isUniformLattice_iff_compactSpace_orbitRelQuotient_ball.2 ⟨‹_›, ‹_›⟩).toIsLattice

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
