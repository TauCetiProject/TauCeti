/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.WeakWhitney
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.CoveringHom
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Representation
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Framed
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.SO3
import TauCeti.Geometry.Lie.Subgroup.Unitary.DoubleCover
import TauCeti.Geometry.Lie.Subgroup.Unitary.SpecialOrthogonal
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Homeomorph
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Range
import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.GroupCohomology.SurfaceGroup
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer.LieAlgebra
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.PointwiseTopology.SurfaceGroup

/-!
# Flat `SO(3)`-connections in the class `w₂ ≠ 0`

Let `B` be a closed connected surface of genus `g`, entering only through an isomorphism
`e : S⁺(g, 0) ≃* π₁(B, b₀)` with the closed orientable surface group, and let `P` be a principal
`SO(3)`-bundle over `B` which does not lift to `SU(2)` along the double cover
(`TauCeti.PrincipalBundle.LiftsAlong`), that is, a bundle with `w₂(P) ≠ 0`. This file describes the
flat connections on `P` through their holonomy.

* **The class of the bundle is read off from the holonomy.** The holonomy tuple of a flat
  connection on a principal `SO(3)`-bundle lies in `TauCeti.relationSetSO3 1 g` if the bundle lifts
  to `SU(2)`, and in `TauCeti.relationSetSO3 (-1) g` if it does not
  (`TauCeti.GaugeModuli.holonomyTuple_flatHolonomy_mem_relationSetSO3_neg_one_iff`).
* **Stabilizers.** The gauge stabilizer of a flat connection is the stabilizer of its holonomy tuple
  under conjugation (`TauCeti.GaugeModuli.gaugeStabilizerEquivStabilizerHolonomyTuple`). So on `P`
  every gauge stabilizer is finite and all its elements square to `1`. It need not be trivial: in
  every genus `g + 1` there is a flat bundle with `w₂ ≠ 0` carrying a flat connection whose
  stabilizer is a Klein four-group
  (`TauCeti.GaugeModuli.exists_not_liftsAlong_and_nonempty_gaugeStabilizer_mulEquiv`).
* **Dimension.** Since the stabilizer of `A` is finite, `H⁰_A(ad P) = 0`: every flat connection on
  `P` is infinitesimally irreducible. The Euler formula then gives `dim H¹_A(ad P) = 6g - 6`
  (`TauCeti.GaugeModuli.finrank_adCohomologyOne_add_six_of_not_liftsAlong`), whether or not the
  finite stabilizer is trivial, and the framed deformation space has dimension `6g - 3`.
* **The moduli space.** The holonomy tuple embeds the moduli space of flat connections on `P`, with
  the quotient of the weak Whitney topology, in the holonomy model
  `TauCeti.GaugeModuli.relationModuliSO3 (-1) g`, as an open and closed subspace
  (`TauCeti.GaugeModuli.isOpenEmbedding_flatModuliToRelationModuliSO3`,
  `TauCeti.GaugeModuli.isClosedEmbedding_flatModuliToRelationModuliSO3`).

The holonomy model is the quotient of `relationModuli 2 (-1) g`, a compact manifold of dimension
`6g - 6` when it is nonempty, by a finite group
(`TauCeti.GaugeModuli.relationModuliSO3EquivCenterTwistQuotient`). The points of the model outside
the image are the holonomies of the flat connections on the bundles with `w₂ ≠ 0` which are not
isomorphic to `P`; that there are no such bundles is not proved here.

## Main definitions

* `TauCeti.GaugeModuli.gaugeStabilizerEquivStabilizerHolonomyTuple`: the gauge stabilizer of a flat
  `SO(3)`-connection as the stabilizer of its holonomy tuple.
* `TauCeti.GaugeModuli.flatModuliToRelationModuliSO3`: the map from the moduli space of flat
  connections on `P` to the holonomy model of class `w₂ ≠ 0`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (flat connections and representations of the
  fundamental group).
* W. M. Goldman, *Topological components of spaces of representations*, Inventiones
  Mathematicae 93 (1988), 557–607, §2 (the obstruction class `w₂` and the lift to `SU(2)`).
* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke
  Mathematical Journal 80 (1995), 737–756, §§1–2.
-/

public section

noncomputable section

open Bundle Function Manifold Module Topology
open scoped ContDiff Manifold Matrix.Norms.L2Operator TauCeti.ManifoldWeakWhitney
  TauCeti.PointwiseTopology

namespace TauCeti.GaugeModuli

open PrincipalBundle SurfaceGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-! ### Homomorphisms with holonomy tuple in the class `w₂ ≠ 0` -/

/-- The bracket of `𝔰𝔬(3)`, through which flatness is defined. -/
local notation "hβ₃" => GroupLieAlgebra.bracketCLM_apply I₃ SO3

section Tuple

variable {Γ : Type*} [Group Γ] {g : ℕ} (e : SurfaceGroup.Orientable g 0 ≃* Γ)

/-- The homomorphism `Γ →* SO(3)` with a given holonomy tuple in the class `w₂ ≠ 0`. -/
private def ofTuple (y : relationSetSO3 (-1) g) : Γ →* SO3 :=
  (holonomyTupleEquiv e).symm
    ⟨y.val, commutatorProduct_eq_one_iff_mem_relationSetSO3.2 (.inr y.property)⟩

private theorem holonomyTuple_ofTuple (y : relationSetSO3 (-1) g) :
    holonomyTuple e (ofTuple e y) = y := by
  rw [ofTuple, ← coe_holonomyTupleEquiv_apply, Equiv.apply_symm_apply]

/-- `ofTuple` as an equivariant map. -/
private def ofTupleHom : relationSetSO3 (-1) g →ₑ[(id : ConjAct SO3 → ConjAct SO3)] (Γ →* SO3) where
  toFun := ofTuple e
  map_smul' R y := holonomyTuple_injective e <| by
    rw [holonomyTuple_conjAct_smul, holonomyTuple_ofTuple, holonomyTuple_ofTuple]
    exact coe_conjAct_smul_relationSetSO3 R y

/-- The class `w₂ ≠ 0` is open in the space of homomorphisms `Γ →* SO(3)`: its complement is the
compact class `w₂ = 0`. -/
private theorem isOpenEmbedding_ofTupleHom : IsOpenEmbedding (ofTupleHom e) := by
  have hsub : relationSetSO3 (-1) g ⊆ {y | commutatorProduct g y = 1} := fun y hy ↦
    commutatorProduct_eq_one_iff_mem_relationSetSO3.2 (.inr hy)
  have hopen : IsOpen ((↑) ⁻¹' relationSetSO3 (-1) g :
      Set {y : Fin g → SO3 × SO3 | commutatorProduct g y = 1}) := by
    convert ((isCompact_relationSetSO3 1 g).isClosed.preimage continuous_subtypeVal).isOpen_compl
    ext y
    exact ⟨fun h h' ↦ Set.disjoint_left.1 (disjoint_relationSetSO3_one_neg_one g) h' h, fun h ↦
      (commutatorProduct_eq_one_iff_mem_relationSetSO3.1 y.property).resolve_left h⟩
  convert (holonomyTupleHomeomorph e).symm.isOpenEmbedding.comp
    (IsOpenEmbedding.inclusion hsub hopen) using 1
  exact funext fun y ↦ (holonomyTupleHomeomorph_symm_apply e _).symm

end Tuple

/-! ### Flat connections on principal `SO(3)`-bundles over a surface -/

variable {B : Type} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [FiniteDimensional ℝ EB]
  [IB.Boundaryless] [T2Space B] [PathConnectedSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace SO3 P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle SO3 P] [∀ b, MulAction SO3ᵐᵒᵖ (P b)] [PrincipalBundle SO3 P]
  [ContMDiffFiberBundle ∞ SO3 P IB I₃]

variable {b₀ : B} {g : ℕ} (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)
  {y₀ : ManifoldTotalSpace SO3 P} (hy₀ : ManifoldTotalSpace.proj SO3 P y₀ = b₀)
  (A : flatConnectionForms SO3 P IB I₃ hβ₃)

section SigmaCompact

variable [SigmaCompactSpace B]

/-- **The holonomy of a flat connection on a bundle with `w₂ = 0`**: the holonomy tuple of a flat
connection on a principal `SO(3)`-bundle lies in the class `relationSetSO3 1 g` exactly when the
bundle lifts to `SU(2)`. -/
theorem holonomyTuple_flatHolonomy_mem_relationSetSO3_one_iff :
    holonomyTuple e (flatHolonomy hβ₃ y₀ hy₀ A) ∈ relationSetSO3 1 g ↔
      LiftsAlong IB I₂ I₃ P SU2.toSO3 := by
  rw [holonomyTuple_mem_relationSetSO3_one_iff]
  exact (liftsAlong_iff_exists_comp_eq_flatHolonomy hβ₃
    (SU2.coe_toSO3SmoothHom ▸ SU2.toSO3SmoothHom.contMDiff_toFun)
    SU2.bijective_groupLieAlgebraMap_toSO3 SU2.toSO3_surjective A hy₀).symm

/-- **The holonomy of a flat connection on a bundle with `w₂ ≠ 0`**: the holonomy tuple of a flat
connection on a principal `SO(3)`-bundle lies in the class `relationSetSO3 (-1) g` exactly when the
bundle does not lift to `SU(2)`. -/
theorem holonomyTuple_flatHolonomy_mem_relationSetSO3_neg_one_iff :
    holonomyTuple e (flatHolonomy hβ₃ y₀ hy₀ A) ∈ relationSetSO3 (-1) g ↔
      ¬LiftsAlong IB I₂ I₃ P SU2.toSO3 := by
  rw [← holonomyTuple_flatHolonomy_mem_relationSetSO3_one_iff e hy₀ A,
    holonomyTuple_mem_relationSetSO3_neg_one_iff, holonomyTuple_mem_relationSetSO3_one_iff]

/-- The gauge stabilizer of a flat `SO(3)`-connection is the stabilizer of its holonomy tuple under
simultaneous conjugation, by evaluation at `y₀`. -/
def gaugeStabilizerEquivStabilizerHolonomyTuple :
    gaugeStabilizer A.val ≃*
      MulAction.stabilizer (ConjAct SO3) (holonomyTuple e (flatHolonomy hβ₃ y₀ hy₀ A)) :=
  have hA := (mem_flatConnectionForms_iff hβ₃).1 A.property
  have hp := WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2
  (hA.1.gaugeStabilizerEquivCentralizerRangeHolonomy hp hy₀).trans <|
    (MulEquiv.subgroupCongr (by rw [flatHolonomy_eq_holonomy hβ₃ hy₀ A hp])).trans
      (centralizerEquivStabilizerHolonomyTuple e (flatHolonomy hβ₃ y₀ hy₀ A))

omit [T2Space B] [SigmaCompactSpace B] in
/-- The holonomy stabilizer element attached to a gauge transformation `u` fixing `A` is `u(y₀)`. -/
@[simp]
theorem coe_gaugeStabilizerEquivStabilizerHolonomyTuple_apply (u : gaugeStabilizer A.val) :
    (gaugeStabilizerEquivStabilizerHolonomyTuple e hy₀ A u : ConjAct SO3) =
      ConjAct.toConjAct (((u : gaugeGroup SO3 P IB I₃) : ManifoldTotalSpace SO3 P → SO3) y₀) := by
  have hA := (mem_flatConnectionForms_iff hβ₃).1 A.property
  exact (coe_centralizerEquivStabilizerHolonomyTuple_apply e _ _).trans <|
    congrArg ConjAct.toConjAct <| hA.1.gaugeStabilizerEquivCentralizerRangeHolonomy_apply
      (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hA.1 hA.2) hy₀ u

variable (hP : ¬LiftsAlong IB I₂ I₃ P SU2.toSO3)
include hP

include e in
/-- **A flat connection on a bundle with `w₂ ≠ 0` has finite stabilizer** in the gauge group. -/
theorem finite_gaugeStabilizer_of_not_liftsAlong :
    Finite (gaugeStabilizer A.val) := by
  obtain ⟨y₀, hy₀⟩ := ManifoldTotalSpace.proj_surjective SO3 P b₀
  obtain ⟨x, hx, hxy⟩ := mem_relationSetSO3.1 <|
    (holonomyTuple_flatHolonomy_mem_relationSetSO3_neg_one_iff e hy₀ A).2 hP
  have := finite_stabilizer_toSO3Tuple hx
  rw [hxy] at this
  exact .of_equiv _ (gaugeStabilizerEquivStabilizerHolonomyTuple e hy₀ A).symm.toEquiv

include e in
/-- Every gauge transformation fixing a flat connection on a bundle with `w₂ ≠ 0` squares to `1`;
so the stabilizer is an elementary abelian `2`-group. -/
theorem sq_eq_one_of_mem_gaugeStabilizer_of_not_liftsAlong
    (u : gaugeStabilizer A.val) :
    u ^ 2 = 1 := by
  obtain ⟨y₀, hy₀⟩ := ManifoldTotalSpace.proj_surjective SO3 P b₀
  obtain ⟨x, hx, hxy⟩ := mem_relationSetSO3.1 <|
    (holonomyTuple_flatHolonomy_mem_relationSetSO3_neg_one_iff e hy₀ A).2 hP
  have := sq_eq_one_of_mem_stabilizer_toSO3Tuple hx
  rw [hxy] at this
  exact (gaugeStabilizerEquivStabilizerHolonomyTuple e hy₀ A).injective
    (by rw [map_pow, this, map_one])

include e in
/-- **A flat connection on a bundle with `w₂ ≠ 0` is infinitesimally irreducible**:
`H⁰_A(ad P) = 0`. -/
theorem ker_adCovariantDeriv_eq_bot_of_not_liftsAlong :
    LinearMap.ker (adCovariantDeriv hβ₃ ((mem_flatConnectionForms_iff hβ₃).1 A.property).1) = ⊥ :=
  have := finite_gaugeStabilizer_of_not_liftsAlong e A hP
  IsConnectionForm.ker_adCovariantDeriv_eq_bot_of_finite_gaugeStabilizer hβ₃ _

include e in
/-- **The deformation space of a flat connection on a bundle with `w₂ ≠ 0` has dimension
`6g - 6`**: `dim H¹_A(ad P) + 6 = 6g`. No assumption is made on the finite stabilizer of `A`. -/
theorem finrank_adCohomologyOne_add_six_of_not_liftsAlong :
    finrank ℝ (adCohomologyOne hβ₃ ((mem_flatConnectionForms_iff hβ₃).1 A.property).1) + 6 =
      6 * g := by
  have hA := (mem_flatConnectionForms_iff hβ₃).1 A.property
  have h : _ + 2 * finrank ℝ (GroupLieAlgebra I₃ SO3) =
      2 * g * finrank ℝ (GroupLieAlgebra I₃ SO3) + _ :=
    adCohomologyOne.finrank_add_two_mul_finrank_of_orientable_of_compactSpace hβ₃ hA.1
      (gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero hA.2) e
  rw [ker_adCovariantDeriv_eq_bot_of_not_liftsAlong e A hP, finrank_bot,
    finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three] at h
  omega

include e in
/-- **The framed deformation space of a flat connection on a bundle with `w₂ ≠ 0` has dimension
`6g - 3`**: it exceeds `H¹_A(ad P)` by the dimension of `𝔰𝔬(3)`. -/
theorem finrank_adFramedDeformationSpace_add_three_of_not_liftsAlong
    (hy₀ : ManifoldTotalSpace.proj SO3 P y₀ = b₀) :
    finrank ℝ (adFramedDeformationSpace hβ₃
      ((mem_flatConnectionForms_iff hβ₃).1 A.property).1 y₀) + 3 = 6 * g := by
  have hA := (mem_flatConnectionForms_iff hβ₃).1 A.property
  have h : _ + finrank ℝ (GroupLieAlgebra I₃ SO3) =
      2 * g * finrank ℝ (GroupLieAlgebra I₃ SO3) + _ :=
    adFramedDeformationSpace.finrank_add_finrank_of_orientable_of_compactSpace hβ₃ hA.1
      (gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero hA.2) e y₀ hy₀
  rw [ker_adCovariantDeriv_eq_bot_of_not_liftsAlong e A hP, finrank_bot,
    finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three] at h
  omega

/-- **The holonomy map to the `SO(3)` holonomy model**, for a bundle `P` with `w₂ ≠ 0`: it sends
the gauge class of a flat connection on `P` to the conjugacy class of its holonomy tuple. -/
def flatModuliToRelationModuliSO3 : flatModuli SO3 P IB I₃ hβ₃ → relationModuliSO3 (-1) g :=
  Quotient.lift (fun A ↦ Quotient.mk _ ⟨holonomyTuple e (flatHolonomy hβ₃ y₀ hy₀ A),
    (holonomyTuple_flatHolonomy_mem_relationSetSO3_neg_one_iff e hy₀ A).2 hP⟩) <| by
      rintro _ A ⟨u, rfl⟩
      refine Quotient.sound (MulAction.orbitRel_apply.2 ⟨ConjAct.toConjAct
        ((u : ManifoldTotalSpace SO3 P → SO3) y₀), Subtype.ext ?_⟩)
      rw [coe_conjAct_smul_relationSetSO3, ← holonomyTuple_conjAct_smul, ← flatHolonomy_smul]

/-- The holonomy map sends the class of `A` to the class of the holonomy tuple of `A`. -/
@[simp]
theorem flatModuliToRelationModuliSO3_mk :
    flatModuliToRelationModuliSO3 e hy₀ hP (Quotient.mk'' A) =
      Quotient.mk _ ⟨holonomyTuple e (flatHolonomy hβ₃ y₀ hy₀ A),
        (holonomyTuple_flatHolonomy_mem_relationSetSO3_neg_one_iff e hy₀ A).2 hP⟩ :=
  (rfl)

/-- Under the inclusion of the holonomy model in the conjugacy classes of homomorphisms
`π₁(B, b₀) →* SO(3)`, the map to the holonomy model is the holonomy map of the moduli space. -/
private theorem orbitRelQuotientMap_flatModuliToRelationModuliSO3 (c : flatModuli SO3 P IB I₃ hβ₃) :
    (ofTupleHom e).orbitRelQuotientMap (flatModuliToRelationModuliSO3 e hy₀ hP c) =
      flatModuliHolonomy IB I₃ hβ₃ y₀ hy₀ c := by
  obtain ⟨A, rfl⟩ := Quotient.mk''_surjective c
  rw [flatModuliToRelationModuliSO3_mk, flatModuliHolonomy_mk,
    ← MonoidHom.quotient_mk_eq_conjugacyClass (flatHolonomy hβ₃ y₀ hy₀ A)]
  have h : ofTuple e ⟨holonomyTuple e (flatHolonomy hβ₃ y₀ hy₀ A),
      (holonomyTuple_flatHolonomy_mem_relationSetSO3_neg_one_iff e hy₀ A).2 hP⟩ =
      flatHolonomy hβ₃ y₀ hy₀ A :=
    holonomyTuple_injective e (holonomyTuple_ofTuple e _)
  exact (MulActionHom.orbitRelQuotientMap_mk _ _).trans (congrArg (Quotient.mk _) h)

end SigmaCompact

/-! ### A flat bundle in the class `w₂ ≠ 0` with a connection of stabilizer the Klein four-group -/

/-- **A flat connection with `w₂ ≠ 0` and nontrivial stabilizer.** Over a closed surface of genus
`g + 1` there is a homomorphism `ρ : π₁(B, b₀) →* SO(3)` whose flat bundle does not lift to `SU(2)`
and carries a flat connection with gauge stabilizer isomorphic to `Z(SU(2)) × Z(SU(2))`, a Klein
four-group. -/
theorem exists_not_liftsAlong_and_nonempty_gaugeStabilizer_mulEquiv [SigmaCompactSpace B]
    [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B]
    (e : SurfaceGroup.Orientable (g + 1) 0 ≃* FundamentalGroup B b₀) :
    ∃ ρ : FundamentalGroup B b₀ →* SO3,
      ¬LiftsAlong IB I₂ I₃ (ρ.flatBundleCore UniversalCover.isQuotientCoveringMap).Fiber
        SU2.toSO3 ∧
      ∃ A : flatConnectionForms SO3
          (ρ.flatBundleCore UniversalCover.isQuotientCoveringMap).Fiber IB I₃ hβ₃,
        Nonempty (gaugeStabilizer A.val ≃*
          Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) ×
            Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  obtain ⟨y, hy, ⟨f⟩⟩ := exists_mem_relationSetSO3_neg_one_nonempty_stabilizer_mulEquiv g
  let ρ := ofTuple e ⟨y, hy⟩
  have hρ : holonomyTuple e ρ = y := holonomyTuple_ofTuple e ⟨y, hy⟩
  let y₀ := ρ.flatBundleLift UniversalCover.isQuotientCoveringMap
    (UniversalCover.basepointLift b₀)
  have hy₀ : ManifoldTotalSpace.proj SO3 _ y₀ = b₀ :=
    (ρ.proj_flatBundleLift _ _).trans (UniversalCover.proj_basepointLift b₀)
  obtain ⟨A, hA⟩ : ∃ A : flatConnectionForms SO3
      (ρ.flatBundleCore UniversalCover.isQuotientCoveringMap).Fiber IB I₃ hβ₃,
      flatHolonomy hβ₃ y₀ hy₀ A = ρ :=
    ⟨_, ρ.flatHolonomy_mpullback_flatConnection hβ₃ (Ψ := id) contMDiff_id (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) hy₀ rfl⟩
  have hAy : holonomyTuple e (flatHolonomy hβ₃ y₀ hy₀ A) = y := by rw [hA, hρ]
  exact ⟨ρ, (holonomyTuple_flatHolonomy_mem_relationSetSO3_neg_one_iff e hy₀ A).1 (hAy ▸ hy), A,
    ⟨(gaugeStabilizerEquivStabilizerHolonomyTuple e hy₀ A).trans
      ((MulEquiv.subgroupCongr (by rw [hAy])).trans f)⟩⟩

section Compact

variable [CompactSpace B] (hP : ¬LiftsAlong IB I₂ I₃ P SU2.toSO3)

/-- **The moduli space of flat connections on a bundle with `w₂ ≠ 0` is open in the `SO(3)` holonomy
model** of that class: over a compact base, the holonomy map is an open embedding, for the quotient
of the weak Whitney topology on flat connection forms. -/
theorem isOpenEmbedding_flatModuliToRelationModuliSO3 :
    IsOpenEmbedding (flatModuliToRelationModuliSO3 e hy₀ hP) := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  refine .of_comp _ ((ofTupleHom e).isOpenEmbedding_orbitRelQuotientMap
    (isOpenEmbedding_ofTupleHom e) surjective_id) ?_
  convert isOpenEmbedding_flatModuliHolonomy hβ₃ hy₀ using 1
  exact funext (orbitRelQuotientMap_flatModuliToRelationModuliSO3 e hy₀ hP)

/-- **The moduli space of flat connections on a bundle with `w₂ ≠ 0` is closed in the `SO(3)`
holonomy model** of that class: over a compact base, the holonomy map is a closed embedding. -/
theorem isClosedEmbedding_flatModuliToRelationModuliSO3 :
    IsClosedEmbedding (flatModuliToRelationModuliSO3 e hy₀ hP) := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  have hj := (ofTupleHom e).isOpenEmbedding_orbitRelQuotientMap
    (isOpenEmbedding_ofTupleHom e) surjective_id
  refine ⟨(isOpenEmbedding_flatModuliToRelationModuliSO3 e hy₀ hP).isEmbedding, ?_⟩
  have h : Set.range (flatModuliToRelationModuliSO3 e hy₀ hP) =
      (ofTupleHom e).orbitRelQuotientMap ⁻¹' representationLocus SO3 P IB I₃ b₀ := by
    rw [← range_flatModuliHolonomy hβ₃ hy₀,
      ← funext (orbitRelQuotientMap_flatModuliToRelationModuliSO3 e hy₀ hP)]
    exact (hj.injective.preimage_image _).symm.trans (by rw [← Set.range_comp]; rfl)
  rw [h]
  exact isClosed_representationLocus.preimage hj.continuous

end Compact

end TauCeti.GaugeModuli
