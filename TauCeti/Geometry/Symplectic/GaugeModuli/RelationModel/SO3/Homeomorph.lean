/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.SO3.FlatModuli
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Range
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Lift.SpecialOrthogonalThree
import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Connected

/-!
# The moduli space of flat `SO(3)`-connections with `w₂ ≠ 0` is its holonomy model

Let `B` be a closed orientable surface of genus `g` and `P` a principal `SO(3)`-bundle over `B` with
`w₂(P) ≠ 0`, that is, one which does not lift to `SU(2)`. The holonomy map from the moduli space of
flat connections on `P` to the model `TauCeti.GaugeModuli.relationModuliSO3 (-1) g` of conjugacy
classes of `SO(3)`-tuples of class `w₂ ≠ 0` is an open embedding
(`TauCeti.GaugeModuli.isOpenEmbedding_flatModuliToRelationModuliSO3`). Here it is shown to be a
homeomorphism (`TauCeti.GaugeModuli.flatModuliHomeomorphRelationModuliSO3`): a representation of
class `w₂ ≠ 0` has a flat bundle with `w₂ ≠ 0`, which is isomorphic to `P`
(`TauCeti.PrincipalBundle.exists_equivariant_of_not_liftsAlong_toSO3`).

The model is the quotient by a finite group of `relationModuli 2 (-1) g`, a compact manifold of
dimension `6g - 6` when it is nonempty
(`TauCeti.GaugeModuli.relationModuliSO3EquivCenterTwistQuotient`). So the moduli space has dimension
`6g - 6`, in accordance with the dimension of `H¹_A(ad P)`
(`TauCeti.GaugeModuli.finrank_adCohomologyOne_add_six_of_not_liftsAlong`), and nothing is assumed
about the finite stabilizers, which are the isotropy groups of this quotient. In positive genus the
moduli space is nonempty: every bundle with `w₂ ≠ 0` is flat.

## Main definitions

* `TauCeti.GaugeModuli.flatModuliHomeomorphRelationModuliSO3`: the homeomorphism from the moduli
  space of flat connections on `P` to the holonomy model.

## Main results

* `TauCeti.GaugeModuli.flatModuliToRelationModuliSO3_surjective`: every representation of class
  `w₂ ≠ 0` is the holonomy of a flat connection on `P`.
* `TauCeti.GaugeModuli.compactSpace_flatModuli_of_not_liftsAlong`,
  `TauCeti.GaugeModuli.connectedSpace_flatModuli_of_not_liftsAlong`: the moduli space is compact,
  and in positive genus it is nonempty and connected.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 (flat connections and representations of the
  fundamental group).
* W. M. Goldman, *Topological components of spaces of representations*, Inventiones
  Mathematicae 93 (1988), 557–607, §2 (the obstruction class `w₂` and the lift to `SU(2)`).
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

/-- The bracket of `𝔰𝔬(3)`, through which flatness is defined. -/
local notation "hβ₃" => GroupLieAlgebra.bracketCLM_apply I₃ SO3

-- The base lies in `Type`, as in the classification of the bundles with `w₂ ≠ 0`.
variable {B : Type} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [FiniteDimensional ℝ EB]
  [IB.Boundaryless] [T2Space B] [PathConnectedSpace B] [CompactSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace SO3 P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle SO3 P] [∀ b, MulAction SO3ᵐᵒᵖ (P b)] [PrincipalBundle SO3 P]
  [ContMDiffFiberBundle ∞ SO3 P IB I₃]

variable {b₀ : B} {g : ℕ} (hB : finrank ℝ EB = 2)
  (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)
  {y₀ : ManifoldTotalSpace SO3 P} (hy₀ : ManifoldTotalSpace.proj SO3 P y₀ = b₀)
  (hP : ¬LiftsAlong IB I₂ I₃ P SU2.toSO3)

include hB

/-- **Every representation with `w₂ ≠ 0` is the holonomy of a flat connection on `P`**: over a
closed surface, the holonomy map from the moduli space of flat connections on a principal
`SO(3)`-bundle with `w₂ ≠ 0` to the holonomy model is surjective. The flat bundle of such a
representation has `w₂ ≠ 0`, so it is isomorphic to `P`. -/
theorem flatModuliToRelationModuliSO3_surjective :
    Surjective (flatModuliToRelationModuliSO3 e hy₀ hP) := by
  have : LocallyPathConnectedSpace B := IB.locallyPathConnectedSpace_of_chartedSpace B
  have : SemilocallySimplyConnectedSpace B := IB.semilocallySimplyConnectedSpace B
  rw [← Set.range_eq_univ, range_flatModuliToRelationModuliSO3, Set.eq_univ_iff_forall]
  intro c
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective c
  let ρ := relationSetSO3ToHom e (-1) x
  have hρ : holonomyTuple e ρ = x := holonomyTuple_relationSetSO3ToHom e x
  obtain ⟨y₁, hy₁, A, hA⟩ := ρ.exists_flatHolonomy_flatBundleCore_eq IB hβ₃
  have hQ := (holonomyTuple_flatHolonomy_mem_relationSetSO3_neg_one_iff e hy₁ A).1
    (by rw [hA, hρ]; exact x.property)
  obtain ⟨φ, hφ, hφs⟩ := exists_equivariant_of_not_liftsAlong_toSO3 hB hP hQ
  have hmem : ρ.conjugacyClass ∈ representationLocus SO3 P IB I₃ b₀ :=
    ρ.conjugacyClass_mem_representationLocus_iff.2 ⟨diffeomorphOfEquivariant SO3 φ hφ hφs,
      fun y ↦ by rw [coe_diffeomorphOfEquivariant, ManifoldTotalSpace.proj_fiberwiseMap],
      diffeomorphOfEquivariant_op_smul φ hφ hφs⟩
  have hx : (relationSetSO3ToHom e (-1)).orbitRelQuotientMap (Quotient.mk _ x) =
      ρ.conjugacyClass :=
    (MulActionHom.orbitRelQuotientMap_mk _ _).trans ρ.quotient_mk_eq_conjugacyClass
  exact Set.mem_preimage.2 (hx ▸ hmem)

/-- **The moduli space of flat connections with `w₂ ≠ 0` is the `SO(3)` holonomy model.** For a
principal `SO(3)`-bundle `P` with `w₂ ≠ 0` over a closed surface of genus `g`, the holonomy is a
homeomorphism from the moduli space of flat connections on `P`, with the quotient of the weak
Whitney topology, to the space of conjugacy classes of `SO(3)`-tuples of class `w₂ ≠ 0`. -/
def flatModuliHomeomorphRelationModuliSO3 :
    flatModuli SO3 P IB I₃ hβ₃ ≃ₜ relationModuliSO3 (-1) g :=
  (isOpenEmbedding_flatModuliToRelationModuliSO3 e hy₀ hP).toHomeomorphOfSurjective
    (flatModuliToRelationModuliSO3_surjective hB e hy₀ hP)

/-- The homeomorphism is the holonomy map. -/
@[simp]
theorem coe_flatModuliHomeomorphRelationModuliSO3 :
    ⇑(flatModuliHomeomorphRelationModuliSO3 hB e hy₀ hP) =
      flatModuliToRelationModuliSO3 e hy₀ hP :=
  (rfl)

include e hP

/-- The moduli space of flat connections on a principal `SO(3)`-bundle with `w₂ ≠ 0` over a closed
surface is compact. -/
theorem compactSpace_flatModuli_of_not_liftsAlong :
    CompactSpace (flatModuli SO3 P IB I₃ hβ₃) := by
  obtain ⟨y₀, hy₀⟩ := ManifoldTotalSpace.proj_surjective SO3 P b₀
  exact (flatModuliHomeomorphRelationModuliSO3 hB e hy₀ hP).symm.compactSpace

/-- **Every bundle with `w₂ ≠ 0` over a closed surface of positive genus is flat**, and the moduli
space of its flat connections is connected. -/
theorem connectedSpace_flatModuli_of_not_liftsAlong (hg : 1 ≤ g) :
    ConnectedSpace (flatModuli SO3 P IB I₃ hβ₃) := by
  obtain ⟨y₀, hy₀⟩ := ManifoldTotalSpace.proj_surjective SO3 P b₀
  obtain ⟨x, hx⟩ := (isConnected_relationSetSO3_neg_one hg).nonempty
  have : ConnectedSpace (relationModuliSO3 (-1) g) := { toNonempty := ⟨Quotient.mk _ ⟨x, hx⟩⟩ }
  exact (flatModuliHomeomorphRelationModuliSO3 hB e hy₀ hP).symm.surjective.connectedSpace
    (flatModuliHomeomorphRelationModuliSO3 hB e hy₀ hP).symm.continuous

end TauCeti.GaugeModuli
