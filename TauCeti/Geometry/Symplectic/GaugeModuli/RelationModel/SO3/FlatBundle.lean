/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Image
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
public import TauCeti.GroupTheory.SurfaceGroup.Basic
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Homeomorph
import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.Connected
import TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.SO3.Basic

/-!
# Flat `SO(3)`-bundles of class `w₂ ≠ 0` over a surface are isomorphic

Let `B` be a compact connected manifold without boundary whose fundamental group is that of the
closed orientable surface of genus `g`. A representation `ρ : π₁(B, b₀) → SO(3)` has
`w₂ ≠ 0` when it does not lift through the double cover `SU(2) → SO(3)`. This file shows that any
two such representations have isomorphic flat bundles
(`TauCeti.GaugeModuli.exists_diffeomorph_flatBundleCore_of_not_exists_lift`).

The representations that do not lift are those whose holonomy tuple
(`TauCeti.SurfaceGroup.holonomyTuple`) lies in `TauCeti.relationSetSO3 (-1) g`
(`TauCeti.holonomyTuple_mem_relationSetSO3_neg_one_iff`), and the homomorphism depends continuously
on the tuple (`TauCeti.GaugeModuli.isOpenEmbedding_relationSetSO3ToHom_neg_one`). These tuples form
a preconnected set (`TauCeti.GaugeModuli.isPreconnected_relationSetSO3_neg_one`). So the
representations form a preconnected set for the topology of pointwise convergence
(`TauCeti.GaugeModuli.isPreconnected_setOf_not_exists_lift`), and representations in a preconnected
set have isomorphic flat bundles (`IsPreconnected.exists_diffeomorph_flatBundleCore`). No
classification of principal bundles by characteristic classes is used.

Consequently, if a principal `SO(3)`-bundle `P` is isomorphic to the flat bundle of one
representation which does not lift, then every representation which does not lift is, up to
conjugation, the holonomy of a flat connection on `P`
(`TauCeti.GaugeModuli.conjugacyClass_mem_representationLocus_of_not_exists_lift`).

As for the smooth structure of `SO(3)`, matrices carry the `ℓ²` operator norm: the statements are
made with `open scoped Matrix.Norms.L2Operator` and the local instance
`Matrix.l2OpNormedAlgebraReal`.

## Main results

* `TauCeti.GaugeModuli.isPreconnected_setOf_not_exists_lift`: the homomorphisms from a closed
  orientable surface group to `SO(3)` which do not lift to `SU(2)` form a preconnected set.
* `TauCeti.GaugeModuli.exists_diffeomorph_flatBundleCore_of_not_exists_lift`: their flat bundles are
  all isomorphic.
* `TauCeti.GaugeModuli.conjugacyClass_mem_representationLocus_of_not_exists_lift`: if one of them is
  the holonomy of a flat connection on `P`, all of them are.

## References

* W. M. Goldman, *Topological components of spaces of representations*, Inventiones
  Mathematicae 93 (1988), 557–607 (the components of the spaces of representations of surface
  groups and the obstruction class `w₂`).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (flat connections and representations of
  the fundamental group).
-/

public section

open Bundle Function Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator TauCeti.PointwiseTopology

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace TauCeti.GaugeModuli

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

variable {g : ℕ}

/-! ### Representations which do not lift to `SU(2)` -/

/-- **The representations of class `w₂ ≠ 0` form a preconnected set.** Let `Γ` be isomorphic to the
fundamental group of the closed orientable surface of genus `g`. The homomorphisms `Γ →* SO(3)`
which do not lift through the double cover `SU(2) → SO(3)` form a preconnected set for the topology
of pointwise convergence. -/
theorem isPreconnected_setOf_not_exists_lift {Γ : Type*} [Group Γ]
    (e : SurfaceGroup.Orientable g 0 ≃* Γ) :
    IsPreconnected {ρ : Γ →* SO3 | ¬∃ ρ' : Γ →* SU2, SU2.toSO3.comp ρ' = ρ} := by
  convert isPreconnected_range (isOpenEmbedding_relationSetSO3ToHom_neg_one e).continuous using 1
  ext ρ
  rw [mem_ofPred_eq, ← holonomyTuple_mem_relationSetSO3_neg_one_iff e]
  constructor
  · exact fun h ↦ ⟨⟨_, h⟩, relationSetSO3ToHom_holonomyTuple e h⟩
  · rintro ⟨y, rfl⟩
    rw [holonomyTuple_relationSetSO3ToHom]
    exact y.property

/-! ### Their flat bundles -/

variable {B : Type*} {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [LocallyPathConnectedSpace B] [SemilocallySimplyConnectedSpace B] {b₀ : B}
  [PathConnectedSpace B] [T2Space B] [CompactSpace B] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  (e : SurfaceGroup.Orientable g 0 ≃* FundamentalGroup B b₀)
  {ρ σ : FundamentalGroup B b₀ →* SO3}
  (hρ : ¬∃ ρ' : FundamentalGroup B b₀ →* SU2, SU2.toSO3.comp ρ' = ρ)
  (hσ : ¬∃ σ' : FundamentalGroup B b₀ →* SU2, SU2.toSO3.comp σ' = σ)

include e hρ hσ

/-- **Flat `SO(3)`-bundles with `w₂ ≠ 0` over a closed orientable surface are isomorphic.** Let `B`
be a compact connected manifold with the fundamental group of the closed orientable surface of genus
`g`, and let `ρ` and `σ` be representations of `π₁(B, b₀)` in `SO(3)` neither of which lifts to
`SU(2)`. Then there is a diffeomorphism between the total spaces of their flat bundles, over the
identity of `B` and commuting with the right actions. -/
theorem exists_diffeomorph_flatBundleCore_of_not_exists_lift :
    ∃ Φ : ManifoldTotalSpace SO3 (ρ.flatBundleCore UniversalCover.isQuotientCoveringMap).Fiber
        ≃ₘ⟮IB.prod I₃, IB.prod I₃⟯
          ManifoldTotalSpace SO3 (σ.flatBundleCore UniversalCover.isQuotientCoveringMap).Fiber,
      (∀ y, ManifoldTotalSpace.proj SO3 _ (Φ y) = ManifoldTotalSpace.proj SO3 _ y) ∧
      ∀ (h : SO3) y, Φ (MulOpposite.op h • y) = MulOpposite.op h • Φ y :=
  (isPreconnected_setOf_not_exists_lift e).exists_diffeomorph_flatBundleCore hρ hσ

/-- If a principal `SO(3)`-bundle `P` over a closed orientable surface is isomorphic to the flat
bundle of one representation which does not lift to `SU(2)`, then every representation which does
not lift is the holonomy of a flat connection on `P`, up to conjugation: its class lies in the
representation locus of `P` (`TauCeti.PrincipalBundle.range_flatModuliHolonomy`). -/
theorem conjugacyClass_mem_representationLocus_of_not_exists_lift
    {P : B → Type*} [TopologicalSpace (TotalSpace SO3 P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle SO3 P] [∀ b, MulAction SO3ᵐᵒᵖ (P b)]
    (h : ρ.conjugacyClass ∈ PrincipalBundle.representationLocus SO3 P IB I₃ b₀) :
    σ.conjugacyClass ∈ PrincipalBundle.representationLocus SO3 P IB I₃ b₀ :=
  (isPreconnected_setOf_not_exists_lift e).conjugacyClass_mem_representationLocus hρ hσ h

end TauCeti.GaugeModuli
