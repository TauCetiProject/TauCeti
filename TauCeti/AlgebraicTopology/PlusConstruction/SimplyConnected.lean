/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.PlusConstruction.Homology
public import TauCeti.AlgebraicTopology.Singular.Acyclic.PlusConstruction
public import TauCeti.Topology.Homotopy.Extension.RelativeCWComplex
import TauCeti.AlgebraicTopology.Singular.Acyclic.LocalCoefficients

/-!
# Plus constructions that kill the whole fundamental group

When the attaching loops normally generate the whole fundamental group, the cell-attachment
model of the plus construction is simply connected. Its integral homology comparison then
implies acyclicity, so the inclusion satisfies `ContinuousMap.IsPlusConstruction`.
The homotopy extension property of the inclusion lets maps to a simply connected space
extend with exact agreement on the original space.
-/

public section

open CategoryTheory Set

namespace TauCeti.PlusConstruction

universe u

variable {X ι : Type u} [TopologicalSpace X] [T2Space X] {x : X}
  {γ : ι → Path x x} [Group.IsPerfect (TwoCellAttachment.loopNormalClosure γ)]

/-- The inclusion into the cell-attachment plus construction is a cofibration. -/
theorem hasHomotopyExtensionProperty_range_incl :
    HasHomotopyExtensionProperty (range (incl γ)) := by
  have h₂ : HasHomotopyExtensionProperty (range (TwoCellAttachment.incl γ)) :=
    (TwoCellAttachment.attachCells γ).toRelativeCWComplex.hasHomotopyExtensionProperty_range
  have h₃ : HasHomotopyExtensionProperty (range (twoCellIncl γ)) :=
    (attachCells γ).toRelativeCWComplex.hasHomotopyExtensionProperty_range
  have h := h₂.image_of_isEmbedding (isClosedEmbedding_twoCellIncl γ).isEmbedding h₃
  rwa [← range_comp, ← ContinuousMap.coe_comp, twoCellIncl_comp_incl] at h

variable [PathConnectedSpace X]

/-- The cell-attachment plus space is simply connected if the attaching loops normally generate
the entire fundamental group. -/
theorem simplyConnectedSpace_of_loopNormalClosure_eq_top
    (hγ : TwoCellAttachment.loopNormalClosure γ = ⊤) :
    SimplyConnectedSpace (PlusConstruction γ) := by
  have := QuotientGroup.subsingleton_iff.mpr hγ
  have := (quotientMulEquiv γ).symm.injective.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (incl γ x)

/-- Attaching cells along loops that normally generate the whole fundamental group gives an
acyclic plus construction relative to the whole group. -/
theorem isPlusConstruction_incl_of_loopNormalClosure_eq_top
    (hγ : TwoCellAttachment.loopNormalClosure γ = ⊤) :
    (incl γ).IsPlusConstruction x ⊤ := by
  have := simplyConnectedSpace_of_loopNormalClosure_eq_top hγ
  exact ⟨(ContinuousMap.isAcyclicMap_iff_isIso_singularHomologyMap (incl γ)).2
    (isIso_singularHomologyMap_incl (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) γ),
    (ker_map_incl γ).trans hγ⟩

/-- A map to a simply connected space extends across the plus inclusion when the attaching loops
normally generate the entire fundamental group. -/
theorem exists_comp_incl_eq_of_simplyConnectedSpace [CWType X]
    {Y : Type u} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (hγ : TwoCellAttachment.loopNormalClosure γ = ⊤) (g : C(X, Y)) :
    ∃ k : C(PlusConstruction γ, Y), k.comp (incl γ) = g := by
  have h := isPlusConstruction_incl_of_loopNormalClosure_eq_top hγ
  obtain ⟨k, ⟨H⟩⟩ := (h.exists_comp_homotopic_iff g).2 <|
    le_of_eq (MonoidHom.ker_eq_top_iff.2 (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)).symm
  -- Extend the homotopy on the old space to make the extension agree strictly there.
  let e := (isClosedEmbedding_incl γ).isEmbedding.toHomeomorph
  let H' : C(unitInterval × range (incl γ), Y) :=
    H.toContinuousMap.comp ⟨fun p ↦ (p.1, e.symm p.2), by fun_prop⟩
  have hHEP := hasHomotopyExtensionProperty_range_incl (γ := γ)
  obtain ⟨K, -, hK⟩ := hHEP.exists_extension k H' fun a ↦
    (H.apply_zero (e.symm a)).trans (congrArg (k ∘ Subtype.val) (e.apply_symm_apply a))
  refine ⟨⟨fun y ↦ K (1, y), by fun_prop⟩, ContinuousMap.ext fun y ↦ ?_⟩
  exact (hK 1 (e y)).trans ((H.apply_one (e.symm (e y))).trans
    (congrArg g (e.symm_apply_apply y)))

end TauCeti.PlusConstruction
