/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.PointedCoverQuotient
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import TauCeti.Topology.Algebra.ConstMulAction

/-!
# The deck group as a discrete Fuchsian group

For a pointed cover `F : 𝔻 → Ω`, the image `deckPSLSubgroup F ≤ PSL(2, ℝ)` of the deck group acts
properly discontinuously on the upper half-plane. The key input is that the deck action on the
disc has, at every point, a neighbourhood whose translates by nonidentity elements are disjoint
(`IsQuotientCoveringMap.disjoint`), which yields discreteness of the `PSL(2, ℝ)` image via
`TauCeti.discreteTopology_of_disjoint_smul`; the standard Fuchsian-group instance then gives
proper discontinuity.
-/

public noncomputable section

open Set Topology
open _root_.UpperHalfPlane

open scoped ContDiff Manifold MatrixGroups Pointwise

namespace TauCeti

namespace PointedCover

variable {Ω : Set ℂ} {a : ℂ} (F : PointedCover Ω a)

/-- A `deckSubgroup F`-invariant open set on the disc whose nonidentity translates are disjoint
gives, after transporting along the Cayley transform, a `deckPSLSubgroup F`-invariant open set on
`ℍ` whose nonidentity translates are disjoint. -/
private lemma deckPSLSubgroup_disjoint_cayleyImage {U_d : Set Complex.UnitDisc}
    (hU_d_disj : ∀ g : deckSubgroup F, g ≠ 1 → Disjoint (g • U_d) U_d) :
    ∀ g : deckPSLSubgroup F, g ≠ 1 →
      Disjoint (g • (UnitDiscHyperbolic.cayleyHomeomorphInv '' U_d))
        (UnitDiscHyperbolic.cayleyHomeomorphInv '' U_d) := by
  intro g hg
  rw [Set.disjoint_left]
  intro w hwg hw
  obtain ⟨u, hu, hgu⟩ := Set.mem_smul_set.mp hwg
  obtain ⟨z', hz'U, rfl⟩ := hu
  obtain ⟨z, hzU, rfl⟩ := hw
  obtain ⟨h, hh⟩ := (mem_deckPSLSubgroup_iff F (g : PSL(2, ℝ))).mp g.property
  have hgu' : UnitDiscHyperbolic.cayleyHomeomorphInv
      (((h : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z') =
        UnitDiscHyperbolic.cayleyHomeomorphInv z := by
    rw [Subgroup.smul_def] at hgu
    rw [← hh, UnitDiscHyperbolic.unitDiscAutToPSL_smul_cayley] at hgu
    exact hgu
  have hz_eq : (((h : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z') = z :=
    UnitDiscHyperbolic.cayleyHomeomorphInv.injective hgu'
  have hz_in : z ∈ (h • U_d) ∩ U_d := by
    refine ⟨?_, hzU⟩
    rw [Set.mem_smul_set]
    exact ⟨z', hz'U, by simpa [Subgroup.smul_def] using hz_eq⟩
  have h_one : h = 1 := by
    by_contra hne
    exact Set.disjoint_left.mp (hU_d_disj h hne) hz_in.1 hz_in.2
  have hg_one : g = 1 := by
    apply Subtype.ext
    change (g : PSL(2, ℝ)) = 1
    have h_one' : (h : unitDiscAut) = 1 := by
      simpa using congrArg (fun x : deckSubgroup F => (x : unitDiscAut)) h_one
    rw [← hh, h_one']
    exact map_one UnitDiscHyperbolic.unitDiscAutToPSL
  exact hg hg_one

/-- The `PSL(2, ℝ)`-image of the deck group of a pointed cover is discrete. -/
instance deckPSLSubgroup.instDiscreteTopology : DiscreteTopology (deckPSLSubgroup F) := by
  classical
  have hcont : ∀ x : ℍ, Continuous fun g : deckPSLSubgroup F => g • x := by
    intro x
    have hval : Continuous fun g : deckPSLSubgroup F => (g : PSL(2, ℝ)) :=
      continuous_subtypeVal
    have h1 : Continuous fun g : deckPSLSubgroup F => ((g : PSL(2, ℝ)), x) :=
      hval.prodMk continuous_const
    have h2 := (ContinuousSMul.continuous_smul (M := PSL(2, ℝ)) (X := ℍ)).comp h1
    simpa [Function.comp_def, Subgroup.smul_def] using h2
  obtain ⟨V, hV_nhds, hV_disj⟩ := (F.isQuotientCoveringMap_coverMap).disjoint (0 : Complex.UnitDisc)
  let U_d : Set Complex.UnitDisc := interior V
  have hU_d_open : IsOpen U_d := isOpen_interior
  have hU_d_nonempty : U_d.Nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr hV_nhds⟩
  have hU_d_disj : ∀ g : deckSubgroup F, g ≠ 1 → Disjoint (g • U_d) U_d := by
    intro g hg
    rw [Set.disjoint_left]
    intro z hzg hz
    apply hg
    apply hV_disj g
    refine ⟨z, ?_, interior_subset hz⟩
    exact Set.smul_set_mono interior_subset hzg
  let U : Set ℍ := UnitDiscHyperbolic.cayleyHomeomorphInv '' U_d
  have hU_open : IsOpen U :=
    UnitDiscHyperbolic.cayleyHomeomorphInv.isOpenMap U_d hU_d_open
  have hU_nonempty : U.Nonempty := hU_d_nonempty.image _
  have hU_disj : ∀ g : deckPSLSubgroup F, g ≠ 1 → Disjoint (g • U) U :=
    deckPSLSubgroup_disjoint_cayleyImage F hU_d_disj
  exact TauCeti.discreteTopology_of_disjoint_smul hcont hU_open hU_nonempty hU_disj

/-- The `PSL(2, ℝ)`-image of the deck group acts freely on the upper half-plane. -/
instance deckPSLSubgroup.instIsCancelSMul : IsCancelSMul (deckPSLSubgroup F) ℍ where
  left_cancel' a b c h := by
    have h' := congrArg (fun w : ℍ => a⁻¹ • w) h
    simpa [mul_smul] using h'
  right_cancel' g h x hg := by
    obtain ⟨g₀, hg₀⟩ := (mem_deckPSLSubgroup_iff F (g : PSL(2, ℝ))).mp g.property
    obtain ⟨h₀, hh₀⟩ := (mem_deckPSLSubgroup_iff F (h : PSL(2, ℝ))).mp h.property
    obtain ⟨z, rfl⟩ := UnitDiscHyperbolic.cayleyHomeomorphInv.surjective x
    have h_eq : (g : PSL(2, ℝ)) • UnitDiscHyperbolic.cayleyHomeomorphInv z =
        (h : PSL(2, ℝ)) • UnitDiscHyperbolic.cayleyHomeomorphInv z := by
      simpa [Subgroup.smul_def] using hg
    have h_eq' : UnitDiscHyperbolic.cayleyHomeomorphInv
        (((g₀ : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z) =
      UnitDiscHyperbolic.cayleyHomeomorphInv
        (((h₀ : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z) := by
      rw [← UnitDiscHyperbolic.unitDiscAutToPSL_smul_cayley g₀ z,
        ← UnitDiscHyperbolic.unitDiscAutToPSL_smul_cayley h₀ z, hg₀, hh₀]
      exact h_eq
    have hz : (((g₀ : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z) =
        (((h₀ : unitDiscAut) : Equiv.Perm Complex.UnitDisc) z) :=
      UnitDiscHyperbolic.cayleyHomeomorphInv.injective h_eq'
    have hz' : (g₀ : deckSubgroup F) • z = (h₀ : deckSubgroup F) • z := by
      simpa [Subgroup.smul_def] using hz
    have hgh : g₀ = h₀ := IsCancelSMul.right_cancel g₀ h₀ z hz'
    apply Subtype.ext
    rw [← hg₀, ← hh₀]
    exact congrArg (fun e : unitDiscAut => UnitDiscHyperbolic.unitDiscAutToPSL e)
      (congrArg (fun e : deckSubgroup F => (e : unitDiscAut)) hgh)

/-- Every stabilizer for the deck `PSL(2, ℝ)` action on `ℍ` is finite. -/
instance deckPSLSubgroup.instFiniteStabilizer (z : ℍ) :
    Finite (MulAction.stabilizer (deckPSLSubgroup F) z) :=
  (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype

end PointedCover

end TauCeti
