/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.Coset
public import TauCeti.Dynamics.Ergodic.Action.ConnectedOrbit
public import TauCeti.Analysis.Polynomial.Matrix.Flow
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Topology.Algebra.MulAction.Basic
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet

/-!
# Reduction to an algebraic subgroup

Every positive algebraic set contains a coset of a subgroup containing
the acting group. One orbit of the identity component carries the entire
probability. No proper algebraic subset of the subgroup has positive
projected measure at the new base point.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3, pp. 356–358.
-/

public section

open scoped Matrix.Norms.Operator Manifold
open Subgroup TauCeti MeasureTheory MulAction Set Topology

namespace TauCeti

variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [T2Space X]
  [BorelSpace X] [ContinuousSMul G X]
  [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  (hρ : IsClosedEmbedding ρ) {ν : Measure X} [IsProbabilityMeasure ν]
  [ν.InnerRegularCompactLTTop] {U : Subgroup G} [ErgodicSMul U X ν]
  (hU : GeneratedByFlows U (fun g ↦ IsNilpotent ((ρ g).val - 1)))

include hρ hU

/-- A positive algebraic set contains a coset of an algebraic subgroup with minimal
support at the new base point. The identity component contains the acting group and
its orbit has full measure. -/
theorem exists_subgroup_isMinimalAlgebraicSupport_of_generatedByFlows {x : X}
    [DiscreteTopology (stabilizer G x)]
    {S : Set G} (hS : IsAlgebraicSet (matrixCoordinates ρ) S)
    (hs : ν ((fun g : G ↦ g • x) '' S) ≠ 0) :
    ∃ (H : Subgroup G) (a : G), U ≤ H ∧ U ≤ H.ambientConnectedComponentOfOne ∧
      IsClosed (H : Set G) ∧
      (∀ h ∈ H, h * a ∈ S) ∧ IsMinimalAlgebraicSupport (matrixCoordinates ρ) (a • x) ν (H : Set G) ∧
      ν (orbit H.ambientConnectedComponentOfOne (a • x))ᶜ = 0 := by
  have := FiniteDimensional.completeSpace ℝ (Matrix ι ι ℝ)
  have hsc : SecondCountableTopology (Matrix ι ι ℝ)ˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (Matrix.GeneralLinearGroup ι ℝ) := hsc
  have : LocallyCompactSpace (Matrix.GeneralLinearGroup ι ℝ) :=
    Units.isOpenEmbedding_val.locallyCompactSpace
  have := hρ.isEmbedding.secondCountableTopology
  have := hρ.locallyCompactSpace
  have := hU.connectedSpace
  have ha := hasAlgebraicTranslates_matrixCoordinates ρ
  have hc := continuous_matrixCoordinates hρ.continuous
  obtain ⟨M, hMS, hM⟩ := IsMinimalAlgebraicSupport.exists_subset hS hs
  obtain ⟨H, a, hle, hH, he, hcoset⟩ := hM.exists_subgroup ha hc hU
    (fun _ hu _ ↦ hasPolynomialTranslates_of_unipotent_flow (hρ.continuous.comp hu))
  have hpos : ν (orbit H (a • x)) ≠ 0 := by
    apply mt (measure_mono_null _) hM.measure_ne_zero
    rintro _ ⟨g, hg, rfl⟩
    rw [hcoset] at hg
    obtain ⟨b, hb, rfl⟩ := hg
    exact ⟨⟨b, hb⟩, by simp only [Subgroup.smul_def, mul_smul]⟩
  have hemb : IsClosedEmbedding (ρ.comp H.subtype) :=
    hρ.comp (hH.isClosed hc).isClosedEmbedding_subtypeVal
  -- Infer the manifold structure on units before specializing to matrix coordinates.
  have count {A : Type _} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
      [CompleteSpace A] [instSC : SecondCountableTopology Aˣ]
      {φ : H →* Aˣ} (hφ : IsClosedEmbedding φ) :
      Countable (H ⧸ Subgroup.connectedComponentOfOne H) :=
    hφ.countable_quotient_connectedComponentOfOne 𝓘(ℝ, A)
  have := count (A := Matrix ι ι ℝ) (instSC := hsc) hemb
  have : SigmaCompactSpace H := (hH.isClosed hc).sigmaCompactSpace
  obtain ⟨_, ⟨b, rfl⟩, hall⟩ :=
    exists_mem_orbit_measure_compl_orbit_ambientConnectedComponentOfOne_eq_zero hle
      (fun z ↦ TauCeti.continuous_smul_const z) hpos
  refine ⟨H, b.val * a, hle, Subgroup.le_ambientConnectedComponentOfOne hle,
    hH.isClosed hc, ?_, ?_, ?_⟩
  · intro k hk
    rw [← mul_assoc]
    exact hMS ((he _).mp (H.mul_mem hk b.property))
  · have hi : (· * (b.val * a)) ⁻¹' M = (H : Set G) := by
      ext g
      rw [mem_preimage, ← mul_assoc, ← he, H.mul_mem_cancel_right b.property, SetLike.mem_coe]
    exact hi ▸ hM.preimage_mul_right_smul ha (b.val * a)
  · rw [mul_smul]
    exact hall

end TauCeti
