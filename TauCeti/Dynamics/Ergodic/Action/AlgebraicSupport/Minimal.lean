/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.AlgebraicSupport.Coset
public import TauCeti.Dynamics.Ergodic.Action.ConnectedOrbit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicSet

/-!
# Reduction to an algebraic subgroup

Every positive algebraic set contains a coset of a subgroup containing
the acting group. One orbit of the identity component carries the entire
probability. No proper algebraic subset of the subgroup has positive
projected measure at the new base point.
-/

public section

open scoped Matrix.Norms.Operator Manifold
open Subgroup TauCeti MeasureTheory MulAction Set Topology

namespace MvPolynomial

variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Change the base point of a minimal support by right translation. -/
theorem MinimalSupport.changeBase {c : G → ι → ℝ} {x : X} {ν : Measure X} {M : Set G}
    (h : MinimalSupport c x ν M) (ha : HasAlgebraicTranslates c) (b : G) :
    MinimalSupport c (b • x) ν ((· * b) ⁻¹' M) := by
  refine ⟨by simpa using TauCeti.hasAlgebraicTranslates_iff.mp ha _ h.algebraic 1 b, ?_, ?_⟩
  · apply mt (measure_mono_null _) h.positive
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g * b⁻¹, by simpa using hg, by simp [mul_smul]⟩
  intro S hS hs hp
  have he : (· * b⁻¹) ⁻¹' S = M := by
    apply h.minimal
    · intro g hg
      simpa using (show g * b⁻¹ * b ∈ M from hS hg)
    · simpa using TauCeti.hasAlgebraicTranslates_iff.mp ha _ hs 1 b⁻¹
    apply mt (measure_mono_null _) hp
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g * b, by simpa using hg, mul_smul g b x⟩
  refine Subset.antisymm hS fun g hg ↦ ?_
  have hb : g * b ∈ (· * b⁻¹) ⁻¹' S := he.symm ▸ hg
  simpa using hb

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [T2Space X]
  [BorelSpace X] [ContinuousSMul G X]
  [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix.GeneralLinearGroup ι ℝ}
  (hρ : IsClosedEmbedding ρ) {ν : Measure X} [IsProbabilityMeasure ν]
  [ν.InnerRegularCompactLTTop] {U : Subgroup G} [ErgodicSMul U X ν]
  (hU : GeneratedByFlows U (fun g ↦ IsNilpotent ((ρ g).val - 1)))

private theorem countable_components_units {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {φ : H →* Aˣ} (hφ : IsClosedEmbedding φ) :
    Countable (H ⧸ Subgroup.connectedComponentOfOne H) := by
  have := FiniteDimensional.completeSpace ℝ A
  have : SecondCountableTopology Aˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  exact hφ.countable_quotient_connectedComponentOfOne 𝓘(ℝ, A)

include hρ hU

/-- **Minimal algebraic support**, in the real setting of MT94 §3.
The input set can be any algebraic set of positive projected measure. -/
theorem minimal_algebraic_support {x : X} [DiscreteTopology (stabilizer G x)]
    {S : Set G} (hS : IsAlgebraicSet (matrixCoordinates ρ) S)
    (hs : ν ((fun g : G ↦ g • x) '' S) ≠ 0) :
    ∃ (H : Subgroup G) (a : G), U ≤ H ∧ IsClosed (H : Set G) ∧
      (∀ h ∈ H, h * a ∈ S) ∧ MinimalSupport (matrixCoordinates ρ) (a • x) ν (H : Set G) ∧
      ν (orbit H.ambientConnectedComponentOfOne (a • x))ᶜ = 0 := by
  have := FiniteDimensional.completeSpace ℝ (Matrix ι ι ℝ)
  have : SecondCountableTopology (Matrix.GeneralLinearGroup ι ℝ) :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (Matrix.GeneralLinearGroup ι ℝ) :=
    Units.isOpenEmbedding_val.locallyCompactSpace
  have := hρ.isEmbedding.secondCountableTopology
  have := hρ.locallyCompactSpace
  have := hU.connectedSpace
  have ha := hasAlgebraicTranslates_matrixCoordinates ρ
  have hc := continuous_matrixCoordinates hρ.continuous
  obtain ⟨M, hMS, hM⟩ := MinimalSupport.exists_subset hS hs
  obtain ⟨H, a, hle, hH, he, hcoset⟩ := hM.exists_subgroup ha hc hU
    (fun _ hu _ ↦ hasPolynomialTranslates_of_unipotent_flow (hρ.continuous.comp hu))
  have hpos : ν (orbit H (a • x)) ≠ 0 := by
    apply mt (measure_mono_null _) hM.positive
    rintro _ ⟨g, hg, rfl⟩
    rw [hcoset] at hg
    obtain ⟨b, hb, rfl⟩ := hg
    exact ⟨⟨b, hb⟩, (mul_smul b a x).symm⟩
  have hemb : IsClosedEmbedding (ρ.comp H.subtype) :=
    hρ.comp (hH.isClosed hc).isClosedEmbedding_subtypeVal
  have := countable_components_units (A := Matrix ι ι ℝ) hemb
  have : SigmaCompactSpace H := (hH.isClosed hc).sigmaCompactSpace
  obtain ⟨_, ⟨b, rfl⟩, hall⟩ :=
    exists_mem_orbit_measure_compl_orbit_ambientConnectedComponentOfOne_eq_zero hle
      (fun _ ↦ continuous_id.smul continuous_const) hpos
  refine ⟨H, b.val * a, hle, hH.isClosed hc, ?_, ?_, ?_⟩
  · intro k hk
    rw [← mul_assoc]
    exact hMS ((he _).mp (H.mul_mem hk b.property))
  · have hi : (· * (b.val * a)) ⁻¹' M = (H : Set G) := by
      ext g
      rw [mem_preimage, ← mul_assoc, ← he, H.mul_mem_cancel_right b.property]
      rfl
    exact hi ▸ hM.changeBase ha (b.val * a)
  · rw [mul_smul]
    exact hall

end MvPolynomial
