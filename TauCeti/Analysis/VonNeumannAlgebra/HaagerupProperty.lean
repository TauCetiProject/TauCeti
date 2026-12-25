/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.GNS
public import TauCeti.Analysis.CStarAlgebra.TracialFunctional
public import TauCeti.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Haagerup approximation of a von Neumann algebra

`HasHaagerupApproximation` asks for normal subunital completely positive maps that decrease
a given positive functional `τ` on the positive cone, act compactly on its GNS space and
approximate the identity pointwise in the GNS seminorm. This allows a nontrivial null space.
Normality of a map is tested by pulling back normal functionals.

`HasHaagerupProperty` is the standard specialization to a faithful normal tracial state.
In this case the maps are subtracial and approximation takes place in `L²(M, τ)`.

The finite-set definition is equivalent to strong convergence of a net of compact GNS
implementers. This formulation needs no separability assumption. In finite dimension the
identity itself is an approximant.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Definition 16.2.1.
-/

public section

open Filter Topology
open scoped ComplexOrder CStarAlgebra

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)

/-- A normal subunital completely positive map decreasing `τ` on the positive cone and
acting compactly on the GNS space of `τ`. -/
structure IsHaagerupApproximant (φ : M.toStarSubalgebra →CP M.toStarSubalgebra) : Prop where
  /-- Pullback preserves normality. -/
  normal : ∀ ω, M.IsNormalFunctional ω → M.IsNormalFunctional (ω ∘ₗ φ.toLinearMap)
  /-- The map is subunital. -/
  map_one_le : φ 1 ≤ 1
  /-- The map is subtracial when `τ` is a trace. -/
  apply_le : ∀ a, 0 ≤ a → τ (φ a) ≤ τ a
  /-- Compactness is required on the Hilbert space completion. -/
  compact : IsCompactOperator (φ.gnsMap τ τ)

/-- **Haagerup approximation** relative to a positive functional `τ`. On each finite set of
algebra elements, Haagerup approximants approach the identity in the GNS seminorm. -/
def HasHaagerupApproximation : Prop :=
  ∀ (F : Finset M.toStarSubalgebra) (ε : ℝ), 0 < ε →
    ∃ φ, M.IsHaagerupApproximant τ φ ∧ ∀ a ∈ F, dist (τ.toGNS (φ a)) (τ.toGNS a) < ε

/-- Unfold Haagerup approximation into the finite-set condition in the GNS seminorm. -/
theorem hasHaagerupApproximation_iff :
    M.HasHaagerupApproximation τ ↔ ∀ (F : Finset M.toStarSubalgebra) (ε : ℝ), 0 < ε →
      ∃ φ, M.IsHaagerupApproximant τ φ ∧ ∀ a ∈ F, dist (τ.toGNS (φ a)) (τ.toGNS a) < ε :=
  Iff.rfl

/-- The identity is a Haagerup approximant exactly when the GNS space is finite-dimensional. -/
@[simp]
theorem isHaagerupApproximant_id_iff :
    M.IsHaagerupApproximant τ (CompletelyPositiveMap.id _) ↔ FiniteDimensional ℂ τ.GNS := by
  rw [← isCompactOperator_id_iff_finiteDimensional]
  constructor
  · intro h
    simpa only [CompletelyPositiveMap.gnsMap_id, ContinuousLinearMap.coe_id'] using h.compact
  · intro h
    refine ⟨fun ω hω ↦ by simpa using hω, by simp, by simp, ?_⟩
    simpa only [CompletelyPositiveMap.gnsMap_id, ContinuousLinearMap.coe_id'] using h

/-- If the GNS space is finite-dimensional, the identity itself gives Haagerup approximation. -/
theorem hasHaagerupApproximation_of_finiteDimensional [FiniteDimensional ℂ τ.GNS] :
    M.HasHaagerupApproximation τ :=
  fun _ _ hε ↦ ⟨_, (M.isHaagerupApproximant_id_iff τ).mpr inferInstance,
    fun _ _ ↦ by simpa using hε⟩

section Tracial

variable (σ : TauCeti.PositiveTracialFunctional M.toStarSubalgebra)

/-- The **Haagerup property** of a von Neumann algebra with faithful normal tracial state `σ`. -/
structure HasHaagerupProperty : Prop where
  /-- The trace is normalized. -/
  map_one : σ 1 = 1
  /-- The trace is normal. -/
  normal : M.IsNormalFunctional σ.toLinearMap
  /-- The trace is faithful. -/
  faithful : ∀ a, σ (star a * a) = 0 → a = 0
  /-- The identity admits compact approximation in the norm of `L²(M, σ)`. -/
  approximation : M.HasHaagerupApproximation σ.toPositiveLinearMap

/-- For a faithful normal tracial state, the Haagerup property reduces to the finite-set
approximation condition. -/
theorem hasHaagerupProperty_iff (h1 : σ 1 = 1) (hn : M.IsNormalFunctional σ.toLinearMap)
    (hf : ∀ a, σ (star a * a) = 0 → a = 0) :
    M.HasHaagerupProperty σ ↔ M.HasHaagerupApproximation σ.toPositiveLinearMap :=
  ⟨fun h ↦ h.approximation, fun h ↦ ⟨h1, hn, hf, h⟩⟩

/-- A faithful normal tracial state with finite-dimensional GNS space has the Haagerup property. -/
theorem hasHaagerupProperty_of_finiteDimensional [FiniteDimensional ℂ σ.toPositiveLinearMap.GNS]
    (h1 : σ 1 = 1) (hn : M.IsNormalFunctional σ.toLinearMap)
    (hf : ∀ a, σ (star a * a) = 0 → a = 0) :
    M.HasHaagerupProperty σ :=
  (M.hasHaagerupProperty_iff σ h1 hn hf).mpr (M.hasHaagerupApproximation_of_finiteDimensional _)

end Tracial

variable {M τ}

/-- The diagonal coefficients of a Haagerup approximant vanish at infinity along any family
of algebra elements with orthonormal GNS classes. -/
theorem IsHaagerupApproximant.tendsto_cofinite {ι : Type*}
    {φ : M.toStarSubalgebra →CP M.toStarSubalgebra} (hφ : M.IsHaagerupApproximant τ φ)
    {u : ι → M.toStarSubalgebra} (ho : Orthonormal ℂ fun i ↦ τ.toGNS (u i)) :
    Tendsto (fun i ↦ τ (star (u i) * φ (u i))) cofinite (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (ho.tendsto_norm_apply_cofinite hφ.compact))
  rw [φ.gnsMap_apply_toGNS τ τ hφ.map_one_le hφ.apply_le]
  have h := norm_inner_le_norm (𝕜 := ℂ) (τ.toGNS (u i)) (τ.toGNS (φ (u i)))
  rw [ho.1 i, one_mul, τ.inner_toGNS] at h
  exact h

/-- A net of Haagerup approximants converging pointwise on algebra classes suffices. -/
theorem HasHaagerupApproximation.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {φ : ι → M.toStarSubalgebra →CP M.toStarSubalgebra}
    (hφ : ∀ i, M.IsHaagerupApproximant τ (φ i))
    (hlim : ∀ a, Tendsto (fun i ↦ τ.toGNS (φ i a)) l (𝓝 (τ.toGNS a))) :
    M.HasHaagerupApproximation τ := by
  intro F ε hε
  obtain ⟨i, hi⟩ := ((eventually_all_finset F).mpr fun a _ ↦
    Metric.tendsto_nhds.mp (hlim a) ε hε).exists
  exact ⟨_, hφ i, hi⟩

/-- Equivalently, a net of compact implementers converges strongly to the identity. One can
index the net by finite sets and precision, ordered by inclusion and increasing precision. -/
theorem hasHaagerupApproximation_iff_exists_tendsto_gnsMap :
    M.HasHaagerupApproximation τ ↔
      ∃ φ : Finset M.toStarSubalgebra × ℕ → M.toStarSubalgebra →CP M.toStarSubalgebra,
        (∀ i, M.IsHaagerupApproximant τ (φ i)) ∧
        ∀ v, Tendsto (fun i ↦ (φ i).gnsMap τ τ v) atTop (𝓝 v) := by
  classical
  constructor
  · intro h
    choose φ hφ hdist using fun i : Finset M.toStarSubalgebra × ℕ ↦
      h i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
    refine ⟨φ, hφ, (CompletelyPositiveMap.tendsto_gnsMap_apply_iff φ τ
      (fun i ↦ (hφ i).map_one_le) (fun i ↦ (hφ i).apply_le)).mpr ?_⟩
    intro a
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))
    exact eventually_atTop.2 ⟨({a}, n), fun i hi ↦
      (hdist i a (hi.1 (Finset.mem_singleton_self a))).trans (hn _ hi.2)⟩
  · rintro ⟨φ, hφ, hlim⟩
    exact .of_tendsto hφ ((CompletelyPositiveMap.tendsto_gnsMap_apply_iff φ τ
      (fun i ↦ (hφ i).map_one_le) (fun i ↦ (hφ i).apply_le)).mp hlim)

end VonNeumannAlgebra
