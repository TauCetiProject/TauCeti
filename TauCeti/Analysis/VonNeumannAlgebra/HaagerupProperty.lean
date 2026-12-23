/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.GNS
public import TauCeti.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Haagerup approximation of a von Neumann algebra

For a faithful normal tracial state `τ`, the Haagerup property asks for normal, subunital,
subtracial completely positive maps with compact operators on `L²(M, τ)` approximating the
identity pointwise in `‖·‖₂`. We state the approximation condition for
a positive functional so that the GNS construction also handles a nontrivial null space.
Normality of a map is tested by pulling back normal functionals.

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

/-- **Haagerup property** relative to `τ`. On each finite set of algebra elements, the identity
can be approximated arbitrarily well in the GNS seminorm by Haagerup approximants. -/
def HasHaagerupProperty : Prop :=
  ∀ (F : Finset M.toStarSubalgebra) (ε : ℝ), 0 < ε →
    ∃ φ, M.IsHaagerupApproximant τ φ ∧ ∀ a ∈ F, dist (τ.toGNS (φ a)) (τ.toGNS a) < ε

theorem hasHaagerupProperty_iff :
    M.HasHaagerupProperty τ ↔ ∀ (F : Finset M.toStarSubalgebra) (ε : ℝ), 0 < ε →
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

/-- Every finite-dimensional von Neumann algebra has the Haagerup property. -/
theorem hasHaagerupProperty_of_finiteDimensional [FiniteDimensional ℂ M.toStarSubalgebra] :
    M.HasHaagerupProperty τ := by
  have hd : FiniteDimensional ℂ τ.GNS := by
    refine Module.Finite.of_surjective τ.toGNS.toLinearMap fun v ↦ ?_
    exact τ.denseRange_toGNS.induction_on v
      (LinearMap.range τ.toGNS.toLinearMap).isClosed_of_finiteDimensional (fun a ↦ ⟨a, rfl⟩)
  exact fun _ _ hε ↦ ⟨_, (M.isHaagerupApproximant_id_iff τ).mpr hd, fun _ _ ↦ by simpa using hε⟩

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
  rw [ho.1 i, one_mul] at h
  simpa [PositiveLinearMap.preGNS_inner_def] using h

/-- A net of Haagerup approximants converging pointwise on algebra classes suffices. -/
theorem HasHaagerupProperty.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {φ : ι → M.toStarSubalgebra →CP M.toStarSubalgebra}
    (hφ : ∀ i, M.IsHaagerupApproximant τ (φ i))
    (hlim : ∀ a, Tendsto (fun i ↦ τ.toGNS (φ i a)) l (𝓝 (τ.toGNS a))) :
    M.HasHaagerupProperty τ := by
  intro F ε hε
  obtain ⟨i, hi⟩ := ((eventually_all_finset F).mpr fun a _ ↦
    Metric.tendsto_nhds.mp (hlim a) ε hε).exists
  exact ⟨_, hφ i, hi⟩

/-- Equivalently, a net of compact implementers converges strongly to the identity. One can
index the net by finite sets and precision, ordered by inclusion and increasing precision. -/
theorem hasHaagerupProperty_iff_exists_tendsto_gnsMap :
    M.HasHaagerupProperty τ ↔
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
