/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Continuous.LinHom
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Continuous vectors of a representation

Let a topological monoid `G` act on a topological module `V` by continuous linear maps `π g`,
without any continuity in `g`. A vector `v` is *continuous* if its orbit map `g ↦ π g v` is
continuous. The continuous vectors form a submodule of `V`
(`ContRepresentation.continuousVectors`), stable under `G`
(`ContRepresentation.apply_mem_continuousVectors`), and `π` is strongly continuous exactly when
every vector is continuous (`ContRepresentation.continuousVectors_eq_top_iff`).

On a normed space the continuous vectors are closed as soon as the operators `π g` are bounded near
each point of `G` (`ContRepresentation.isClosed_continuousVectors`), because the orbit map of a
limit of continuous vectors is then a locally uniform limit of continuous maps.

The main example is conjugation of operators. If `π` and `ρ` are strongly continuous
representations on Banach spaces `V` and `W`, then `T ↦ ρ g ∘ T ∘ π g⁻¹` is in general not strongly
continuous on `V →L[𝕜] W` with the operator norm, and its continuous vectors are the operators `T`
whose conjugates depend continuously on `g` in the operator norm. When `G` is locally compact they
form a closed subspace (`ContRepresentation.isClosed_continuousVectors_linHom`), since the
operators `π g` and `ρ g` are then bounded uniformly near each point.
-/

public section

open Filter Topology

namespace ContRepresentation

section Defs

variable {R G V : Type*} [Ring R] [Monoid G] [TopologicalSpace G] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V] [ContinuousConstSMul R V]
  (π : ContRepresentation R G V)

/-- The *continuous vectors* of a representation `π` by continuous linear maps: the vectors `v`
whose orbit map `g ↦ π g v` is continuous. -/
def continuousVectors : Submodule R V where
  carrier := {v | Continuous fun g ↦ π g v}
  add_mem' hv hw := (Continuous.add hv hw).congr fun g ↦ (map_add (π g) _ _).symm
  zero_mem' := continuous_const.congr fun g ↦ (map_zero (π g)).symm
  smul_mem' c _ hv := (Continuous.const_smul hv c).congr fun g ↦ (map_smul (π g) c _).symm

variable {π}

/-- A vector is continuous exactly when its orbit map is continuous. -/
@[simp]
theorem mem_continuousVectors {v : V} :
    v ∈ π.continuousVectors ↔ Continuous fun g ↦ π g v :=
  Iff.rfl

/-- The continuous vectors form a `G`-stable submodule. -/
theorem apply_mem_continuousVectors [SeparatelyContinuousMul G] (h : G) {v : V}
    (hv : v ∈ π.continuousVectors) : π h v ∈ π.continuousVectors :=
  ((mem_continuousVectors.1 hv).comp (continuous_mul_const h)).congr fun g ↦ by
    simp only [Function.comp_apply, map_mul, mul_apply_eq_comp]

/-- A representation is strongly continuous exactly when all its vectors are continuous. -/
theorem continuousVectors_eq_top_iff :
    π.continuousVectors = ⊤ ↔ ∀ v, Continuous fun g ↦ π g v := by
  simp only [Submodule.eq_top_iff', mem_continuousVectors]

end Defs

section Normed

variable {𝕜 G V : Type*} [NormedField 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}

/-- **The continuous vectors are closed.** If the operators of a representation on a normed space
are uniformly bounded near each point of `G`, then a limit of vectors with continuous orbit maps has
a continuous orbit map. -/
theorem isClosed_continuousVectors
    (hπ : ∀ g₀, ∃ C, ∀ᶠ g in 𝓝 g₀, ∀ v, ‖π g v‖ ≤ C * ‖v‖) :
    IsClosed (π.continuousVectors : Set V) := by
  refine isClosed_of_closure_subset fun v hv ↦
    continuous_of_locally_uniform_approx_of_continuousAt fun g₀ U hU ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨C, hC⟩ := hπ g₀
  have hC' : 0 < |C| + 1 := by positivity
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 hv (ε / (|C| + 1)) (by positivity)
  refine ⟨_, hC, fun g ↦ π g w, (mem_continuousVectors.1 hw).continuousAt, fun g hg ↦ hεU ?_⟩
  rw [dist_eq_norm] at hvw ⊢
  calc ‖π g v - π g w‖ = ‖π g (v - w)‖ := by rw [map_sub]
    _ ≤ C * ‖v - w‖ := hg _
    _ ≤ (|C| + 1) * ‖v - w‖ := by gcongr; linarith [le_abs_self C]
    _ < ε := by rwa [lt_div_iff₀' hC'] at hvw

end Normed

section LinHom

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}

/-- **Norm continuity of conjugates is a closed condition.** For strongly continuous representations
`π` and `ρ` of a locally compact group, the operators `T` for which `g ↦ ρ g ∘ T ∘ π g⁻¹` is
continuous in the operator norm are closed in the operator norm. -/
theorem isClosed_continuousVectors_linHom [WeaklyLocallyCompactSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w) :
    IsClosed ((linHom π ρ).continuousVectors : Set (V →L[𝕜] W)) := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  refine isClosed_continuousVectors fun g₀ ↦ ?_
  obtain ⟨K, hK, hKg⟩ := exists_compact_mem_nhds g₀
  obtain ⟨Cπ, hCπ0, hCπ⟩ := exists_norm_apply_le_of_isCompact_of_baire hπ hK.inv
  obtain ⟨Cρ, hCρ0, hCρ⟩ := exists_norm_apply_le_of_isCompact_of_baire hρ hK
  refine ⟨Cρ * Cπ, eventually_of_mem hKg fun g hg T ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  rw [linHom_apply_apply]
  calc ‖ρ g (T (π g⁻¹ v))‖ ≤ Cρ * ‖T (π g⁻¹ v)‖ := hCρ g hg _
    _ ≤ Cρ * (‖T‖ * (Cπ * ‖v‖)) := by
      gcongr
      exact (T.le_opNorm _).trans (by gcongr; exact hCπ _ (Set.inv_mem_inv.2 hg) v)
    _ = Cρ * Cπ * ‖T‖ * ‖v‖ := by ring

end LinHom

end ContRepresentation
