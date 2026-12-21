/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.MatrixMultiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Basic
import TauCeti.Geometry.Manifold.Sobolev.ChartReading
import TauCeti.Geometry.Manifold.Sobolev.Completion

/-!
# Sobolev spaces of sections of a vector bundle as completions of smooth sections

Let `M` be a manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle with model fibre
`V` and a basis `(b_k)` of `V`. A smooth section `u` of `E` is read in a chart `eᵢ` of the maximal
atlas, a trivialization `tᵢ` of `E` and a cutoff `ψᵢ` with compact support in the chart target
through its frame coefficients: the Schwartz functions

`ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)`

on `ℝⁿ`, where `ρᵢ b_k*(tᵢ u)` is the cut-off frame coefficient `x ↦ ρᵢ(x) b_k*(tᵢ,ₓ (u x))`
(`Bundle.Trivialization.cutoffFrameCoeff`) for a smooth function `ρᵢ` supported in the base set of
`tᵢ`. When `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)` the reading does not depend on `ρᵢ`. For a real order `s`,
the **chart readings** of `u` are the tuple of these readings in the Hilbert sum `⨁ᵢₖ H^s(ℝⁿ)`
(`TauCeti.sectionChartReading`), whose norm is `(∑ᵢ ∑ₖ ‖ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)‖²_{H^s})^{1/2}`.

The **Sobolev space** `H^s(M; E)` of these data is the closure of the chart readings of all smooth
sections (`TauCeti.sectionChartSobolevSpace`), an instance of the closure of the range of a linear
map (`LinearMap.rangeClosure`): a closed subspace of `⨁ᵢₖ H^s(ℝⁿ)`, hence a Hilbert space, in which
the smooth sections are dense (`LinearMap.denseRange_toRangeClosure`).
When the readings `ψᵢ ∘ eᵢ` of the cutoffs on `M` add up to `1`, which forces `M` to be compact,
it is the completion of the smooth sections in Taylor's norm for the Sobolev spaces of sections
of a vector bundle over a compact manifold. This is the bundle version of the Sobolev space
`TauCeti.chartSobolevSpace` of functions, and the space on which operators between sections of
bundles, such as pseudodifferential operators, act once they satisfy an a priori estimate in the
chart-reading norms (`TauCeti.sectionChartSobolevExtension`).

* For `r ≤ s`, the inclusions `H^s(ℝⁿ) ⊆ H^r(ℝⁿ)` give the inclusion `H^s(M; E) ⊆ H^r(M; E)`
  (`TauCeti.sectionChartSobolevInclusion`), which restricts to the identity on smooth sections.
  It is injective (`TauCeti.sectionChartSobolevInclusion_injective`) with dense range
  (`LinearMap.denseRange_rangeClosureMap`), and does not increase norms
  (`TauCeti.norm_sectionChartSobolevInclusion_apply_le`).
* **Rellich's theorem.** For `r < s` this inclusion is compact
  (`TauCeti.isCompactOperator_sectionChartSobolevInclusion`): the component of index `(i, k)` of
  every chart reading is fixed by a Schwartz function equal to `1` on the support of `ψᵢ`
  (`TauCeti.smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz`), so componentwise the
  inclusion is multiplication by that function, compact by the Euclidean Rellich theorem for a
  common compact support in a finite Hilbert sum
  (`BesselPotentialSpace.isCompactOperator_rangeClosureMap_piMap_inclusion`).
* **Pulling back from a chart.** For a cutoff `θ` in a chart `c` and a smooth section `σ` of `E`,
  the map sending a Schwartz function `u` to the section `((θ u) ∘ c) σ`, with `(θ u) ∘ c`
  extended by `0`, extends to `H^s(ℝⁿ) → H^s(M; E)` (`TauCeti.sectionChartSobolevPullback`): each
  frame coefficient of `σ`, read in `c`, acts on `u` as a Schwartz multiplier. Together with the
  reading of `H^s(M; E)` in a chart and a frame (`TauCeti.sectionChartSobolevReading`, defined
  with the Sobolev estimates for pseudodifferential operators since it needs the estimate for the
  identity), this compares an operator between sections with its matrix entries in charts.
* **Reconstruction.** For cutoffs `χᵢ` in the charts `eᵢ`, the sum of the pullbacks
  `(wᵢₖ)ᵢₖ ↦ ∑ᵢₖ ((χᵢ wᵢₖ) ∘ eᵢ) ρᵢ tᵢ⁻¹ b_k` along the cut-off frame sections is a map
  `⨁ᵢₖ H^s(ℝⁿ) → H^s(M; E)` (`TauCeti.sectionChartSobolevReconstruction`) commuting with the
  inclusions (`TauCeti.sectionChartSobolevInclusion_sectionChartSobolevReconstruction`). For
  a chart partition, `χᵢ = 1` on the support of `ψᵢ` and `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`, it is a left
  inverse of the inclusion `H^s(M; E) ⊆ ⨁ᵢₖ H^s(ℝⁿ)`
  (`TauCeti.sectionChartSobolevReconstruction_coe`), so `H^s(M; E)` is a retract of
  `⨁ᵢₖ H^s(ℝⁿ)`, with the same retraction for every order.
* **Extension of operators.** A linear map `P` from the smooth sections of `E` to those of a second
  bundle `F` extends to a continuous linear map `H^s(M; E) → H^q(M; F)` when it satisfies an a
  priori estimate `‖P u‖_{H^q} ≤ C ‖u‖_{H^s}` in the chart-reading norms
  (`LinearMap.rangeClosureExtension_toRangeClosure`); the extension is unique
  (`LinearMap.rangeClosureExtension_eq`), and extensions add and compose
  (`LinearMap.rangeClosureExtension_add`, `LinearMap.rangeClosureExtension_comp`).

Such data exist on every compact manifold
(`TauCeti.exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff`). Up to isomorphism the space does
not depend on them (`TauCeti.sectionChartSobolevSpaceCongr`); this follows from the Sobolev
estimate for the identity, a pseudodifferential operator of order `0`, and is proved next to that
estimate.

## Main definitions

* `TauCeti.sectionChartReading`: the chart readings of a smooth section, in `⨁ᵢₖ H^s(ℝⁿ)`.
* `TauCeti.sectionChartSobolevSpace`: the closure of the chart readings of smooth sections.
* `TauCeti.toSectionChartSobolevSpace`: a smooth section as an element of `H^s(M; E)`.
* `TauCeti.sectionChartSobolevInclusion`: the inclusion `H^s(M; E) ⊆ H^r(M; E)` for `r ≤ s`.
* `TauCeti.sectionChartSobolevPullback`: the pullback `H^s(ℝⁿ) → H^s(M; E)` through a cutoff in a
  chart, along a smooth section.
* `TauCeti.sectionChartSobolevReconstruction`: the reconstruction `⨁ᵢₖ H^s(ℝⁿ) → H^s(M; E)` from
  cutoffs in the charts.
* `TauCeti.sectionChartSobolevExtension`: the continuous extension `H^s(M; E) → H^q(M; F)` of an
  operator on smooth sections satisfying an a priori estimate.

## Main results

* `TauCeti.denseRange_toSectionChartSobolevSpace`: smooth sections are dense in `H^s(M; E)`, so
  continuous maps on `H^s(M; E)` agreeing on them are equal
  (`TauCeti.ext_toSectionChartSobolevSpace`).
* `TauCeti.toSectionChartSobolevSpace_injective`: for a chart partition, a smooth section is
  determined by its element of `H^s(M; E)`.
* `TauCeti.sectionChartSobolevInclusion_injective`: the inclusion `H^s(M; E) ⊆ H^r(M; E)` is
  injective.
* `TauCeti.norm_sectionChartReading_le_of_le`: the chart-reading norms increase with the order.
* `TauCeti.isCompactOperator_sectionChartSobolevInclusion`: the Rellich theorem,
  `H^s(M; E) ⊆ H^r(M; E)` is compact for `r < s`.
* `TauCeti.exists_norm_sectionChartReading_complexCutoffPullback_smul_le`: the chart readings of
  `((θ u) ∘ c) σ` are bounded by the `H^s` norm of the Schwartz function `u`.
* `TauCeti.sectionChartSobolevReconstruction_coe`: the reconstruction is a left inverse of the
  inclusion `H^s(M; E) ⊆ ⨁ᵢₖ H^s(ℝⁿ)`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts,
  local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

/-- The **chart readings** of a smooth section `u` of `E` of order `s`: the tuple of its readings
`ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)` in the charts `eᵢ`, trivializations `tᵢ` and basis vectors `b_k`, in
the Hilbert sum `⨁ᵢₖ H^s(ℝⁿ)`. -/
def sectionChartReading (s : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n) where
  toFun u := WithLp.toLp 2 fun ik ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2
    ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1)
      ((t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap u))
  map_add' u v := by
    ext1 ik
    simp
  map_smul' c u := by
    ext1 ik
    simp

@[simp]
theorem sectionChartReading_apply (s : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (ik : ι × κ) :
    sectionChartReading he ψ t ρ hρ b s u ik = SchwartzMap.toBesselPotentialSpaceCLM s 2
      ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1)
        ((t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap u)) :=
  (rfl)

/-- The componentwise inclusion `⨁ᵢₖ H^s(ℝⁿ) ⊆ ⨁ᵢₖ H^r(ℝⁿ)` sends the chart readings of order `s`
to those of order `r`. -/
theorem piMap_inclusion_sectionChartReading {r s : ℝ} (h : r ≤ s)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h)
        (sectionChartReading he ψ t ρ hρ b s u) =
      sectionChartReading he ψ t ρ hρ b r u := by
  ext1 ik
  simp

variable [Fintype ι] [Fintype κ]

/-- The **Sobolev space** `H^s(M; E)` of the charts `eᵢ`, cutoffs `ψᵢ`, trivializations `tᵢ` and the
basis `(b_k)`: the closure in the Hilbert sum `⨁ᵢₖ H^s(ℝⁿ)` of the chart readings of the smooth
sections of `E` (`LinearMap.rangeClosure`). It is closed, hence a Hilbert space. -/
abbrev sectionChartSobolevSpace (s : ℝ) :
    Submodule ℂ (PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) :=
  (sectionChartReading he ψ t ρ hρ b s).rangeClosure

/-- A smooth section `u` of `E` as an element of the Sobolev space `H^s(M; E)`: its chart
readings. Smooth sections are dense in `H^s(M; E)`
(`TauCeti.denseRange_toSectionChartSobolevSpace`). -/
abbrev toSectionChartSobolevSpace (s : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s :=
  (sectionChartReading he ψ t ρ hρ b s).toRangeClosure

/-- **Smooth sections are dense in `H^s(M; E)`.** -/
theorem denseRange_toSectionChartSobolevSpace (s : ℝ) :
    DenseRange (toSectionChartSobolevSpace he ψ t ρ hρ b s) :=
  (sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure

variable {he ψ t ρ hρ b} in
/-- Two continuous maps from `H^s(M; E)` to a Hausdorff space that agree on the smooth sections are
equal, since smooth sections are dense. -/
theorem ext_toSectionChartSobolevSpace {s : ℝ} {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : sectionChartSobolevSpace he ψ t ρ hρ b s → X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, f (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      g (toSectionChartSobolevSpace he ψ t ρ hρ b s u)) : f = g :=
  (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s).equalizer hf hg (funext h)

/-- **A smooth section is determined by its element of `H^s(M; E)`** when the readings `ψᵢ ∘ eᵢ` of
the cutoffs on `M`, extended by `0`, add up to `1` and each `ρᵢ` is `1` on `eᵢ⁻¹(supp ψᵢ)`: its
readings `ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)` are then its components, and they determine `u`. -/
theorem toSectionChartSobolevSpace_injective [T2Space M]
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    Function.Injective (toSectionChartSobolevSpace he ψ t ρ hρ b s) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦
    eq_zero_of_forall_cutoffPushforwardSchwartz_cutoffFrameCoeff_eq_zero he ψ hψ t ρ hρ hρψ b
      fun i k ↦ SchwartzMap.toBesselPotentialSpaceCLM_injective s 2 ?_
  simpa using congrArg (fun z : sectionChartSobolevSpace he ψ t ρ hρ b s ↦
    (z : PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) (i, k)) hu

/-! ### The inclusions between the Sobolev spaces -/

variable {r s : ℝ}

/-- The inclusion `H^s(M; E) ⊆ H^r(M; E)` for `r ≤ s`: the inclusion `H^s(ℝⁿ) ⊆ H^r(ℝⁿ)`
(`BesselPotentialSpace.inclusion`) in every component, which sends the chart readings of order
`s` of a smooth section to those of order `r` (`TauCeti.piMap_inclusion_sectionChartReading`). -/
abbrev sectionChartSobolevInclusion (h : r ≤ s) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b r :=
  (sectionChartReading he ψ t ρ hρ b s).rangeClosureMap (sectionChartReading he ψ t ρ hρ b r)
    (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion h)
    (piMap_inclusion_sectionChartReading he ψ t ρ hρ b h)

/-- The inclusion `H^s(M; E) ⊆ H^r(M; E)` does not increase norms. -/
theorem norm_sectionChartSobolevInclusion_apply_le (h : r ≤ s)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    ‖sectionChartSobolevInclusion he ψ t ρ hρ b h x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using (sectionChartSobolevInclusion he ψ t ρ hρ b h).le_of_opNorm_le
    ((LinearMap.norm_rangeClosureMap_le _).trans
      (PiLp.norm_piMap_le zero_le_one fun _ ↦ BesselPotentialSpace.norm_inclusion_le h)) x

/-- **The chart-reading norms increase with the order.** For `r ≤ s` and every smooth section `u`,
`‖u‖_{H^r(M; E)} ≤ ‖u‖_{H^s(M; E)}`. -/
theorem norm_sectionChartReading_le_of_le (h : r ≤ s) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ‖sectionChartReading he ψ t ρ hρ b r u‖ ≤ ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  rw [← piMap_inclusion_sectionChartReading he ψ t ρ hρ b h]
  exact (ContinuousLinearMap.le_of_opNorm_le _
    (PiLp.norm_piMap_le zero_le_one fun _ ↦ BesselPotentialSpace.norm_inclusion_le h) _).trans_eq
      (one_mul _)

/-- The inclusion `H^s(M; E) ⊆ H^r(M; E)` is injective. -/
theorem sectionChartSobolevInclusion_injective (h : r ≤ s) :
    Function.Injective (sectionChartSobolevInclusion he ψ t ρ hρ b h) :=
  LinearMap.rangeClosureMap_injective _
    (PiLp.piMap_injective 2 fun _ ↦ BesselPotentialSpace.inclusion_injective h)

/-- The inclusion `H^s(M; E) ⊆ H^s(M; E)` is the identity. -/
@[simp]
theorem sectionChartSobolevInclusion_self :
    sectionChartSobolevInclusion he ψ t ρ hρ b (le_refl s) = 1 :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-- The inclusions `H^s(M; E) ⊆ H^r(M; E) ⊆ H^q(M; E)` compose to the inclusion
`H^s(M; E) ⊆ H^q(M; E)`. -/
@[simp]
theorem sectionChartSobolevInclusion_comp_sectionChartSobolevInclusion {q : ℝ} (h₁ : r ≤ s)
    (h₂ : q ≤ r) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h₂ ∘L sectionChartSobolevInclusion he ψ t ρ hρ b h₁ =
      sectionChartSobolevInclusion he ψ t ρ hρ b (h₂.trans h₁) :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-- The inclusions `H^s(M; E) ⊆ H^r(M; E) ⊆ H^q(M; E)`, applied in turn to `x`, give the inclusion
`H^s(M; E) ⊆ H^q(M; E)` applied to `x`. -/
@[simp]
theorem sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply {q : ℝ} (h₁ : r ≤ s)
    (h₂ : q ≤ r) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h₂
        (sectionChartSobolevInclusion he ψ t ρ hρ b h₁ x) =
      sectionChartSobolevInclusion he ψ t ρ hρ b (h₂.trans h₁) x := by
  rw [← ContinuousLinearMap.comp_apply,
    sectionChartSobolevInclusion_comp_sectionChartSobolevInclusion]

/-! ### The Rellich theorem -/

/-- **The Rellich theorem.** For real orders `r < s`, the inclusion `H^s(M; E) ⊆ H^r(M; E)` is a
compact operator: the component of index `(i, k)` of every chart reading is fixed by a Schwartz
function equal to `1` on the support of `ψᵢ`. -/
theorem isCompactOperator_sectionChartSobolevInclusion (h : r < s) :
    IsCompactOperator (sectionChartSobolevInclusion he ψ t ρ hρ b h.le) := by
  -- A Schwartz function `θ` equal to `1` on the finitely many compact supports of the `ψᵢ`.
  obtain ⟨θ, -, -, hθ1⟩ := (isCompact_iUnion fun i ↦
    (ψ i).hasCompactSupport.isCompact).exists_schwartzMap_cutoff isOpen_univ (subset_univ _)
  exact BesselPotentialSpace.isCompactOperator_rangeClosureMap_piMap_inclusion θ h
    (fun u ik ↦ smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz (he ik.1)
      (fun y hy ↦ hθ1.self_of_nhdsSet y (mem_iUnion_of_mem ik.1 hy)) s _)
    (piMap_inclusion_sectionChartReading he ψ t ρ hρ b h.le)

/-! ### Pulling back from a chart along a section -/

section Chart

variable [T2Space M] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)

/-- **The readings of a function pulled back from a chart along a section.** For a cutoff `θ` in a
chart `c`, a smooth section `σ` of `E` and every real `s` there is a constant `C` such that for
every Schwartz function `u`, the smooth section `((θ u) ∘ c) σ` of `E`, with `(θ u) ∘ c` extended
by `0`, has chart readings

`‖(ψᵢ · (ρᵢ b_k*(tᵢ (((θ u) ∘ c) σ)) ∘ eᵢ⁻¹))ᵢₖ‖_{⨁ H^s} ≤ C ‖u‖_{H^s}`. -/
theorem exists_norm_sectionChartReading_complexCutoffPullback_smul_le (s : ℝ) :
    ∃ C, ∀ u : 𝓢(CoordinateSpace n, ℂ),
      ‖sectionChartReading he ψ t ρ hρ b s
          (c.complexCutoffPullback hc θ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) • σ)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  -- A cutoff `θ₁` equal to `1` near the support of `θ`, through which the frame coefficients
  -- `g ik` of `σ` are read in `c` as the Schwartz functions `w ik`.
  obtain ⟨θ₁, hθ₁, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨c.target, c.open_target⟩)
    (n := ⊤) θ.hasCompactSupport.isCompact θ.tsupport_subset
  set g : ι × κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun ik ↦
    (t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap σ
  set w : ι × κ → 𝓢(CoordinateSpace n, ℂ) := fun ik ↦ c.cutoffPushforwardSchwartz hc θ₁ (g ik)
  obtain ⟨C, hC⟩ := exists_norm_chartReading_complexCutoffPullback_le he ψ hc θ s
  refine ⟨∑ ik, |C| * ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s (w ik)‖, fun u ↦ ?_⟩
  set U := ContMDiffMap.ofContDiff u (u.smooth ⊤)
  -- The coefficient `g ik` times `(θ u) ∘ c` is `(θ (w ik u)) ∘ c`, since `θ₁ = 1` on `supp θ`.
  have hpull (ik : ι × κ) : g ik * c.complexCutoffPullback hc θ U =
      c.complexCutoffPullback hc θ (ContMDiffMap.ofContDiff
        (SchwartzMap.smulLeftCLM ℂ (w ik : CoordinateSpace n → ℂ) u)
        ((SchwartzMap.smulLeftCLM ℂ (w ik : CoordinateSpace n → ℂ) u).smooth ⊤)) := by
    ext x
    by_cases hx : x ∈ c.source
    · by_cases hθx : θ (c x) = 0
      · simp [complexCutoffPullback_apply_of_mem hc _ _ hx, hθx]
      · simp [complexCutoffPullback_apply_of_mem hc _ _ hx,
          SchwartzMap.smulLeftCLM_apply_apply (w ik).hasTemperateGrowth, w, U, c.left_inv hx,
          hθ₁.self_of_nhdsSet _ (subset_tsupport _ hθx), mul_left_comm]
    · simp [complexCutoffPullback_apply_of_notMem hc _ _ hx]
  have hik (ik : ι × κ) : ‖sectionChartReading he ψ t ρ hρ b s
      (c.complexCutoffPullback hc θ U • σ) ik‖ ≤
        |C| * ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s (w ik)‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
    rw [sectionChartReading_apply, Trivialization.cutoffFrameCoeff_smul_of_normedAlgebra,
      mul_comm, hpull, ← chartReading_apply he ψ s _ ik.1, mul_assoc]
    refine (PiLp.norm_apply_le _ ik.1).trans ((hC _).trans ?_)
    rw [← BesselPotentialSpace.smulLeftCLM_toBesselPotentialSpaceCLM]
    exact mul_le_mul (le_abs_self C) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      (abs_nonneg C)
  calc ‖sectionChartReading he ψ t ρ hρ b s (c.complexCutoffPullback hc θ U • σ)‖
      ≤ ∑ ik, ‖sectionChartReading he ψ t ρ hρ b s (c.complexCutoffPullback hc θ U • σ) ik‖ :=
        PiLp.norm_le_sum_norm _
    _ ≤ ∑ ik, |C| * ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s (w ik)‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := Finset.sum_le_sum fun ik _ ↦ hik ik
    _ = (∑ ik, |C| * ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s (w ik)‖) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := (Finset.sum_mul ..).symm

/-- **Pulling back from a chart into `H^s(M; E)` along a section.** The continuous linear map
`H^s(ℝⁿ) → H^s(M; E)` extending the map that sends a Schwartz function `u` to the smooth section
`((θ u) ∘ c) σ` of `E`, where `(θ u) ∘ c` is extended by `0` outside the chart source
(`OpenPartialHomeomorph.complexCutoffPullback`), for a cutoff `θ` in a chart `c` and a smooth
section `σ` (`TauCeti.sectionChartSobolevPullback_toBesselPotentialSpaceCLM`). -/
def sectionChartSobolevPullback (s : ℝ) :
    H^{s}(CoordinateSpace n) →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s :=
  ({ toFun u := toSectionChartSobolevSpace he ψ t ρ hρ b s
       (c.complexCutoffPullback hc θ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) • σ)
     map_add' u v := by
       rw [← map_add, ← add_smul, ← map_add]
       congr 3
       ext
       simp
     map_smul' a u := by
       rw [RingHom.id_apply, ← map_smul, ← smul_assoc, ← map_smul]
       congr 3
       ext
       simp } :
      𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s).extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap

/-- The pullback `H^s(ℝⁿ) → H^s(M; E)` through the cutoff `θ` in the chart `c` along the section
`σ` sends a Schwartz function `u` to the smooth section `((θ u) ∘ c) σ` of `E`. -/
@[simp]
theorem sectionChartSobolevPullback_toBesselPotentialSpaceCLM (s : ℝ)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    sectionChartSobolevPullback he ψ t ρ hρ b hc θ σ s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s
        (c.complexCutoffPullback hc θ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) • σ) := by
  obtain ⟨C, hC⟩ :=
    exists_norm_sectionChartReading_complexCutoffPullback_smul_le he ψ t ρ hρ b hc θ σ s
  refine LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
    ⟨C, fun v ↦ ?_⟩ u
  rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.norm_toRangeClosure]
  exact hC v

/-- The pullback from a chart along a section commutes with the inclusions: for `r ≤ s`, pulling
back `v ∈ H^s(ℝⁿ)` into `H^s(M; E)` and including the result in `H^r(M; E)` is pulling back `v`,
included in `H^r(ℝⁿ)`, into `H^r(M; E)`. -/
@[simp]
theorem sectionChartSobolevInclusion_sectionChartSobolevPullback {r s : ℝ} (h : r ≤ s)
    (v : H^{s}(CoordinateSpace n)) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h
        (sectionChartSobolevPullback he ψ t ρ hρ b hc θ σ s v) =
      sectionChartSobolevPullback he ψ t ρ hρ b hc θ σ r (BesselPotentialSpace.inclusion h v) := by
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s
    ENNReal.ofNat_ne_top).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp

end Chart

/-! ### Reconstruction from the chart readings -/

section Reconstruction

variable [T2Space M] (χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-- The **reconstruction** `⨁ᵢₖ H^s(ℝⁿ) → H^s(M; E)` through cutoffs `χᵢ` in the charts `eᵢ`: the
sum of the pullbacks `wᵢₖ ↦ ((χᵢ wᵢₖ) ∘ eᵢ) ρᵢ tᵢ⁻¹ b_k` of the components along the cut-off frame
sections of the trivializations `tᵢ` (`TauCeti.sectionChartSobolevPullback`,
`Bundle.Trivialization.cutoffFrameSection`). When the readings `ψᵢ ∘ eᵢ` add up to `1`, `χᵢ = 1`
on the support of `ψᵢ` and `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`, it is a left inverse of the inclusion
`H^s(M; E) ⊆ ⨁ᵢₖ H^s(ℝⁿ)` (`TauCeti.sectionChartSobolevReconstruction_coe`). -/
def sectionChartSobolevReconstruction (s : ℝ) :
    (PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b s :=
  ∑ ik : ι × κ, sectionChartSobolevPullback he ψ t ρ hρ b (he ik.1) (χ ik.1)
      ((t ik.1).cutoffFrameSection (ρ ik.1) (hρ ik.1) (b ik.2)) s ∘L
    PiLp.proj 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) ik

theorem sectionChartSobolevReconstruction_apply (s : ℝ)
    (w : PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) :
    sectionChartSobolevReconstruction he ψ t ρ hρ b χ s w =
      ∑ ik : ι × κ, sectionChartSobolevPullback he ψ t ρ hρ b (he ik.1) (χ ik.1)
        ((t ik.1).cutoffFrameSection (ρ ik.1) (hρ ik.1) (b ik.2)) s (w ik) := by
  simp [sectionChartSobolevReconstruction]

/-- The reconstructions of different orders commute with the inclusions: for `r ≤ s`, including
the reconstruction of `w ∈ ⨁ᵢₖ H^s(ℝⁿ)` in `H^r(M; E)` is reconstructing `w`, included in
`⨁ᵢₖ H^r(ℝⁿ)`. -/
@[simp]
theorem sectionChartSobolevInclusion_sectionChartSobolevReconstruction {r s : ℝ} (h : r ≤ s)
    (w : PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h
        (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s w) =
      sectionChartSobolevReconstruction he ψ t ρ hρ b χ r
        (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) w) := by
  simp [sectionChartSobolevReconstruction_apply]

/-- **The chart and frame expansion of a section.** If the readings `Ψᵢ = ψᵢ ∘ eᵢ` of the cutoffs
add up to `1` and `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`, a smooth section `u` of `E` is the sum over the
charts `eᵢ` and the basis vectors `b_k` of the cut-off frame sections `ρᵢ tᵢ⁻¹ b_k` multiplied by
the coefficients `Ψᵢ ρᵢ b_k*(tᵢ u)`. -/
theorem sum_mulLeft_cutoffFrameCoeff_smul_cutoffFrameSection
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∑ i, ∑ k, LinearMap.mulLeft ℂ (ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1))
        ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u) •
          (t i).cutoffFrameSection (ρ i) (hρ i) (b k) = u := by
  -- `ρᵢ = 1` wherever `Ψᵢ = ψᵢ ∘ eᵢ` does not vanish.
  have hΨρ (i : ι) (x : M) (hx : (e i).cutoffPullback (he i) (ψ i) 1 x ≠ 0) : ρ i x = 1 := by
    obtain ⟨y, hy, rfl⟩ :=
      (e i).tsupport_cutoffPullback_subset (he i) (ψ i) 1 (subset_tsupport _ hx)
    exact hρψ i y hy
  -- The terms of index `i` add up to `Ψᵢ u`, and these add up to `u`.
  calc _ = ∑ i, ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1) • u :=
        Finset.sum_congr rfl fun i _ ↦ ((t i).smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection
          (ρ i) (hρ i) _ (hΨρ i) b u).symm
    _ = u := by
        rw [← Finset.sum_smul]
        ext x
        rw [ContMDiffSection.smul_apply_of_normedAlgebra]
        simp [← Complex.ofReal_sum, hψ x]

/-- For a chart partition, cutoffs `χᵢ = 1` on the supports of the `ψᵢ` and `ρᵢ = 1` on
`eᵢ⁻¹(supp ψᵢ)`, the reconstruction of the chart readings `(ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹))ᵢₖ` of a
smooth section `u` is `u`: the pieces `(ψᵢ ∘ eᵢ) ρᵢ b_k*(tᵢ u) ρᵢ tᵢ⁻¹ b_k` add up over `k` to
`(ψᵢ ∘ eᵢ) u`, and these add up to `u`. -/
theorem sectionChartSobolevReconstruction_sectionChartReading
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevReconstruction he ψ t ρ hρ b χ s (sectionChartReading he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s u := by
  simp only [sectionChartSobolevReconstruction_apply, sectionChartReading_apply,
    sectionChartSobolevPullback_toBesselPotentialSpaceCLM, ← map_sum, Fintype.sum_prod_type]
  congr 1
  conv_rhs => rw [← sum_mulLeft_cutoffFrameCoeff_smul_cutoffFrameSection he ψ t ρ hρ b hψ hρψ u]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mulLeft_ofReal_cutoffPullback_one_eq_complexCutoffPullback (he i) (hχ i)]

/-- **The reconstruction is a retraction.** For a chart partition, cutoffs `χᵢ = 1` on the supports
of the `ψᵢ` and `ρᵢ = 1` on `eᵢ⁻¹(supp ψᵢ)`, the reconstruction `⨁ᵢₖ H^s(ℝⁿ) → H^s(M; E)` is a left
inverse of the inclusion `H^s(M; E) ⊆ ⨁ᵢₖ H^s(ℝⁿ)`. Such cutoffs exist
(`TestFunction.exists_forall_eq_one_of_mem_tsupport`). -/
@[simp]
theorem sectionChartSobolevReconstruction_coe
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1) {s : ℝ}
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevReconstruction he ψ t ρ hρ b χ s x = x := by
  refine (LinearMap.denseRange_toRangeClosure _).induction_on x
    (isClosed_eq (by fun_prop) continuous_id) fun u ↦ ?_
  rw [LinearMap.coe_toRangeClosure,
    sectionChartSobolevReconstruction_sectionChartReading he ψ t ρ hρ b χ hψ hρψ hχ]

end Reconstruction

/-! ### Extending operators by continuity -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)

/-- The **extension of an operator** `P` from the smooth sections of `E` to those of `F` to a
continuous linear map `H^s(M; E) → H^q(M; F)`, from the Sobolev space of the data `eᵢ`, `ψᵢ`,
`tᵢ`, `ρᵢ`, `(b_k)` to that of the data `e'ⱼ`, `φⱼ`, `t'ⱼ`, `χⱼ`, `(b'ₗ)`, by continuity from the
dense smooth sections (`LinearMap.rangeClosureExtension`). It extends `P` exactly when `P`
satisfies an a priori estimate `‖P u‖_{H^q} ≤ C ‖u‖_{H^s}` in the chart-reading norms
(`LinearMap.rangeClosureExtension_toRangeClosure`), and it is then the unique continuous extension
(`LinearMap.rangeClosureExtension_eq`); extensions add and compose. -/
abbrev sectionChartSobolevExtension
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s q : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q :=
  (sectionChartReading he ψ t ρ hρ b s).rangeClosureExtension
    (sectionChartReading he' φ t' χ hχ b' q) P

end TauCeti
