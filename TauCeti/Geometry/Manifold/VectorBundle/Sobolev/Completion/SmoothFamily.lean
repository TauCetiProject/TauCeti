/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Family
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Family
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Topology
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Families of smooth sections in the Sobolev spaces of a vector bundle

Let `M` be a manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle of finite rank,
with the Sobolev spaces `H^s(M; E)` of chart and frame data (`TauCeti.sectionChartSobolevSpace`).
This file treats families `u g` of smooth sections of `E`, depending on a parameter `g`, as families
of vectors of `H^s(M; E)`.

* **Continuity.** The map `Γ(E) → H^s(M; E)` is continuous for the `C^∞` topology
  `ContMDiffSection.frameTopology` on the smooth sections, for every real order `s`
  (`TauCeti.continuous_toSectionChartSobolevSpace`). A family `(g, x) ↦ u g x` which is
  jointly smooth in a parameter `g` of a manifold and the point `x` gives a continuous family
  `g ↦ u g` in every `H^s(M; E)` (`TauCeti.continuous_toSectionChartSobolevSpace_of_contMDiff`),
  because its chart readings are continuous (`TauCeti.continuous_sectionChartReading_of_contMDiff`).
* **Integration.** If a smooth section `q` is the weak pointwise average of the family,
  `ℓ (q x) = ∫ ℓ (u g x) dμ(g)` for every point `x` and every linear functional `ℓ` on the fibre
  `E_x`, then `q` is the Bochner integral `∫ u g dμ(g)` in `H^s(M; E)`
  (`TauCeti.toSectionChartSobolevSpace_eq_integral_of_forall_apply_eq_integral`), as soon as the
  family is integrable in `H^r(M; E)` for some `r ≥ s` with `r > n / 2`. No joint measurability of
  the family in `(g, x)` is needed.

The coordinates of `u` in `⨁ᵢₖ H^s(ℝⁿ)` are its frame coefficients in charts, cut off by smooth
functions with compact support. They depend continuously on `u` as Schwartz functions
(`Bundle.Trivialization.continuous_cutoffPushforwardSchwartz_cutoffFrameCoeff`). For `r > n / 2` the
Sobolev embedding makes the values of these coefficients at a point continuous linear functionals
on `H^r(M; E)`, which commute with the Bochner integral and determine an element of the space.

## Main results

* `TauCeti.continuous_toSectionChartSobolevSpace` and
  `TauCeti.continuous_toSectionChartSobolevSpace_of_contMDiff`: continuity into `H^s(M; E)`.
* `TauCeti.toSectionChartSobolevSpace_eq_integral_of_forall_apply_eq_integral`: weak pointwise
  averages of smooth sections are Bochner integrals in `H^s(M; E)`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §§1 and 3
  (the Sobolev embedding theorem, and Sobolev spaces of sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set MeasureTheory TopologicalSpace ContMDiffSection TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-! ### Families of smooth sections in `H^s(M; E)` -/

namespace TauCeti

variable [FiniteDimensional ℂ V] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

section JointlySmooth

variable {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] {u : Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [Fintype ι] [Fintype κ] in
variable {he ψ t ρ hρ b} in
/-- The chart readings in `H^s` of a family `u g` of smooth sections of `E`, indexed by a manifold
`Y` and jointly smooth in `g` and the point of `M`, depend continuously on `g`. -/
theorem continuous_sectionChartReading_of_contMDiff
    (hu : ContMDiff (IY.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun z : Y × M ↦ TotalSpace.mk' V z.2 (u z.1 z.2)) (s : ℝ) :
    Continuous fun g ↦ sectionChartReading he ψ t ρ hρ b s (u g) := by
  refine (PiLp.continuous_toLp 2 _).comp (f := fun g ik ↦ sectionChartReading he ψ t ρ hρ b s (u g)
    ik) (continuous_pi fun ik ↦ ?_)
  simp only [sectionChartReading_apply]
  exact (SchwartzMap.toBesselPotentialSpaceCLM s 2).continuous.comp
    (OpenPartialHomeomorph.continuous_cutoffPushforwardSchwartz_of_contMDiff (he ik.1) (ψ ik.1)
      ((t ik.1).contMDiff_cutoffFrameCoeff_apply hu (ρ ik.1) (hρ ik.1) _))

/-- **Jointly smooth families of sections are continuous in the Sobolev spaces.** If `u g` is a
family of smooth sections of `E`, indexed by a manifold `Y`, such that `(g, x) ↦ u g x` is smooth
as a map into the total space, then `g ↦ u g` is continuous into `H^s(M; E)` for every real `s`. -/
theorem continuous_toSectionChartSobolevSpace_of_contMDiff
    (hu : ContMDiff (IY.prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      fun z : Y × M ↦ TotalSpace.mk' V z.2 (u z.1 z.2)) (s : ℝ) :
    Continuous fun g ↦ toSectionChartSobolevSpace he ψ t ρ hρ b s (u g) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  simpa only [Function.comp_def, LinearMap.coe_toRangeClosure] using
    continuous_sectionChartReading_of_contMDiff hu s

end JointlySmooth

section Continuity

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **Smooth sections map continuously into the Sobolev spaces.** For every real order `s` the map
`Γ(E) → H^s(M; E)` is continuous for the `C^∞` topology `ContMDiffSection.frameTopology` of any
covering family of smooth frames of `E`. -/
theorem continuous_toSectionChartSobolevSpace
    {ν : Type*} (f : ν → Trivialization V (π V E)) [∀ j, MemTrivializationAtlas (f j)]
    (U : ν → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (f j).baseSet) (hcover : ∀ x, ∃ j, x ∈ U j)
    (s : ℝ) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
    Continuous (toSectionChartSobolevSpace he ψ t ρ hρ b s) := by
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  refine Topology.IsInducing.subtypeVal.continuous_iff.2
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun ik ↦ ?_))
  refine ((SchwartzMap.toBesselPotentialSpaceCLM s 2).continuous.comp
    ((t ik.1).continuous_cutoffPushforwardSchwartz_cutoffFrameCoeff f U hU hcover (he ik.1)
      (ψ ik.1) (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap)).congr fun u ↦ ?_
  simp

end Continuity

/-! ### Weak pointwise averages are Bochner integrals -/

variable {he ψ t ρ hρ b}

/-- **Weak pointwise averages of smooth sections are Bochner integrals in the Sobolev spaces.** Let
`u g` be a family of smooth sections of `E`, integrable for a measure `μ` as a family of vectors of
`H^r(M; E)` for some `r > n / 2`. If the smooth section `q` satisfies `ℓ (q x) = ∫ ℓ (u g x) dμ(g)`
for every point `x` and every continuous linear functional `ℓ` on `E_x`, then `q = ∫ u g dμ(g)` in
`H^s(M; E)` for every `s ≤ r`. -/
theorem toSectionChartSobolevSpace_eq_integral_of_forall_apply_eq_integral
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {r s : ℝ} (hr : n < 2 * r) (hsr : s ≤ r)
    {u : X → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : Integrable (fun g ↦ toSectionChartSobolevSpace he ψ t ρ hρ b r (u g)) μ)
    {q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hq : ∀ x (ℓ : E x →L[ℂ] ℂ), ℓ (q x) = ∫ g, ℓ (u g x) ∂μ) :
    toSectionChartSobolevSpace he ψ t ρ hρ b s q =
      ∫ g, toSectionChartSobolevSpace he ψ t ρ hρ b s (u g) ∂μ := by
  -- It suffices to treat the order `r`, since the inclusion `H^r ⊆ H^s` commutes with integrals.
  suffices h : toSectionChartSobolevSpace he ψ t ρ hρ b r q =
      ∫ g, toSectionChartSobolevSpace he ψ t ρ hρ b r (u g) ∂μ by
    simpa [← ContinuousLinearMap.integral_comp_comm _ hu] using
      congrArg (sectionChartSobolevInclusion he ψ t ρ hρ b hsr) h
  have hr' : Module.finrank ℝ (CoordinateSpace n) < 2 * r := by simpa using hr
  refine Subtype.ext (PiLp.ext fun ik ↦
    BesselPotentialSpace.toZeroAtInfty_injective (hs := hr') (ZeroAtInftyContinuousMap.ext
      fun y ↦ ?_))
  -- The value at `y` of the component of index `ik`, a continuous linear functional on `H^r(M; E)`.
  let Λ : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ] ℂ :=
    ZeroAtInftyContinuousMap.evalCLM ℂ y ∘L BesselPotentialSpace.toZeroAtInfty hr' ∘L
      PiLp.proj 2 _ ik ∘L (sectionChartSobolevSpace he ψ t ρ hρ b r).subtypeL
  -- On a smooth section `v` it is a linear functional of the value of `v` at `e⁻¹ y`.
  let x := (e ik.1).symm y
  let ℓ : E x →L[ℂ] ℂ := ((ψ ik.1 y * ρ ik.1 x : ℝ) : ℂ) •
    ((b.coord ik.2).toContinuousLinearMap ∘L (t ik.1).continuousLinearMapAt ℂ x)
  have hΛ (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      Λ (toSectionChartSobolevSpace he ψ t ρ hρ b r v) = ℓ (v x) := by
    simp [Λ, ℓ, x, mul_assoc]
  have hΛx (z : sectionChartSobolevSpace he ψ t ρ hρ b r) :
      BesselPotentialSpace.toZeroAtInfty hr'
        ((z : PiLp 2 fun _ : ι × κ ↦ H^{r}(CoordinateSpace n)) ik) y = Λ z := by
    simp [Λ]
  rw [hΛx, hΛx, hΛ, hq, ← Λ.integral_comp_comm hu]
  simp only [hΛ]

end TauCeti
