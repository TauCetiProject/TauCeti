/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Smoothing
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev

/-!
# Operators between bundles gaining every Sobolev order have order `-∞`

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres. Read the Sobolev spaces `H^s(M; E)` and `H^s(M; F)` through
finitely many charts, trivializations, cutoffs and bases (`TauCeti.sectionChartReading`), those of
`F` forming a partition: the chart cutoffs read on `M` add up to `1`, which forces `M` to be
compact, and the frame cutoffs equal `1` over them. An operator `P : Γ(E) → Γ(F)` that gains every
Sobolev order, in the sense that for every real `s` there is a constant `C` with

`‖P u‖_{H^s(M; F)} ≤ C ‖u‖_{H^{-s}(M; E)}`

for every smooth section `u`, is an operator of order `-∞` between the bundles
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le`).
Conversely, an operator of order `-∞` is a classical pseudodifferential operator of order `-2s`,
so it maps `H^{-s}(M; E)` to `H^s(M; F)`: when the data of `E` form a partition as well, the
operators of order `-∞` between the bundles are exactly the operators gaining every Sobolev order
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_forall_norm_sectionChartReading_le`).

This is the bundle form of
`TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_norm_chartReading_le` for functions.
It recognises an operator between bundles known only through its mapping properties as smoothing,
for instance the difference between a spectral power of an elliptic operator on a bundle and the
quantization of an asymptotic expansion of its symbol.

## The argument

An operator between bundles has order `-∞` exactly when it is properly supported, which every
operator on a compact manifold is (`TauCeti.IsSectionProperlySupported.of_compactSpace`), and all
its matrix entries `f ↦ χ₀ ℓ(t'₀ (P (f ψ₀ t₀⁻¹ v)))` in cut-off frames have order `-∞`
(`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`). The entries inherit
the Sobolev estimates of `P` on the scalar Sobolev spaces of the charts of `F`
(`TauCeti.exists_norm_chartReading_sectionEntry_apply_le`): multiplying a function by the smooth
section `ψ₀ t₀⁻¹ v` is bounded `H^r(M) → H^r(M; E)`
(`TauCeti.exists_norm_sectionChartReading_smul_le`), and the frame coefficient `χ₀ ℓ(t'₀ ·)` is
bounded `H^s(M; F) → H^s(M)` (`TauCeti.exists_norm_chartReading_cutoffFrameCoeff_le`). So each
entry gains every Sobolev order, and has order `-∞` by the scalar theorem
`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_norm_chartReading_le`.

## Main results

* `TauCeti.exists_norm_chartReading_sectionEntry_apply_le`: the matrix entries of an operator
  bounded `H^r(M; E) → H^s(M; F)` are bounded `H^r(M) → H^s(M)`.
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le`:
  an operator between bundles gaining every Sobolev order has order `-∞`.
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_forall_norm_sectionChartReading_le`:
  on a compact manifold, the operators of order `-∞` between the bundles are the operators gaining
  every Sobolev order.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, §18.1
  (pseudodifferential operators between sections of vector bundles, and operators of order `-∞`).
* M. E. Taylor, *Pseudodifferential Operators*, Princeton University Press, 1981, Chapter II, §2
  (operators of order `-∞`).
-/

public section

open Bundle
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W}

/-- **Matrix entries inherit Sobolev estimates.** Let the chart and frame data
`(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` defining the Sobolev norms of `F` form a partition: the chart cutoffs `φⱼ`
read on `M` add up to `1`, and the frame cutoffs `χⱼ` equal `1` over them. If an operator
`P : Γ(E) → Γ(F)` satisfies `‖P u‖_{H^s(M; F)} ≤ C ‖u‖_{H^r(M; E)}` in the chart readings for
every smooth section `u`, where the Sobolev norms of `E` are those of any finite chart and frame
data, then every matrix entry `f ↦ χ₀ ℓ(t'₀ (P (f ψ₀ t₀⁻¹ v)))` of `P` in cut-off frames satisfies
`‖A f‖_{H^s(M)} ≤ C' ‖f‖_{H^r(M)}` on the scalar Sobolev spaces of the charts `e'ⱼ`. -/
theorem exists_norm_chartReading_sectionEntry_apply_le
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {r s : ℝ}
    (hP : ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (P u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b r u‖)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t'₀ : Trivialization W (π W F)) [MemTrivializationAtlas t'₀]
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t'₀.baseSet)
    (ℓ : W →L[ℂ] ℂ) :
    ∃ C, ∀ f, ‖chartReading he' φ s (sectionEntry t₀ ψ₀ hψ₀ v t'₀ χ₀ hχ₀ ℓ P f)‖ ≤
      C * ‖chartReading he' φ r f‖ := by
  set σ := t₀.cutoffFrameSection ψ₀ hψ₀ v
  obtain ⟨C₁, hC₁⟩ :=
    exists_norm_chartReading_cutoffFrameCoeff_le (t := t') (b := b') (hc := he') (φ₀ := φ) hφ hχφ
      t'₀ χ₀ hχ₀ ℓ s
  obtain ⟨C₂, hC₂⟩ := hP
  obtain ⟨C₃, hC₃⟩ : ∃ C, ∀ g, ‖sectionChartReading he ψ t ρ hρ b r (g • σ)‖ ≤
      C * ‖chartReading he' φ r g‖ :=
    exists_norm_sectionChartReading_smul_le hφ σ r
  refine ⟨|C₁| * |C₂| * |C₃|, fun f ↦ ?_⟩
  rw [sectionEntry_apply_eq_cutoffFrameCoeff]
  calc ‖chartReading he' φ s (t'₀.cutoffFrameCoeff χ₀ hχ₀ ℓ (P (f • σ)))‖
      ≤ |C₁| * ‖sectionChartReading he' φ t' χ hχ b' s (P (f • σ))‖ :=
        (hC₁ _).trans (by gcongr; exact le_abs_self _)
    _ ≤ |C₁| * (|C₂| * ‖sectionChartReading he ψ t ρ hρ b r (f • σ)‖) := by
        gcongr
        exact (hC₂ _).trans (by gcongr; exact le_abs_self _)
    _ ≤ |C₁| * (|C₂| * (|C₃| * ‖chartReading he' φ r f‖)) := by
        gcongr
        exact (hC₃ f).trans (by gcongr; exact le_abs_self _)
    _ = |C₁| * |C₂| * |C₃| * ‖chartReading he' φ r f‖ := by ring

/-- **Operators between bundles gaining every Sobolev order have order `-∞`.** Let the chart and
frame data `(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` defining the Sobolev norms of `F` form a partition: the chart
cutoffs `φⱼ` read on `M` add up to `1`, so that `M` is compact, and the frame cutoffs `χⱼ` equal
`1` over them. If an operator `P : Γ(E) → Γ(F)` satisfies, for every real `s`,
`‖P u‖_{H^s(M; F)} ≤ C ‖u‖_{H^{-s}(M; E)}` in the chart readings for some constant `C`, where the
Sobolev norms of `E` are those of any finite chart and frame data, then `P` is an operator of
order `-∞` between the bundles. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hP : ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (P u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b (-s) u‖) :
    P ∈ sectionSmoothingPseudodifferentialOperators := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' φ hφ
  -- Every matrix entry gains every order on the scalar Sobolev spaces of the charts `e'ⱼ`.
  exact mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨.of_compactSpace P, fun t₀ _ ψ₀ hψ₀ v t'₀ _ χ₀ hχ₀ ℓ ↦
      mem_smoothingPseudodifferentialOperators_of_forall_norm_chartReading_le hφ fun s ↦
        exists_norm_chartReading_sectionEntry_apply_le hφ hχφ (hP s) t₀ ψ₀ hψ₀ v t'₀ χ₀ hχ₀ ℓ⟩

/-- **The operators of order `-∞` between bundles are the operators gaining every Sobolev
order.** Let the chart and frame data `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` of `E` and `(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')`
of `F` form partitions: their chart cutoffs read on `M` add up to `1`, so that `M` is compact,
and their frame cutoffs equal `1` over them. An operator `P : Γ(E) → Γ(F)` has order `-∞` exactly
when for every real `s` there is a constant `C` with `‖P u‖_{H^s(M; F)} ≤ C ‖u‖_{H^{-s}(M; E)}`
in the chart readings. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_iff_forall_norm_sectionChartReading_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔
      ∀ s : ℝ, ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (P u)‖ ≤
        C * ‖sectionChartReading he ψ t ρ hρ b (-s) u‖ :=
  ⟨fun hP s ↦ exists_norm_sectionChartReading_apply_le
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
        (-(2 * s)) hP) hψ hρψ (by linarith),
    mem_sectionSmoothingPseudodifferentialOperators_of_forall_norm_sectionChartReading_le hφ hχφ⟩

end TauCeti
