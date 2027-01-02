/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Sobolev
import TauCeti.Analysis.Calculus.LocalSlice

/-!
# Local gauge slices of the Seiberg–Witten equations on Sobolev spaces

Let `M` be a compact Riemannian manifold modelled on `ℝⁿ`, without boundary, and `W → M` a complex
vector bundle with a smooth fibre metric, for instance the half-spinor bundle `W⁺` of a `Spinᶜ`
structure on a four-manifold. Let `n < 2 s`. The gauge transformations

`e^{i f} · (a, ψ) = (a - 2 df, e^{i f} ψ)`, `f ∈ H^(s + 1)`,

act analytically on the configurations `(a, ψ) ∈ H^s(T*M) × H^s(W)`, with infinitesimal action
`d₀ f = (-2 df, f · i ψ)` (`TauCeti.SeibergWitten.sobolevGaugeTransform`, in
`TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Sobolev`). This file constructs local slices for
this action.

Since `H^s(T*M) × H^s(W) = d₀ H^(s + 1) ⊕ ker d₀*`, the inverse function theorem shows that the
affine subspace `p₀ + ker d₀*` is a local slice at every configuration `p₀ = (a₀, ψ₀)` of class
`H^s`. For a closed complement `N` of the infinitesimal stabilizer `ker d₀`, the map
`(f, q) ↦ e^{i f} · (p₀ + q)` is a local analytic diffeomorphism from `N × ker d₀*` to
`H^s(T*M) × H^s(W)`. Equivalently, every configuration near `p₀` is moved into the gauge
`d₀* (p - p₀) = 0` by `e^{i f}` for a unique small `f ∈ N`. For connected `M` there are two
cases.

* If `ψ₀ ≠ 0`, then `ker d₀ = 0`, and no complement is needed.
* If `ψ₀ = 0`, then `ker d₀` is the line of constant functions
  (`TauCeti.SeibergWitten.ker_sobolevGaugeDirection_zero`), and `N` can be taken to be the space of
  functions of mean value zero
  (`TauCeti.SeibergWitten.isTopCompl_ker_sobolevIntegralL_ker_sobolevGaugeDirection_zero`).

## Main results

* `TauCeti.SeibergWitten.exists_openPartialHomeomorph_sobolevGaugeTransform`,
  `TauCeti.SeibergWitten.exists_openPartialHomeomorph_sobolevGaugeTransform_of_ne_zero`: the slice.
* `TauCeti.SeibergWitten.exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker`,
  `TauCeti.SeibergWitten.exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker_of_ne_zero`: moving
  configurations into the slice.
* `TauCeti.SeibergWitten.exists_continuousAt_sobolevGaugeTransform_sub_mem_ker`: moving
  configurations into the slice by a continuous choice of gauge transformations, whether or not
  `ψ₀ = 0`.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (the same construction for connections).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff Topology

namespace TauCeti.SeibergWitten

open BundleDistribution SquareChartPartition TauCeti.Manifold CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, ContinuousConstSMul ℂ (W x)] [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) {s : ℝ}

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F W] [PreconnectedSpace M]
  (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (p₀ : B.sobolevSpace s × C.sobolevSpace s)

/-- **Local gauge slices.** Let `M` be connected, `n < 2 s`, and `p₀ = (a₀, ψ₀)` a configuration of
class `H^s`. For a closed complement `N` of the infinitesimal stabilizer `ker d₀` in `H^(s + 1)`,
the map `(f, q) ↦ e^{i f} · (p₀ + q)` restricts to an analytic diffeomorphism with analytic inverse
from a neighbourhood of `0` in `N × ker d₀*` to an open subset of `H^s(T*M) × H^s(W)`.

At a reducible configuration `p₀ = (a₀, 0)`, the space `N` of functions of mean value zero is such a
complement
(`TauCeti.SeibergWitten.isTopCompl_ker_sobolevIntegralL_ker_sobolevGaugeDirection_zero`). -/
theorem exists_openPartialHomeomorph_sobolevGaugeTransform
    {N : Submodule ℝ (A.sobolevSpace (s + 1))}
    (hN : N.IsTopCompl (sobolevGaugeDirection A B C hs p₀.2).ker) :
    ∃ e : OpenPartialHomeomorph (N × (sobolevGaugeAdjoint A B C hs p₀.2).ker)
        (B.sobolevSpace s × C.sobolevSpace s),
      0 ∈ e.source ∧ (∀ q, e q = sobolevGaugeTransform A B C hs q.1.val (p₀ + q.2.val)) ∧
      ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target :=
  ContDiffOn.exists_openPartialHomeomorph_slice
    (f := fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs q.1 q.2)
    (contDiff_sobolevGaugeTransform A B C hs).contDiffOn isOpen_univ (Set.mem_univ _)
    WithTop.top_ne_zero (hasFDerivAt_sobolevGaugeTransform_zero A B C hs p₀) hN
    (isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint hs p₀.2)

/-- **Local gauge slices at irreducible configurations.** Let `M` be connected, `n < 2 s`, and
`p₀ = (a₀, ψ₀)` a configuration of class `H^s` with `ψ₀ ≠ 0`. Then `(f, q) ↦ e^{i f} · (p₀ + q)`
restricts to an analytic diffeomorphism with analytic inverse from a neighbourhood of `0` in
`H^(s + 1) × ker d₀*` to an open subset of `H^s(T*M) × H^s(W)`. -/
theorem exists_openPartialHomeomorph_sobolevGaugeTransform_of_ne_zero (hp₀ : p₀.2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph
        (A.sobolevSpace (s + 1) × (sobolevGaugeAdjoint A B C hs p₀.2).ker)
        (B.sobolevSpace s × C.sobolevSpace s),
      0 ∈ e.source ∧ (∀ q, e q = sobolevGaugeTransform A B C hs q.1 (p₀ + q.2.val)) ∧
      ContDiffOn ℝ ω e e.source ∧ ContDiffOn ℝ ω e.symm e.target :=
  ContDiffOn.exists_openPartialHomeomorph_slice_of_injective
    (f := fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs q.1 q.2)
    (contDiff_sobolevGaugeTransform A B C hs).contDiffOn isOpen_univ (Set.mem_univ _)
    WithTop.top_ne_zero (hasFDerivAt_sobolevGaugeTransform_zero A B C hs p₀)
    (sobolevGaugeDirection_injective hs hp₀)
    (isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint hs p₀.2)

/-- **Moving configurations into the slice.** Let `p₀` and `N` be as in
`TauCeti.SeibergWitten.exists_openPartialHomeomorph_sobolevGaugeTransform`. Every configuration `p`
close to `p₀` in `H^s(T*M) × H^s(W)` is moved into the slice at `p₀` by some `e^{i f(p)}` with
`f(p) ∈ N`: `d₀* (e^{i f(p)} · p - p₀) = 0`. Here `f(p)` depends analytically on `p` at `p₀`,
vanishes at `p₀`, and is the only small solution in `N`. -/
theorem exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker
    {N : Submodule ℝ (A.sobolevSpace (s + 1))}
    (hN : N.IsTopCompl (sobolevGaugeDirection A B C hs p₀.2).ker) :
    ∃ f : B.sobolevSpace s × C.sobolevSpace s → N, f p₀ = 0 ∧ ContDiffAt ℝ ω f p₀ ∧
      (∀ᶠ p in 𝓝 p₀, sobolevGaugeAdjoint A B C hs p₀.2
        (sobolevGaugeTransform A B C hs (f p).val p - p₀) = 0) ∧
      ∀ᶠ q : N × (B.sobolevSpace s × C.sobolevSpace s) in 𝓝 (0, p₀),
        sobolevGaugeAdjoint A B C hs p₀.2
          (sobolevGaugeTransform A B C hs q.1.val q.2 - p₀) = 0 → q.1 = f q.2 :=
  ContDiffOn.exists_contDiffAt_sub_mem_slice
    (f := fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs q.1 q.2)
    (contDiff_sobolevGaugeTransform A B C hs).contDiffOn isOpen_univ (Set.mem_univ _)
    WithTop.top_ne_zero (hasFDerivAt_sobolevGaugeTransform_zero A B C hs p₀)
    (sobolevGaugeTransform_zero A B C hs p₀)
    (.of_forall fun q ↦ sobolevGaugeTransform_neg_sobolevGaugeTransform A B C hs q.1 q.2) hN
    (isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint hs p₀.2)

/-- **Moving configurations into the slice at an irreducible configuration.** Let `M` be connected,
`n < 2 s`, and `p₀ = (a₀, ψ₀)` a configuration of class `H^s` with `ψ₀ ≠ 0`. Every configuration `p`
close to `p₀` is moved into the slice at `p₀` by some `e^{i f(p)}`, `f(p) ∈ H^(s + 1)`:
`d₀* (e^{i f(p)} · p - p₀) = 0`. Here `f(p)` depends analytically on `p` at `p₀`, vanishes at `p₀`,
and is the only small solution. -/
theorem exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker_of_ne_zero (hp₀ : p₀.2 ≠ 0) :
    ∃ f : B.sobolevSpace s × C.sobolevSpace s → A.sobolevSpace (s + 1),
      f p₀ = 0 ∧ ContDiffAt ℝ ω f p₀ ∧
      (∀ᶠ p in 𝓝 p₀, sobolevGaugeAdjoint A B C hs p₀.2
        (sobolevGaugeTransform A B C hs (f p) p - p₀) = 0) ∧
      ∀ᶠ q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) in 𝓝 (0, p₀),
        sobolevGaugeAdjoint A B C hs p₀.2
          (sobolevGaugeTransform A B C hs q.1 q.2 - p₀) = 0 → q.1 = f q.2 :=
  ContDiffOn.exists_contDiffAt_sub_mem_slice_of_injective
    (f := fun q : A.sobolevSpace (s + 1) × (B.sobolevSpace s × C.sobolevSpace s) ↦
      sobolevGaugeTransform A B C hs q.1 q.2)
    (contDiff_sobolevGaugeTransform A B C hs).contDiffOn isOpen_univ (Set.mem_univ _)
    WithTop.top_ne_zero (hasFDerivAt_sobolevGaugeTransform_zero A B C hs p₀)
    (sobolevGaugeTransform_zero A B C hs p₀)
    (.of_forall fun q ↦ sobolevGaugeTransform_neg_sobolevGaugeTransform A B C hs q.1 q.2)
    (sobolevGaugeDirection_injective hs hp₀)
    (isTopCompl_range_sobolevGaugeDirection_ker_sobolevGaugeAdjoint hs p₀.2)

/-- **Moving configurations into the slice, continuously.** Let `M` be connected, `n < 2 s`, and
`p₀ = (a₀, ψ₀)` a configuration of class `H^s`, reducible or not. Every configuration `p` close to
`p₀` is moved into the slice at `p₀` by some `e^{i f(p)}`, `f(p) ∈ H^(s + 1)`:
`d₀* (e^{i f(p)} · p - p₀) = 0`. Here `f(p)` depends continuously on `p` at `p₀` and vanishes at
`p₀`. -/
theorem exists_continuousAt_sobolevGaugeTransform_sub_mem_ker :
    ∃ f : B.sobolevSpace s × C.sobolevSpace s → A.sobolevSpace (s + 1),
      f p₀ = 0 ∧ ContinuousAt f p₀ ∧ ∀ᶠ p in 𝓝 p₀, sobolevGaugeAdjoint A B C hs p₀.2
        (sobolevGaugeTransform A B C hs (f p) p - p₀) = 0 := by
  by_cases h : p₀.2 = 0
  · obtain ⟨f, hf₀, hf, hf', -⟩ := exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker A B C hs p₀
      (h ▸ isTopCompl_ker_sobolevIntegralL_ker_sobolevGaugeDirection_zero hs)
    exact ⟨fun p ↦ f p, by simp [hf₀], continuous_subtypeVal.continuousAt.comp hf.continuousAt, hf'⟩
  · obtain ⟨f, hf₀, hf, hf', -⟩ :=
      exists_contDiffAt_sobolevGaugeTransform_sub_mem_ker_of_ne_zero A B C hs p₀ h
    exact ⟨f, hf₀, hf.continuousAt, hf'⟩

end TauCeti.SeibergWitten
