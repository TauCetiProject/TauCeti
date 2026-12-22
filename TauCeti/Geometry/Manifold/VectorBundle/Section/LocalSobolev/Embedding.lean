/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev
import TauCeti.Analysis.Sobolev.BesselPotential.Local.Embedding

/-!
# Embeddings of locally `H^{s,p}` functionals on bundle tests

Let `M` be a manifold modelled on a finite-dimensional real inner product space `E` of dimension
`n`. This file carries the local embeddings of
`TauCeti/Analysis/Sobolev/BesselPotential/Local/Embedding.lean` over to the local `H^{s,p}`
regularity of functionals on bundle tests (`TauCeti.BundleTest.IsLocallyMemSobolevAt`), chart by
chart: `H^{s + δ,p}` near `x` gives `H^{s,q}` near `x` when `1 / q = 1 / p - δ / n`
(`TauCeti.BundleTest.IsLocallyMemSobolevAt.of_add_of_inv_eq`), and for `1 < q ≤ p < ∞`, `H^{s,p}`
near `x` gives `H^{s,q}` near `x` (`TauCeti.BundleTest.IsLocallyMemSobolevAt.of_le_exponent`).

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.12 (Sobolev embeddings).
-/

public section

noncomputable section

open Set Filter Function Bundle MeasureTheory TopologicalSpace Module
open scoped ENNReal NNReal Manifold ContDiff Distributions Topology CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  {T : BundleTest I F V →L_c[ℝ] ℝ} {x : M} {s : ℝ}

/-- **Local Sobolev embedding on bundles.** If `1 / q = 1 / p - δ / n` with `δ > 0`, where `n` is
the dimension of the model, a functional on bundle tests `H^{s + δ,p}` near `x` is `H^{s,q}` near
`x`. -/
theorem IsLocallyMemSobolevAt.of_add_of_inv_eq {δ : ℝ} (hδ : 0 < δ) {p q : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - δ / finrank ℝ E)
    (h : IsLocallyMemSobolevAt (s + δ) p T x) : IsLocallyMemSobolevAt s q T x :=
  isLocallyMemSobolevAt_def.2 <| (isLocallyMemSobolevAt_def.1 h).mono fun _ _ _ h ↦
    h.of_add_of_inv_eq hδ hp hpq

/-- **Local `H^{s,p}` regularity on bundles decreases with the exponent.** For `1 < q ≤ p < ∞`, a
functional on bundle tests `H^{s,p}` near `x` is `H^{s,q}` near `x`. -/
theorem IsLocallyMemSobolevAt.of_le_exponent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (h : IsLocallyMemSobolevAt s p T x) :
    IsLocallyMemSobolevAt s q T x :=
  isLocallyMemSobolevAt_def.2 <| (isLocallyMemSobolevAt_def.1 h).mono fun _ _ _ h ↦
    h.of_le_exponent hq hp_top hqp

end TauCeti.BundleTest
