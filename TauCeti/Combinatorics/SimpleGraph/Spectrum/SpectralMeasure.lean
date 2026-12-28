/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Probability.Process.Empirical.Measure
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Polynomial
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.LinearAlgebra.Matrix.Transpose
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The adjacency spectral measure of a graph

For a finite simple graph `G` on `n` vertices, the *adjacency spectral measure*
`G.adjSpectralMeasure` is the empirical finite measure `(1 / n) ∑ δ_θ` over the adjacency
eigenvalues `θ`, counted with multiplicity (the zero measure on the empty graph). On a nonempty
graph it is a probability measure and agrees with
`Matrix.spectralMeasure (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ)`. Integrals against it are
normalized sums over the adjacency spectrum, so the `TauCeti.OrthogonalPolynomials.pairing` of
`G.adjSpectralMeasure` is `⟨p, q⟩ = (1 / n) ∑ p(θ) q(θ) = tr ((p q)(A)) / n`.

## Main definitions

* `SimpleGraph.adjSpectralMeasure`: the empirical spectral measure `(1 / n) ∑ δ_θ` of the
  adjacency matrix of `G`.

## Main results

* `SimpleGraph.isProbabilityMeasure_adjSpectralMeasure`: on a nonempty graph,
  `G.adjSpectralMeasure` is a probability measure.
* `SimpleGraph.adjSpectralMeasure_eq_spectralMeasure`: on a nonempty graph,
  `G.adjSpectralMeasure` equals `Matrix.spectralMeasure (G.adjMatrix ℝ) _`.
* `SimpleGraph.integral_adjSpectralMeasure`: `∫ f d(G.adjSpectralMeasure) = (1 / n) ∑ f(θ)`.
* `SimpleGraph.pairing_adjSpectralMeasure_eq_sum_adjSpectrum`:
  `⟨p, q⟩ = (1 / n) ∑ p(θ) q(θ)`.
* `SimpleGraph.pairing_adjSpectralMeasure_eq_trace_aeval_mul`:
  `⟨p, q⟩ = tr ((p q)(A)) / n`.
* `SimpleGraph.pairing_adjSpectralMeasure_eq_sum_aeval_apply_mul`:
  `⟨p, q⟩ = (1 / n) ∑_(x, y) p(A)_(x, y) q(A)_(x, y)`.
* `SimpleGraph.support_adjSpectralMeasure`: the support of `G.adjSpectralMeasure` is the set of
  distinct adjacency eigenvalues.
* `SimpleGraph.ae_le_adjSpectralMeasure`: if every adjacency eigenvalue is at most `k`, then
  `G.adjSpectralMeasure` is concentrated on `(-∞, k]`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.11,
  p. 184.
-/

public section

open Finset Matrix MeasureTheory Polynomial TauCeti.OrthogonalPolynomials TauCeti.Probability

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The empirical spectral measure `(1 / |V|) ∑ δ_θ` of the adjacency matrix of `G`, with
eigenvalues counted with multiplicity (zero on the empty graph). -/
noncomputable def adjSpectralMeasure : Measure ℝ :=
  (empiricalFiniteMeasure G.adjEigenvalues : Measure ℝ)

theorem adjSpectralMeasure_def :
    G.adjSpectralMeasure = (empiricalFiniteMeasure G.adjEigenvalues : Measure ℝ) := (rfl)

/-- On a nonempty graph, `G.adjSpectralMeasure` is a probability measure. -/
instance isProbabilityMeasure_adjSpectralMeasure [Nonempty V] :
    IsProbabilityMeasure G.adjSpectralMeasure :=
  isProbabilityMeasure_empiricalFiniteMeasure G.adjEigenvalues

/-- On a nonempty graph, `G.adjSpectralMeasure` agrees with the matrix spectral measure
`Matrix.spectralMeasure (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ)`. -/
theorem adjSpectralMeasure_eq_spectralMeasure [Nonempty V] :
    G.adjSpectralMeasure =
      (Matrix.spectralMeasure (G.adjMatrix ℝ) (G.isHermitian_adjMatrix ℝ) : Measure ℝ) := by
  rw [adjSpectralMeasure_def, Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure, adjEigenvalues_def]

/-- Every real-valued function is integrable against `G.adjSpectralMeasure`. -/
@[simp]
theorem integrable_adjSpectralMeasure (f : ℝ → ℝ) : Integrable f G.adjSpectralMeasure :=
  integrable_empiricalFiniteMeasure f

/-- Every monomial is integrable against `G.adjSpectralMeasure`. -/
theorem integrable_pow_adjSpectralMeasure (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) G.adjSpectralMeasure :=
  G.integrable_adjSpectralMeasure _

/-- **The integral over the spectrum**: `∫ f d(G.adjSpectralMeasure) = (1 / n) ∑ f(θ)`, the sum
over the adjacency spectrum with multiplicity. -/
@[simp]
theorem integral_adjSpectralMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂G.adjSpectralMeasure = (G.adjSpectrum.map f).sum / Fintype.card V := by
  rw [adjSpectralMeasure_def, integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [adjSpectrum_def, Finset.sum_eq_multiset_sum, inv_mul_eq_div, Function.comp_def]

/-- **The spectral pairing over the spectrum**: `⟨p, q⟩ = (1 / n) ∑ p(θ) q(θ)`, the sum over
the adjacency spectrum with multiplicity. -/
theorem pairing_adjSpectralMeasure_eq_sum_adjSpectrum (p q : ℝ[X]) :
    pairing G.adjSpectralMeasure p q =
      (G.adjSpectrum.map fun θ ↦ p.eval θ * q.eval θ).sum / Fintype.card V := by
  rw [pairing_def, integral_adjSpectralMeasure]

/-- **The spectral pairing via trace**: `⟨p, q⟩ = tr ((p q)(A)) / n`. -/
theorem pairing_adjSpectralMeasure_eq_trace_aeval_mul (p q : ℝ[X]) :
    pairing G.adjSpectralMeasure p q = (aeval (G.adjMatrix ℝ) (p * q)).trace / Fintype.card V := by
  rw [pairing_adjSpectralMeasure_eq_sum_adjSpectrum, trace_aeval_adjMatrix]
  simp only [eval_mul]

/-- The spectral pairing is the normalized entrywise inner product of the matrices `p(A)` and
`q(A)`: `⟨p, q⟩ = (1 / n) ∑_(x, y) p(A)_(x, y) q(A)_(x, y)`. -/
theorem pairing_adjSpectralMeasure_eq_sum_aeval_apply_mul (p q : ℝ[X]) :
    pairing G.adjSpectralMeasure p q =
      (∑ x, ∑ y, aeval (G.adjMatrix ℝ) p x y * aeval (G.adjMatrix ℝ) q x y) / Fintype.card V := by
  rw [pairing_adjSpectralMeasure_eq_trace_aeval_mul, map_mul, ← trace_transpose_mul_eq_sum,
    ← aeval_transpose, transpose_adjMatrix]

/-- The topological support of `G.adjSpectralMeasure` is the set of distinct adjacency
eigenvalues. -/
@[simp]
theorem support_adjSpectralMeasure :
    G.adjSpectralMeasure.support = (G.adjSpectrum.toFinset : Set ℝ) := by
  rw [adjSpectralMeasure_def, empiricalFiniteMeasure_toMeasure, ← Measure.sum_fintype,
    Measure.support_sum_smul_dirac _ (fun _ ↦ by simp),
    (Set.finite_range _).isClosed.closure_eq]
  ext x
  simp [adjSpectrum_def]

/-- If every adjacency eigenvalue is at most `k`, then `G.adjSpectralMeasure` is concentrated on
`(-∞, k]`. -/
theorem ae_le_adjSpectralMeasure {k : ℝ} (hk : ∀ θ ∈ G.adjSpectrum, θ ≤ k) :
    ∀ᵐ x ∂G.adjSpectralMeasure, x ≤ k := by
  filter_upwards [Measure.support_mem_ae] with x hx
  exact hk x (by simpa using hx)

end SimpleGraph
