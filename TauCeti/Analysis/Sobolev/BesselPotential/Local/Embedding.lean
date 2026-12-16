/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Local
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Sobolev.BesselPotential.LowerExponent
import TauCeti.Analysis.Sobolev.BesselPotential.SobolevEmbedding

/-!
# Embeddings of locally `H^{s,p}` distributions

Let `Ω` be an open subset of a finite-dimensional real inner product space `E` of dimension `n`.
This file carries two embeddings of the Bessel-potential spaces `H^{s,p}(E)` over to the local
regularity `Distribution.IsLocallyMemSobolevAt`.

* **Sobolev embedding** (`Distribution.IsLocallyMemSobolevAt.of_add_of_inv_eq`): a distribution
  `H^{s + δ,p}` near `x` is `H^{s,q}` near `x` when `1 / q = 1 / p - δ / n`.
* **Lower exponents** (`Distribution.IsLocallyMemSobolevAt.of_le_exponent`): for
  `1 < q ≤ p < ∞`, a distribution `H^{s,p}` near `x` is `H^{s,q}` near `x`. Unlike the global
  spaces `H^{s,p}(E)`, the local ones decrease as `p` grows.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.12 (Sobolev embeddings).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TestFunction Module
open scoped ENNReal NNReal Topology SchwartzMap Distributions ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T : 𝓓'(Ω, ℂ)} {x : E} {s : ℝ}

/-- **Local Sobolev embedding.** If `1 / q = 1 / p - δ / n` with `δ > 0`, where `n` is the
dimension of `E`, a distribution `H^{s + δ,p}` near `x` is `H^{s,q}` near `x`. -/
theorem IsLocallyMemSobolevAt.of_add_of_inv_eq {δ : ℝ} (hδ : 0 < δ) {p q : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - δ / finrank ℝ E)
    (h : T.IsLocallyMemSobolevAt (s + δ) p x) : T.IsLocallyMemSobolevAt s q x :=
  let ⟨U, hU, hUΩ, hT⟩ := isLocallyMemSobolevAt_iff.1 h
  isLocallyMemSobolevAt_iff.2 ⟨U, hU, hUΩ, fun φ hφ ↦ (hT φ hφ).of_add_of_inv_eq hδ hp hpq⟩

/-- **Local `H^{s,p}` regularity decreases with the exponent.** For `1 < q ≤ p < ∞`, a
distribution `H^{s,p}` near `x` is `H^{s,q}` near `x`: a cut-off distribution has compact
support, and Schwartz multipliers lower the exponent
(`TemperedDistribution.MemSobolev.of_smulLeftCLM_schwartzMap_eq`). -/
theorem IsLocallyMemSobolevAt.of_le_exponent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (h : T.IsLocallyMemSobolevAt s p x) :
    T.IsLocallyMemSobolevAt s q x := by
  obtain ⟨U, hU, hUΩ, hT⟩ := isLocallyMemSobolevAt_iff.1 h
  refine isLocallyMemSobolevAt_iff.2 ⟨U, hU, hUΩ, fun φ hφ ↦ ?_⟩
  -- A cutoff `χ` equal to one near the support of `φ`, so that `χ (φ T) = φ T`.
  obtain ⟨χ, hχ1, -⟩ := exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
    φ.hasCompactSupport Filter.univ_mem φ.tsupport_subset
  refine (hT φ hφ).of_smulLeftCLM_schwartzMap_eq hp_top hq hqp
    (φ := TestFunction.toSchwartzMapCLM ℂ χ) ?_
  simpa using smulLeftCLM_cutoffTempered_of_eqOn_one T φ
    (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff) fun y hy ↦ hχ1.self_of_nhdsSet y hy

end Distribution
