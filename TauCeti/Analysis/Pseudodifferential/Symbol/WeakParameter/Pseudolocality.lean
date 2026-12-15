/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Pseudolocality
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Basic

/-!
# Uniform pseudolocality in the weakly parametric calculus

For compactly supported Schwartz cutoffs `ψ` and `χ` with disjoint supports and a weakly
parameter-dependent symbol `a`, the operators `ψ Op(a(r)) χ` map `H^s` into `H^t` for all real
`s` and `t`, with norms bounded uniformly in `r ∈ R`. The output of a local parametrix
`ψ₁ Op(Bₙ(r)) φ` of `1 - r A`
(`TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix`) is not confined
near the support of `φ`, and this makes its part away from that support harmless uniformly in the
spectral parameter.

## Main results

* `TauCeti.WeakParameterSymbol.exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le`:
  between cutoffs with disjoint supports, weakly parametric operators map every `H^s` into every
  `H^t`, uniformly in the parameter.

## Proof outline

This is uniform pseudolocality
(`TauCeti.Symbol.exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le`) applied to the
symbols `a(r)`, whose seminorms are bounded uniformly in `r`
(`TauCeti.WeakParameterSymbol.bddAbove_seminorm_toSymbol`).

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff SchwartzMap BesselPotentialSpace

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : Opens ℂ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {d m : ℝ}

/-- **Weakly parametric operators between separated cutoffs are uniformly smoothing.** Let `a` be a
weakly parameter-dependent symbol, for instance the truncated parametrix `ψ₁ Bₙ` of `1 - r p`, and
let `ψ` and `χ` be compactly supported Schwartz functions with disjoint supports. For all real `s`
and `t` the operators `v ↦ ψ Op(a(r)) (χ v)` map `H^s` into `H^t`, with operator norms bounded
uniformly in `r ∈ R`. This controls the part of a local parametrix `ψ₁ Op(Bₙ(r)) φ` read away from
the support of `φ`, uniformly in the spectral parameter. -/
theorem exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le
    (a : WeakParameterSymbol n R V W d m) {ψ χ : 𝓢(CoordinateSpace n, ℂ)}
    (hψ : HasCompactSupport ψ) (hχ : HasCompactSupport χ)
    (hψχ : Disjoint (tsupport ψ) (tsupport χ)) (s t : ℝ) :
    ∃ C, ∀ r : R, ∃ T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{t}(CoordinateSpace n, W),
      ‖T‖ ≤ C ∧ ∀ v, (T v).toDistr =
        ((Symbol.smulLeft (ψ.smooth ⊤) (a.toSymbol r.property)).quantizeSobolev
          (Symbol.hasCompactSpatialSupport_smulLeft (ψ.smooth ⊤) hψ _) s
            (BesselPotentialSpace.smulLeftCLM s χ v)).toDistr :=
  Symbol.exists_norm_toDistr_quantizeSobolev_smulLeft_smulLeftCLM_le
    (fun K α β ↦ a.bddAbove_seminorm_toSymbol K α β) hψ hχ hψχ s t

end WeakParameterSymbol

end TauCeti
