/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Opus 5, GPT-6
-/
module

import TauCeti.Analysis.InnerProductSpace.Small
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
public import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge

/-!
# Faithfulness of induced symmetric operator-ideal families

Over any `RCLike` field, the induced operator-ideal family determines the symmetric
gauge and hence its extension to every `ℝ≥0∞`-valued sequence.

By `Finsupp.exists_perm_antitone_comp_of_nonneg`, each finitely supported gauge
input can be permuted into nonincreasing order. A diagonal operator on `ℓ²` has
this sorted sequence as its approximation numbers. Transport to isometric copies
of `ℓ²` in the source and target universes preserves those numbers. Evaluating
the family on the transported operator thus recovers the gauge on the original
input by permutation invariance.

## Main result

* `TauCeti.SymmetricGauge.operatorIdealFamily_injective` gives injectivity for
  independent field, source and target universes.

## References

* I. C. Gohberg and M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint
  Operators in Hilbert Space*, Chapter III, on recovering symmetric norming functions
  from diagonal operators.

## Provenance

The diagonal test is adapted from
`ForTauCeti/Analysis/OperatorIdeal/Family/SymmetricGauge.lean`
in the Kitware Davis--Kahan formalization (Apache-2.0).
-/

public section

open scoped ENNReal

namespace TauCeti
namespace SymmetricGauge

universe u v w

/-- Over any `RCLike` field, the induced operator-ideal family determines the symmetric gauge.
The universes of the field, the source spaces and the target spaces are independent. -/
theorem operatorIdealFamily_injective (𝕜 : Type u) [RCLike 𝕜] :
    Function.Injective (operatorIdealFamily.{u, v, w} 𝕜) := by
  intro Φ Ψ h
  apply SymmetricGauge.ext
  intro b
  obtain ⟨σ, hs⟩ := b.exists_perm_antitone_comp_of_nonneg (fun _ ↦ zero_le)
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := exists_linearIsometryEquiv_lp_of_small.{v} 𝕜 ℕ
  obtain ⟨Y, _, _, _, ⟨f⟩⟩ := exists_linearIsometryEquiv_lp_of_small.{w} 𝕜 ℕ
  let D := lp.diagonalCLM (p := 2) (lp.ofAntitone 𝕜 hs)
  let S : X →L[𝕜] Y :=
    f.symm.toLinearIsometry.toContinuousLinearMap ∘L D ∘L e.toLinearIsometry.toContinuousLinearMap
  have hS : (fun n ↦ (S.singularValue n : ℝ≥0∞)) = (fun n ↦ (b n : ℝ≥0∞)) ∘ σ := by
    funext n
    simp [S, D]
  simpa only [operatorIdealFamily_gauge, opGauge_def, hS, extend_comp_perm, extend_coe,
    ENNReal.coe_inj] using congrArg (fun I : OperatorIdealFamily.{u, v, w} 𝕜 ↦ I.gauge S) h

end SymmetricGauge
end TauCeti
