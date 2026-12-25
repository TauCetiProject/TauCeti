/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Affine changes of variables in `W^{k,p}`

Let `E` be a finite-dimensional real normed space with an additive Haar measure. An invertible
affine map `x ↦ A x + b` of `E` which maps the open set `Ω'` into the open set `Ω` pulls
`W^{k,p}(Ω; X)` (`TauCeti.MemWkp`) back to `W^{k,p}(Ω'; X)`, for every order `k`, every exponent `p`
and every real Banach space `X`. The first weak derivative of `x ↦ u (A x + b)` in the direction `v`
is the pullback of that of `u` in the direction `A v`, and the higher orders follow by induction.

## Main results

* `TauCeti.MemWkp.comp_continuousLinearEquiv_add`: invertible affine maps act on `W^{k,p}`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.6.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω Ω' : Opens E} {p : ℝ≥0∞} {k : ℕ} {u : E → X}

/-- **Affine changes of variables in `W^{k,p}`.** For `A : E ≃L[ℝ] E` and `b : E` with
`x ↦ A x + b` mapping `Ω'` into `Ω`, if `u ∈ W^{k,p}(Ω; X)` then `x ↦ u (A x + b)` lies in
`W^{k,p}(Ω'; X)`. -/
theorem MemWkp.comp_continuousLinearEquiv_add (hu : MemWkp k p Ω u μ) (A : E ≃L[ℝ] E) (b : E)
    (hΩ : MapsTo (fun x => A x + b) Ω' Ω) : MemWkp k p Ω' (fun x => u (A x + b)) μ := by
  have := hu.completeSpace
  have hLp {f : E → X} (hf : MemLp f p (μ.restrict Ω)) :
      MemLp (fun x => f (A x + b)) p (μ.restrict Ω') :=
    ((hf.comp_add_right_restrict_of_mapsTo (mapsTo_preimage (· + b) Ω)
      ).comp_continuousLinearEquiv_restrict_preimage A).mono_measure
        (Measure.restrict_mono_set μ hΩ)
  have h₀ {k : ℕ} {f : E → X} (hf : MemWkp k p Ω f μ) (v : Fin 0 → E) :
      ∃ f' : E → X, MemLp f' p (μ.restrict Ω') ∧
        HasWeakIteratedLineDerivOn μ Ω' (fun x => f (A x + b)) f' v :=
    ⟨_, hLp hf.memLp, hasWeakIteratedLineDerivOn_self
      ((hf.locallyIntegrableOn.comp_add_right_of_mapsTo (mapsTo_preimage (· + b) Ω)
        ).comp_continuousLinearEquiv_of_mapsTo A hΩ) v⟩
  induction k generalizing u with
  | zero =>
    refine memWkp_iff.2 ⟨hLp hu.memLp, fun n hn v => ?_⟩
    obtain rfl := Nat.le_zero.1 hn
    exact h₀ hu v
  | succ k ih =>
    refine memWkp_iff.2 ⟨hLp hu.memLp, fun n hn v => ?_⟩
    cases n with
    | zero => exact h₀ hu v
    | succ n =>
      -- The derivative of `u ∘ φ` in the direction `v 0` is `D (φ x) (A (v 0))`, of order `k`.
      obtain ⟨D, -, hD⟩ := hu.exists_memLp_hasWeakFDerivOn
      obtain ⟨g, hgp, hg⟩ := (ih ((hu.memWkp_of_hasWeakFDerivOn hD).clm_comp
        (ContinuousLinearMap.apply ℝ X (A (v 0))))).exists_hasWeakIteratedLineDerivOn
          (Nat.succ_le_succ_iff.1 hn) (Fin.tail v)
      refine ⟨g, hgp, ?_⟩
      simpa only [Fin.cons_self_tail] using HasWeakIteratedLineDerivOn.cons
        (hasWeakFDerivOn_iff.1 (hD.comp_continuousLinearEquiv_add A b hΩ) (v 0)) hg

end TauCeti
