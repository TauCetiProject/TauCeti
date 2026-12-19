/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.EvenOrder
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Fourier.Multiplier.TemperedDistribution
import TauCeti.Analysis.Fourier.RieszTransform.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.GraphStep.TemperedDistribution

/-!
# `W^{k,p} = H^{k,p}` for Banach targets with a bounded Hilbert transform

Let `X` be a complex Banach space and `1 ≤ p < ∞`, and suppose that the line Hilbert transform,
the Fourier multiplier with symbol `-i sgn ξ`, is bounded on `Lᵖ(ℝ; X)`
(`TauCeti.FourierMultiplierBound` for `rieszSymbol (1 : ℝ)`). By the Burkholder–Bourgain theorem,
for nonzero `X` this holds exactly when `1 < p < ∞` and `X` is a UMD space. Then, for every
finite-dimensional real inner product space `E` and every natural order `k`, an `Lᵖ` function
`f : E → X` lies in the weak-derivative Sobolev space `W^{k,p}(E; X)` exactly when its tempered
distribution lies in Mathlib's Bessel-potential space `H^{k,p}(E, X)`
(`TauCeti.memWkp_iff_memSobolev_of_hilbert`).

The argument follows the scalar one (`TemperedDistribution.memSobolev_add_one_iff`, which uses the
Mihlin–Hörmander theorem), with the Hilbert transform in place of Mihlin's theorem. The operator
`J^{-1} ∂_m`, with `J^s` the Bessel potential of order `s`, is `-2π` times the regularized Riesz
transform with symbol `-i ⟪ξ, m⟫ / (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`, whose multiplier norm is controlled by
the Hilbert transform by the method of rotations
(`TauCeti.FourierMultiplierBound.regularizedRiesz_of_hilbert`). Fourier multiplier bounds act on
every `H^{s,p}(E, X)`
(`TemperedDistribution.MemSobolev.fourierMultiplierCLM_of_fourierMultiplierBound`), so `∂_m` maps
`H^{s,p}` to `H^{s-1,p}`
(`TemperedDistribution.MemSobolev.lineDerivOp_of_hilbert`). Conversely, if
`f` and its first derivatives lie in `H^{s,p}`, then all derivatives of `f` of order at most two lie
in `H^{s-1,p}`, and `J² = 1 - (2π)⁻² Δ` raises the order by two
(`TemperedDistribution.memSobolev_add_two_mul_of_forall_iteratedLineDerivOp`), so `f ∈ H^{s+1,p}`
(`TemperedDistribution.memSobolev_add_one_iff_of_hilbert`). The inclusions
`H^{s,p} ⊆ H^{r,p}` for `r ≤ s` hold for every Banach target
(`TemperedDistribution.MemSobolev.of_le`). Iterating, `f ∈ H^{k,p}` exactly when all iterated
derivatives of `f` of order at most `k` lie in `H^{0,p} = Lᵖ`
(`TemperedDistribution.memSobolev_natCast_iff_forall_iteratedLineDerivOp_of_hilbert`),
which is the description of `W^{k,p}` by tempered derivatives
(`TauCeti.memWkp_iff_forall_memSobolev_zero_iteratedLineDerivOp`).

At even orders the inclusion `W^{2ℓ,p} ⊆ H^{2ℓ,p}` needs no assumption on `X`
(`TauCeti.MemWkp.memSobolev_two_mul`). Conversely, for nonzero `E`, an estimate of the
`W^{k,p}` norm by the `H^{k,p}` norm on Schwartz functions at an odd order `k` forces the Hilbert
transform to be bounded
(`TauCeti.fourierMultiplierNorm_hilbert_le_of_eLpNorm_iteratedLineDerivOp_le`).

## Main declarations

* `TemperedDistribution.MemSobolev.lineDerivOp_of_hilbert`: `∂_m` maps
  `H^{s,p}(E, X)` to `H^{s-1,p}(E, X)`.
* `TemperedDistribution.memSobolev_add_one_iff_of_hilbert`: `f ∈ H^{s+1,p}`
  exactly when `f` and its first derivatives lie in `H^{s,p}`.
* `TemperedDistribution.memSobolev_natCast_iff_forall_iteratedLineDerivOp_of_hilbert`:
  `f ∈ H^{k,p}` exactly when its iterated derivatives of order at most `k` lie in `Lᵖ`.
* `TauCeti.memWkp_iff_memSobolev_of_hilbert`: `W^{k,p}(E; X)` and
  `H^{k,p}(E, X)` contain the same `Lᵖ` functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, §5.6, pp. 452–457.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution LineDeriv Real
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

namespace TemperedDistribution

open TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- **Derivatives lower the order by one.** If the line Hilbert transform is bounded on
`Lᵖ(ℝ; X)`, `p < ∞`, then every directional derivative maps `H^{s,p}(E, X)` to `H^{s-1,p}(E, X)`.
For Hilbert targets this is `TemperedDistribution.MemSobolev.lineDerivOp_of_one_lt`. -/
theorem MemSobolev.lineDerivOp_of_hilbert (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    {s : ℝ} {f : 𝓢'(E, X)} (hf : MemSobolev s p f) (m : E) :
    MemSobolev (s - 1) p (∂_{m} f) := by
  rw [sub_eq_add_neg, add_comm, ← memSobolev_besselPotential_iff,
    besselPotential_neg_one_lineDerivOp_eq]
  refine MemSobolev.smul _ (hf.fourierMultiplierCLM_of_fourierMultiplierBound hp
    (((hH.regularizedRiesz_of_hilbert Fact.out 1 m).smul Complex.I).congr (.of_forall fun ξ ↦ ?_)))
  simp only [Pi.smul_apply, smul_smul, NNReal.I_mul_regularizedRieszSymbol, NNReal.coe_one]

/-- **One order of regularity through first derivatives.** If the line Hilbert transform is
bounded on `Lᵖ(ℝ; X)`, `p < ∞`, a tempered distribution lies in `H^{s+1,p}(E, X)` exactly when it
and all its first directional derivatives lie in `H^{s,p}(E, X)`. For Hilbert targets this is
`TemperedDistribution.memSobolev_add_one_iff`. -/
theorem memSobolev_add_one_iff_of_hilbert (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    {s : ℝ} {f : 𝓢'(E, X)} :
    MemSobolev (s + 1) p f ↔ MemSobolev s p f ∧ ∀ m : E, MemSobolev s p (∂_{m} f) := by
  refine ⟨fun hf ↦ ⟨hf.of_le (by linarith), fun m ↦ by
      simpa using hf.lineDerivOp_of_hilbert hp hH m⟩, fun ⟨hf, hdf⟩ ↦ ?_⟩
  -- The derivatives of `f` of order at most `2` lie in `H^{s-1,p}`, and
  -- `J² = 1 - (2π)⁻² Δ` raises the order by two.
  have h := memSobolev_add_two_mul_of_forall_iteratedLineDerivOp (s := s - 1) (p := p) (ℓ := 1)
    (f := f) fun n hn v ↦ ?_
  · convert h using 1
    push_cast
    ring
  interval_cases n
  · simpa using hf.of_le (by linarith)
  · simpa using (hdf (v 0)).of_le (by linarith)
  · simpa [iteratedLineDerivOp_succ_left, Fin.tail] using
      (hdf (v 1)).lineDerivOp_of_hilbert hp hH (v 0)

/-- **`H^{k,p}` through iterated derivatives.** If the line Hilbert transform is bounded on
`Lᵖ(ℝ; X)`, `p < ∞`, a tempered distribution lies in `H^{k,p}(E, X)`, `k` a natural number,
exactly when its iterated directional derivatives of order at most `k` all lie in
`H^{0,p}(E, X) = Lᵖ(E; X)`. -/
theorem memSobolev_natCast_iff_forall_iteratedLineDerivOp_of_hilbert
    (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    {k : ℕ} {f : 𝓢'(E, X)} :
    MemSobolev k p f ↔ ∀ n ≤ k, ∀ v : Fin n → E, MemSobolev 0 p (∂^{v} f) := by
  induction k generalizing f with
  | zero =>
      refine ⟨fun hf n hn v ↦ ?_, fun h ↦ by simpa using h 0 le_rfl Fin.elim0⟩
      obtain rfl := Nat.le_zero.1 hn
      simpa using hf
  | succ k ih =>
      rw [Nat.cast_succ, memSobolev_add_one_iff_of_hilbert hp hH]
      simp only [ih]
      refine ⟨fun ⟨hf, hdf⟩ n hn v ↦ ?_, fun h ↦ ⟨fun n hn v ↦ h n (by omega) v,
        fun m n hn v ↦ ?_⟩⟩
      · -- Peel the last direction off `v`: `∂^{v} f = ∂^{init v} (∂_{v (last _)} f)`.
        cases n with
        | zero => exact hf 0 (Nat.zero_le k) v
        | succ n =>
            rw [iteratedLineDerivOp_succ_right]
            exact hdf _ n (by omega) _
      · simpa [iteratedLineDerivOp_succ_right] using h (n + 1) (by omega) (Fin.snoc v m)

end TemperedDistribution

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- **`W^{k,p} = H^{k,p}` for Banach targets with a bounded Hilbert transform.** If the line
Hilbert transform is bounded on `Lᵖ(ℝ; X)`, `p < ∞`, as it is for UMD spaces `X` and
`1 < p < ∞`, then for every natural order `k` an `Lᵖ` function `f : E → X` lies in the
weak-derivative Sobolev space `W^{k,p}(E; X)` exactly when its tempered distribution lies in the
Bessel-potential space `H^{k,p}(E, X)`. -/
theorem memWkp_iff_memSobolev_of_hilbert (hp : p ≠ ∞)
    (hH : FourierMultiplierBound p
      (fun ξ : ℝ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    {k : ℕ} {f : Lp X p (volume : Measure E)} :
    MemWkp k p ⊤ f ↔ MemSobolev k p (f : 𝓢'(E, X)) := by
  rw [memWkp_iff_forall_memSobolev_zero_iteratedLineDerivOp,
    memSobolev_natCast_iff_forall_iteratedLineDerivOp_of_hilbert hp hH]

end TauCeti
