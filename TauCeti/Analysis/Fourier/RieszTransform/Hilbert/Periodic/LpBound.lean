/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Extension
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.Fourier.AddCircle.Rescaling
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Transference
import TauCeti.Analysis.Fourier.RieszTransform.Lp

/-!
# M. Riesz's theorem on the circle and norm convergence of Fourier series

Let `1 < p < ∞`, let `H` be a complex Hilbert space, for instance `ℂ`, and consider `H`-valued
functions on a circle `AddCircle T` of any positive period with its normalized Haar measure.
**M. Riesz's theorem** states that the conjugation operator, which multiplies the `n`-th Fourier
coefficient by `-i sign n`, is bounded on `Lᵖ`. It is equivalent to the convergence of Fourier
series in `Lᵖ`: the symmetric partial sums `∑_{|n| ≤ N} f̂(n) e_n` converge to `f` in the `Lᵖ` norm
for every `f ∈ Lᵖ`.

The equivalence, and the transference of multiplier bounds between the line and the circle, hold
for functions with values in any complex Banach space. This file adds the bound itself for Hilbert
spaces, and so the unconditional statements. At `p = 1` and at `p = ∞` both fail, unless `H` is
trivial.

## Main results

* `TauCeti.exists_forall_eLpNorm_periodicHilbertSum_le`: the bound on trigonometric polynomials,
  with one constant for all positive periods.
* `TauCeti.exists_periodicHilbertTransform`: the bounded conjugation operator on `Lᵖ`.
* `TauCeti.tendsto_fourierPartialSumCLM`: convergence of the symmetric Fourier partial sums in the
  space `Lᵖ`.
* `TauCeti.tendsto_eLpNorm_fourierPartialSum_sub`: the same for functions, in terms of the `Lᵖ`
  seminorm of `∑_{|n| ≤ N} f̂(n) e_n - f`.

## References

* M. Riesz, *Sur les fonctions conjuguées*, Math. Z. **27** (1928), 218–244.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, Theorem 4.1.7.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.4.
-/

public section

open MeasureTheory AddCircle Filter
open Int (periodicHilbertSymbol)
open Finset (periodicHilbertSum)
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p : ℝ≥0∞}

/-- **M. Riesz's inequality on trigonometric polynomials.** For `1 < p < ∞` there is a constant
`C` such that multiplying the coefficients of a trigonometric polynomial with values in the
complex inner product space `H` by `-i sign n` increases its `Lᵖ` norm at most by the factor `C`,
on the circle of every positive period. -/
theorem exists_forall_eLpNorm_periodicHilbertSum_le (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) [Fact (0 < T)] (s : Finset ℤ) (c : ℤ → H),
      eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
          p haarAddCircle := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  let j : H →ₗᵢ[ℂ] UniformSpace.Completion H := UniformSpace.Completion.toComplₗᵢ
  obtain ⟨C, hC⟩ := exists_fourierMultiplierBound_rieszSymbol (V := ℝ)
    (H := UniformSpace.Completion H) hp hp_top
  refine ⟨C * ‖(1 : ℝ)‖₊, fun T hT s c ↦ ?_⟩
  -- Transfer the bound from the line to the circle of period `1`, with coefficients in the
  -- completion of `H`.
  have h := (fourierMultiplierBound_hilbert_iff_periodicHilbertSum hp hp_top).mp (hC 1) s (j ∘ c)
  -- Neither the change of period nor the completion affects the norm of a polynomial.
  have hpoly (d : ℤ → H) :
      eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • d n) p haarAddCircle =
        eLpNorm (fun t : AddCircle (1 : ℝ) ↦ ∑ n ∈ s, AddCircle.fourier n t • j (d n))
          p haarAddCircle := by
    rw [← eLpNorm_comp_measurePreserving (by fun_prop)
      (measurePreserving_equivAddCircle (T := T) (T' := 1))]
    refine eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (.of_forall fun t ↦ ?_)
    simp only [Function.comp_apply, fourier_equivAddCircle, ← map_smul, ← map_sum, j.norm_map]
  simpa only [Finset.periodicHilbertSum_def, hpoly, Function.comp_apply, map_smul] using h

variable {T : ℝ} [Fact (0 < T)]

/-- **M. Riesz's theorem on the circle.** For `1 < p < ∞` and a complex Hilbert space `H` there
is a bounded operator on `Lᵖ(AddCircle T; H)` that multiplies the `n`-th Fourier coefficient by
`-i sign n`, for every `n`. Completeness of `H` is not assumed, but the statement has no content
without it, since all Fourier coefficients are then `0` by convention. -/
theorem exists_periodicHilbertTransform [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ S : Lp H p (haarAddCircle (T := T)) →L[ℂ] Lp H p (haarAddCircle (T := T)),
      ∀ f n, AddCircle.fourierCoeff (S f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n := by
  by_cases hH : CompleteSpace H
  · exact (exists_periodicHilbertTransform_iff_bound hp_top).mpr <|
      (exists_forall_eLpNorm_periodicHilbertSum_le hp hp_top).imp fun _ hC ↦ hC T
  · exact ⟨0, fun f n ↦ by simp [AddCircle.fourierCoeff, integral_of_not_completeSpace hH]⟩

variable [CompleteSpace H]

/-- **Fourier series converge in `Lᵖ`**, `1 < p < ∞`: for `f` in `Lᵖ` with values in a complex
Hilbert space, the symmetric Fourier partial sums of `f` converge to `f` in `Lᵖ`. -/
theorem tendsto_fourierPartialSumCLM [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp H p (haarAddCircle (T := T))) :
    Tendsto (fun N ↦ fourierPartialSumCLM p N f) atTop (𝓝 f) :=
  (exists_periodicHilbertTransform_iff_tendsto_fourierPartialSumCLM hp_top).mp
    (exists_periodicHilbertTransform hp hp_top) f

/-- **Fourier series converge in `Lᵖ`**, `1 < p < ∞`, for functions: if `f : AddCircle T → H` is
in `Lᵖ`, where `H` is a complex Hilbert space, then
`‖∑_{|n| ≤ N} f̂(n) e_n - f‖_p → 0` as `N → ∞`. -/
theorem tendsto_eLpNorm_fourierPartialSum_sub (hp : 1 < p) (hp_top : p ≠ ∞) {f : AddCircle T → H}
    (hf : MemLp f p haarAddCircle) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      AddCircle.fourier n x • AddCircle.fourierCoeff f n - f x) p haarAddCircle) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    (tendsto_fourierPartialSumCLM hp hp_top (hf.toLp f))
  refine h.congr fun N ↦ eLpNorm_congr_ae ?_
  filter_upwards [coeFn_fourierSumCLM (Finset.Icc (-(N : ℤ)) N) (hf.toLp f), hf.coeFn_toLp]
    with x hS hx
  rw [Pi.sub_apply, fourierPartialSumCLM_def, hS, hx, AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp]

end TauCeti
