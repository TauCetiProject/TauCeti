/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Extension
public import TauCeti.Analysis.Normed.Module.UMD.Hilbert
import TauCeti.Analysis.Fourier.AddCircle.Rescaling
import TauCeti.Analysis.Fourier.Haar.UMDBound
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Transference
import TauCeti.Analysis.Normed.Module.UMD.FiniteRepresentability
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.UMD.ScalarField

/-!
# M. Riesz's theorem on the circle and norm convergence of Fourier series

Let `1 < p < ∞` and consider functions with values in a complex Banach space `E` on a circle
`AddCircle T` of any positive period with its normalized Haar measure. **M. Riesz's theorem**
states that the conjugation operator, which multiplies the `n`-th Fourier coefficient by
`-i sign n`, is bounded on `Lᵖ`. It is equivalent to the convergence of Fourier series in `Lᵖ`:
the symmetric partial sums `∑_{|n| ≤ N} f̂(n) e_n` converge to `f` in the `Lᵖ` norm for every
`f ∈ Lᵖ`.

The equivalence, and the transference of multiplier bounds between the line and the circle, hold
for every complex Banach space. This file proves the bound when `E` has a finite real-sign UMD
cube constant `C` at the exponent `p` (`TauCeti.UMD.CubeBound ℝ`): then the bound `2 C²` of the
Hilbert transform on the line, from the randomized martingale constants of the completion of `E`,
transfers to the circle.
Every complex Hilbert space, for instance `ℂ`, has a finite cube constant
(`TauCeti.UMD.exists_cubeBound_hilbert`), which gives the statements for Hilbert spaces. At
`p = 1` and at `p = ∞` all of them fail, unless the space is trivial.

## Main results

* `TauCeti.eLpNorm_periodicHilbertSum_le_of_cubeBound`: the bound on trigonometric polynomials with
  values in a normed space with a UMD cube bound, complete or not, with constant `2 C²` for all
  positive periods;
  `TauCeti.exists_forall_eLpNorm_periodicHilbertSum_le`: the same for a complex inner product
  space, complete or not.
* `TauCeti.exists_periodicHilbertTransform_of_cubeBound`, `TauCeti.exists_periodicHilbertTransform`:
  the bounded conjugation operator on `Lᵖ`.
* `TauCeti.tendsto_fourierPartialSumCLM_of_cubeBound`, `TauCeti.tendsto_fourierPartialSumCLM`:
  convergence of the symmetric Fourier partial sums in the space `Lᵖ`.
* `TauCeti.tendsto_eLpNorm_fourierPartialSum_sub_of_cubeBound`,
  `TauCeti.tendsto_eLpNorm_fourierPartialSum_sub`: the same for functions, in terms of the `Lᵖ`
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

/-! ### Spaces with a finite UMD cube constant -/

section UMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ≥0∞} {C : ℝ≥0}

/-- **M. Riesz's inequality on trigonometric polynomials, UMD spaces.** Let `1 < p < ∞` and let
the complex normed space `E` have the real-sign UMD cube bound `C` at `p`. Multiplying the
coefficients of a trigonometric polynomial with values in `E` by `-i sign n` increases its `Lᵖ`
norm at most by the factor `2 C²`, on the circle of every positive period. A complex-phase cube
bound gives a real-sign one with the same constant (`TauCeti.UMD.CubeBound.real`). -/
theorem eLpNorm_periodicHilbertSum_le_of_cubeBound (hE : UMD.CubeBound ℝ E p C) (hp : 1 < p)
    (hp_top : p ≠ ∞) (T : ℝ) [Fact (0 < T)] (s : Finset ℤ) (c : ℤ → E) :
    eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
      (2 * (C * C) : ℝ≥0) * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
        p haarAddCircle := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  let j : E →ₗᵢ[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  have hE' : UMD.CubeBound ℝ (UniformSpace.Completion E) p C :=
    UMD.cubeBound_completion_iff.mpr hE
  -- The bound `2 C²` on the line, transferred to the circle of period `1`, in the completion.
  have h := (fourierMultiplierBound_hilbert_iff_periodicHilbertSum hp hp_top).mp
    (fourierMultiplierBound_hilbert_two_mul_of_randomBound (hE'.randomBound hp.le hp_top false)
      (hE'.randomBound hp.le hp_top true) hp_top) s (j ∘ c)
  -- Neither the change of period nor the completion affects the norm of a polynomial.
  have hpoly (d : ℤ → E) :
      eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • d n) p haarAddCircle =
        eLpNorm (fun t : AddCircle (1 : ℝ) ↦ ∑ n ∈ s, AddCircle.fourier n t • j (d n))
          p haarAddCircle := by
    rw [← eLpNorm_comp_measurePreserving (by fun_prop)
      (measurePreserving_equivAddCircle (T := T) (T' := 1))]
    exact eLpNorm_congr_norm_ae (by fun_prop) (by fun_prop) (.of_forall fun t ↦ by
      simp only [Function.comp_apply, fourier_equivAddCircle, ← map_smul, ← map_sum, j.norm_map])
  simpa only [Finset.periodicHilbertSum_def, hpoly, Function.comp_apply, map_smul] using h

variable {T : ℝ} [Fact (0 < T)]

/-- **M. Riesz's theorem on the circle, UMD spaces.** For `1 < p < ∞` and a complex normed space
`E` with a real-sign UMD cube bound at `p`, there is a bounded operator on `Lᵖ(AddCircle T; E)`
that multiplies the `n`-th Fourier coefficient by `-i sign n`, for every `n`. Completeness of `E`
is not assumed, but the statement has no content without it, since all Fourier coefficients are
then `0` by convention. -/
theorem exists_periodicHilbertTransform_of_cubeBound [Fact (1 ≤ p)] (hE : UMD.CubeBound ℝ E p C)
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ S : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)),
      ∀ f n, AddCircle.fourierCoeff (S f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n := by
  by_cases hE' : CompleteSpace E
  · exact (exists_periodicHilbertTransform_iff_bound hp_top).mpr
      ⟨_, eLpNorm_periodicHilbertSum_le_of_cubeBound hE hp hp_top T⟩
  · exact ⟨0, fun f n ↦ by simp [AddCircle.fourierCoeff, integral_of_not_completeSpace hE']⟩

variable [CompleteSpace E]

/-- **Fourier series converge in `Lᵖ`, UMD spaces**, `1 < p < ∞`: for `f` in `Lᵖ` with values in
a complex Banach space with a real-sign UMD cube bound at `p`, the symmetric Fourier partial sums
of `f` converge to `f` in `Lᵖ`. -/
theorem tendsto_fourierPartialSumCLM_of_cubeBound [Fact (1 ≤ p)] (hE : UMD.CubeBound ℝ E p C)
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp E p (haarAddCircle (T := T))) :
    Tendsto (fun N ↦ fourierPartialSumCLM p N f) atTop (𝓝 f) :=
  (exists_periodicHilbertTransform_iff_tendsto_fourierPartialSumCLM hp_top).mp
    (exists_periodicHilbertTransform_of_cubeBound hE hp hp_top) f

/-- **Fourier series converge in `Lᵖ`, UMD spaces**, `1 < p < ∞`, for functions: if
`f : AddCircle T → E` is in `Lᵖ`, where `E` is a complex Banach space with a real-sign UMD cube
bound at `p`, then `‖∑_{|n| ≤ N} f̂(n) e_n - f‖_p → 0` as `N → ∞`. -/
theorem tendsto_eLpNorm_fourierPartialSum_sub_of_cubeBound (hE : UMD.CubeBound ℝ E p C)
    (hp : 1 < p) (hp_top : p ≠ ∞) {f : AddCircle T → E} (hf : MemLp f p haarAddCircle) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      AddCircle.fourier n x • AddCircle.fourierCoeff f n - f x) p haarAddCircle) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    (tendsto_fourierPartialSumCLM_of_cubeBound hE hp hp_top (hf.toLp f))
  refine h.congr fun N ↦ eLpNorm_congr_ae ?_
  filter_upwards [coeFn_fourierSumCLM (Finset.Icc (-(N : ℤ)) N) (hf.toLp f), hf.coeFn_toLp]
    with x hS hx
  rw [Pi.sub_apply, fourierPartialSumCLM_def, hS, hx, AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp]

end UMD

/-! ### Hilbert spaces -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p : ℝ≥0∞}

/-- **M. Riesz's inequality on trigonometric polynomials.** For `1 < p < ∞` there is a constant
`C` such that multiplying the coefficients of a trigonometric polynomial with values in the
complex inner product space `H` by `-i sign n` increases its `Lᵖ` norm at most by the factor `C`,
on the circle of every positive period. -/
theorem exists_forall_eLpNorm_periodicHilbertSum_le (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (T : ℝ) [Fact (0 < T)] (s : Finset ℤ) (c : ℤ → H),
      eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
          p haarAddCircle :=
  (UMD.exists_cubeBound_hilbert (𝕜 := ℂ) (E := H) hp hp_top).elim fun _ hC ↦
    ⟨_, eLpNorm_periodicHilbertSum_le_of_cubeBound hC.real hp hp_top⟩

variable {T : ℝ} [Fact (0 < T)]

/-- **M. Riesz's theorem on the circle.** For `1 < p < ∞` and a complex inner product space `H`
there is a bounded operator on `Lᵖ(AddCircle T; H)` that multiplies the `n`-th Fourier
coefficient by `-i sign n`, for every `n`. Completeness of `H` is not assumed, but the statement
has no content without it, since all Fourier coefficients are then `0` by convention. -/
theorem exists_periodicHilbertTransform [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ S : Lp H p (haarAddCircle (T := T)) →L[ℂ] Lp H p (haarAddCircle (T := T)),
      ∀ f n, AddCircle.fourierCoeff (S f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n :=
  (UMD.exists_cubeBound_hilbert (𝕜 := ℂ) (E := H) hp hp_top).elim fun _ hC ↦
    exists_periodicHilbertTransform_of_cubeBound hC.real hp hp_top

variable [CompleteSpace H]

/-- **Fourier series converge in `Lᵖ`**, `1 < p < ∞`: for `f` in `Lᵖ` with values in a complex
Hilbert space, the symmetric Fourier partial sums of `f` converge to `f` in `Lᵖ`. -/
theorem tendsto_fourierPartialSumCLM [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp H p (haarAddCircle (T := T))) :
    Tendsto (fun N ↦ fourierPartialSumCLM p N f) atTop (𝓝 f) :=
  (UMD.exists_cubeBound_hilbert (𝕜 := ℂ) (E := H) hp hp_top).elim fun _ hC ↦
    tendsto_fourierPartialSumCLM_of_cubeBound hC.real hp hp_top f

/-- **Fourier series converge in `Lᵖ`**, `1 < p < ∞`, for functions: if `f : AddCircle T → H` is
in `Lᵖ`, where `H` is a complex Hilbert space, then
`‖∑_{|n| ≤ N} f̂(n) e_n - f‖_p → 0` as `N → ∞`. -/
theorem tendsto_eLpNorm_fourierPartialSum_sub (hp : 1 < p) (hp_top : p ≠ ∞) {f : AddCircle T → H}
    (hf : MemLp f p haarAddCircle) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      AddCircle.fourier n x • AddCircle.fourierCoeff f n - f x) p haarAddCircle) atTop (𝓝 0) :=
  (UMD.exists_cubeBound_hilbert (𝕜 := ℂ) (E := H) hp hp_top).elim fun _ hC ↦
    tendsto_eLpNorm_fourierPartialSum_sub_of_cubeBound hC.real hp hp_top hf

end Hilbert

end TauCeti
