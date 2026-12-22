/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.Torus

/-!
# Sign transforms of torus martingale differences bound the UMD constant

On the torus `(ℝ / ℤ)ⁿ`, call `f₀, …, fₙ₋₁` *coordinate martingale differences in Fourier form*
when the Fourier coefficients of `fⱼ` vanish at every frequency `k` other than those with
`k j ≠ 0` and `k i = 0` for all `i > j`: then `fⱼ` depends only on the first `j + 1` coordinates
and has mean zero in coordinate `j`. Fourier-analytic arguments, such as transference of the
periodic Hilbert transform to products of circles, give real-sign transform bounds
`‖∑ⱼ σⱼ fⱼ‖ₚ ≤ C ‖∑ⱼ fⱼ‖ₚ` for these differences.

Such a bound for all `n` is a finite Paley–Walsh cube bound `TauCeti.UMD.CubeBound ℝ E p C`,
and so bounds the real-sign UMD constant `TauCeti.UMD.beta ℝ E p` by `C`. Indeed, the
half-period bits of the coordinates realize every Paley–Walsh path of length `n` on
`(ℝ / ℤ)ⁿ` with its law on the Boolean cube, and its increments are coordinate martingale
differences in Fourier form (`UnitAddTorus.mFourierCoeff_paleyWalshIncrement_halfBits`).

## Main results

* `TauCeti.UMD.cubeBound_of_forall_unitAddTorus_eLpNorm_sum_smul_le`: a real-sign transform
  bound for coordinate martingale differences in Fourier form on all finite-dimensional tori is
  an admissible cube bound.
* `TauCeti.UMD.beta_le_of_forall_unitAddTorus_eLpNorm_sum_smul_le`: the same bound for the
  optimal constant.

## References

* J. Bourgain, *Some remarks on Banach spaces in which martingale difference sequences are
  unconditional*, Ark. Mat. 21 (1983), 163–168.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Chapter 5 (necessity of the UMD property for the Hilbert transform).
-/

public section

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ≥0∞} {C : ℝ≥0}

/-- **Torus martingale differences detect the UMD constant.** If every real-sign transform of
coordinate martingale differences in Fourier form on every finite-dimensional torus
`(ℝ / ℤ)ⁿ` is bounded in `Lᵖ` by `C`, then `C` is an admissible real-sign Paley–Walsh cube
bound for `E`. Difference `j` is in Fourier form when its coefficient at a frequency `k`
vanishes whenever `k j = 0` or `k i ≠ 0` for some `i > j`. -/
theorem cubeBound_of_forall_unitAddTorus_eLpNorm_sum_smul_le
    (h : ∀ (n : ℕ) (f : Fin n → UnitAddTorus (Fin n) → E), (∀ j, MemLp (f j) p volume) →
      (∀ j k, (k j = 0 ∨ ∃ i, j < i ∧ k i ≠ 0) → mFourierCoeff (f j) k = 0) →
      ∀ σ : Fin n → ℝ, (∀ j, |σ j| = 1) →
        eLpNorm (fun θ ↦ ∑ j, σ j • f j θ) p volume ≤
          C * eLpNorm (fun θ ↦ ∑ j, f j θ) p volume) :
    CubeBound ℝ E p C := by
  rw [cubeBound_iff]
  intro n v c hc
  have hr (m : ℕ) : AEMeasurable (bitPrefix (halfBits n) m) volume :=
    (measurable_bitPrefix fun i ↦ measurable_halfBits n i).aemeasurable
  have hsum (a : ℕ → ℝ) : (∑ i : Fin n, a i • paleyWalshIncrement (halfBits n) v i) =
      fun θ ↦ ∑ j : Fin n, a j • paleyWalshIncrement (halfBits n) v j θ := by
    ext θ
    simp [Finset.sum_apply]
  have hmemLp (j : Fin n) : MemLp (paleyWalshIncrement (halfBits n) v j) p volume := by
    rw [paleyWalshIncrement_eq_comp_bitPrefix]
    exact MemLp.comp_of_map .of_discrete (hr _)
  have htest := h n (fun j ↦ paleyWalshIncrement (halfBits n) v j) hmemLp
    (fun j _ hk ↦ mFourierCoeff_paleyWalshIncrement_halfBits j v hk) (fun j ↦ c j)
    (fun j ↦ by simpa [Real.norm_eq_abs] using hc j)
  rw [← eLpNorm_paleyWalshProcess_eq_cube 0 _ n p (hr n) (map_bitPrefix_halfBits n),
    ← eLpNorm_paleyWalshProcess_eq_cube 0 v n p (hr n) (map_bitPrefix_halfBits n),
    paleyWalshProcess_zero_smul_eq_sum, hsum, paleyWalshProcess_zero_eq_sum]
  simpa using htest

/-- **Torus martingale differences bound the UMD constant.** A real-sign transform bound `C`
for coordinate martingale differences in Fourier form on all finite-dimensional tori bounds
the optimal real-sign Paley–Walsh cube constant of `E` by `C`. -/
theorem beta_le_of_forall_unitAddTorus_eLpNorm_sum_smul_le
    (h : ∀ (n : ℕ) (f : Fin n → UnitAddTorus (Fin n) → E), (∀ j, MemLp (f j) p volume) →
      (∀ j k, (k j = 0 ∨ ∃ i, j < i ∧ k i ≠ 0) → mFourierCoeff (f j) k = 0) →
      ∀ σ : Fin n → ℝ, (∀ j, |σ j| = 1) →
        eLpNorm (fun θ ↦ ∑ j, σ j • f j θ) p volume ≤
          C * eLpNorm (fun θ ↦ ∑ j, f j θ) p volume) :
    beta ℝ E p ≤ C :=
  (cubeBound_of_forall_unitAddTorus_eLpNorm_sum_smul_le h).beta_le

end TauCeti.UMD
