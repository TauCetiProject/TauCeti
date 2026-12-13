/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdelicGaussSum
public import TauCeti.NumberTheory.NumberField.CMField.Norm.Density
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.IdealZeta

/-!
# The density of the standard lattice at an integral norm is close to `vol(Ô)^n`

Let `E` be a CM field with integral finite adeles `Ô`, standard finite character `ψ_f`, and
dual lattice `𝔡 = {z ∈ 𝔸_f⁺ : ψ_f(zÔ) = 1}` in the self-adjoint finite adeles `𝔸_f⁺`. Suppose
that `Ô` contains an element `τ` of trace one, `τ + star τ = 1` (for instance the element
`TauCeti.WeilData.traceOne` of Weil data). For the indicator of the standard lattice `Ô^n`, the
density `δ(1_{Ô^n}, α)` (`TauCeti.normDensity`) at an integral self-adjoint norm `α` is the
integral over `𝔸_f⁺` of the adelic Gauss sums `G(b) = ∫_{Ô^n} ψ_f(b (w*w − α) / 2) dw`
(`TauCeti.adelicGaussSum`). The trace-one element makes `G = μ(Ô)^n` on `𝔡`
(`TauCeti.adelicGaussSum_eq_pow_of_mem_selfAdjointFiniteAdeleDual`), and `𝔡` has measure one. The
other frequencies are bounded by the ideal-zeta bound `∫ ‖G‖ ≤ ζ_Ô(k) μ(Ô)^n` of
`TauCeti.lintegral_enorm_adelicGaussSum_le_submoduleZeta`, minus the contribution of `𝔡`. Hence

`‖δ(1_{Ô^n}, α) − μ(Ô)^n‖ ≤ (ζ_Ô(k) − 1) μ(Ô)^n` whenever `n ≥ 2 (k + 1)`.

Let `f` be the number of infinite places of `E`, so `[E : ℚ] = 2 f`. If `8 f ≤ 2^u`, then
`[E : ℚ] ≤ 2^(u-2)`, and `TauCeti.submoduleZeta_integralAdeles_pow_le` (with exponent `1`) gives
`ζ_Ô(2u + 3) ≤ 1 + 2^(-u-1)`. Taking `k = 2u + 3`, the standard density
`δ(1_{Ô^n}, 1) = x vol(Ô)^n` satisfies `|x − 1| ≤ 2^(-u-1)` as soon as `n ≥ 4u + 8`. This is
the estimate behind the comparison of the masses of the standard lattices in consecutive ranks.

## Main results

* `TauCeti.normDensity_indicator_eq_integral_adelicGaussSum`: the density of the indicator of
  `Ô^n` is the integral of the Gauss sums.
* `TauCeti.eNorm_normDensity_indicator_sub_le`: `‖δ(1_{Ô^n}, α) − μ(Ô)^n‖ ≤ (ζ_Ô(k) − 1) μ(Ô)^n`
  for `n ≥ 2 (k + 1)`, `α ∈ Ô` self-adjoint, and an element of trace one in `Ô`.
* `TauCeti.norm_sub_one_le_of_standardNormDensity_eq`: if `Ô` has an element of trace one,
  `8 f ≤ 2^u`, `n ≥ 4u + 8`, and `δ(1_{Ô^n}, 1) = x vol(Ô)^n` for the standard density, then
  `|x − 1| ≤ 2^(-u-1)`.

## References

* W. T. Gan, J. Hanke, J.-K. Yu, *On an exact mass formula of Shimura*, Duke Math. J. 107 (2001).
* M. Kirschmer, *Definite quadratic and hermitian forms with small class number* (2016), 4.2.7
  and 4.2.9.
* The statement of `TauCeti.norm_sub_one_le_of_standardNormDensity_eq` and its route (integral
  frequencies, then the ideal-zeta bounds) follow `New.norm_sub_one_le_of_normDensity_eq` in
  `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
  NumberField.InfinitePlace MeasureTheory MeasureTheory.Measure TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]

/-- The density `δ(1_{Ô^ι}, α)` of the indicator of the standard lattice `Ô^ι` is the integral
over the self-adjoint finite adeles of the adelic Gauss sums `G(b)` with shift `α`. -/
theorem normDensity_indicator_eq_integral_adelicGaussSum (μ : Measure 𝔸ᶠ[E]) (α : 𝔸ᶠ[E]) :
    normDensity E μ ((Set.univ.pi fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])).indicator 1)
      α = ∫ b, adelicGaussSum E ι μ b α ∂selfAdjointFiniteAdeleHaar E := by
  rw [normDensity_def]
  refine integral_congr_ae (.of_forall fun b ↦ ?_)
  dsimp only
  rw [adelicGaussSum_def, ← integral_indicator
    (.univ_pi fun _ ↦ (isOpen_integralAdeles (𝓞 E) E).measurableSet)]
  congr 1
  ext x
  by_cases hx : x ∈ Set.univ.pi fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) <;> simp [hx]

/-- **The density of the standard lattice is close to `μ(Ô)^n`.** Let `E` be a CM field whose
integral finite adeles `Ô` contain an element of trace one, `μ` a translation-invariant measure on
`𝔸_f` that is finite on compact sets, and `α ∈ Ô` self-adjoint. If `2 (k + 1) ≤ n = |ι|`, then the
density of the indicator of `Ô^ι` at `α` satisfies
`‖δ(1_{Ô^ι}, α) − μ(Ô)^n‖ ≤ (ζ_Ô(k) − 1) μ(Ô)^n`, where `ζ_Ô` is the ideal zeta sum of `Ô`. -/
theorem eNorm_normDensity_indicator_sub_le
    (hτ : ∃ τ ∈ integralAdeles (𝓞 E) E, τ + star τ = 1) (μ : Measure 𝔸ᶠ[E])
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] {α : 𝔸ᶠ[E]}
    (hα : α ∈ integralAdeles (𝓞 E) E) (hαs : IsSelfAdjoint α) {k : ℕ}
    (hk : 2 * (k + 1) ≤ Fintype.card ι) :
    ‖normDensity E μ ((Set.univ.pi fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])).indicator 1)
        α - ((μ (integralAdeles (𝓞 E) E)).toReal : ℂ) ^ Fintype.card ι‖ₑ ≤
      (Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) k - 1) *
        μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι := by
  set ζ := Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) k
  set G : selfAdjoint 𝔸ᶠ[E] → ℂ := fun b ↦ adelicGaussSum E ι μ b α
  set C : ℂ := ((μ (integralAdeles (𝓞 E) E)).toReal : ℂ) ^ Fintype.card ι
  set c := μ (integralAdeles (𝓞 E) E) ^ Fintype.card ι
  have hc : c ≠ ⊤ := ENNReal.pow_ne_top isCompact_integralAdeles.measure_lt_top.ne
  set D : Set (selfAdjoint 𝔸ᶠ[E]) := (selfAdjointFiniteAdeleDual E : Set (selfAdjoint 𝔸ᶠ[E]))
  have hD : MeasurableSet D := (isOpen_selfAdjointFiniteAdeleDual E).measurableSet
  have hDν : selfAdjointFiniteAdeleHaar E D = 1 :=
    selfAdjointFiniteAdeleHaar_selfAdjointFiniteAdeleDual E
  have hGD : Set.EqOn G (fun _ ↦ C) D :=
    fun b hb ↦ adelicGaussSum_eq_pow_of_mem_selfAdjointFiniteAdeleDual hτ μ hb hα hαs
  have hbound : ∫⁻ b, ‖G b‖ₑ ∂selfAdjointFiniteAdeleHaar E ≤ ζ * c :=
    lintegral_enorm_adelicGaussSum_le_submoduleZeta μ α hk
  -- the integral frequencies contribute `c` to the integral of `‖G‖`
  have hnorm : ‖C‖ₑ = c := by
    simp only [C, c, ← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal isCompact_integralAdeles.measure_lt_top.ne]
  have hDlint : ∫⁻ b in D, ‖G b‖ₑ ∂selfAdjointFiniteAdeleHaar E = c := by
    rw [setLIntegral_congr_fun hD fun b hb ↦ congrArg (‖·‖ₑ) (hGD hb), setLIntegral_const,
      hnorm, hDν, mul_one]
  have hsum := lintegral_add_compl (fun b ↦ ‖G b‖ₑ) hD (μ := selfAdjointFiniteAdeleHaar E)
  rw [hDlint] at hsum
  by_cases hint : Integrable G (selfAdjointFiniteAdeleHaar E)
  · have hDint : ∫ b in D, G b ∂selfAdjointFiniteAdeleHaar E = C := by
      simp [setIntegral_congr_fun hD hGD, Measure.real_def, hDν]
    rw [normDensity_indicator_eq_integral_adelicGaussSum, ← integral_add_compl hD hint, hDint,
      add_sub_cancel_left, ENNReal.sub_mul fun _ _ ↦ hc, one_mul]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (ENNReal.le_sub_of_add_le_left hc (hsum.trans_le hbound))
  -- otherwise `∫ ‖G‖ = ∞`, which forces `ζ_Ô(k) = ∞` and `c ≠ 0`
  have hinf : ζ * c = ⊤ := by
    refine top_le_iff.mp (le_of_not_gt fun hlt ↦ hint ?_)
    exact ⟨(continuous_adelicGaussSum μ α).aestronglyMeasurable, hbound.trans_lt hlt⟩
  obtain ⟨hζ, hc0⟩ := (ENNReal.mul_eq_top.mp hinf).resolve_left fun h ↦ hc h.2
  rw [hζ, ENNReal.top_sub ENNReal.one_ne_top, ENNReal.top_mul hc0]
  exact le_top

/-- **The standard density of the standard lattice in large rank.** Let `E` be a CM field with `f`
infinite places (all complex, so `f = nrComplexPlaces E`) whose integral finite adeles `Ô` contain
an element of trace one. If `8 f ≤ 2^u`, `4u + 8 ≤ n = |ι|`, and the standard density of the
indicator of `Ô^ι` at the norm `1` is `δ(1_{Ô^ι}, 1) = x vol(Ô)^n`, then `‖x − 1‖ ≤ 2^(-u-1)`. -/
theorem norm_sub_one_le_of_standardNormDensity_eq
    (hτ : ∃ τ ∈ integralAdeles (𝓞 E) E, τ + star τ = 1) {u : ℕ}
    (hu : 8 * nrComplexPlaces E ≤ 2 ^ u) (hn : 4 * u + 8 ≤ Fintype.card ι) {x : ℂ}
    (hx : standardNormDensity E
      ((Set.univ.pi fun _ : ι ↦ (integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])).indicator 1) 1 =
        x * (volIntegralAdeles E : ℂ) ^ Fintype.card ι) :
    ‖x - 1‖ ≤ 2⁻¹ ^ (u + 1) := by
  -- `[E : ℚ] = 2 f ≤ 2^(u - 2)`, so `ζ_Ô(2u + 3) ≤ 1 + 2^(-u-1)`
  have hdeg := IsTotallyComplex.finrank (K := E)
  have hf : 0 < nrComplexPlaces E := by
    have := Module.finrank_pos (R := ℚ) (M := E)
    omega
  obtain ⟨w, rfl⟩ : ∃ w, u = w + 3 := by
    have : 2 ^ 3 ≤ 2 ^ u := (by omega : 2 ^ 3 ≤ 8 * nrComplexPlaces E).trans hu
    exact ⟨u - 3, by have := (Nat.pow_le_pow_iff_right (by norm_num)).mp this; omega⟩
  have hv : 1 * Module.finrank ℚ E ≤ 2 ^ (w + 1) := by
    have : 2 ^ (w + 3) = 4 * 2 ^ (w + 1) := by ring
    omega
  have hζ : Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E)
      (2 * (w + 3) + 3) ≤ 1 + 2⁻¹ ^ (w + 3 + 1) := by
    simpa [show w + 3 + 1 + (w + 1) + 4 = 2 * (w + 3) + 3 by omega] using
      submoduleZeta_integralAdeles_pow_le (u := w + 3 + 1) hv
  have h := eNorm_normDensity_indicator_sub_le (ι := ι) (k := 2 * (w + 3) + 3) hτ
    (standardFiniteAdeleHaar E) (one_mem _) (.one _) (by omega)
  rw [← standardNormDensity_def, hx, standardFiniteAdeleHaar_integralAdeles] at h
  rw [ENNReal.coe_toReal, ← sub_one_mul, eNorm_mul] at h
  have hV : (volIntegralAdeles E : ℝ≥0∞) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (by simpa using volIntegralAdeles_ne_zero E)
  have h1 : ‖x - 1‖ₑ ≤ 2⁻¹ ^ (w + 3 + 1) :=
    ((ENNReal.mul_le_mul_iff_left hV (by simp)).mp (by simpa [eNorm_eq_nnNorm] using h)).trans
      (tsub_le_iff_left.mpr hζ)
  simpa using ENNReal.toReal_mono (by simp) h1

end TauCeti
