/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.Duality.Weighted

/-!
# Lower Littlewood–Paley estimates by duality

A randomized Littlewood–Paley estimate has two halves. The upper half bounds the Steinhaus
average `‖∑ⱼ εⱼ Δⱼ f‖` of the frequency projections by `‖f‖`; the lower half bounds `‖f‖` by
that average. This file derives the lower half on `Lᵖ(V; X)` from the upper half on the dual
side, `L^q(V; X⋆)` with `q` the conjugate exponent, for the reflected bands `-Bⱼ`
(`TauCeti.eLpNorm_sum_fourierInv_le_of_dual_randomized_bound`).

Pairing `f = ∑ⱼ 𝓕⁻ aⱼ`, with `aⱼ` supported in the band `Bⱼ`, against an inverse Fourier test
`g = 𝓕⁻ v` gives `∫ g (f) = ∑ⱼ ∫ (𝓕⁻ vⱼ) (𝓕⁻ aⱼ)`, where `vⱼ` is the restriction of `v` to
`-Bⱼ`: the bilinear pairing matches the frequency `ξ` of `g` with the frequency `-ξ` of `f`.
Pointwise in space, independent uniform phases give
`|∑ⱼ φⱼ (xⱼ)| ≤ steinhausMoment q φ * steinhausMoment p x`
(`TauCeti.norm_sum_apply_le_steinhausMoment_mul`),
and Hölder's inequality in space together with the dual upper estimate bound the pairing by
`C ‖g‖_q` times the randomized `Lᵖ` norm of the projections of `f`. Integral pairings with such
tests norm `Lᵖ(V; X)`
(`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_fourierInv_apply_le`).

Neither disjointness nor a covering property of the bands is needed. The projected pieces are
only assumed to have inverse transforms in `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.3 (lower Littlewood–Paley estimates by duality).
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal FourierTransform Pointwise

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Lower Littlewood–Paley estimate by duality.** Let `p, q` be conjugate exponents and
`B₀, …, Bₙ₋₁` measurable frequency bands. Suppose the upper randomized estimate holds on
`L^q(V; X⋆)` for the reflected bands `-Bⱼ` with constant `C`, at least on inverse transforms of
integrable data that are themselves integrable. Then for integrable `aⱼ` vanishing
off `Bⱼ`, with inverse transforms in `Lᵖ`, the sum `∑ⱼ 𝓕⁻ aⱼ` has `Lᵖ` norm at most `C` times the
randomized `Lᵖ` norm `‖(∑ⱼ εⱼ 𝓕⁻ aⱼ)‖`, with independent uniform phases `εⱼ`. -/
theorem eLpNorm_sum_fourierInv_le_of_dual_randomized_bound {p q : ℝ} (hpq : p.HolderConjugate q)
    {n : ℕ} {B : Fin n → Set V} (hB : ∀ j, MeasurableSet (B j)) {C : ℝ≥0}
    (hdual : ∀ v : V → StrongDual ℂ X, Integrable v → Integrable (𝓕⁻ v) →
      MemLp (𝓕⁻ v) (.ofReal q) volume →
      eLpNorm (fun x ↦ steinhausMoment q (fun j ↦ 𝓕⁻ ((-B j).indicator v) x)) (.ofReal q)
        volume ≤ C * eLpNorm (𝓕⁻ v) (.ofReal q) volume)
    {a : Fin n → V → X} (ha : ∀ j, Integrable (a j)) (hs : ∀ j, ∀ᵐ ξ, ξ ∉ B j → a j ξ = 0)
    (hap : ∀ j, MemLp (𝓕⁻ (a j)) (.ofReal p) volume) :
    eLpNorm (fun x ↦ ∑ j, 𝓕⁻ (a j) x) (.ofReal p) volume ≤
      C * eLpNorm (fun x ↦ steinhausMoment p (fun j ↦ 𝓕⁻ (a j) x)) (.ofReal p) volume := by
  let w (j : Fin n) : V → ℂ := (B j).indicator (fun _ ↦ 1)
  have hw (j : Fin n) : MemLp (w j) ∞ volume :=
    (memLp_top_const (1 : ℂ)).indicator (hB j).nullMeasurableSet
  have heq (j : Fin n) : (fun ξ ↦ w j ξ • a j ξ) =ᵐ[volume] a j := by
    filter_upwards [hs j] with ξ hξ
    by_cases hmem : ξ ∈ B j <;> simp [w, hmem, hξ]
  have hF (j : Fin n) : 𝓕⁻ (fun ξ ↦ w j ξ • a j ξ) = 𝓕⁻ (a j) :=
    funext (Real.fourierInv_congr_ae (heq j))
  have hdual' (j : Fin n) (v : V → StrongDual ℂ X) :
      (fun ξ ↦ w j (-ξ) • v ξ) = (-B j).indicator v := by
    funext ξ
    by_cases hmem : -ξ ∈ B j
    · simp [w, Set.mem_neg, hmem]
    · have hnot : ξ ∉ -B j := by simpa only [Set.mem_neg] using hmem
      simp only [w, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnot]
      exact zero_smul ℂ (v ξ)
  simpa only [hF] using eLpNorm_sum_fourierInv_smul_le_of_dual_randomized_bound hpq hw
    (fun v hv hvi hvq ↦ by simpa only [hdual'] using hdual v hv hvi hvq)
    ha hap (fun j ↦ by rw [hF]; exact hap j)

end TauCeti
