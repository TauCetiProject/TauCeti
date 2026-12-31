/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.RandomSums.Duality
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Pairing operators with integral means

Let `u` be a centered probability law on `𝕜 = ℝ` or `ℂ` with second absolute moment one, and let
`ū` be its image under conjugation. For a tuple of operators `gᵢ` and a tuple of vectors `yᵢ`, the
norm of `∑ i, gᵢ(yᵢ)` is at most the product of the random norm of `(gᵢ)ᵢ` for `ū` and that of
`(yᵢ)ᵢ` for `u`, at conjugate moments that are finite for `u`
(`MeasureTheory.MemLp.enorm_sum_apply_le_lawNorm_mul`). This file integrates the estimate for
vectors that are weighted integral means over a measure space.

* `MeasureTheory.MemLp.enorm_sum_apply_integral_smul_le`: for a bounded operator
  `D : X → Lʳ(μ; Y)` with `r < ∞` and weights `φᵢ ∈ Lˢ(μ)`, `1 / r + 1 / s = 1`, the norm of
  `∑ i, gᵢ(∫ φᵢ(t) • (D xᵢ)(t) dμ(t))` is at most the `Lˢ(μ)` norm of the random norms of
  `(φᵢ(t) • gᵢ)ᵢ`, times `‖D‖` and the random norm of `(xᵢ)ᵢ`. The weights go to the operators.
* `MeasureTheory.MemLp.enorm_sum_apply_integral_mul_smul_le`: for a field of operators
  `A(t)` and weights `χᵢ ψᵢ`, the norm of `∑ i, gᵢ(∫ χᵢ(t) ψᵢ(t) • A(t) xᵢ dμ(t))` is at most the
  product of the `Lʳ`, `Lᶜ` and `Lᵇ` norms of `‖A(t)‖` and of the random norms of `(χᵢ(t) • gᵢ)ᵢ`
  and `(ψᵢ(t) • xᵢ)ᵢ`, where `1 / r + 1 / b + 1 / c = 1`.

A unit probability law, such as uniform signs or phases, has all moments and is invariant under
conjugation, so both estimates hold for it with the same law on the two sides
(`MeasureTheory.Measure.IsUnitLaw.enorm_sum_apply_integral_smul_le` and
`MeasureTheory.Measure.IsUnitLaw.enorm_sum_apply_integral_mul_smul_le`). A standard Gaussian law is
allowed at finite moments.

The weights need not be normalized, so that they can also be controlled by a common bound of another
kind. If a norm on the right is that of a function which is not almost everywhere strongly
measurable, it is infinite by convention.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.5.b, pp. 225–229.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 X Y Z Ω ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z]
  [NormedSpace 𝕜 Z] [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] {u : Measure 𝕜}
  [IsProbabilityMeasure u] {r s : ℝ≥0∞} [r.HolderConjugate s]

/-- **Pairing with means along an operator into `Lʳ`.** Let `u` be a centered probability law with
second absolute moment one, and let `r < ∞` and `s` be conjugate exponents at which `u` has finite
moments. For a bounded operator `D : X → Lʳ(μ; Y)`, weights `φᵢ` in `Lˢ(μ)`, vectors `xᵢ` and
operators `gᵢ`, the norm of `∑ i, gᵢ(∫ φᵢ(t) • (D xᵢ)(t) dμ(t))` is at most the `Lˢ(μ)` norm of
`t ↦ lawNorm (u.map star) s (φᵢ(t) • gᵢ)ᵢ` times `‖D‖` and the random norm of `x` of order `r`. -/
theorem _root_.MeasureTheory.MemLp.enorm_sum_apply_integral_smul_le [Fact (1 ≤ r)]
    (hr : MemLp id r u) (hs : MemLp id s u) (hmean : ∫ z, z ∂u = 0)
    (hsecond : ∫ z, ‖z‖ ^ 2 ∂u = 1) (hr_top : r ≠ ∞) (D : X →L[𝕜] Lp Y r μ) {φ : ι → Ω → 𝕜}
    (hφ : ∀ i, MemLp (φ i) s μ) (x : ι → X) (g : ι → Y →L[𝕜] Z) :
    ‖∑ i, g i (∫ t, φ i t • D (x i) t ∂μ)‖ₑ ≤
      eLpNorm (fun t ↦ lawNorm (u.map star) s (fun i ↦ φ i t • g i)) s μ *
        (‖D‖ₑ * lawNorm u r x) := by
  let G (t : Ω) : ℝ≥0∞ := lawNorm (u.map star) s (fun i ↦ φ i t • g i)
  let H (t : Ω) : ℝ≥0∞ := lawNorm u r (fun i ↦ D (x i) t)
  calc ‖∑ i, g i (∫ t, φ i t • D (x i) t ∂μ)‖ₑ
      ≤ ∫⁻ t, ‖∑ i, g i (φ i t • D (x i) t)‖ₑ ∂μ :=
        enorm_sum_apply_integral_le
          (fun i _ ↦ (hφ i).integrable_smul (Lp.memLp (D (x i)))) g
    _ ≤ ∫⁻ t, ‖(G * H) t‖ₑ ∂μ := by
        refine lintegral_mono fun t ↦ ?_
        simpa [G, H] using hr.enorm_sum_apply_le_lawNorm_mul hs hmean hsecond
          (fun i ↦ φ i t • g i) (fun i ↦ D (x i) t)
    _ ≤ eLpNorm G s μ * eLpNorm H r μ :=
        lintegral_eNorm_le_eLpNorm_one.trans
          (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos)
    _ ≤ _ := by
        rw [← lawNorm_Lp_eq_eLpNorm_lawNorm hr_top]
        gcongr
        exact D.lawNorm_comp_le x

/-- For a unit probability law, such as uniform signs or phases, the pairing with means along an
operator `D : X → Lʳ(μ; Y)`, `r < ∞`, is bounded with the same law on both sides: the norm of
`∑ i, gᵢ(∫ φᵢ(t) • (D xᵢ)(t) dμ(t))` is at most the `Lˢ(μ)` norm of
`t ↦ lawNorm u s (φᵢ(t) • gᵢ)ᵢ` times `‖D‖` and the random norm of `x` of order `r`. -/
theorem IsUnitLaw.enorm_sum_apply_integral_smul_le [Fact (1 ≤ r)] (hu : IsUnitLaw u) (hr : r ≠ ∞)
    (D : X →L[𝕜] Lp Y r μ) {φ : ι → Ω → 𝕜} (hφ : ∀ i, MemLp (φ i) s μ) (x : ι → X)
    (g : ι → Y →L[𝕜] Z) :
    ‖∑ i, g i (∫ t, φ i t • D (x i) t ∂μ)‖ₑ ≤
      eLpNorm (fun t ↦ lawNorm u s (fun i ↦ φ i t • g i)) s μ * (‖D‖ₑ * lawNorm u r x) := by
  simpa only [hu.map_star_eq] using (hu.memLp_id r).enorm_sum_apply_integral_smul_le
    (hu.memLp_id s) hu.integral_id hu.integral_norm_sq hr D hφ x g

/-- **Pairing with means of a field with a norm majorant.** Let `u` be a centered probability law
with second absolute moment one, let `r` and `s` be conjugate exponents, let
`1 / c + 1 / b = 1 / s`, and let `a` and `a'` be conjugate moments that are finite for `u`. For a
field of operators `A(t)`, weights `χᵢ ψᵢ` with integrable products `χᵢ ψᵢ • A xᵢ`, vectors `xᵢ` and
operators `gᵢ`, the norm of `∑ i, gᵢ(∫ χᵢ(t) ψᵢ(t) • A(t) xᵢ dμ(t))` is at most the product of the
`Lʳ` norm of `‖A(t)‖`, the `Lᶜ` norm of `t ↦ lawNorm (u.map star) a' (χᵢ(t) • gᵢ)ᵢ` and the `Lᵇ`
norm of `t ↦ lawNorm u a (ψᵢ(t) • xᵢ)ᵢ`. -/
theorem _root_.MeasureTheory.MemLp.enorm_sum_apply_integral_mul_smul_le {a a' b c : ℝ≥0∞}
    [a.HolderConjugate a'] [c.HolderTriple b s] (ha : MemLp id a u) (ha' : MemLp id a' u)
    (hmean : ∫ z, z ∂u = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂u = 1) {A : Ω → X →L[𝕜] Y}
    {χ ψ : ι → Ω → 𝕜} (x : ι → X) (g : ι → Y →L[𝕜] Z)
    (hint : ∀ i, Integrable (fun t ↦ (χ i t * ψ i t) • A t (x i)) μ) :
    ‖∑ i, g i (∫ t, (χ i t * ψ i t) • A t (x i) ∂μ)‖ₑ ≤ eLpNorm (fun t ↦ ‖A t‖) r μ *
      (eLpNorm (fun t ↦ lawNorm (u.map star) a' (fun i ↦ χ i t • g i)) c μ *
        eLpNorm (fun t ↦ lawNorm u a (fun i ↦ ψ i t • x i)) b μ) := by
  let G (t : Ω) : ℝ≥0∞ := lawNorm (u.map star) a' (fun i ↦ χ i t • g i)
  let H (t : Ω) : ℝ≥0∞ := lawNorm u a (fun i ↦ ψ i t • x i)
  calc _ ≤ ∫⁻ t, ‖∑ i, g i ((χ i t * ψ i t) • A t (x i))‖ₑ ∂μ :=
        enorm_sum_apply_integral_le (fun i _ ↦ hint i) g
    _ ≤ ∫⁻ t, ‖‖‖A t‖‖ₑ * (G * H) t‖ₑ ∂μ := by
        refine lintegral_mono fun t ↦ ?_
        calc ‖∑ i, g i ((χ i t * ψ i t) • A t (x i))‖ₑ
            = ‖∑ i, (χ i t • g i) (A t (ψ i t • x i))‖ₑ := by
              simp [smul_smul, mul_comm]
          _ ≤ G t * lawNorm u a (fun i ↦ A t (ψ i t • x i)) :=
              ha.enorm_sum_apply_le_lawNorm_mul ha' hmean hsecond _ _
          _ ≤ G t * (‖A t‖ₑ * H t) := by
              gcongr
              exact (A t).lawNorm_comp_le _
          _ = _ := by simp only [eNorm_eq_self, eNorm_norm, Pi.mul_apply]; ring
    _ ≤ eLpNorm (fun t ↦ ‖A t‖) r μ * eLpNorm (G * H) s μ := by
        refine lintegral_eNorm_le_eLpNorm_one.trans ?_
        simpa only [ENNReal.coe_one, one_mul] using
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (p := r) (q := s) (μ := μ)
            (f := fun t ↦ ‖A t‖) (g := G * H) (fun (y : ℝ) (z : ℝ≥0∞) ↦ ‖y‖ₑ * z) 1
            (fun hA hGH ↦ (hA.eNorm.mul hGH.aemeasurable).aestronglyMeasurable) (by simp) one_pos
    _ ≤ _ := by
        gcongr
        exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (ENNReal.HolderConjugate.pos s r)

/-- For a unit probability law, such as uniform signs or phases, the pairing with means of a field
of operators `A(t)` is bounded with the same law on both sides, at all conjugate moments `a` and
`a'`: if `r` and `s` are conjugate and `1 / c + 1 / b = 1 / s`, the norm of
`∑ i, gᵢ(∫ χᵢ(t) ψᵢ(t) • A(t) xᵢ dμ(t))` is at most the product of the `Lʳ` norm of `‖A(t)‖`, the
`Lᶜ` norm of `t ↦ lawNorm u a' (χᵢ(t) • gᵢ)ᵢ` and the `Lᵇ` norm of
`t ↦ lawNorm u a (ψᵢ(t) • xᵢ)ᵢ`. -/
theorem IsUnitLaw.enorm_sum_apply_integral_mul_smul_le {a a' b c : ℝ≥0∞} [a.HolderConjugate a']
    [c.HolderTriple b s] (hu : IsUnitLaw u) {A : Ω → X →L[𝕜] Y} {χ ψ : ι → Ω → 𝕜} (x : ι → X)
    (g : ι → Y →L[𝕜] Z) (hint : ∀ i, Integrable (fun t ↦ (χ i t * ψ i t) • A t (x i)) μ) :
    ‖∑ i, g i (∫ t, (χ i t * ψ i t) • A t (x i) ∂μ)‖ₑ ≤ eLpNorm (fun t ↦ ‖A t‖) r μ *
      (eLpNorm (fun t ↦ lawNorm u a' (fun i ↦ χ i t • g i)) c μ *
        eLpNorm (fun t ↦ lawNorm u a (fun i ↦ ψ i t • x i)) b μ) := by
  simpa only [hu.map_star_eq] using
    (hu.memLp_id a).enorm_sum_apply_integral_mul_smul_le (r := r) (s := s) (b := b) (c := c)
      (hu.memLp_id a') hu.integral_id hu.integral_norm_sq x g hint

end MeasureTheory.Measure
