/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# The squared norm of a cumulative integral

Let `a : ℝ → H` be integrable for a measure `ρ` on `ℝ` without atoms at points, with values in an
inner product space `H` over `𝕜 = ℝ` or `ℂ`. Write `W(s) = ∫_{τ < s} a(τ) dρ(τ)` for its cumulative
integral. Formally `d‖W‖² = 2 Re ⟪W, a⟫ dρ`, and this holds in integrated form for every integrable
`a`, with no continuity in time:

`‖∫ a dρ‖² = 2 Re ∫ ⟪W(s), a(s)⟫ dρ(s)`

(`MeasureTheory.Integrable.norm_integral_sq_eq_two_mul_re_integral_inner`). The proof writes
`‖∫ a‖² = ∫∫ ⟪a(τ), a(s)⟫` over the square, splits the square along the diagonal, which is null,
and uses that exchanging `τ` and `s` conjugates the integrand.

The form used for evolution equations is the complex one: for `f ∈ H`, the curve
`v(t) = f - i W(t)`, which formally solves `v' = -i a`, satisfies

`‖v(t)‖² = ‖f‖² + 2 Im ∫_{s < t} ⟪v(s), a(s)⟫ dρ(s)`

(`MeasureTheory.IntegrableOn.norm_sub_I_smul_setIntegral_Iio_sq`). This is the identity behind
Ozawa's proof of the conservation of mass for the nonlinear Schrödinger equation, applied to
`a(s) = S(-s) F(s)` with `S` the Schrödinger group.

Along the way, `MeasureTheory.Integrable.integral_inner_left` is Mathlib's `integral_inner` with the
integrand in the first, conjugate-linear, slot of the inner product.

## References

* T. Ozawa, *Remarks on proofs of conservation laws for nonlinear Schrödinger equations*,
  Calc. Var. Partial Differential Equations 25 (2006), 403–408.
-/

public section

open Set Filter RCLike
open scoped InnerProductSpace ComplexConjugate

namespace MeasureTheory

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [CompleteSpace H] {ρ : Measure ℝ} {a : ℝ → H}

/-- Integrating `⟪f(x), y⟫` over `x` gives `⟪∫ f, y⟫`: the form of `integral_inner` with the
integrand in the first, conjugate-linear, slot. -/
theorem Integrable.integral_inner_left {α : Type*} {mα : MeasurableSpace α} {ν : Measure α}
    {f : α → H} (hf : Integrable f ν) (y : H) :
    ∫ x, ⟪f x, y⟫_𝕜 ∂ν = ⟪∫ x, f x ∂ν, y⟫_𝕜 := by
  calc ∫ x, ⟪f x, y⟫_𝕜 ∂ν = ∫ x, conj ⟪y, f x⟫_𝕜 ∂ν := by simp_rw [inner_conj_symm]
    _ = ⟪∫ x, f x ∂ν, y⟫_𝕜 := by rw [integral_conj, integral_inner hf, inner_conj_symm]

omit [CompleteSpace H] in
/-- **The squared norm of an integral as a cumulative pairing.** For a measure `ρ` on `ℝ` without
atoms at points and an integrable `a : ℝ → H`,

`‖∫ a dρ‖² = 2 Re ∫ ⟪∫_{τ < s} a(τ) dρ(τ), a(s)⟫ dρ(s)`,

the integrated form of `d‖W‖² = 2 Re ⟪W, W'⟫` for the cumulative integral `W`. -/
theorem Integrable.norm_integral_sq_eq_two_mul_re_integral_inner [SFinite ρ]
    [NullSingletonClass ρ] (ha : Integrable a ρ) :
    ‖∫ s, a s ∂ρ‖ ^ 2 = 2 * RCLike.re (∫ s, ⟪∫ τ in Iio s, a τ ∂ρ, a s⟫_𝕜 ∂ρ) := by
  -- Without completeness every integral in `H` is `0`.
  by_cases hH : CompleteSpace H
  swap
  · simp [integral_of_not_completeSpace hH]
  -- The pairing `K(s, τ) = ⟪a τ, a s⟫` is integrable on the square.
  set K : ℝ × ℝ → 𝕜 := fun p ↦ ⟪a p.2, a p.1⟫_𝕜 with hK_def
  have hK : Integrable K (ρ.prod ρ) := by
    refine (ha.norm.mul_prod ha.norm).mono'
      ((ha.aestronglyMeasurable.comp_snd).inner (ha.aestronglyMeasurable.comp_fst))
      (ae_of_all _ fun p ↦ ?_)
    exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  -- Over the whole square, `K` integrates to `‖∫ a‖²`.
  have hsq : ∫ p, K p ∂(ρ.prod ρ) = ⟪∫ s, a s ∂ρ, ∫ s, a s ∂ρ⟫_𝕜 := by
    rw [integral_prod _ hK]
    simp_rw [hK_def, ha.integral_inner_left]
    exact integral_inner ha _
  -- Below the diagonal, it integrates to the cumulative pairing.
  set A : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have hbelow : ∫ p in A, K p ∂(ρ.prod ρ) = ∫ s, ⟪∫ τ in Iio s, a τ ∂ρ, a s⟫_𝕜 ∂ρ := by
    rw [← integral_indicator hA, integral_prod _ (hK.indicator hA)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [integral_indicator_prodMk hA s, show Prod.mk s ⁻¹' A = Iio s from rfl, hK_def]
    dsimp only
    exact (ha.integrableOn (s := Iio s)).integral_inner_left (𝕜 := 𝕜) _
  -- Above the diagonal, it integrates to the conjugate, since exchanging the variables
  -- conjugates `K`.
  have hswap : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have habove : ∫ p in Prod.swap ⁻¹' A, K p ∂(ρ.prod ρ) = conj (∫ p in A, K p ∂(ρ.prod ρ)) := by
    have hK' : ∀ p, K p = conj (K p.swap) := fun p ↦ (inner_conj_symm _ _).symm
    rw [setIntegral_congr_fun (hA.preimage measurable_swap) fun p _ ↦ hK' p,
      (Measure.measurePreserving_swap (μ := ρ) (ν := ρ)).setIntegral_preimage_emb hswap
      (fun q ↦ conj (K q)), integral_conj]
  -- The diagonal is null, so the two halves fill the square.
  have hdiag : A ∪ Prod.swap ⁻¹' A =ᵐ[ρ.prod ρ] (univ : Set (ℝ × ℝ)) := by
    rw [ae_eq_univ, Measure.measure_prod_null (hA.union (hA.preimage measurable_swap)).compl]
    refine ae_of_all _ fun s ↦ ?_
    have hslice : Prod.mk s ⁻¹' (A ∪ Prod.swap ⁻¹' A)ᶜ = {s} := by
      ext τ
      simp [A, le_antisymm_iff, and_comm]
    change ρ (Prod.mk s ⁻¹' _) = 0
    rw [hslice, measure_singleton]
  have hdisj : Disjoint A (Prod.swap ⁻¹' A) :=
    disjoint_left.2 fun p h₁ h₂ ↦ lt_asymm h₁ (show p.1 < p.2 from h₂)
  have hsplit : ∫ p, K p ∂(ρ.prod ρ) =
      ∫ p in A, K p ∂(ρ.prod ρ) + ∫ p in Prod.swap ⁻¹' A, K p ∂(ρ.prod ρ) := by
    rw [← setIntegral_union hdisj (hA.preimage measurable_swap) hK.integrableOn hK.integrableOn,
      setIntegral_congr_set hdiag, setIntegral_univ]
  rw [@norm_sq_eq_re_inner 𝕜, ← hsq, hsplit, habove, ← hbelow, map_add, conj_re]
  ring

omit [CompleteSpace H] in
/-- **The squared norm of a cumulative integral.** For a measure `ρ` on `ℝ` without atoms at
points, a time `t` and `a : ℝ → H` integrable on `(-∞, t)`,

`‖∫_{s < t} a(s) dρ(s)‖² = 2 Re ∫_{s < t} ⟪∫_{τ < s} a(τ) dρ(τ), a(s)⟫ dρ(s)`. -/
theorem IntegrableOn.norm_setIntegral_Iio_sq [SFinite ρ] [NullSingletonClass ρ] {t : ℝ}
    (ha : IntegrableOn a (Iio t) ρ) :
    ‖∫ s in Iio t, a s ∂ρ‖ ^ 2 =
      2 * RCLike.re (∫ s in Iio t, ⟪∫ τ in Iio s, a τ ∂ρ, a s⟫_𝕜 ∂ρ) := by
  rw [Integrable.norm_integral_sq_eq_two_mul_re_integral_inner (𝕜 := 𝕜) ha]
  congr 2
  refine setIntegral_congr_fun measurableSet_Iio fun s hs ↦ ?_
  rw [Measure.restrict_restrict measurableSet_Iio, inter_eq_left.2 (Iio_subset_Iio (le_of_lt hs))]

/-- **The mass identity of a Duhamel curve.** For a measure `ρ` on `ℝ` without atoms at points,
a time `t`, a function `a : ℝ → H` with values in a complex inner product space, integrable on
`(-∞, t)`, and `f ∈ H`, the curve `v(s) = f - i ∫_{τ < s} a(τ) dρ(τ)`, which formally solves
`v' = -i a`, satisfies

`‖v(t)‖² = ‖f‖² + 2 Im ∫_{s < t} ⟪v(s), a(s)⟫ dρ(s)`. -/
theorem IntegrableOn.norm_sub_I_smul_setIntegral_Iio_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [CompleteSpace H] {a : ℝ → H} [SFinite ρ]
    [NullSingletonClass ρ] {t : ℝ} (ha : IntegrableOn a (Iio t) ρ) (f : H) :
    ‖f - Complex.I • ∫ s in Iio t, a s ∂ρ‖ ^ 2 =
      ‖f‖ ^ 2 + 2 * (∫ s in Iio t, ⟪f - Complex.I • ∫ τ in Iio s, a τ ∂ρ, a s⟫_ℂ ∂ρ).im := by
  -- Before `t`, the cumulative integral is that of `a` cut off at `t`, which is continuous.
  have hb := ha.integrable_indicator measurableSet_Iio
  have hcut : ∀ s ∈ Iio t, ∫ τ in Iio s, (Iio t).indicator a τ ∂ρ = ∫ τ in Iio s, a τ ∂ρ :=
    fun s hs ↦ setIntegral_congr_fun measurableSet_Iio fun τ hτ ↦
      indicator_of_mem (lt_trans hτ hs) a
  have hc : Continuous fun s ↦ ∫ τ in Iio s, (Iio t).indicator a τ ∂ρ := by
    simpa only [setIntegral_congr_set Iio_ae_eq_Iic] using hb.continuous_integral_Iic
  have hW : Integrable (fun s ↦ ⟪∫ τ in Iio s, a τ ∂ρ, a s⟫_ℂ) (ρ.restrict (Iio t)) := by
    refine (ha.norm.const_mul (∫ τ in Iio t, ‖a τ‖ ∂ρ)).mono' ?_ ?_
    · refine (hc.aestronglyMeasurable.congr ?_).inner ha.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs using hcut s hs
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set ha.norm
        (ae_of_all _ fun _ ↦ norm_nonneg _) (Iio_subset_Iio hs.le).eventuallySubset)
  simp_rw [inner_sub_left, inner_smul_left]
  rw [integral_sub (ha.const_inner (𝕜 := ℂ) f) (hW.const_mul _),
    integral_const_mul, integral_inner (𝕜 := ℂ) ha, norm_sub_sq (𝕜 := ℂ),
    inner_smul_right, norm_smul, Complex.norm_I, one_mul, ha.norm_setIntegral_Iio_sq (𝕜 := ℂ)]
  simp [Complex.mul_im]
  ring

end MeasureTheory
