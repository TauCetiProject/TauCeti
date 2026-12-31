/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Kernel.Pairing
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Prod.Diagonal

/-!
# The squared norm of a cumulative integral

Let `a : ℝ → H` be integrable for an s-finite measure `ρ` on `ℝ` without atoms at points, with
values in an inner product space `H` over `𝕜 = ℝ` or `ℂ`. Write `W(s) = ∫_{τ < s} a(τ) dρ(τ)` for
its cumulative integral. Formally `d‖W‖² = 2 Re ⟪W, a⟫ dρ`, and this holds in integrated form for
every integrable `a`, with no continuity in time:

`‖∫ a dρ‖² = 2 Re ∫ ⟪W(s), a(s)⟫ dρ(s)`

(`MeasureTheory.Integrable.norm_integral_sq_eq_two_mul_re_integral_inner`). The proof writes
`‖∫ a‖² = ∫∫ ⟪a(τ), a(s)⟫` over the square, splits the square along the diagonal, which is null,
and uses that exchanging `τ` and `s` conjugates the integrand.

If `H` is complete, there is also a version with an initial value: for `f ∈ H`, the curve
`v(t) = f + W(t)`, which formally solves `v' = a`, satisfies the energy identity

`‖v(t)‖² = ‖f‖² + 2 Re ∫_{s < t} ⟪v(s), a(s)⟫ dρ(s)`

(`MeasureTheory.IntegrableOn.norm_add_setIntegral_Iio_sq`). Over `ℂ`, applying it to `-i a` gives

`‖v(t)‖² = ‖f‖² + 2 Im ∫_{s < t} ⟪v(s), a(s)⟫ dρ(s)`

for `v(t) = f - i W(t)` (`MeasureTheory.IntegrableOn.norm_sub_I_smul_setIntegral_Iio_sq`). This is
the identity behind Ozawa's proof of the conservation of mass for the nonlinear Schrödinger
equation, applied to `a(s) = S(-s) F(s)` with `S` the Schrödinger group.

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

omit [CompleteSpace H] in
/-- **The squared norm of an integral as a cumulative pairing.** For an s-finite measure `ρ` on `ℝ`
without atoms at points and an integrable `a : ℝ → H`,

`‖∫ a dρ‖² = 2 Re ∫ ⟪∫_{τ < s} a(τ) dρ(τ), a(s)⟫ dρ(s)`,

the integrated form of `d‖W‖² = 2 Re ⟪W, W'⟫` for the cumulative integral `W`. -/
theorem Integrable.norm_integral_sq_eq_two_mul_re_integral_inner [SFinite ρ]
    [NullSingletonClass ρ] (ha : Integrable a ρ) :
    ‖∫ s, a s ∂ρ‖ ^ 2 = 2 * RCLike.re (∫ s, ⟪∫ τ in Iio s, a τ ∂ρ, a s⟫_𝕜 ∂ρ) := by
  -- Without completeness every integral in `H` is `0`.
  by_cases hH : CompleteSpace H
  swap
  · simp [integral_of_not_completeSpace hH]
  -- The pairing `K(τ, s) = ⟪a τ, a s⟫` is integrable on the square, where it integrates to
  -- `‖∫ a‖²`.
  set K : ℝ × ℝ → 𝕜 := fun z ↦ ⟪a z.1, a z.2⟫_𝕜
  have hK : Integrable K (ρ.prod ρ) := ha.inner_fst_snd ha
  have hsq : ⟪∫ s, a s ∂ρ, ∫ s, a s ∂ρ⟫_𝕜 = ∫ z, K z ∂(ρ.prod ρ) :=
    TauCeti.inner_integral_integral_eq_integral_prod ha ha
  -- Below the diagonal, it integrates to the cumulative pairing.
  set A : Set (ℝ × ℝ) := {z | z.1 < z.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have hbelow : ∫ s, ⟪∫ τ in Iio s, a τ ∂ρ, a s⟫_𝕜 ∂ρ = ∫ z in A, K z ∂(ρ.prod ρ) := by
    rw [← TauCeti.integral_setIntegral_Iio_eq_setIntegral hK.integrableOn]
    exact integral_congr_ae (ae_of_all _ fun s ↦ (integral_inner_left ha.integrableOn _).symm)
  -- Above the diagonal, it integrates to the conjugate, since exchanging the variables
  -- conjugates `K`.
  have hswap : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have habove : ∫ z in Prod.swap ⁻¹' A, K z ∂(ρ.prod ρ) = conj (∫ z in A, K z ∂(ρ.prod ρ)) := by
    have hK' : ∀ z, K z = conj (K z.swap) := fun z ↦ (inner_conj_symm _ _).symm
    rw [setIntegral_congr_fun (hA.preimage measurable_swap) fun z _ ↦ hK' z,
      (Measure.measurePreserving_swap (μ := ρ) (ν := ρ)).setIntegral_preimage_emb hswap
      (fun q ↦ conj (K q)), integral_conj]
  -- The diagonal is null, so the two halves fill the square.
  have hdiag : A ∪ Prod.swap ⁻¹' A =ᵐ[ρ.prod ρ] (univ : Set (ℝ × ℝ)) := by
    refine ae_eq_univ.2 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [Measure.ae_fst_ne_snd_prod ρ ρ] with z hz using
      notMem_compl_iff.2 hz.lt_or_gt
  have hdisj : Disjoint A (Prod.swap ⁻¹' A) :=
    disjoint_left.2 fun z h₁ h₂ ↦ lt_asymm h₁ (show z.2 < z.1 from h₂)
  have hsplit : ∫ z, K z ∂(ρ.prod ρ) =
      ∫ z in A, K z ∂(ρ.prod ρ) + ∫ z in Prod.swap ⁻¹' A, K z ∂(ρ.prod ρ) := by
    rw [← setIntegral_union hdisj (hA.preimage measurable_swap) hK.integrableOn hK.integrableOn,
      setIntegral_congr_set hdiag, setIntegral_univ]
  rw [@norm_sq_eq_re_inner 𝕜, hsq, hsplit, habove, hbelow, map_add, conj_re]
  ring

omit [CompleteSpace H] in
/-- **The squared norm of a cumulative integral.** For an s-finite measure `ρ` on `ℝ` without
atoms at points, a time `t` and `a : ℝ → H` integrable on `(-∞, t)`,

`‖∫_{s < t} a(s) dρ(s)‖² = 2 Re ∫_{s < t} ⟪∫_{τ < s} a(τ) dρ(τ), a(s)⟫ dρ(s)`. -/
theorem IntegrableOn.norm_setIntegral_Iio_sq [SFinite ρ] [NullSingletonClass ρ] {t : ℝ}
    (ha : IntegrableOn a (Iio t) ρ) :
    ‖∫ s in Iio t, a s ∂ρ‖ ^ 2 =
      2 * RCLike.re (∫ s in Iio t, ⟪∫ τ in Iio s, a τ ∂ρ, a s⟫_𝕜 ∂ρ) := by
  rw [Integrable.norm_integral_sq_eq_two_mul_re_integral_inner (𝕜 := 𝕜) ha]
  congr 2
  refine setIntegral_congr_fun measurableSet_Iio fun s hs ↦ ?_
  rw [Measure.restrict_restrict measurableSet_Iio, inter_eq_left.2 (Iio_subset_Iio (le_of_lt hs))]

/-- **The energy identity of a cumulative integral with an initial value.** For an s-finite measure
`ρ` on `ℝ` without atoms at points, a time `t`, a function `a : ℝ → H` with values in a Hilbert
space over `𝕜 = ℝ` or `ℂ`, integrable on `(-∞, t)`, and `f ∈ H`, the curve
`v(s) = f + ∫_{τ < s} a(τ) dρ(τ)`, which formally solves `v' = a`, satisfies

`‖v(t)‖² = ‖f‖² + 2 Re ∫_{s < t} ⟪v(s), a(s)⟫ dρ(s)`. -/
theorem IntegrableOn.norm_add_setIntegral_Iio_sq [SFinite ρ] [NullSingletonClass ρ] {t : ℝ}
    (ha : IntegrableOn a (Iio t) ρ) (f : H) :
    ‖f + ∫ s in Iio t, a s ∂ρ‖ ^ 2 =
      ‖f‖ ^ 2 + 2 * RCLike.re (∫ s in Iio t, ⟪f + ∫ τ in Iio s, a τ ∂ρ, a s⟫_𝕜 ∂ρ) := by
  have hW : Integrable (fun s ↦ ⟪∫ τ in Iio s, a τ ∂ρ, a s⟫_𝕜) (ρ.restrict (Iio t)) := by
    refine (ha.norm.const_mul (∫ τ in Iio t, ‖a τ‖ ∂ρ)).mono' ?_ ?_
    · exact ((ha.continuousOn_Iic_primitive_Iio.mono Iio_subset_Iic_self).aestronglyMeasurable
        measurableSet_Iio).inner ha.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set ha.norm
        (ae_of_all _ fun _ ↦ norm_nonneg _) (Iio_subset_Iio hs.le).eventuallySubset)
  simp_rw [inner_add_left]
  rw [integral_add (ha.const_inner (𝕜 := 𝕜) f) hW, integral_inner (𝕜 := 𝕜) ha,
    norm_add_sq (𝕜 := 𝕜), ha.norm_setIntegral_Iio_sq (𝕜 := 𝕜), map_add]
  ring

/-- **The mass identity of a Duhamel curve.** For an s-finite measure `ρ` on `ℝ` without atoms at
points, a time `t`, a function `a : ℝ → H` with values in a complex Hilbert space, integrable on
`(-∞, t)`, and `f ∈ H`, the curve `v(s) = f - i ∫_{τ < s} a(τ) dρ(τ)`, which formally solves
`v' = -i a`, satisfies

`‖v(t)‖² = ‖f‖² + 2 Im ∫_{s < t} ⟪v(s), a(s)⟫ dρ(s)`.

This is `MeasureTheory.IntegrableOn.norm_add_setIntegral_Iio_sq` for `-i a`. -/
theorem IntegrableOn.norm_sub_I_smul_setIntegral_Iio_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [CompleteSpace H] {a : ℝ → H} [SFinite ρ]
    [NullSingletonClass ρ] {t : ℝ} (ha : IntegrableOn a (Iio t) ρ) (f : H) :
    ‖f - Complex.I • ∫ s in Iio t, a s ∂ρ‖ ^ 2 =
      ‖f‖ ^ 2 + 2 * (∫ s in Iio t, ⟪f - Complex.I • ∫ τ in Iio s, a τ ∂ρ, a s⟫_ℂ ∂ρ).im := by
  have h := IntegrableOn.norm_add_setIntegral_Iio_sq (𝕜 := ℂ) (ha.smul (-Complex.I)) f
  simp only [Pi.smul_apply, neg_smul, integral_neg, integral_smul, ← sub_eq_add_neg,
    inner_neg_right, inner_smul_right, integral_const_mul] at h
  rw [h]
  simp

end MeasureTheory
