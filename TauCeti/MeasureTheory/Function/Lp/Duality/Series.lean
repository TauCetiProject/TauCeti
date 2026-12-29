/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Series of integral pairings

Let `u i` and `v i` be linear maps from two modules into the scalar functions on a measure space,
and let `p` and `q` be Hölder conjugate exponents. If `∑ i, ‖u i f‖_p ‖v i g‖_q` is finite for all
`f` and `g`, then `(f, g) ↦ ∑ i, ∫ (u i f) (v i g) dμ` is a bilinear form, bounded by that sum
(`MeasureTheory.exists_linearMap_hasSum_integral_mul_and_enorm_le`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- **The bilinear form of a series of integral pairings.** Let `p` and `q` be Hölder conjugate and
let `u i` and `v i` be linear maps with values in the scalar functions on a measure space. If
`∑ i, ‖u i f‖_p ‖v i g‖_q` is finite for all `f` and `g`, there is a bilinear form `P` such that
`∑ i, ∫ (u i f) (v i g) dμ` converges to `P f g` and `‖P f g‖ ≤ ∑ i, ‖u i f‖_p ‖v i g‖_q`. -/
theorem exists_linearMap_hasSum_integral_mul_and_enorm_le {α ι 𝕜 E F : Type*}
    {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [AddCommMonoid F] [Module 𝕜 F] {p q : ℝ≥0∞} [p.HolderConjugate q] {u : ι → E →ₗ[𝕜] α → 𝕜}
    {v : ι → F →ₗ[𝕜] α → 𝕜}
    (huv : ∀ f g, ∑' i, eLpNorm (u i f) p μ * eLpNorm (v i g) q μ ≠ ∞) :
    ∃ P : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜, (∀ f g, HasSum (fun i ↦ ∫ x, u i f x * v i g x ∂μ) (P f g)) ∧
      ∀ f g, ‖P f g‖ₑ ≤ ∑' i, eLpNorm (u i f) p μ * eLpNorm (v i g) q μ := by
  have hle (f : E) (g : F) : ∑' i, ‖∫ x, u i f x * v i g x ∂μ‖ₑ ≤
      ∑' i, eLpNorm (u i f) p μ * eLpNorm (v i g) q μ :=
    tsum_le_tsum fun _ ↦ TauCeti.enorm_integral_mul_le
  have hs (f : E) (g : F) : Summable fun i ↦ ∫ x, u i f x * v i g x ∂μ :=
    .of_norm (tsum_eNorm_ne_top_iff_summable_norm.1 (ne_top_of_le_ne_top (huv f g) (hle f g)))
  have hi (i : ι) (f : E) (g : F) : Integrable (fun x ↦ u i f x * v i g x) μ :=
    memLp_one_iff_integrable.1 <| (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 <|
      (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := p) (q := q) (φ := u i f) (f := v i g)
        one_pos).trans_lt (ne_top_of_tsum_ne_top (huv f g) i).lt_top
  refine ⟨LinearMap.mk₂ 𝕜 (fun f g ↦ ∑' i, ∫ x, u i f x * v i g x ∂μ) (fun f f' g ↦ ?_)
    (fun c f g ↦ ?_) (fun f g g' ↦ ?_) (fun c f g ↦ ?_), fun f g ↦ (hs f g).hasSum,
    fun f g ↦ eNorm_tsum_le_tsum_eNorm.trans (hle f g)⟩
  · simp only [map_add, Pi.add_apply, add_mul, integral_add (hi _ _ _) (hi _ _ _)]
    exact (hs f g).tsum_add (hs f' g)
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, tsum_mul_left]
  · simp only [map_add, Pi.add_apply, mul_add, integral_add (hi _ _ _) (hi _ _ _)]
    exact (hs f g).tsum_add (hs f g')
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul,
      tsum_mul_left]

end MeasureTheory
