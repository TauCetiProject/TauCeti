/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The transform `T ↦ T (1 + ω T)⁻¹` in a normed algebra

Let `ω` be a scalar. On the elements `T` of a normed algebra for which `1 + ω T` is invertible, the
transform `T ↦ T (1 + ω T)⁻¹` is injective, with inverse `T' ↦ T' (1 - ω T')⁻¹`. Inversion is
continuous on the units of a normed ring, so the transform is a homeomorphism onto its image. The
algebra need not be complete. If `T` is the inverse of an operator `A`, its transform is the inverse
of `A + ω`.

## Main results

* `TauCeti.tendsto_ringInverse`: inversion is continuous on the units.
* `TauCeti.tendsto_mul_inverse_one_add_smul_iff`: `Tᵢ (1 + ω Tᵢ)⁻¹ → T₀ (1 + ω T₀)⁻¹` if and only if
  `Tᵢ → T₀`.
-/

public section

open Filter Topology
open scoped Ring

namespace TauCeti

variable {𝕜 A : Type*} [NormedField 𝕜] [SeminormedRing A] [NormedAlgebra 𝕜 A]

/-- The map `T ↦ T (1 + ω T)⁻¹` is inverted by `T' ↦ T' (1 - ω T')⁻¹`. -/
private theorem isUnit_and_mul_inverse_eq {ω : 𝕜} {T : A} (h : IsUnit (1 + ω • T)) :
    IsUnit (1 + (-ω) • (T * (1 + ω • T)⁻¹ʳ)) ∧
      T * (1 + ω • T)⁻¹ʳ * (1 + (-ω) • (T * (1 + ω • T)⁻¹ʳ))⁻¹ʳ = T := by
  have hinv : 1 + (-ω) • (T * (1 + ω • T)⁻¹ʳ) = (1 + ω • T)⁻¹ʳ := by
    rw [← h.mul_left_inj, Ring.inverse_mul_cancel _ h, add_mul, one_mul, smul_mul_assoc, mul_assoc,
      Ring.inverse_mul_cancel _ h, mul_one, neg_smul, add_neg_cancel_right]
  rw [hinv]
  refine ⟨h.ringInverse, ?_⟩
  rw [mul_assoc, Ring.mul_inverse_cancel _ h.ringInverse, mul_one]

variable {ι : Type*} {l : Filter ι}

/-- **Inversion is continuous on the units of a normed ring**, complete or not. For operators this
is `ContinuousAt.clm_inverse_of_eventually_isInvertible`; in a complete ring the units are open and
`NormedRing.inverse_continuousAt` applies. -/
theorem tendsto_ringInverse {A : Type*} [SeminormedRing A] {x : ι → A} {y : A} (hy : IsUnit y)
    (hx : ∀ᶠ i in l, IsUnit (x i)) (h : Tendsto x l (𝓝 y)) :
    Tendsto (fun i ↦ (x i)⁻¹ʳ) l (𝓝 y⁻¹ʳ) := by
  have hdist : Tendsto (fun i ↦ ‖y - x i‖ * ‖y⁻¹ʳ‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := y)).sub h).norm.mul_const ‖y⁻¹ʳ‖
  -- `xᵢ⁻¹ - y⁻¹ = xᵢ⁻¹ (y - xᵢ) y⁻¹`, and `‖xᵢ⁻¹‖ ≤ 2 ‖y⁻¹‖` once `‖y - xᵢ‖ ‖y⁻¹‖ ≤ 1 / 2`.
  have hle (i : ι) (hxi : IsUnit (x i)) :
      ‖(x i)⁻¹ʳ - y⁻¹ʳ‖ ≤ ‖(x i)⁻¹ʳ‖ * (‖y - x i‖ * ‖y⁻¹ʳ‖) := by
    rw [Ring.inverse_sub_inverse (iff_of_true hxi hy), mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hdist.const_mul (2 * ‖y⁻¹ʳ‖))
  filter_upwards [hdist.eventually_le_const one_half_pos, hx] with i hi hxi
  refine (hle i hxi).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h1 := (norm_le_norm_add_norm_sub' (x i)⁻¹ʳ y⁻¹ʳ).trans (add_le_add_right (hle i hxi) _)
  nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg (x i)⁻¹ʳ)]

private theorem tendsto_mul_inverse_one_add_smul {ω : 𝕜} {T : ι → A} {T₀ : A}
    (h₀ : IsUnit (1 + ω • T₀)) (h : ∀ᶠ i in l, IsUnit (1 + ω • T i)) (hT : Tendsto T l (𝓝 T₀)) :
    Tendsto (fun i ↦ T i * (1 + ω • T i)⁻¹ʳ) l (𝓝 (T₀ * (1 + ω • T₀)⁻¹ʳ)) :=
  hT.mul (tendsto_ringInverse h₀ h ((hT.const_smul ω).const_add 1))

/-- For elements `Tᵢ` and `T₀` with `1 + ω T₀` and eventually `1 + ω Tᵢ` invertible,
`Tᵢ (1 + ω Tᵢ)⁻¹ → T₀ (1 + ω T₀)⁻¹` if and only if `Tᵢ → T₀`. -/
theorem tendsto_mul_inverse_one_add_smul_iff {ω : 𝕜} {T : ι → A} {T₀ : A}
    (h₀ : IsUnit (1 + ω • T₀)) (h : ∀ᶠ i in l, IsUnit (1 + ω • T i)) :
    Tendsto (fun i ↦ T i * (1 + ω • T i)⁻¹ʳ) l (𝓝 (T₀ * (1 + ω • T₀)⁻¹ʳ)) ↔
      Tendsto T l (𝓝 T₀) := by
  refine ⟨fun hT ↦ ?_, tendsto_mul_inverse_one_add_smul h₀ h⟩
  have := tendsto_mul_inverse_one_add_smul (isUnit_and_mul_inverse_eq h₀).1
    (h.mono fun i hi ↦ (isUnit_and_mul_inverse_eq hi).1) hT
  rw [(isUnit_and_mul_inverse_eq h₀).2] at this
  exact this.congr' (h.mono fun i hi ↦ (isUnit_and_mul_inverse_eq hi).2)

end TauCeti
