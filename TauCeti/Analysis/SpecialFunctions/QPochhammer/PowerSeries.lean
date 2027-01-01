/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.QCalculus.Series
import Mathlib.Analysis.Normed.Ring.Lemmas
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.PiTopology.Rescale
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Euler's product as an identity of formal power series

For `‖u‖ < 1` in a normed field `𝕜`, Euler's product expansion holds in `𝕜⟦X⟧`:

`∏_{r ≥ 1} (1 - uʳ X)⁻¹ = ∑_{k ≥ 0} uᵏ Xᵏ / (u; u)ₖ`.

The right side is `U_u(u X)`, for the series `U_u = TauCeti.qPochhammerInvSeries u`. Every factor
has a nonzero coefficient of `X` when `u ≠ 0`, so the product does not converge `(X)`-adically; it
converges for the coefficientwise topology of `𝕜⟦X⟧` that comes from the norm of `𝕜`. The field
need not be complete. The expansion of the function `1 / (z; u)_∞` for `‖z‖ < 1`, over a complete
field, is `TauCeti.hasSum_inv_tprod_one_sub_mul_pow`.

The proof iterates the shift identity `(1 - X) U_u(X) = U_u(u X)`. Substituting `t Xᵈ` for `X`
gives `∏_{r ≥ 1} (1 - uʳ t Xᵈ)⁻¹ = U_u(u t Xᵈ)`, the form of the factors of the cycle index of the
matrix algebra over a finite field.

## Main results

* `TauCeti.hasProd_inv_one_sub_pow_mul_X`: Euler's product in `𝕜⟦X⟧`.
* `TauCeti.hasProd_inv_one_sub_pow_mul_C_mul_X_pow`: Euler's product at `t Xᵈ`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Proposition 1.8.6(a), and its use in the proof of Lemma 1.10.9.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, theorem `hasProd_one_sub_pow_mul_X_inv` of
  `EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean`: the case `𝕜 = ℝ`,
  `0 ≤ u < 1`, which is generalized here.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

/-- **Euler's product** in `𝕜⟦X⟧`: for `‖u‖ < 1` in a normed field `𝕜`,
`∏_{r ≥ 1} (1 - uʳ X)⁻¹ = U_u(u X) = ∑_{k ≥ 0} uᵏ Xᵏ / (u; u)ₖ`, the product converging
unconditionally for the coefficientwise topology. -/
theorem hasProd_inv_one_sub_pow_mul_X {𝕜 : Type*} [NormedField 𝕜] {u : 𝕜} (hu : ‖u‖ < 1) :
    HasProd (fun r : ℕ ↦ (1 - C (u ^ (r + 1)) * X : 𝕜⟦X⟧)⁻¹)
      (rescale u (qPochhammerInvSeries u)) := by
  have hunit (n : ℕ) : IsUnit (1 - u ^ (n + 1)) := (one_sub_pow_ne_zero hu n.succ_ne_zero).isUnit
  have hshift : rescale u (qPochhammerInvSeries u) =
      rescale u (1 - X)⁻¹ * rescale u (rescale u (qPochhammerInvSeries u)) :=
    calc rescale u (qPochhammerInvSeries u)
        = rescale u ((1 - X)⁻¹ * ((1 - X) * qPochhammerInvSeries u)) := by
          rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), one_mul]
      _ = _ := by rw [one_sub_X_mul_qPochhammerInvSeries hunit, map_mul]
  simpa using WithPiTopology.hasProd_rescale_pow hu (by simp) hshift

/-- **Euler's product at `t Xᵈ`** in `𝕜⟦X⟧`: for `‖u‖ < 1` in a normed field `𝕜`, `t ∈ 𝕜` and
`d ≠ 0`, `∏_{r ≥ 1} (1 - uʳ t Xᵈ)⁻¹ = U_u(u t Xᵈ) = ∑_{k ≥ 0} uᵏ tᵏ X ^ (d k) / (u; u)ₖ`, the
product converging unconditionally for the coefficientwise topology. The factors are indexed by
`r - 1`. -/
theorem hasProd_inv_one_sub_pow_mul_C_mul_X_pow {𝕜 : Type*} [NormedField 𝕜] {u : 𝕜} (hu : ‖u‖ < 1)
    (t : 𝕜) {d : ℕ} (hd : d ≠ 0) :
    HasProd (fun r : ℕ ↦ (1 - C (u ^ (r + 1) * t) * X ^ d : 𝕜⟦X⟧)⁻¹)
      (expand d hd (rescale (u * t) (qPochhammerInvSeries u))) := by
  -- Apply the continuous substitution `ψ : X ↦ t Xᵈ` to Euler's product.
  let ψ : 𝕜⟦X⟧ →+* 𝕜⟦X⟧ := (expand d hd : 𝕜⟦X⟧ →ₐ[𝕜] 𝕜⟦X⟧).toRingHom.comp (rescale t)
  have hψ (f : 𝕜⟦X⟧) : ψ f = expand d hd (rescale t f) := rfl
  have h := (hasProd_inv_one_sub_pow_mul_X hu).map ψ
    ((WithPiTopology.continuous_expand d hd).comp (WithPiTopology.continuous_coe_rescale t))
  rw [hψ, rescale_rescale] at h
  refine h.congr_fun fun r ↦ ?_
  have h1 : ψ (1 - C (u ^ (r + 1)) * X) = 1 - C (u ^ (r + 1) * t) * X ^ d := by
    simp [hψ, rescale_X, expand_C, expand_X, mul_assoc]
  have h0 (a : 𝕜) : constantCoeff (1 - C a * X ^ d : 𝕜⟦X⟧) ≠ 0 := by
    simp [zero_pow hd]
  rw [Function.comp_apply, eq_comm, PowerSeries.eq_inv_iff_mul_eq_one (h0 _), ← h1, ← map_mul,
    PowerSeries.inv_mul_cancel _ (by simp), map_one]

end TauCeti
