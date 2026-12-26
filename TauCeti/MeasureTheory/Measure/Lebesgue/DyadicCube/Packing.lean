/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Average
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Parseval

/-!
# Carleson packing of the squared dyadic differences

Let `D_k b = E_k b - E_{k+1} b` be the dyadic differences (`TauCeti.dyadicDifference`) of a
function `b` on `ℝⁿ = ι → ℝ`, where dyadic cubes of level `k` have side `2 ^ k`. Give the dyadic
cube `dyadicCube j m` the weight `a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2`. By
orthogonality the weights of the dyadic cubes contained in a dyadic cube `Q` sum to at most
`∫⁻ x in Q, ‖b x‖ₑ ^ 2`. If `‖b‖ ≤ M` almost everywhere, this is at most `M ^ 2 |Q|`: the weights
satisfy the dyadic Carleson packing condition with constant `M ^ 2`.

## Main results

* `TauCeti.tsum_dyadicCube_subset_setLIntegral_eNorm_dyadicDifference_sq_le`: the weights of the
  cubes contained in `Q` sum to at most `∫⁻ x in Q, ‖b x‖ₑ ^ 2`.
* `TauCeti.tsum_dyadicCube_subset_setLIntegral_eNorm_dyadicDifference_sq_le_mul_volume`: the
  Carleson packing condition for `‖b‖ ≤ M`.

## References

* P. Auscher, P. Tchamitchian, *Square root problem for divergence operators and related topics*,
  Astérisque 249 (1998).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Packing of the squared dyadic differences.** If `b` is almost everywhere strongly measurable
on the cube `Q = dyadicCube K m₀`, then the weights
`a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2` of the dyadic cubes contained in `Q` sum to
at most `∫⁻ x in Q, ‖b x‖ₑ ^ 2`. -/
theorem tsum_dyadicCube_subset_setLIntegral_eNorm_dyadicDifference_sq_le (K : ℤ) (m₀ : ι → ℤ)
    {b : (ι → ℝ) → E} (hb : AEStronglyMeasurable b (volume.restrict (dyadicCube K m₀))) :
    ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
        ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 ≤
      ∫⁻ x in dyadicCube K m₀, ‖b x‖ₑ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  let S : Set (ℤ × (ι → ℤ)) := {q | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀}
  let a : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦
    ∫⁻ x in dyadicCube q.1 q.2, ‖dyadicDifference (q.1 - 1) b x‖ₑ ^ 2
  let F : ℤ → ℝ≥0∞ := fun k ↦ ∫⁻ x in dyadicCube K m₀, ‖dyadicDifference k b x‖ₑ ^ 2
  -- The cubes of level `k + 1` contained in `Q` make up `Q` if `k < K`; otherwise there are none.
  have hlevel (k : ℤ) : ∑' m, S.indicator a (k + 1, m) = (Iio K).indicator F k := by
    by_cases hk : k < K
    · rw [indicator_of_mem (mem_Iio.2 hk)]
      calc ∑' m, S.indicator a (k + 1, m)
          = ∑' m, {m | dyadicCube (k + 1) m ⊆ dyadicCube K m₀}.indicator
              (fun m ↦ ∫⁻ x in dyadicCube (k + 1) m, ‖dyadicDifference k b x‖ₑ ^ 2) m :=
            tsum_congr fun m ↦ by
              by_cases hm : dyadicCube (k + 1) m ⊆ dyadicCube K m₀ <;>
                simp [S, a, hm]
        _ = F k := (tsum_subtype _ _).symm.trans
            (setLIntegral_dyadicCube_eq_tsum_dyadicCube_subset (Int.add_one_le_iff.2 hk) m₀ _).symm
    · have hS (m : ι → ℤ) : ¬ dyadicCube (k + 1) m ⊆ dyadicCube K m₀ := fun h ↦
        hk <| Int.add_one_le_iff.1 <| le_of_dyadicCube_subset h
      rw [indicator_of_notMem (mem_Iio.not.2 hk)]
      exact tsum_eq_zero_iff.2 fun m ↦ indicator_of_notMem (by simpa [S] using hS m) a
  calc ∑' q : S, a q = ∑' q, S.indicator a q := tsum_subtype S a
    _ = ∑' j, ∑' m, S.indicator a (j, m) := tsum_prod'
    _ = ∑' k, ∑' m, S.indicator a (k + 1, m) :=
        ((Equiv.addRight (1 : ℤ)).tsum_eq fun j ↦ ∑' m, S.indicator a (j, m)).symm
    _ = ∑' k, (Iio K).indicator F k := tsum_congr hlevel
    _ = ∑' k : Iio K, F k := (tsum_subtype (Iio K) F).symm
    _ ≤ ∫⁻ x in dyadicCube K m₀, ‖b x‖ₑ ^ 2 :=
        tsum_setLIntegral_eNorm_dyadicDifference_sq_le K m₀ hb

/-- **Carleson packing of `|D_k b|²`.** If `b` is almost everywhere strongly measurable on the
cube `Q = dyadicCube K m₀` and `‖b x‖ ≤ M` for almost every `x ∈ Q`, then the weights
`a(j, m) = ∫⁻ x in dyadicCube j m, ‖D_{j-1} b x‖ₑ ^ 2` of the dyadic cubes contained in `Q` sum to
at most `M ^ 2 |Q|`. -/
theorem tsum_dyadicCube_subset_setLIntegral_eNorm_dyadicDifference_sq_le_mul_volume (K : ℤ)
    (m₀ : ι → ℤ) {b : (ι → ℝ) → E}
    (hb : AEStronglyMeasurable b (volume.restrict (dyadicCube K m₀))) {M : ℝ}
    (hb_norm : ∀ᵐ x ∂volume.restrict (dyadicCube K m₀), ‖b x‖ ≤ M) :
    ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube K m₀},
        ∫⁻ x in dyadicCube q.val.1 q.val.2, ‖dyadicDifference (q.val.1 - 1) b x‖ₑ ^ 2 ≤
      ENNReal.ofReal M ^ 2 * volume (dyadicCube K m₀) := by
  refine (tsum_dyadicCube_subset_setLIntegral_eNorm_dyadicDifference_sq_le K m₀ hb).trans ?_
  rw [← setLIntegral_const]
  refine lintegral_mono_ae (hb_norm.mono fun x hx ↦ ?_)
  gcongr
  exact ofReal_norm (b x) ▸ ENNReal.ofReal_le_ofReal hx

end TauCeti
