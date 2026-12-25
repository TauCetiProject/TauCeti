/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalIncrements

/-!
# Elementary integrals along paths with orthogonal increments

Let `X` be a process with values in a real inner product space `H`, and suppose that along the path
of `ω` the squared norms of the increments are given by a measure `μ` on the time index:
`‖X b ω - X a ω‖² = μ (a, b]` for `a ≤ b`. The increments of the path are then orthogonal, and for
every real simple process `V`

`‖(V ● X) t ω‖² = ∫_{(⊥, t]} V_s(ω)² dμ(s)`.

This is a pathwise identity, with no expectation. If `μ` is the Stieltjes measure of a nondecreasing
function `A`, it bounds the elementary integrals of real integrands by an integral against `dA`,
even when the paths of `X` have infinite variation. The identity holds more generally for integrands
with values in an inner product space `E` paired with `X` by a bilinear map `B` such that
`⟪B e x, B e' x'⟫ = ⟪e, e'⟫ ⟪x, x'⟫`, such as a tensor product. When `H` is
infinite-dimensional, there is in general no such control for the integrands with values in the dual
of `H` paired by evaluation: see `TauCeti.harmonicPath`.

## Main statements

* `TauCeti.SimpleProcess.norm_integral_sq_eq_setIntegral`,
  `TauCeti.SimpleProcess.enorm_integral_sq_eq_setLIntegral`: the isometry, for a bilinear map which
  multiplies inner products.
* `TauCeti.SimpleProcess.enorm_integral_lsmul_sq_eq_setLIntegral`: the isometry for real integrands.
* `TauCeti.SimpleProcess.norm_integral_le_mul_norm_sub`,
  `TauCeti.SimpleProcess.norm_integral_lsmul_le`: the elementary integral at time `t` of a simple
  process bounded by `C` has norm at most `C ‖X t ω - X ⊥ ω‖`.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §23.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace TauCeti.SimpleProcess

namespace TauCeti.SimpleProcess

variable {ι Ω E H G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → H} {ω : Ω} {μ : Measure ι}

section Norm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] in
/-- On `(⊥, t]`, a simple process is the step function on its intervals truncated at `t`; that step
function vanishes outside `(⊥, t]`. -/
private theorem norm_sum_indicator_Ioc_min_sq (V : SimpleProcess E 𝓕) (t s : ι) (ω : Ω) :
    ‖∑ p ∈ V.value.support,
        (Ioc (min p.1 t) (min p.2 t)).indicator (fun _ ↦ V.value p ω) s‖ ^ 2 =
      (Ioc ⊥ t).indicator (fun s ↦ ‖V s ω‖ ^ 2) s := by
  by_cases hs : s ∈ Ioc ⊥ t
  · rw [indicator_of_mem hs, V.apply_of_ne_bot hs.1.ne']
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ indicator_eq_indicator ?_ rfl
    simp [hs.2, hs.2.not_gt]
  · have h (p : ι × ι) : s ∉ Ioc (min p.1 t) (min p.2 t) := fun h ↦
      hs ⟨bot_le.trans_lt h.1, h.2.trans (min_le_right _ _)⟩
    simp [hs, h, -mem_Ioc]

/-- The squared norm of a simple process is integrable on `(⊥, t]` for every measure which is finite
on `(⊥, t]`. -/
theorem integrableOn_norm_sq_Ioc_bot (V : SimpleProcess E 𝓕) {t : ι} (hμ : μ (Ioc ⊥ t) ≠ ∞)
    (ω : Ω) : IntegrableOn (fun s ↦ ‖V s ω‖ ^ 2) (Ioc ⊥ t) μ := by
  rw [← integrable_indicator_iff measurableSet_Ioc]
  simpa only [norm_sum_indicator_Ioc_min_sq] using
    integrable_norm_sum_indicator_Ioc_sq (S := V.value.support) (l := fun p ↦ min p.1 t)
      (u := fun p ↦ min p.2 t)
      (fun _ _ ↦ measure_ne_top_of_subset (Ioc_subset_Ioc bot_le (min_le_right _ _)) hμ)
      (V.value · ω)

end Norm

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G] {B : E →L[ℝ] H →L[ℝ] G}

/-- **Isometry of the elementary integral along a path with orthogonal increments.** If
`‖X b ω - X a ω‖² = μ (a, b]` for `a ≤ b`, and `B` multiplies inner products, then
`‖(V ●[B] X) t ω‖² = ∫_{(⊥, t]} ‖V_s(ω)‖² dμ(s)`. -/
theorem norm_integral_sq_eq_setIntegral (V : SimpleProcess E 𝓕)
    (hB : ∀ e e' x x', ⟪B e x, B e' x'⟫_ℝ = ⟪e, e'⟫_ℝ * ⟪x, x'⟫_ℝ)
    (hX : ∀ a b, a ≤ b → ‖X b ω - X a ω‖ₑ ^ 2 = μ (Ioc a b)) (t : ι) :
    ‖(V ●[B] X) t ω‖ ^ 2 = ∫ s in Ioc ⊥ t, ‖V s ω‖ ^ 2 ∂μ := by
  rw [integral_apply, norm_sum_bilin_sub_sq_eq_integral (x := (X · ω)) hX hB
    (fun p hp ↦ min_le_min_right t (V.le_of_mem_support_value p hp)) (V.value · ω),
    ← integral_indicator measurableSet_Ioc]
  simp_rw [norm_sum_indicator_Ioc_min_sq]

/-- **Isometry of the elementary integral along a path with orthogonal increments**, with extended
norms and a lower Lebesgue integral. -/
theorem enorm_integral_sq_eq_setLIntegral (V : SimpleProcess E 𝓕)
    (hB : ∀ e e' x x', ⟪B e x, B e' x'⟫_ℝ = ⟪e, e'⟫_ℝ * ⟪x, x'⟫_ℝ)
    (hX : ∀ a b, a ≤ b → ‖X b ω - X a ω‖ₑ ^ 2 = μ (Ioc a b)) (t : ι) :
    ‖(V ●[B] X) t ω‖ₑ ^ 2 = ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂μ := by
  have hμ := measure_Ioc_ne_top_of_enorm_sub_sq_eq (x := (X · ω)) hX ⊥ t
  have h := ofReal_integral_eq_lintegral_ofReal (V.integrableOn_norm_sq_Ioc_bot hμ ω)
    (.of_forall fun _ ↦ sq_nonneg _)
  rw [← V.norm_integral_sq_eq_setIntegral hB hX t] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h

/-- If `‖X b ω - X a ω‖² = μ (a, b]` for `a ≤ b`, and `B` multiplies inner products, then the
elementary integral for `B` at time `t` of a simple process bounded by `C` on `(⊥, t]` has norm at
most `C ‖X t ω - X ⊥ ω‖`. -/
theorem norm_integral_le_mul_norm_sub (V : SimpleProcess E 𝓕)
    (hB : ∀ e e' x x', ⟪B e x, B e' x'⟫_ℝ = ⟪e, e'⟫_ℝ * ⟪x, x'⟫_ℝ)
    (hX : ∀ a b, a ≤ b → ‖X b ω - X a ω‖ₑ ^ 2 = μ (Ioc a b)) {C : ℝ} {t : ι}
    (hV : ∀ s ∈ Ioc ⊥ t, ‖V s ω‖ ≤ C) : ‖(V ●[B] X) t ω‖ ≤ C * ‖X t ω - X ⊥ ω‖ := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simp [integral_bot]
  have hC : 0 ≤ C := (norm_nonneg _).trans (hV t ⟨bot_lt_iff_ne_bot.2 ht, le_rfl⟩)
  refine le_of_sq_le_sq ?_ (by positivity)
  have hμ := measure_Ioc_ne_top_of_enorm_sub_sq_eq (x := (X · ω)) hX ⊥ t
  rw [V.norm_integral_sq_eq_setIntegral hB hX t, mul_pow,
    norm_sub_sq_eq_measureReal (x := (X · ω)) hX bot_le, mul_comm]
  calc ∫ s in Ioc ⊥ t, ‖V s ω‖ ^ 2 ∂μ ≤ ∫ _ in Ioc ⊥ t, C ^ 2 ∂μ :=
        setIntegral_mono_on (V.integrableOn_norm_sq_Ioc_bot hμ ω) (integrableOn_const hμ)
          measurableSet_Ioc fun s hs ↦ by gcongr; exact hV s hs
    _ = μ.real (Ioc ⊥ t) * C ^ 2 := by rw [setIntegral_const, smul_eq_mul]

/-! ### Real integrands -/

/-- **Isometry for real integrands.** If `‖X b ω - X a ω‖² = μ (a, b]` for `a ≤ b`, then
`‖(V ● X) t ω‖² = ∫_{(⊥, t]} V_s(ω)² dμ(s)` for every real simple process `V`. -/
theorem enorm_integral_lsmul_sq_eq_setLIntegral (V : SimpleProcess ℝ 𝓕)
    (hX : ∀ a b, a ≤ b → ‖X b ω - X a ω‖ₑ ^ 2 = μ (Ioc a b)) (t : ι) :
    ‖(V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω‖ₑ ^ 2 = ∫⁻ s in Ioc ⊥ t, ‖V s ω‖ₑ ^ 2 ∂μ :=
  V.enorm_integral_sq_eq_setLIntegral inner_lsmul_lsmul hX t

/-- If `‖X b ω - X a ω‖² = μ (a, b]` for `a ≤ b`, then the elementary integral at time `t` of a real
simple process bounded by `C` on `(⊥, t]` has norm at most `C ‖X t ω - X ⊥ ω‖`. -/
theorem norm_integral_lsmul_le (V : SimpleProcess ℝ 𝓕)
    (hX : ∀ a b, a ≤ b → ‖X b ω - X a ω‖ₑ ^ 2 = μ (Ioc a b)) {C : ℝ} {t : ι}
    (hV : ∀ s ∈ Ioc ⊥ t, ‖V s ω‖ ≤ C) :
    ‖(V ●[ContinuousLinearMap.lsmul ℝ ℝ] X) t ω‖ ≤ C * ‖X t ω - X ⊥ ω‖ :=
  V.norm_integral_le_mul_norm_sub inner_lsmul_lsmul hX hV

end TauCeti.SimpleProcess
