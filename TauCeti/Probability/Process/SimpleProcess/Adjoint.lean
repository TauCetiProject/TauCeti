/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Process.SimpleProcess.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.SecondMoment

/-!
# The adjoint of the elementary integral

Let `X` and `Y` be two martingales which are in `L^p` and `L^q` at time `t`, for Hölder conjugate
exponents `p` and `q`, and let `V` be a simple process. In an expectation `E[C (V ●[B] X)_t Y_t]`,
where `C` is a continuous bilinear pairing, the elementary integral can be moved from `X` to `Y`: if
`C (B e x) y = C' x (B' e y)` for all `e`, `x` and `y`, then

`E[C (V ●[B] X)_t Y_t] = E[C' X_t (V ●[B'] Y)_t]`.

For Hilbert-valued martingales and the inner products, `B' e` is the adjoint of `B e`. The reason is
that both sides are sums over the intervals of `V`, and that only the increments of `X` and `Y` over
the same interval contribute to the expectation.

In discrete time, this is the adjoint pairing of martingale transforms,
`TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp`, which is proved by the same
comparison of each term with the product of the increments. There the time is an integer, the
coefficients are operators which are only measurable on each vector, and the pairing is that of a
Banach space with its dual. Here the time set is any linear order with a first element, the
integrand is a simple process and the pairings are any continuous bilinear maps.

## Main statements

* `TauCeti.SimpleProcess.integral_bilin_integral_eq`: the adjunction formula above.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5.a (the dual transform and Proposition 3.5.5), for the discrete case.
-/

public section

open MeasureTheory
open scoped ENNReal TauCeti.SimpleProcess

namespace TauCeti.SimpleProcess

variable {ι Ω E F G H I K : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup I] [NormedSpace ℝ I]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {B : E →L[ℝ] F →L[ℝ] G} {B' : E →L[ℝ] H →L[ℝ] I} {C : G →L[ℝ] H →L[ℝ] K} {C' : F →L[ℝ] I →L[ℝ] K}
  {X : ι → Ω → F} {Y : ι → Ω → H} {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- **The adjoint of the elementary integral.** Let `X` and `Y` be martingales which are in `L^p`
and `L^q` at time `t`, for Hölder conjugate exponents `p` and `q`. If the bilinear maps `B`, `B'`
and the pairings `C`, `C'` satisfy `C (B e x) y = C' x (B' e y)`, then
`E[C (V ●[B] X)_t Y_t] = E[C' X_t (V ●[B'] Y)_t]` for every simple process `V`. -/
theorem integral_bilin_integral_eq (V : SimpleProcess E 𝓕) (hX : Martingale X 𝓕 P)
    (hY : Martingale Y 𝓕 P) (h : ∀ e x y, C (B e x) y = C' x (B' e y)) {t : ι}
    (hXt : MemLp (X t) p P) (hYt : MemLp (Y t) q P) :
    ∫ ω, C ((V ●[B] X) t ω) (Y t ω) ∂P = ∫ ω, C' (X t ω) ((V ●[B'] Y) t ω) ∂P := by
  obtain ⟨c, hc⟩ := V.exists_norm_value_le
  have hv (r : ι × ι) : MemLp (V.value r) ∞ P := memLp_top_of_bound
    ((V.stronglyMeasurable_value r).mono (𝓕.le _)).aestronglyMeasurable c (ae_of_all _ (hc r))
  have hX' (s : ι) := hX.memLp_of_le (min_le_right s t) (ENNReal.HolderConjugate.one_le p q) hXt
  have hY' (s : ι) := hY.memLp_of_le (min_le_right s t) (ENNReal.HolderConjugate.one_le q p) hYt
  have hΔX (r : ι × ι) : MemLp (fun ω ↦ X (min r.2 t) ω - X (min r.1 t) ω) p P :=
    (hX' r.2).sub (hX' r.1)
  have hΔY (r : ι × ι) : MemLp (fun ω ↦ Y (min r.2 t) ω - Y (min r.1 t) ω) q P :=
    (hY' r.2).sub (hY' r.1)
  simp only [integral_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
  rw [integral_finsetSum _ fun r _ ↦ memLp_one_iff_integrable.1
      (C.memLp_of_bilin 1 (B.memLp_of_bilin p (hv r) (hΔX r)) hYt),
    integral_finsetSum _ fun r _ ↦ memLp_one_iff_integrable.1
      (C'.memLp_of_bilin 1 hXt (B'.memLp_of_bilin q (hv r) (hΔY r)))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr₁₂ := V.le_of_mem_support_value r hr
  rcases le_total r.1 t with hr₁ | hr₁
  · have hab := min_le_min_right t hr₁₂
    have hv' : AEStronglyMeasurable[𝓕 (min r.1 t)] (V.value r) P :=
      ((min_eq_left hr₁).symm ▸ V.stronglyMeasurable_value r).aestronglyMeasurable
    -- Both sides are the expectation of the pairing of the increments over the same interval.
    have h₁ := hX.integral_trilin_sub_eq_sub_sub hY (.compL ℝ F G (H →L[ℝ] K) C ∘L B) hab
      (min_le_right _ _) (hX' r.2) hYt hv' (ae_of_all _ (hc r))
    have h₂ := hY.integral_trilin_sub_eq_sub_sub hX (.compL ℝ H I (F →L[ℝ] K) C'.flip ∘L B') hab
      (min_le_right _ _) (hY' r.2) hXt hv' (ae_of_all _ (hc r))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply] at h₁ h₂
    rw [h₁, h₂]
    simp only [h]
  · simp [min_eq_right hr₁, min_eq_right (hr₁.trans hr₁₂)]

end TauCeti.SimpleProcess
