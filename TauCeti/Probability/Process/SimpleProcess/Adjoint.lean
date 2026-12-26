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

/-!
# The adjoint of the elementary integral

Let `X` and `Y` be two martingales and let `V` be a simple process. In an expectation
`E[C (V ●[B] X)_t Y_t]`, where `C` is a continuous bilinear pairing, the elementary integral can be
moved from `X` to `Y`: if `C (B e x) y = C' x (B' e y)` for all `e`, `x` and `y`, then

`E[C (V ●[B] X)_t Y_t] = E[C' X_t (V ●[B'] Y)_t]`.

For Hilbert-valued martingales and the inner products, `B' e` is the adjoint of `B e`. The reason is
that both sides are sums over the intervals of `V`, and that only the increments of `X` and `Y` over
the same interval contribute to the expectation.

## Main statements

* `TauCeti.SimpleProcess.integral_bilin_integral_eq`: the adjunction formula above.
-/

public section

open MeasureTheory
open scoped ENNReal TauCeti.SimpleProcess

namespace TauCeti.SimpleProcess

variable {ι Ω E F G H I K : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup I] [NormedSpace ℝ I]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {B : E →L[ℝ] F →L[ℝ] G} {B' : E →L[ℝ] H →L[ℝ] I} {C : G →L[ℝ] H →L[ℝ] K} {C' : F →L[ℝ] I →L[ℝ] K}
  {X : ι → Ω → F} {Y : ι → Ω → H} {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- Let `a ≤ b ≤ t`, and let `v` be a bounded height known at time `a`. In the expectation of
`C (B v (X b - X a)) (Y t)`, the value `Y t` can be replaced by the increment `Y b - Y a`. -/
private theorem integral_bilin_height_sub_eq (hX : Martingale X 𝓕 P) (hY : Martingale Y 𝓕 P)
    (h : ∀ e x y, C (B e x) y = C' x (B' e y)) {a b t : ι} (hab : a ≤ b) (hbt : b ≤ t)
    (hXt : MemLp (X t) p P) (hYt : MemLp (Y t) q P) {v : Ω → E} (hv : StronglyMeasurable[𝓕 a] v)
    {c : ℝ} (hc : ∀ ω, ‖v ω‖ ≤ c) :
    ∫ ω, C (B (v ω) (X b ω - X a ω)) (Y t ω) ∂P =
      ∫ ω, C (B (v ω) (X b ω - X a ω)) (Y b ω - Y a ω) ∂P := by
  have hp := ENNReal.HolderConjugate.one_le p q
  have hq := ENNReal.HolderConjugate.one_le q p
  have hXb := hX.memLp_of_le hbt hp hXt
  have hYb := hY.memLp_of_le hbt hq hYt
  have hYa := hY.memLp_of_le hab hq hYb
  have hΔ : MemLp (fun ω ↦ B (v ω) (X b ω - X a ω)) p P :=
    B.memLp_of_bilin p (memLp_top_of_bound (hv.mono (𝓕.le a)).aestronglyMeasurable c
      (ae_of_all _ hc)) (hXb.sub (hX.memLp_of_le hab hp hXb))
  have hint {Z : Ω → H} (hZ : MemLp Z q P) :
      Integrable (fun ω ↦ C (B (v ω) (X b ω - X a ω)) (Z ω)) P :=
    memLp_one_iff_integrable.1 (C.memLp_of_bilin 1 hΔ hZ)
  -- `E[C (B v (X b - X a)) (Y t - Y b)] = 0`: the left factor is known at time `b`.
  have h₁ : ∫ ω, C (B (v ω) (X b ω - X a ω)) (Y t ω - Y b ω) ∂P = 0 :=
    hY.integral_bilin_sub_eq_zero C hbt (B.continuous₂.comp_stronglyMeasurable
      ((hv.mono (𝓕.mono hab)).prodMk ((hX.stronglyMeasurable b).sub
        ((hX.stronglyMeasurable a).mono (𝓕.mono hab))))).aestronglyMeasurable
  -- `E[C (B v (X b - X a)) (Y a)] = E[C' (X b - X a) (B' v (Y a))] = 0`: `v` and `Y a` are known at
  -- time `a`.
  have h₂ : ∫ ω, C (B (v ω) (X b ω - X a ω)) (Y a ω) ∂P = 0 := by
    simpa only [h, ContinuousLinearMap.flip_apply, Function.uncurry_apply_pair] using
      hX.integral_bilin_sub_eq_zero C'.flip hab (B'.continuous₂.comp_stronglyMeasurable
        (hv.prodMk (hY.stronglyMeasurable a))).aestronglyMeasurable
  have h₃ := integral_sub (hint hYt) (hint hYb)
  have h₄ := integral_sub (hint hYb) (hint hYa)
  simp only [← map_sub] at h₃ h₄
  rw [h₄, h₂, sub_zero, ← sub_eq_zero, ← h₃, h₁]

variable [OrderBot ι]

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
    have hv' : StronglyMeasurable[𝓕 (min r.1 t)] (V.value r) :=
      (min_eq_left hr₁).symm ▸ V.stronglyMeasurable_value r
    -- Both sides are the expectation of the pairing of the increments over the same interval.
    have h₁ := integral_bilin_height_sub_eq hX hY h hab (min_le_right _ _) hXt hYt hv' (hc r)
    have h₂ := integral_bilin_height_sub_eq (C := C'.flip) (C' := C.flip) hY hX
      (fun e y x ↦ (h e x y).symm) hab (min_le_right _ _) hYt hXt hv' (hc r)
    simp only [ContinuousLinearMap.flip_apply] at h₂
    rw [h₁, h₂]
    simp only [h]
  · simp [min_eq_right hr₁, min_eq_right (hr₁.trans hr₁₂)]

end TauCeti.SimpleProcess
