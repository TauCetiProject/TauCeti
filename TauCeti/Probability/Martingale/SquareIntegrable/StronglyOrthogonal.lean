/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct
public import TauCeti.Probability.Martingale.StronglyOrthogonal
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Probability.Martingale.LpLimit

/-!
# Strong orthogonality is a closed condition in `ℳ²`

Two square-integrable martingales `X` and `Y` with values in a real Hilbert space are strongly
orthogonal (`TauCeti.IsStronglyOrthogonal`) when `⟪X, Y⟫` is a martingale. For a fixed `X`, this
condition on `Y` is preserved by limits and by sums of series in `ℳ²`: at each time, the map
`Y ↦ ⟪X_t, Y_t⟫` is continuous from `ℳ²` to `L¹` by Hölder's inequality, and limits in `L¹` of
martingales are martingales.

## Main statements

* `TauCeti.SquareIntegrable.isClosed_setOf_isStronglyOrthogonal`: the `Z ∈ ℳ²` which are strongly
  orthogonal to `X` form a closed set.
* `TauCeti.SquareIntegrable.isStronglyOrthogonal_of_hasSum`: if `X` is strongly orthogonal to every
  term of a convergent series `w = ∑ k, Z k` in `ℳ²`, then it is strongly orthogonal to `w`.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology RealInnerProductSpace

namespace TauCeti.SquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [SigmaFiniteFiltration P 𝓕] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The elements `Z` of `ℳ²` which are strongly orthogonal to `X` form a closed set. -/
theorem isClosed_setOf_isStronglyOrthogonal (X : SquareIntegrable E P 𝓕) :
    IsClosed {Z : SquareIntegrable E P 𝓕 | IsStronglyOrthogonal X Z 𝓕 P} := by
  simp only [isStronglyOrthogonal_iff]
  refine IsSeqClosed.isClosed fun Z w hZ hw ↦ martingale_of_tendsto_eLpNorm_one hZ
    (fun t ↦ (X.isSquareIntegrable.martingale.stronglyAdapted t).inner
      (w.isSquareIntegrable.martingale.stronglyAdapted t)) fun t ↦ ?_
  -- By Hölder's inequality `E|⟪X_t, Z_t - w_t⟫|` is at most a multiple of `‖X_t‖₂ ‖Z - w‖`.
  have hlim : Tendsto (fun n ↦ ‖innerSL ℝ (E := E)‖ₑ * eLpNorm (X t) 2 P * ‖Z n - w‖ₑ) atTop
      (𝓝 0) := by
    have h : Tendsto (fun n ↦ ‖Z n - w‖ₑ) atTop (𝓝 0) := by
      simpa using (tendsto_sub_nhds_zero_iff.2 hw).eNorm
    simpa using ENNReal.Tendsto.const_mul h
      (.inr (ENNReal.mul_ne_top eNorm_ne_top (X.isSquareIntegrable.memLp_two t).eLpNorm_lt_top.ne))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun n ↦ ?_
  have hae : (fun ω ↦ ⟪X t ω, Z n t ω⟫) - (fun ω ↦ ⟪X t ω, w t ω⟫) =ᵐ[P]
      fun ω ↦ innerSL ℝ (X t ω) ((Z n - w : SquareIntegrable E P 𝓕) t ω) := by
    filter_upwards [(coeFn_sub (Z n) w).ae_eq_eval t] with ω hω
    rw [hω, innerSL_apply_apply]
    simp [inner_sub_right]
  refine (eLpNorm_congr_ae hae).trans_le <| (eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (p := 2)
    (q := 2) (innerSL ℝ) (X.isSquareIntegrable.memLp_two t).aestronglyMeasurable
    ((Z n - w).isSquareIntegrable.memLp_two t).aestronglyMeasurable).trans ?_
  gcongr
  exact eLpNorm_apply_le _ t

/-- If `X` is strongly orthogonal to every term of a convergent series `w = ∑ k, Z k` in `ℳ²`, then
it is strongly orthogonal to `w`. -/
theorem isStronglyOrthogonal_of_hasSum {κ : Type*} (X : SquareIntegrable E P 𝓕)
    {Z : κ → SquareIntegrable E P 𝓕} {w : SquareIntegrable E P 𝓕} (hw : HasSum Z w)
    (hZ : ∀ k, IsStronglyOrthogonal X (Z k) 𝓕 P) : IsStronglyOrthogonal X w 𝓕 P := by
  classical
  have hadp (Y : SquareIntegrable E P 𝓕) := Y.isSquareIntegrable.martingale.stronglyAdapted
  refine X.isClosed_setOf_isStronglyOrthogonal.mem_of_tendsto hw (.of_forall fun s ↦ ?_)
  rw [mem_ofPred_eq]
  induction s using Finset.induction_on with
  | empty =>
    exact IsStronglyOrthogonal.zero_right.congr (hadp X) (hadp _) (fun _ ↦ .rfl)
      fun t ↦ ((coeFn_zero (E := E) (P := P) (𝓕 := 𝓕)).ae_eq_eval t).symm
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact ((hZ k).add_right ih).congr (hadp X) (hadp _) (fun _ ↦ .rfl)
      fun t ↦ ((coeFn_add (Z k) (∑ k ∈ s, Z k)).ae_eq_eval t).symm

end TauCeti.SquareIntegrable
