/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1ContinuousOn
public import TauCeti.NumericalAnalysis.ConservationLaws.ConservativeScheme
public import TauCeti.NumericalAnalysis.ConservationLaws.Grid.CellAverage
import TauCeti.Algebra.Order.Floor.Semiring
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.NumericalAnalysis.ConservationLaws.Compactness
import TauCeti.NumericalAnalysis.ConservationLaws.DiscreteEstimates
import TauCeti.NumericalAnalysis.ConservationLaws.MonotoneScheme

/-!
# Compactness of the approximations of a monotone scheme

A conservative scheme with mesh ratio `μ = Δt / Δx`, started from the cell averages of `u₀`, gives
for each mesh width `Δx` the approximation whose value at time `t` is the piecewise constant
reconstruction of the grid function after `⌊t / (μ Δx)⌋₊` steps. If the update is monotone on the
grid functions with values in `[m, M]`, and `u₀` has values in `[m, M]` and finite variation, these
approximations are Lipschitz in time in `L¹(ℝ)` up to an error of the order of the time step, and
a sequence of them with `Δx → 0` has a subsequence that converges in `L¹(K)` uniformly on `[0, T]`,
for every compact `K`.

## Main results

* `TauCeti.tsum_eNorm_iterate_conservativeUpdate_sub_le`: the `ℓ¹` distance of two time levels of
  a monotone scheme is at most `|μ| L (p + q + 1)` times the number of steps between them times
  the variation of the data.
* `TauCeti.lintegral_finiteVolumeReconstruction_iterate_sub_le`,
  `TauCeti.lintegral_finiteVolumeReconstruction_iterate_cellAverage_sub_le`: the approximations are
  Lipschitz in time in `L¹(ℝ)`, up to one time step, with the variation of the grid function or of
  `u₀` in the constant.
* `TauCeti.exists_subseq_tendsto_iSup_lintegral_of_monotoneOn_conservativeUpdate`: compactness of
  the approximations in `C([0, T]; L¹_loc(ℝ))`.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015, Theorem 3.8, p. 109, and Theorem 3.9, p. 111.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {p q : ℕ} {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ m M : ℝ}

/-- **Time levels of a monotone scheme.** Suppose that the conservative update is monotone on the
grid functions with values in `[m, M]`, and that its flux is `L`-Lipschitz on the stencil values in
`[m, M]` for the sup norm. Then the time levels `n₁` and `n₂` of data `v` with values in `[m, M]`
differ in `ℓ¹` by at most `|n₁ - n₂| |μ| L (p + q + 1)` times the variation of `v`. -/
theorem tsum_eNorm_iterate_conservativeUpdate_sub_le {L : ℝ≥0}
    (hF : LipschitzOnWith L F (univ.pi fun _ ↦ Icc m M))
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) {v : ℤ → ℝ}
    (hv : ∀ j, v j ∈ Icc m M) (n₁ n₂ : ℕ) :
    ∑' j, ‖(conservativeUpdate p q F μ)^[n₁] v j - (conservativeUpdate p q F μ)^[n₂] v j‖ₑ ≤
      ENNReal.ofReal (|(n₁ : ℝ) - n₂| * (|μ| * L * (p + q + 1))) * gridTV v := by
  wlog h : n₂ ≤ n₁ generalizing n₁ n₂
  · simpa only [abs_sub_comm, eNorm_sub_rev] using this n₂ n₁ (le_of_not_ge h)
  induction n₁, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : (0 : ℝ) ≤ n - n₂ := sub_nonneg.2 (Nat.cast_le.2 hn)
    have hC : 0 ≤ |μ| * L * (p + q + 1) := by positivity
    calc _ ≤ ∑' j, (‖(conservativeUpdate p q F μ)^[n + 1] v j -
              (conservativeUpdate p q F μ)^[n] v j‖ₑ +
            ‖(conservativeUpdate p q F μ)^[n] v j - (conservativeUpdate p q F μ)^[n₂] v j‖ₑ) :=
          tsum_le_tsum fun j ↦ eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
      _ ≤ ENNReal.ofReal (|μ| * L * (p + q + 1)) * gridTV v +
            ENNReal.ofReal (|(n : ℝ) - n₂| * (|μ| * L * (p + q + 1))) * gridTV v := by
          rw [tsum_add]
          exact add_le_add (iterate_conservativeUpdate_bounds hF hmono hv n).2.2 ih
      _ = _ := by
          have h1 : |((n + 1 : ℕ) : ℝ) - n₂| = n - n₂ + 1 := by
            rw [abs_of_nonneg (by push_cast; linarith)]
            push_cast
            ring
          rw [← add_mul, ← ENNReal.ofReal_add hC (by positivity), abs_of_nonneg hn', h1]
          congr 2
          ring

/-- **Lipschitz continuity in time, up to one time step.** Suppose that the conservative update is
monotone on the grid functions with values in `[m, M]`, and that its flux is `L`-Lipschitz on the
stencil values in `[m, M]` for the sup norm. For data `v` with values in `[m, M]`, the
reconstructions of the grid functions at the times `t` and `s`, that is, after `⌊t / (μ Δx)⌋₊` and
`⌊s / (μ Δx)⌋₊` steps, differ in `L¹(ℝ)` by at most `L (p + q + 1) (|t - s| + |μ Δx|)` times the
variation of `v`. -/
theorem lintegral_finiteVolumeReconstruction_iterate_sub_le {L : ℝ≥0}
    (hF : LipschitzOnWith L F (univ.pi fun _ ↦ Icc m M))
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) {v : ℤ → ℝ}
    (hv : ∀ j, v j ∈ Icc m M) (Δx t s : ℝ) :
    ∫⁻ x, ‖finiteVolumeReconstruction Δx ((conservativeUpdate p q F μ)^[⌊t / (μ * Δx)⌋₊] v) x -
        finiteVolumeReconstruction Δx ((conservativeUpdate p q F μ)^[⌊s / (μ * Δx)⌋₊] v) x‖ₑ ≤
      ENNReal.ofReal (L * (p + q + 1) * (|t - s| + |μ * Δx|)) * gridTV v := by
  rcases eq_or_ne (μ * Δx) 0 with h0 | h0
  · simp [h0]
  have hΔx := right_ne_zero_of_mul h0
  have hsub := lintegral_finiteVolumeReconstruction hΔx fun j ↦
    ‖(conservativeUpdate p q F μ)^[⌊t / (μ * Δx)⌋₊] v j -
      (conservativeUpdate p q F μ)^[⌊s / (μ * Δx)⌋₊] v j‖ₑ
  simp only [finiteVolumeReconstruction_def] at hsub ⊢
  rw [hsub]
  refine (mul_le_mul_right
    (tsum_eNorm_iterate_conservativeUpdate_sub_le hF hmono hv _ _) _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg Δx)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h := mul_le_mul_of_nonneg_right
    (Nat.abs_floor_sub_floor_lt (t / (μ * Δx)) (s / (μ * Δx))).le (abs_nonneg (μ * Δx))
  rw [add_mul, one_mul, ← sub_div, abs_div, div_mul_cancel₀ _ (abs_ne_zero.2 h0)] at h
  calc _ = L * (p + q + 1) *
        (|(⌊t / (μ * Δx)⌋₊ : ℝ) - ⌊s / (μ * Δx)⌋₊| * |μ * Δx|) := by rw [abs_mul μ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- The cell averages of a function with values almost everywhere in `[m, M]` lie in `[m, M]`. -/
private theorem cellAverage_mem_Icc {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume)
    (hmem : ∀ᵐ x, u₀ x ∈ Icc m M) {Δx : ℝ} (hΔx : Δx ≠ 0) (j : ℤ) :
    cellAverage Δx u₀ j ∈ Icc m M :=
  (convex_Icc m M).cellAverage_mem isClosed_Icc hΔx (hu₀.intervalIntegrable _ _)
    (ae_restrict_of_ae hmem)

/-- **Lipschitz continuity in time of the approximations.** For a scheme as in
`TauCeti.lintegral_finiteVolumeReconstruction_iterate_sub_le` started from the cell averages of a
locally integrable `u₀` with values almost everywhere in `[m, M]`, the approximations at the times
`t` and `s` differ in `L¹(ℝ)` by at most `L (p + q + 1) (|t - s| + |μ Δx|)` times the essential
variation of `u₀`. -/
theorem lintegral_finiteVolumeReconstruction_iterate_cellAverage_sub_le {L : ℝ≥0}
    (hF : LipschitzOnWith L F (univ.pi fun _ ↦ Icc m M))
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) {u₀ : ℝ → ℝ}
    (hu₀ : LocallyIntegrable u₀ volume) (hmem : ∀ᵐ x, u₀ x ∈ Icc m M) (Δx t s : ℝ) :
    ∫⁻ x, ‖finiteVolumeReconstruction Δx
          ((conservativeUpdate p q F μ)^[⌊t / (μ * Δx)⌋₊] (cellAverage Δx u₀)) x -
        finiteVolumeReconstruction Δx
          ((conservativeUpdate p q F μ)^[⌊s / (μ * Δx)⌋₊] (cellAverage Δx u₀)) x‖ₑ ≤
      ENNReal.ofReal (L * (p + q + 1) * (|t - s| + |μ * Δx|)) * essVar u₀ := by
  rcases eq_or_ne Δx 0 with rfl | hΔx
  · simp
  exact (lintegral_finiteVolumeReconstruction_iterate_sub_le hF hmono
    (cellAverage_mem_Icc hu₀ hmem hΔx) Δx t s).trans
      (mul_le_mul_right (gridTV_cellAverage_le Δx hu₀) _)

/-- The numerical flux of a monotone conservative update may be taken Lipschitz: for `μ ≠ 0` it is,
and for `μ = 0` it does not matter. -/
private theorem exists_lipschitzOnWith_conservativeUpdate_eq
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) :
    ∃ (G : (Fin (p + q + 1) → ℝ) → ℝ) (L : ℝ≥0), LipschitzOnWith L G (univ.pi fun _ ↦ Icc m M) ∧
      conservativeUpdate p q F μ = conservativeUpdate p q G μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact ⟨fun _ ↦ 0, 0, (LipschitzWith.const 0).lipschitzOnWith, funext₂ fun v j ↦ by simp⟩
  · exact ⟨F, _, lipschitzOnWith_of_monotoneOn_conservativeUpdate hμ hmono, rfl⟩

/-- The approximations of a monotone scheme are bounded, and their variation is at most that of the
datum, uniformly in the mesh width. -/
private theorem approximation_bounds
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) {u₀ : ℝ → ℝ}
    (hu₀ : LocallyIntegrable u₀ volume) (hmem : ∀ᵐ x, u₀ x ∈ Icc m M) (Δx : ℝ) (n : ℕ) :
    (∀ j, |(conservativeUpdate p q F μ)^[n] (cellAverage Δx u₀) j| ≤ max |m| |M|) ∧
      essVar (finiteVolumeReconstruction Δx
        ((conservativeUpdate p q F μ)^[n] (cellAverage Δx u₀))) ≤ essVar u₀ := by
  rcases eq_or_ne Δx 0 with rfl | hΔx
  · -- For the mesh width `0` the averages are `0`, and the scheme does not change them.
    have havg : cellAverage 0 u₀ = fun _ ↦ 0 := funext fun j ↦ by simp [cellAverage_def]
    have hfix : (conservativeUpdate p q F μ)^[n] (fun _ ↦ 0) = fun _ ↦ 0 :=
      (Function.IsFixedPt.iterate (funext (conservativeUpdate_const p q F μ 0)) n).eq
    have hrec : finiteVolumeReconstruction 0 (fun _ : ℤ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext fun x ↦ finiteVolumeReconstruction_def _ _ _
    simp [havg, hfix, hrec, essVar, totalVariationOn_const]
  obtain ⟨G, L, hG, hFG⟩ := exists_lipschitzOnWith_conservativeUpdate_eq hmono
  rw [hFG] at hmono ⊢
  obtain ⟨h1, h2, -⟩ :=
    iterate_conservativeUpdate_bounds hG hmono (cellAverage_mem_Icc hu₀ hmem hΔx) n
  exact ⟨fun j ↦ abs_le_max_abs_abs (h1 j).1 (h1 j).2,
    (essVar_finiteVolumeReconstruction hΔx _).trans_le (h2.trans (gridTV_cellAverage_le Δx hu₀))⟩

/-- **Compactness of monotone schemes.** Suppose that the conservative update with mesh ratio `μ`
is monotone on the grid functions with values in `[m, M]`, and that `u₀` is measurable with values
almost everywhere in `[m, M]` and has finite variation. For mesh widths `Δx k → 0`, let the `k`-th
approximation at time `t` be the reconstruction of the grid function obtained from the cell
averages of `u₀` after `⌊t / (μ Δx k)⌋₊` steps. Then a subsequence converges in `L¹(K)` uniformly in
`t ∈ [0, T]`, for every compact `K`, to a limit `w` that is continuous on `[0, T]` in `L¹(ℝ)`:
`∫⁻ |w t - w s| → 0` as `t → s`.

No regularity of the flux is assumed, since the flux of a monotone conservative update with `μ ≠ 0`
is Lipschitz, and for `μ = 0` the update does nothing. -/
theorem exists_subseq_tendsto_iSup_lintegral_of_monotoneOn_conservativeUpdate
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (univ.pi fun _ ↦ Icc m M)) {u₀ : ℝ → ℝ}
    (hu₀ : AEStronglyMeasurable u₀ volume) (hmem : ∀ᵐ x, u₀ x ∈ Icc m M) (hTV : essVar u₀ ≠ ∞)
    {Δx : ℕ → ℝ} (hΔx : Tendsto Δx atTop (𝓝 0)) (T : ℝ) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ → ℝ), StrictMono φ ∧
      (∀ t, AEStronglyMeasurable (w t) volume) ∧ IsL1ContinuousOn w (Icc 0 T) ∧
      ∀ K : Set ℝ, IsCompact K → Tendsto (fun k ↦ ⨆ t ∈ Icc 0 T,
        ∫⁻ x in K, ‖finiteVolumeReconstruction (Δx (φ k))
          ((conservativeUpdate p q F μ)^[⌊t / (μ * Δx (φ k))⌋₊] (cellAverage (Δx (φ k)) u₀)) x -
            w t x‖ₑ) atTop (𝓝 0) := by
  obtain ⟨G, L, hG, hFG⟩ := exists_lipschitzOnWith_conservativeUpdate_eq hmono
  rw [hFG] at hmono ⊢
  have hloc : LocallyIntegrable u₀ volume := (memLp_top_of_bound hu₀ (max |m| |M|)
    (hmem.mono fun x hx ↦ abs_le_max_abs_abs hx.1 hx.2)).locallyIntegrable le_top
  have hb := approximation_bounds hmono hloc hmem
  set C : ℝ := L * (p + q + 1) * (essVar u₀).toReal
  refine exists_subseq_tendsto_iSup_lintegral
    (w := fun k t ↦ finiteVolumeReconstruction (Δx k)
      ((conservativeUpdate p q G μ)^[⌊t / (μ * Δx k)⌋₊] (cellAverage (Δx k) u₀))) (C := max |m| |M|)
    (V := (essVar u₀).toReal) (L := C) (ρ := fun k ↦ C * |μ * Δx k|)
    (fun k t ↦ (measurable_finiteVolumeReconstruction _ _).aestronglyMeasurable)
    (fun k t x ↦ ?_) (fun k t _ ↦ ?_) (fun k s _ t _ ↦ ?_) ?_
  · rw [finiteVolumeReconstruction_def]
    exact (hb (Δx k) _).1 _
  · rw [ENNReal.ofReal_toReal hTV]
    exact (hb (Δx k) _).2
  · refine (lintegral_finiteVolumeReconstruction_iterate_cellAverage_sub_le hG hmono hloc hmem
      (Δx k) t s).trans_eq ?_
    rw [← ENNReal.ofReal_toReal hTV, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · simpa using ((hΔx.const_mul μ).abs).const_mul C

end TauCeti
