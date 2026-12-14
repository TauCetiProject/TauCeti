/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Martingale.Transform.Cotlar
import TauCeti.Probability.Martingale.Transform.WeakOne

/-!
# Weak `L¹` bounds for maximal truncations of martingale transforms

Let `f` be a martingale indexed by `ℕ` with values in a real Banach space `E`, on a filtration
with σ-finite levels, and let `z : Ω → E →L[ℝ] Y` and `v : ℕ → Ω → E →L[ℝ] Y` be adapted
operator-valued coefficient fields: every evaluation `ω ↦ z ω x` is strongly measurable at time
`0` and every evaluation `ω ↦ v (k + 1) ω x` at time `k + 1`. This covers predictable coefficients,
measurable at time `k`. The truncations of the transform of `f` at times `j ≤ n` are

`Tⱼ f = z (f 0) + ∑_{k < j} v (k + 1) (f (k + 1) - f k)`,

and the maximal truncation is `T★ f = sup_{j ≤ n} ‖Tⱼ f‖`. This file bounds `T★` from `L¹` to weak
`L¹` in terms of a weak-type bound for the terminal transform `Tₙ`:

* `MeasureTheory.Martingale.eLorentzNorm_iSup_transform_le_of_weak_one`: if
  `‖Tₙ g‖_{1, ∞} ≤ K ‖g n‖₁` for `g = f` and for every martingale `g` on the same filtration
  with `g 0 = 0`, then `‖T★ f‖_{1, ∞} ≤ 48 K ‖f n‖₁`.
* `MeasureTheory.Martingale.eLorentzNorm_iSup_transform_le`: if `‖v (k + 1)‖ ≤ L` almost everywhere
  for `k < n` and, for some `1 ≤ q`, `‖Tₙ g‖_{q, ∞} ≤ K ‖g n‖_q` for every martingale `g` on the
  same filtration with `g n ∈ Lᵠ`, then `‖T★ f‖_{1, ∞} ≤ 48 (18 K + 8 L) ‖f n‖₁`. When the
  coefficients are normalized so that `L ≤ 2 ^ (1 / q) K ≤ 2 K`, the constant is at most
  `1632 K`.

## Implementation notes

The first bound is Cotlar's inequality in its weak-type form,
`TauCeti.eLorentzNorm_iSup_eNorm_le_mul_eLpNorm_of_localized_weak_bound`, for the truncations
`T_{min j n} f`, which are strongly measurable at time `j` since the coefficients are adapted.
Its localized hypothesis is the weak `(1, 1)` bound applied to the martingale
`1_A (f (min k n) - f (min k j))` started at time `j` on a set `A` of level `j`
(`TauCeti.MartingaleOnCover.indicator_sub_min`): the terminal transform of this martingale is
`1_A (Tₙ f - Tⱼ f)` and its terminal value is `1_A (f n - f j)`, where `f j = E_j (f n)`. This
martingale vanishes at time `0`, so the terminal bound is only needed at `f` and at martingales
starting at `0`. These are the processes that remain flat before the initial time when the
window is placed in a filtration indexed by `ℤ`. The second bound combines the first with the
weak `(1, 1)` bound of `MeasureTheory.Martingale.eLorentzNorm_transform_le`, obtained from the
weak `(q, q)` bound by Gundy's decomposition.

Adaptedness is stated with everywhere strongly measurable evaluations. Evaluations that are
only almost everywhere strongly measurable at time `j`, with exceptional sets depending on the
vector, are not known here to give truncations almost everywhere strongly measurable at time `j`:
the composition lemma `MeasureTheory.AEStronglyMeasurable.clm_apply_of_forall` concerns the
σ-algebra of the measure itself.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer (2016), Section 3.5.c, pp. 229–238.
-/

public section

open Finset MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Martingale

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Ω → E →L[ℝ] Y} {v : ℕ → Ω → E →L[ℝ] Y} {n : ℕ}

/-- The truncation at time `j` of the transform of a process `g` by the initial coefficient `z`
and the coefficients `v`: `z (g 0) + ∑_{k < j} v (k + 1) (g (k + 1) - g k)`. -/
private def truncation (z : Ω → E →L[ℝ] Y) (v : ℕ → Ω → E →L[ℝ] Y) (g : ℕ → Ω → E) (j : ℕ)
    (ω : Ω) : Y :=
  z ω (g 0 ω) + ∑ k ∈ range j, v (k + 1) ω (g (k + 1) ω - g k ω)

private theorem truncation_def (g : ℕ → Ω → E) (j : ℕ) :
    truncation z v g j = fun ω ↦ z ω (g 0 ω) + ∑ k ∈ range j, v (k + 1) ω (g (k + 1) ω - g k ω) :=
  rfl

/-- The supremum over all times of the truncations frozen after time `n` is the supremum over the
times up to `n`. -/
private theorem iSup_eNorm_truncation_min (g : ℕ → Ω → E) (ω : Ω) :
    ⨆ j, ‖truncation z v g (min j n) ω‖ₑ = ⨆ j ≤ n, ‖truncation z v g j ω‖ₑ :=
  le_antisymm (iSup_le fun j ↦ le_iSup₂_of_le (min j n) (min_le_right j n) le_rfl)
    (iSup₂_le fun j hj ↦ le_iSup_of_le j (by rw [min_eq_left hj]))

/-- For adapted coefficients, the truncation at time `j` of the transform of an adapted
process, frozen after time `n`, is strongly measurable at time `j`. -/
private theorem stronglyMeasurable_truncation_min {g : ℕ → Ω → E} (hg : StronglyAdapted ℱ g)
    (hz : ∀ x, StronglyMeasurable[ℱ 0] fun ω ↦ z ω x)
    (hv : ∀ k < n, ∀ x, StronglyMeasurable[ℱ (k + 1)] fun ω ↦ v (k + 1) ω x) (j : ℕ) :
    StronglyMeasurable[ℱ j] (truncation z v g (min j n)) := by
  -- Evaluation of an operator field at a vector, both strongly measurable at time `j`.
  have key {u : Ω → E} {A : Ω → E →L[ℝ] Y} (hu : StronglyMeasurable[ℱ j] u)
      (hA : ∀ x, StronglyMeasurable[ℱ j] fun ω ↦ A ω x) :
      StronglyMeasurable[ℱ j] fun ω ↦ A ω (u ω) := by
    let := ℱ j
    exact hu.clm_apply_of_forall hA
  refine (key ((hg 0).mono (ℱ.mono j.zero_le)) fun x ↦ (hz x).mono (ℱ.mono j.zero_le)).add ?_
  refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
  have hk : k < min j n := mem_range.1 hk
  have hkj : k + 1 ≤ j := (lt_min_iff.1 hk).1
  exact key (((hg (k + 1)).mono (ℱ.mono hkj)).sub ((hg k).mono (ℱ.mono (by omega))))
    fun x ↦ (hv k (lt_min_iff.1 hk).2 x).mono (ℱ.mono hkj)

/-- The transform up to time `n` of `g` started at time `j ≤ n` on `A`, that is of
`1_A (g (min k n) - g (min k j))`, is `1_A` times the difference of the truncations of the
transform of `g` at times `n` and `j`. -/
private theorem truncation_indicator_sub_min (g : ℕ → Ω → E) {j : ℕ} (hjn : j ≤ n) (A : Set Ω) :
    truncation z v (fun k ↦ A.indicator (g (min k n) - g (min k j))) n =
      A.indicator (truncation z v g n - truncation z v g j) := by
  funext ω
  by_cases hω : ω ∈ A
  · -- Before time `j` the started process does not move; from time `j` on it moves like `g`.
    have h₁ : ∀ k ∈ range j, v (k + 1) ω ((g (min (k + 1) n) ω - g (min (k + 1) j) ω) -
        (g (min k n) ω - g (min k j) ω)) = 0 := fun k hk ↦ by
      have hk := mem_range.1 hk
      rw [min_eq_left (by omega : k + 1 ≤ n), min_eq_left (by omega : k ≤ n),
        min_eq_left (by omega : k + 1 ≤ j), min_eq_left hk.le]
      simp
    have h₂ : ∀ k ∈ Ico j n, v (k + 1) ω ((g (min (k + 1) n) ω - g (min (k + 1) j) ω) -
        (g (min k n) ω - g (min k j) ω)) = v (k + 1) ω (g (k + 1) ω - g k ω) := fun k hk ↦ by
      obtain ⟨hjk, hkn⟩ := mem_Ico.1 hk
      rw [min_eq_left (by omega : k + 1 ≤ n), min_eq_left hkn.le,
        min_eq_right (by omega : j ≤ k + 1), min_eq_right hjk, sub_sub_sub_cancel_right]
    simp only [truncation, Set.indicator_of_mem hω, Pi.sub_apply]
    rw [← sum_range_add_sum_Ico _ hjn, ← sum_range_add_sum_Ico _ hjn, sum_eq_zero h₁,
      sum_congr rfl h₂]
    simp
  · simp [truncation, Set.indicator_of_notMem hω]

variable [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]

/-- The localized weak bound for the truncations: a weak `(1, 1)` bound for the transform at time
`n` of martingales starting at `0` controls, on every set `A` of level `j`, the weak `L¹` norm of
`1_A (Tₙ f - T_{min j n} f)` by `K ∫_A ‖f n - E_j (f n)‖`. -/
private theorem eLorentzNorm_indicator_truncation_sub_le {f : ℕ → Ω → E}
    (hf : Martingale f ℱ μ) {K : ℝ≥0}
    (hK : ∀ g : ℕ → Ω → E, Martingale g ℱ μ → g 0 = 0 →
      eLorentzNorm (truncation z v g n) 1 ∞ μ ≤ K * eLpNorm (g n) 1 μ)
    (j : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ j] A) :
    eLorentzNorm (A.indicator fun ω ↦ truncation z v f n ω - truncation z v f (min j n) ω)
      1 ∞ μ ≤ K * ∫⁻ ω in A, ‖f n ω - μ[f n | ℱ j] ω‖ₑ ∂μ := by
  rcases le_total n j with hnj | hjn
  · have h0 : (A.indicator fun ω ↦ truncation z v f n ω - truncation z v f (min j n) ω) = 0 := by
      funext ω
      simp [min_eq_right hnj]
    rw [h0, eLorentzNorm_zero]
    exact zero_le
  rw [min_eq_left hjn]
  -- Test the weak bound on `f` started at time `j` on `A` and stopped at time `n`.
  set g : ℕ → Ω → E := fun k ↦ A.indicator (f (min k n) - f (min k j))
  have hg : Martingale g ℱ μ :=
    (martingaleOnCover_iff fun k ↦ ((hf.integrable _).sub (hf.integrable _)).indicator
      (ℱ.le j _ hA)).1 (hf.martingaleOnCover.indicator_sub_min hjn hA)
  have h := hK g hg (by simp [g])
  rw [truncation_indicator_sub_min f hjn A] at h
  refine h.trans (mul_le_mul_right (le_of_eq ?_) _)
  -- The terminal value of the test is `1_A (f n - f j)`, and `f j = E_j (f n)`.
  have hint := ((hf.integrable n).sub (hf.integrable j)).indicator (ℱ.le j _ hA)
  simp only [g, min_self, min_eq_right hjn]
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← lintegral_indicator (ℱ.le j _ hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.condExp_ae_eq hjn] with ω hω
  by_cases hωA : ω ∈ A <;> simp [hωA, hω]

/-- **Weak type `(1, 1)` of the maximal truncation of a martingale transform.** Let `f` be a
martingale indexed by `ℕ` with values in a real Banach space, on a filtration with σ-finite
levels, and let the coefficients be adapted: every evaluation `ω ↦ z ω x` is strongly
measurable at time `0` and every evaluation `ω ↦ v (k + 1) ω x`, `k < n`, at time `k + 1`. If the
transform at time `n`,

`Tₙ g = z (g 0) + ∑_{k < n} v (k + 1) (g (k + 1) - g k)`,

satisfies `‖Tₙ g‖_{1, ∞} ≤ K ‖g n‖₁` for `g = f` and for every martingale `g` on the same
filtration with `g 0 = 0`, then the maximal truncation `T★ f = sup_{j ≤ n} ‖Tⱼ f‖` satisfies
`‖T★ f‖_{1, ∞} ≤ 48 K ‖f n‖₁`. -/
theorem eLorentzNorm_iSup_transform_le_of_weak_one {f : ℕ → Ω → E} (hf : Martingale f ℱ μ)
    (hz : ∀ x, StronglyMeasurable[ℱ 0] fun ω ↦ z ω x)
    (hv : ∀ k < n, ∀ x, StronglyMeasurable[ℱ (k + 1)] fun ω ↦ v (k + 1) ω x) {K : ℝ≥0}
    (hKf : eLorentzNorm (fun ω ↦ z ω (f 0 ω) + ∑ k ∈ range n, v (k + 1) ω (f (k + 1) ω - f k ω))
        1 ∞ μ ≤ K * eLpNorm (f n) 1 μ)
    (hK : ∀ g : ℕ → Ω → E, Martingale g ℱ μ → g 0 = 0 →
      eLorentzNorm (fun ω ↦ z ω (g 0 ω) + ∑ k ∈ range n, v (k + 1) ω (g (k + 1) ω - g k ω))
        1 ∞ μ ≤ K * eLpNorm (g n) 1 μ) :
    eLorentzNorm
        (fun ω ↦ ⨆ j ≤ n, ‖z ω (f 0 ω) + ∑ k ∈ range j, v (k + 1) ω (f (k + 1) ω - f k ω)‖ₑ)
        1 ∞ μ ≤ 48 * K * eLpNorm (f n) 1 μ := by
  simp only [← truncation_def] at hKf hK
  have hT := stronglyMeasurable_truncation_min hf.stronglyAdapted hz hv
  have h := eLorentzNorm_iSup_eNorm_le_mul_eLpNorm_of_localized_weak_bound (F := ℱ)
    (G := truncation z v f n) (T := fun j ↦ truncation z v f (min j n))
    ((min_self n ▸ hT n).mono (ℱ.le n)).aestronglyMeasurable
    (fun j ↦ (hT j).aestronglyMeasurable) (f n) K hKf
    fun j A hA _ ↦ eLorentzNorm_indicator_truncation_sub_le hf hK j hA
  simp only [iSup_eNorm_truncation_min] at h
  simpa only [truncation] using h

/-- **Weak type `(1, 1)` of the maximal truncation from a weak `(q, q)` bound.** Let `f` be a
martingale indexed by `ℕ` with values in a real Banach space, on a filtration with σ-finite
levels, and let the coefficients be adapted: every evaluation `ω ↦ z ω x` is strongly
measurable at time `0` and every evaluation `ω ↦ v (k + 1) ω x`, `k < n`, at time `k + 1`. Suppose
that `‖v (k + 1)‖ ≤ L` almost everywhere for every `k < n` and that, for some `1 ≤ q`, the
transform at time `n`,

`Tₙ g = z (g 0) + ∑_{k < n} v (k + 1) (g (k + 1) - g k)`,

satisfies `‖Tₙ g‖_{q, ∞} ≤ K ‖g n‖_q` for every martingale `g` on the same filtration with
`g n ∈ Lᵠ`. Then the maximal truncation `T★ f = sup_{j ≤ n} ‖Tⱼ f‖` satisfies
`‖T★ f‖_{1, ∞} ≤ 48 (18 K + 8 L) ‖f n‖₁`. -/
theorem eLorentzNorm_iSup_transform_le {f : ℕ → Ω → E} (hf : Martingale f ℱ μ)
    (hz : ∀ x, StronglyMeasurable[ℱ 0] fun ω ↦ z ω x)
    (hv : ∀ k < n, ∀ x, StronglyMeasurable[ℱ (k + 1)] fun ω ↦ v (k + 1) ω x) {L : ℝ≥0}
    (hvL : ∀ k < n, ∀ᵐ ω ∂μ, ‖v (k + 1) ω‖ ≤ L) {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ g : ℕ → Ω → E, Martingale g ℱ μ → MemLp (g n) (ENNReal.ofReal q) μ →
      eLorentzNorm (fun ω ↦ z ω (g 0 ω) + ∑ k ∈ range n, v (k + 1) ω (g (k + 1) ω - g k ω))
        (ENNReal.ofReal q) ∞ μ ≤ K * eLpNorm (g n) (ENNReal.ofReal q) μ) :
    eLorentzNorm
        (fun ω ↦ ⨆ j ≤ n, ‖z ω (f 0 ω) + ∑ k ∈ range j, v (k + 1) ω (f (k + 1) ω - f k ω)‖ₑ)
        1 ∞ μ ≤ 48 * (18 * K + 8 * L) * eLpNorm (f n) 1 μ := by
  -- The weak `(1, 1)` bound from Gundy's decomposition, for every martingale on the filtration.
  have hT (g : ℕ → Ω → E) (hg : Martingale g ℱ μ) :
      eLorentzNorm (fun ω ↦ z ω (g 0 ω) + ∑ k ∈ range n, v (k + 1) ω (g (k + 1) ω - g k ω))
        1 ∞ μ ≤ ↑(18 * K + 8 * L) * eLpNorm (g n) 1 μ := by
    push_cast
    exact eLorentzNorm_transform_le hg (hg.stronglyAdapted 0)
      (fun x ↦ ((hz x).mono (ℱ.le 0)).aestronglyMeasurable)
      (fun k hk x ↦ ((hv k hk x).mono (ℱ.le (k + 1))).aestronglyMeasurable)
      (fun k hk x ↦ (hvL k hk).mono fun ω hω ↦ (ContinuousLinearMap.le_opENorm _ _).trans
        (by gcongr; exact eNorm_le_coe.2 hω))
      hq fun g hg _ ↦ hK g hg
  have h := eLorentzNorm_iSup_transform_le_of_weak_one hf hz hv (hT f hf) fun g hg _ ↦ hT g hg
  push_cast at h
  exact h

end MeasureTheory.Martingale
