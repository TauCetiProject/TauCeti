/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Martingale.Transform.Cotlar
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Weak `L¹` bounds for maximal truncations of martingale transforms on windows of `ℤ`

Let `ℱ` be a filtration indexed by `ℤ` with σ-finite levels, let `z : Ω → E →L[ℝ] Y` be the
coefficient field of the initial value and let `v k : Ω → E →L[ℝ] Y` be adapted coefficient
fields. A *finite test* on the window `[a, b]` is a martingale on a cover
(`TauCeti.MartingaleOnCover`) that is constant up to time `a` and from time `b` on. The
truncations of its transform are

`Tⱼ g = z (g a) + ∑_{a < k ≤ j} v k (g k - g (k - 1))`,

and its maximal truncation is `T★ g = sup_{j ≤ b} ‖Tⱼ g‖`.

**Theorem** (`TauCeti.MartingaleOnCover.eLorentzNorm_iSup_transform_le_of_weak_one`). Let `f` be
a martingale on a cover with `f b ∈ L¹`, and suppose that the orbits `ω ↦ z ω x` are strongly
measurable at time `a` and the orbits `ω ↦ v k ω x`, `a < k ≤ b`, at time `k`. If
`‖T_b f‖_{1, ∞} ≤ K ‖f b‖₁`, and `‖T_{b'} g‖_{1, ∞} ≤ K ‖g b'‖₁` for every finite test `g` on a
window `[a', b']` that vanishes up to time `a'` and has `g b' ∈ L¹`, then

`‖T★ f‖_{1, ∞} ≤ 48 K ‖f b‖₁`.

Both hypotheses hold when the terminal transform is of weak type `(1, 1)` with constant `K` on
all finite tests and `f` is itself a finite test on `[a, b]`: the initial term `z (g a')` of a test
vanishing up to time `a'` is zero. This is the estimate
`‖T★‖_{L¹ → L^{1,∞}} ≤ 48 ‖T‖_{L¹ → L^{1,∞}}` of Hytönen, van Neerven, Veraar and Weis. The
theorem `MeasureTheory.Martingale.eLorentzNorm_iSup_transform_le_of_weak_one` is the
corresponding statement for martingales indexed by `ℕ`.

## Implementation notes

The estimate is Cotlar's inequality in its weak-type form,
`TauCeti.eLorentzNorm_iSup_eNorm_le_mul_eLpNorm_of_localized_weak_bound`, applied to the
filtration `j ↦ ℱ (max j a)` and the truncations `T_{c j} f` with `c j = min (max j a) b`.
Before time `a` the truncations are all equal to `z (f a)`, which is measurable at time `a` but
not, in general, at earlier times; sampling the filtration at `max j a` makes every truncation
adapted without assuming that the coefficient `z` is measurable for the tail σ-algebra.

The localized hypothesis of Cotlar's inequality at level `j` is the weak `(1, 1)` bound applied
to the finite test `1_A (f (min k b) - f (min k j'))`, with `j' = max j a < b` and `A` a set
of level `j'` (`TauCeti.MartingaleOnCover.indicator_sub_min`). This test vanishes up to time
`j'`, is constant from time `b` on, and its transform on the window `[j', b]` is
`1_A (T_b f - T_{j'} f)`; its terminal value is `1_A (f b - f j')`, and `f j'` is the
conditional expectation of `f b` given `ℱ j'`. The global hypothesis of Cotlar's inequality is
the weak bound for `f` itself.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer (2016), Section 3.5.c, pp. 235–238.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.MartingaleOnCover

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℤ m}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {a b : ℤ}

/-- The truncation at time `j` of the transform of `g` on a window starting at `a`:
`z (g a) + ∑_{a < k ≤ j} v k (g k - g (k - 1))`. -/
private def truncation (z : Ω → E →L[ℝ] Y) (v : ℤ → Ω → E →L[ℝ] Y) (a : ℤ) (g : ℤ → Ω → E)
    (j : ℤ) (ω : Ω) : Y :=
  z ω (g a ω) + ∑ k ∈ Ioc a j, v k ω (g k ω - g (k - 1) ω)

private theorem truncation_def (g : ℤ → Ω → E) (j : ℤ) :
    truncation z v a g j = fun ω ↦ z ω (g a ω) + ∑ k ∈ Ioc a j, v k ω (g k ω - g (k - 1) ω) :=
  rfl

/-- Before the start of the window every truncation is the initial term. -/
private theorem truncation_max (g : ℤ → Ω → E) (j : ℤ) :
    truncation z v a g (max j a) = truncation z v a g j := by
  rcases le_total a j with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, truncation_def, truncation_def, Ioc_self,
      Ioc_eq_empty (not_lt.2 h)]

/-- The supremum over all times of the truncations at the clamped times `min (max j a) b` is the
supremum over the times up to `b`. -/
private theorem iSup_eNorm_truncation_clamp (g : ℤ → Ω → E) (hab : a ≤ b) (ω : Ω) :
    ⨆ j, ‖truncation z v a g (min (max j a) b) ω‖ₑ = ⨆ j ≤ b, ‖truncation z v a g j ω‖ₑ := by
  refine le_antisymm (iSup_le fun j ↦ le_iSup₂_of_le _ (min_le_right _ b) le_rfl)
    (iSup₂_le fun j hj ↦ le_iSup_of_le j ?_)
  rw [min_eq_left (max_le hj hab), truncation_max]

/-- With adapted coefficients, the truncation at the clamped time `min (max j a) b` of the
transform of an adapted process is strongly measurable at time `max j a`. -/
private theorem stronglyMeasurable_truncation_clamp {g : ℤ → Ω → E} (hg : StronglyAdapted ℱ g)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ k ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ k] fun ω ↦ v k ω x) (j : ℤ) :
    StronglyMeasurable[ℱ (max j a)] (truncation z v a g (min (max j a) b)) := by
  -- Evaluation of an operator field at a vector, both strongly measurable at time `max j a`.
  have key {u : Ω → E} {A : Ω → E →L[ℝ] Y} (hu : StronglyMeasurable[ℱ (max j a)] u)
      (hA : ∀ x, StronglyMeasurable[ℱ (max j a)] fun ω ↦ A ω x) :
      StronglyMeasurable[ℱ (max j a)] fun ω ↦ A ω (u ω) := by
    let := ℱ (max j a)
    exact hu.clm_apply_of_forall hA
  have ha : ℱ a ≤ ℱ (max j a) := ℱ.mono (le_max_right j a)
  refine (key ((hg a).mono ha) fun x ↦ (hz x).mono ha).add ?_
  refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
  obtain ⟨hak, hkj⟩ := mem_Ioc.1 hk
  have hk : ℱ k ≤ ℱ (max j a) := ℱ.mono (hkj.trans (min_le_left _ _))
  exact key (((hg k).mono hk).sub ((hg (k - 1)).mono ((ℱ.mono (by omega)).trans hk)))
    fun x ↦ (hv k (mem_Ioc.2 ⟨hak, hkj.trans (min_le_right _ _)⟩) x).mono hk

/-- The transform on the window `[j, b]` of `g` started at time `j` on `A` and stopped at time `b`,
that is of `1_A (g (min k b) - g (min k j))`, which vanishes up to time `j`, is `1_A` times the
difference of the truncations of the transform of `g` at times `b` and `j`. -/
private theorem sum_indicator_sub_min (g : ℤ → Ω → E) {j : ℤ} (haj : a ≤ j) (hjb : j ≤ b)
    (A : Set Ω) :
    (fun ω ↦ ∑ k ∈ Ioc j b, v k ω (A.indicator (g (min k b) - g (min k j)) ω -
        A.indicator (g (min (k - 1) b) - g (min (k - 1) j)) ω)) =
      A.indicator (truncation z v a g b - truncation z v a g j) := by
  funext ω
  by_cases hω : ω ∈ A
  · -- Inside the window `(j, b]` the started process moves like `g`.
    have h : ∀ k ∈ Ioc j b, v k ω ((g (min k b) ω - g (min k j) ω) -
        (g (min (k - 1) b) ω - g (min (k - 1) j) ω)) = v k ω (g k ω - g (k - 1) ω) :=
      fun k hk ↦ by
        obtain ⟨hjk, hkb⟩ := mem_Ioc.1 hk
        rw [min_eq_left hkb, min_eq_left (by omega : k - 1 ≤ b), min_eq_right hjk.le,
          min_eq_right (by omega : j ≤ k - 1), sub_sub_sub_cancel_right]
    simp only [truncation, Set.indicator_of_mem hω, Pi.sub_apply]
    rw [sum_congr rfl h, ← Ioc_union_Ioc_eq_Ioc haj hjb,
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    abel
  · simp [Set.indicator_of_notMem hω]

variable [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]

/-- The localized weak bound for the clamped truncations: on a set `A` of level `max j a`, the weak
`(1, 1)` bound for the finite test `1_A (f (min k b) - f (min k (max j a)))`, which vanishes up
to time `max j a`, controls the weak
`L¹` norm of `1_A (T_b f - T_{min (max j a) b} f)` by `K ∫_A ‖f b - E_{max j a} (f b)‖`. -/
private theorem eLorentzNorm_indicator_truncation_sub_le {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) (hfb : Integrable (f b) μ) {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ k ≤ a', g k = 0) → (∀ k, b' ≤ k → g k = g b') → Integrable (g b') μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a' b', v k ω (g k ω - g (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (g b') 1 μ)
    (j : ℤ) {A : Set Ω} (hA : MeasurableSet[ℱ (max j a)] A) :
    eLorentzNorm (A.indicator fun ω ↦
        truncation z v a f b ω - truncation z v a f (min (max j a) b) ω) 1 ∞ μ ≤
      K * ∫⁻ ω in A, ‖f b ω - μ[f b | ℱ (max j a)] ω‖ₑ ∂μ := by
  set j' := max j a
  rcases le_total b j' with hbj | hjb
  · have h0 : (A.indicator fun ω ↦
        truncation z v a f b ω - truncation z v a f (min j' b) ω) = 0 := by
      funext ω
      simp [min_eq_right hbj]
    rw [h0, eLorentzNorm_zero]
    exact zero_le
  rw [min_eq_left hjb]
  have haj : a ≤ j' := le_max_right j a
  -- Test the weak bound on `f` started at time `j'` on `A` and stopped at time `b`.
  obtain ⟨g, hg⟩ : ∃ g : ℤ → Ω → E, g = fun k ↦ A.indicator (f (min k b) - f (min k j')) :=
    ⟨_, rfl⟩
  have hfj : Integrable (f j') μ := memLp_one_iff_integrable.1
    (hf.memLp_of_le hjb le_rfl (memLp_one_iff_integrable.2 hfb))
  have hint : Integrable (A.indicator (f b - f j')) μ := (hfb.sub hfj).indicator (ℱ.le j' _ hA)
  have hgk : ∀ k, b ≤ k → g k = A.indicator (f b - f j') := fun k hk ↦ by
    simp only [hg, min_eq_right hk, min_eq_right (hjb.trans hk)]
  have hgb : g b = A.indicator (f b - f j') := hgk b le_rfl
  have hg₀ : ∀ k ≤ j', g k = 0 := fun k hk ↦ by
    simp only [hg, min_eq_left hk, min_eq_left (hk.trans hjb), sub_self, Set.indicator_zero']
  have hg₁ : ∀ k, b ≤ k → g k = g b := fun k hk ↦ (hgk k hk).trans hgb.symm
  have hgm : MartingaleOnCover g ℱ μ := hg ▸ hf.indicator_sub_min hjb hA
  have h := hK hjb hgm hg₀ hg₁ (hgb ▸ hint)
  have hsum : (fun ω ↦ ∑ k ∈ Ioc j' b, v k ω (g k ω - g (k - 1) ω)) =
      A.indicator (truncation z v a f b - truncation z v a f j') := by
    rw [hg]
    exact sum_indicator_sub_min f haj hjb A
  rw [hsum] at h
  refine h.trans (mul_le_mul_right (le_of_eq ?_) _)
  -- The terminal value of the test is `1_A (f b - f j')`, and `f j' = E_{j'} (f b)`.
  rw [hgb, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← lintegral_indicator (ℱ.le j' _ hA)]
  refine lintegral_congr_ae ?_
  filter_upwards [(hf.isRelativeCondExp hjb).ae_eq_condExp hfb] with ω hω
  by_cases hωA : ω ∈ A <;> simp [hωA, hω]

/-- **Weak type `(1, 1)` of the maximal truncation of a martingale transform on a window of
`ℤ`.** Let `ℱ` be a filtration indexed by `ℤ` with σ-finite levels, let `f` be a martingale on a
cover with `f b ∈ L¹`, and let the coefficients be adapted on the window `[a, b]`: every orbit
`ω ↦ z ω x` is strongly measurable at time `a`, and every orbit `ω ↦ v k ω x`, `a < k ≤ b`, at
time `k`. Suppose that the terminal transform of `f` satisfies

`‖z (f a) + ∑_{a < k ≤ b} v k (f k - f (k - 1))‖_{1, ∞} ≤ K ‖f b‖₁`,

and that `‖∑_{a' < k ≤ b'} v k (g k - g (k - 1))‖_{1, ∞} ≤ K ‖g b'‖₁` for every finite test `g` on a
window `[a', b']` that vanishes up to time `a'`: a martingale on a cover with `g k = 0` for
`k ≤ a'`, constant from time `b'` on, with `g b' ∈ L¹`. Then the maximal truncation satisfies

`‖sup_{j ≤ b} ‖z (f a) + ∑_{a < k ≤ j} v k (f k - f (k - 1))‖‖_{1, ∞} ≤ 48 K ‖f b‖₁`.

Both hypotheses hold when the terminal transform is of weak type `(1, 1)` with constant `K` on
all finite tests and `f` is itself a finite test on `[a, b]`. -/
theorem eLorentzNorm_iSup_transform_le_of_weak_one {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (hfb : Integrable (f b) μ)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ k ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ k] fun ω ↦ v k ω x) {K : ℝ≥0}
    (hKf : eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ k ∈ Ioc a b, v k ω (f k ω - f (k - 1) ω))
      1 ∞ μ ≤ K * eLpNorm (f b) 1 μ)
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ k ≤ a', g k = 0) → (∀ k, b' ≤ k → g k = g b') → Integrable (g b') μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a' b', v k ω (g k ω - g (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (g b') 1 μ) :
    eLorentzNorm
        (fun ω ↦ ⨆ j ≤ b, ‖z ω (f a ω) + ∑ k ∈ Ioc a j, v k ω (f k ω - f (k - 1) ω)‖ₑ)
        1 ∞ μ ≤ 48 * K * eLpNorm (f b) 1 μ := by
  simp only [← truncation_def] at hKf ⊢
  -- Sample the filtration at `max j a`, at which the clamped truncations are adapted.
  have hτ : Monotone fun j : ℤ ↦ max j a := fun _ _ h ↦ max_le_max h le_rfl
  have hT := stronglyMeasurable_truncation_clamp (v := v) (b := b) hf.stronglyAdapted hz hv
  have hG := hT b
  rw [max_eq_left hab, min_self] at hG
  have h := eLorentzNorm_iSup_eNorm_le_mul_eLpNorm_of_localized_weak_bound
    (F := ℱ.comp hτ) (G := truncation z v a f b)
    (T := fun j ↦ truncation z v a f (min (max j a) b)) (hG.mono (ℱ.le b)).aestronglyMeasurable
    (fun j ↦ ((ℱ.stronglyMeasurable_comp_iff hτ j).2 (hT j)).aestronglyMeasurable) (f b) K
    hKf fun j A hA _ ↦ by
      simpa only [Filtration.comp_apply] using eLorentzNorm_indicator_truncation_sub_le hf hfb hK j
        ((ℱ.measurableSet_comp_iff hτ j).1 hA)
  simp only [iSup_eNorm_truncation_clamp f hab] at h
  simpa only [truncation] using h

end TauCeti.MartingaleOnCover
