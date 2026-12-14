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
import TauCeti.Probability.Martingale.OnCover.TwoSidedStopping
import TauCeti.Probability.Martingale.Transform.Cotlar
import TauCeti.Probability.Martingale.Transform.StartedDistribution
import TauCeti.Probability.Martingale.Transform.WeakOne.TwoSided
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
`‖T_b f‖_{1, ∞} ≤ K ‖f b‖₁`, and `‖T_b g‖_{1, ∞} ≤ K ‖g b‖₁` for every finite test `g` on
`[a, b]` that vanishes up to time `a` and has `g b ∈ L¹`, then

`‖T★ f‖_{1, ∞} ≤ 48 K ‖f b‖₁`.

Both hypotheses hold when the terminal transform is of weak type `(1, 1)` with constant `K` on
all finite tests on `[a, b]` and `f` is itself one: the initial term `z (g a)` of a test
vanishing up to time `a` is zero. This is the estimate
`‖T★‖_{L¹ → L^{1,∞}} ≤ 48 ‖T‖_{L¹ → L^{1,∞}}` of Hytönen, van Neerven, Veraar and Weis. The
theorem `MeasureTheory.Martingale.eLorentzNorm_iSup_transform_le_of_weak_one`, the
corresponding statement for martingales indexed by `ℕ`, is derived from this one.

**Theorem** (`TauCeti.MartingaleOnCover.eLorentzNorm_iSup_transform_le`). Let the coefficients
`v k` be predictable, and suppose that for some `1 ≤ q` the terminal transform satisfies the weak
`(q, q)` bound `‖T_{b'} g‖_{q, ∞} ≤ K ‖g b'‖_q` on every finite test `g` on every window
`[a', b']` with `g b' ∈ Lᵠ`. Then every martingale on a cover `f` that is almost everywhere
constant up to time `a`, with `f b ∈ L¹`, satisfies

`‖T★ f‖_{1, ∞} ≤ C_q K ‖f b‖₁`, with `C₁ = 48` and `C_q = 1632 = 48 · 34` for `q > 1`.

This is the estimate `‖T★‖_{L¹ → L^{1,∞}} ≤ C_q ‖T‖_{Lᵠ → L^{q,∞}}` of Hytönen, van Neerven,
Veraar and Weis on finite tests.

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
`j' ≥ a`, so also up to time `a`, is constant from time `b` on, and its transform on the window
`[a, b]` is `1_A (T_b f - T_{j'} f)`; its terminal value is `1_A (f b - f j')`, and `f j'` is the
conditional expectation of `f b` given `ℱ j'`. The global hypothesis of Cotlar's inequality is
the weak bound for `f` itself.

For `q > 1`, both weak `(1, 1)` hypotheses come from the bound `34 K` of
`TauCeti.MartingaleOnCover.eLorentzNorm_transform_le`, obtained from the weak `(q, q)` bound by
Gundy's decomposition. For `q = 1` the hypothesis on finite tests is used directly. A martingale
on a cover that is only almost everywhere constant up to time `a` is not itself a finite test;
its version with tail-measurable value at time `a`
(`TauCeti.MartingaleOnCover.exists_ae_eq_stronglyMeasurable_iInf`), stopped at time `b` and held
constant before time `a` (`TauCeti.martingaleOnCover_extend`), is one, with almost everywhere the
same transform and terminal value.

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

/-- Between two times of the window, the truncations differ by the transform on `(j, b]`. -/
private theorem truncation_sub (g : ℤ → Ω → E) {j : ℤ} (haj : a ≤ j) (hjb : j ≤ b) :
    truncation z v a g b - truncation z v a g j =
      fun ω ↦ ∑ k ∈ Ioc j b, v k ω (g k ω - g (k - 1) ω) := by
  funext ω
  simp only [Pi.sub_apply, truncation_def, ← Ioc_union_Ioc_eq_Ioc haj hjb,
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl), add_sub_add_left_eq_sub, add_sub_cancel_left]

variable [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]

/-- The localized weak bound for the clamped truncations: on a set `A` of level `max j a`, the weak
`(1, 1)` bound for the finite test `1_A (f (min k b) - f (min k (max j a)))`, which vanishes up
to time `max j a`, controls the weak
`L¹` norm of `1_A (T_b f - T_{min (max j a) b} f)` by `K ∫_A ‖f b - E_{max j a} (f b)‖`. -/
private theorem eLorentzNorm_indicator_truncation_sub_le {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) (hfb : Integrable (f b) μ) {K : ℝ≥0}
    (hK : ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ → (∀ k ≤ a, g k = 0) →
      (∀ k, b ≤ k → g k = g b) → Integrable (g b) μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (g k ω - g (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (g b) 1 μ)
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
  have h := hK hgm (fun k hk ↦ hg₀ k (hk.trans haj)) hg₁ (hgb ▸ hint)
  -- The test vanishes up to time `j'`, so its transform on `(a, b]` is that on `(j', b]`.
  have hsum : (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (g k ω - g (k - 1) ω)) =
      A.indicator (truncation z v a f b - truncation z v a f j') := by
    have h0 : ∀ ω, ∑ k ∈ Ioc a j', v k ω (g k ω - g (k - 1) ω) = 0 := fun ω ↦
      sum_eq_zero fun k hk ↦ by
        rw [hg₀ k (mem_Ioc.1 hk).2, hg₀ (k - 1) (by have := (mem_Ioc.1 hk).2; omega)]
        simp
    simp only [← Ioc_union_Ioc_eq_Ioc haj hjb, sum_union (Ioc_disjoint_Ioc_of_le le_rfl), h0,
      zero_add]
    rw [truncation_sub f haj hjb, hg]
    exact sum_indicator_sub_min v f j' b A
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

and that `‖∑_{a < k ≤ b} v k (g k - g (k - 1))‖_{1, ∞} ≤ K ‖g b‖₁` for every finite test `g` on
`[a, b]` that vanishes up to time `a`: a martingale on a cover with `g k = 0` for `k ≤ a`,
constant from time `b` on, with `g b ∈ L¹`. Then the maximal truncation satisfies

`‖sup_{j ≤ b} ‖z (f a) + ∑_{a < k ≤ j} v k (f k - f (k - 1))‖‖_{1, ∞} ≤ 48 K ‖f b‖₁`.

Both hypotheses hold when the terminal transform is of weak type `(1, 1)` with constant `K` on
all finite tests on `[a, b]` and `f` is itself one. -/
theorem eLorentzNorm_iSup_transform_le_of_weak_one {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (hfb : Integrable (f b) μ)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ k ∈ Ioc a b, ∀ x, StronglyMeasurable[ℱ k] fun ω ↦ v k ω x) {K : ℝ≥0}
    (hKf : eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ k ∈ Ioc a b, v k ω (f k ω - f (k - 1) ω))
      1 ∞ μ ≤ K * eLpNorm (f b) 1 μ)
    (hK : ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ → (∀ k ≤ a, g k = 0) →
      (∀ k, b ≤ k → g k = g b) → Integrable (g b) μ →
      eLorentzNorm (fun ω ↦ ∑ k ∈ Ioc a b, v k ω (g k ω - g (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (g b) 1 μ) :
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

/-- The weak `(1, 1)` bound on the finite tests on `[a, b]` extends to a martingale on a cover
`f` that is only almost everywhere constant up to time `a`: the version of `f` with
tail-measurable value at time `a`, stopped at time `b` and held constant before time `a`, is such
a test, with almost everywhere the same transform and terminal value. -/
private theorem eLorentzNorm_transform_le_of_ae_eq {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a)
    (hfb : Integrable (f b) μ) {K : ℝ≥0}
    (hK : ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ → (∀ j ≤ a, g j = g a) →
      (∀ j, b ≤ j → g j = g b) → Integrable (g b) μ →
      eLorentzNorm (fun ω ↦ z ω (g a ω) + ∑ k ∈ Ioc a b, v k ω (g k ω - g (k - 1) ω)) 1 ∞ μ ≤
        K * eLpNorm (g b) 1 μ) :
    eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ k ∈ Ioc a b, v k ω (f k ω - f (k - 1) ω)) 1 ∞ μ ≤
      K * eLpNorm (f b) 1 μ := by
  obtain ⟨g, hg, hfg, hga⟩ := exists_ae_eq_stronglyMeasurable_iInf hf hfa
  have hgb : Integrable (g b) μ := hfb.congr (hfg b)
  -- Stop `g` at time `b`, view it on the filtration `k ↦ ℱ (a + k)` indexed by `ℕ`, and extend it
  -- back to `ℤ`, constant before time `a`.
  set n := (b - a).toNat
  have hg' := martingale_min_add_natCast hg hgb a
  have hg'₀ : StronglyMeasurable[⨅ j, ℱ j] (g (min (a + ((0 : ℕ) : ℤ)) b)) := by
    simpa [min_eq_left hab] using hga
  set G : ℤ → Ω → E := fun j ↦ g (min (a + ((min (j - a).toNat n : ℕ) : ℤ)) b)
  have hG : MartingaleOnCover G ℱ μ := martingaleOnCover_extend n hg' hg'₀
  have hGg (j : ℤ) (haj : a ≤ j) (hjb : j ≤ b) : G j = g j := by
    simp only [G, show min (a + ((min (j - a).toNat n : ℕ) : ℤ)) b = j by omega]
  have hGa (j : ℤ) (hj : j ≤ a) : G j = G a := by
    simp only [G, show (j - a).toNat = 0 by omega, sub_self, Int.toNat_zero]
  have hGb (j : ℤ) (hj : b ≤ j) : G j = G b := by
    simp only [G, show min (j - a).toNat n = n by omega, show min (b - a).toNat n = n by omega]
  have h := hK hG hGa hGb (hGg b hab le_rfl ▸ hgb)
  calc eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ k ∈ Ioc a b, v k ω (f k ω - f (k - 1) ω)) 1 ∞ μ
      = eLorentzNorm (fun ω ↦ z ω (G a ω) + ∑ k ∈ Ioc a b, v k ω (G k ω - G (k - 1) ω)) 1 ∞ μ := by
        refine eLorentzNorm_congr_ae ?_
        filter_upwards [ae_all_iff.2 hfg] with ω hω
        rw [hGg a le_rfl hab, hω a]
        refine congrArg _ (sum_congr rfl fun k hk ↦ ?_)
        obtain ⟨hak, hkb⟩ := mem_Ioc.1 hk
        rw [hGg k hak.le hkb, hGg (k - 1) (by omega) (by omega), hω k, hω (k - 1)]
    _ ≤ K * eLpNorm (G b) 1 μ := h
    _ = K * eLpNorm (f b) 1 μ := by rw [hGg b hab le_rfl, eLpNorm_congr_ae (hfg b).symm]

/-- **Weak type `(1, 1)` of the maximal truncation from a weak `(q, q)` bound on a window of
`ℤ`.** Let `ℱ` be a filtration indexed by `ℤ` with σ-finite levels, let `f` be a martingale on a
cover that is almost everywhere constant up to time `a ≤ b`, with `f b ∈ L¹`, and let the
coefficients be measurable: every orbit `ω ↦ z ω x` is strongly measurable at time `a`, and every
orbit `ω ↦ v k ω x` at time `k - 1`. Suppose that, for some `1 ≤ q`, on every finite test `g` on a
window `[a', b']`, a martingale on a cover constant up to time `a'` and from time `b'` on with
`g b' ∈ Lᵠ`, the transform satisfies

`‖z (g a') + ∑_{a' < k ≤ b'} v k (g k - g (k - 1))‖_{q, ∞} ≤ K ‖g b'‖_q`.

Then the maximal truncation of the transform of `f` satisfies

`‖sup_{j ≤ b} ‖z (f a) + ∑_{a < k ≤ j} v k (f k - f (k - 1))‖‖_{1, ∞} ≤ C_q K ‖f b‖₁`,

with `C₁ = 48` and `C_q = 1632` for `q > 1`. -/
theorem eLorentzNorm_iSup_transform_le {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    (hab : a ≤ b) (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfb : Integrable (f b) μ)
    (hz : ∀ x, StronglyMeasurable[ℱ a] fun ω ↦ z ω x)
    (hv : ∀ k x, StronglyMeasurable[ℱ (k - 1)] fun ω ↦ v k ω x) {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a', g j = g a') → (∀ j, b' ≤ j → g j = g b') → MemLp (g b') (ENNReal.ofReal q) μ →
      eLorentzNorm (fun ω ↦ z ω (g a' ω) + ∑ k ∈ Ioc a' b', v k ω (g k ω - g (k - 1) ω))
        (ENNReal.ofReal q) ∞ μ ≤ K * eLpNorm (g b') (ENNReal.ofReal q) μ) :
    eLorentzNorm
        (fun ω ↦ ⨆ j ≤ b, ‖z ω (f a ω) + ∑ k ∈ Ioc a j, v k ω (f k ω - f (k - 1) ω)‖ₑ)
        1 ∞ μ ≤ (if q = 1 then 48 else 1632) * K * eLpNorm (f b) 1 μ := by
  have hvk (k : ℤ) (_ : k ∈ Ioc a b) (x : E) : StronglyMeasurable[ℱ k] fun ω ↦ v k ω x :=
    (hv k x).mono (ℱ.mono (sub_le_self k zero_le_one))
  split_ifs with hq1
  · -- For `q = 1` the hypothesis is already the weak `(1, 1)` bound on finite tests.
    subst hq1
    have hK1 : ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ → (∀ j ≤ a, g j = g a) →
        (∀ j, b ≤ j → g j = g b) → Integrable (g b) μ →
        eLorentzNorm (fun ω ↦ z ω (g a ω) + ∑ k ∈ Ioc a b, v k ω (g k ω - g (k - 1) ω)) 1 ∞ μ ≤
          K * eLpNorm (g b) 1 μ := fun g hg hga hgb hgi ↦ by
      simpa using hK hab hg hga hgb (by simpa using memLp_one_iff_integrable.2 hgi)
    refine eLorentzNorm_iSup_transform_le_of_weak_one hf hab hfb hz hvk
      (eLorentzNorm_transform_le_of_ae_eq hf hab hfa hfb hK1) fun g hg hg₀ hgb hgi ↦ ?_
    simpa [hg₀ a le_rfl] using hK1 hg (fun j hj ↦ by rw [hg₀ j hj, hg₀ a le_rfl]) hgb hgi
  · -- For `q > 1`, Gundy's decomposition gives the weak `(1, 1)` bound `34 K`.
    have hT {g : ℤ → Ω → E} (hg : MartingaleOnCover g ℱ μ) (hga : ∀ j ≤ a, g j =ᵐ[μ] g a)
        (hgb : Integrable (g b) μ) :
        eLorentzNorm (fun ω ↦ z ω (g a ω) + ∑ k ∈ Ioc a b, v k ω (g k ω - g (k - 1) ω)) 1 ∞ μ ≤
          ↑(34 * K) * eLpNorm (g b) 1 μ := by
      push_cast
      exact eLorentzNorm_transform_le hg hab hga hgb
        (fun x ↦ ((hz x).mono (ℱ.le a)).aestronglyMeasurable) hv hq hK
    have h := eLorentzNorm_iSup_transform_le_of_weak_one hf hab hfb hz hvk (hT hf hfa hfb)
      fun g hg hg₀ _ hgi ↦ by
        simpa [hg₀ a le_rfl] using hT hg (fun j hj ↦ by rw [hg₀ j hj, hg₀ a le_rfl]) hgi
    refine h.trans_eq ?_
    push_cast
    ring

end TauCeti.MartingaleOnCover
