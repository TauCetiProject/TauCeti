/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Probability.Martingale.Transform.Cotlar
import TauCeti.Probability.Martingale.Transform.Cotlar.Window
import TauCeti.Probability.Martingale.Transform.OperatorField.Variation
import TauCeti.Probability.Martingale.Transform.WeakOne.TwoSided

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

The estimate follows from Cotlar's inequality for the truncations,
`TauCeti.MartingaleOnCover.ae_iSup_eNorm_martingaleTransform_le_of_weak_one`, which needs the weak
bound on the tests vanishing up to time `a`, and from Doob's inequalities for its right-hand side at
`δ = 1 / 2`, `AEMeasurable.eLorentzNorm_le_mul_eLpNorm_of_ae_le_conditionalMaxPower`, which need the
weak bound for `f` itself. The coefficient `z` need only be measurable at time `a`, not for the tail
σ-algebra.

Under a weak `(q, q)` bound, the weak `(1, 1)` hypotheses come from
`TauCeti.MartingaleOnCover.eLorentzNorm_transform_le_ite` for `f` and from
`TauCeti.MartingaleOnCover.eLorentzNorm_sum_le_ite_of_ae_eq_zero` for the tests, with constant `K`
for `q = 1` and `34 K`, by Gundy's decomposition, for `q > 1`.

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
  [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {a b : ℤ}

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
  simp only [← martingaleTransform_apply] at hKf ⊢
  have hfm (k : ℤ) : AEStronglyMeasurable (f k) μ :=
    ((hf.stronglyAdapted k).mono (ℱ.le k)).aestronglyMeasurable
  have hS : AEMeasurable (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ) μ := by
    rw [iSup_le_eNorm_martingaleTransform_eq_iSup_Icc hab f]
    exact (aestronglyMeasurable_iSup_eNorm_martingaleTransform (hfm a) (fun k _ ↦ hfm k)
      (fun x ↦ ((hz x).mono (ℱ.le a)).aestronglyMeasurable)
      fun k hk x ↦ ((hv k hk x).mono (ℱ.le k)).aestronglyMeasurable).aemeasurable
  refine hS.eLorentzNorm_le_mul_eLpNorm_of_ae_le_conditionalMaxPower (F := ℱ) hKf ?_
  filter_upwards [hf.ae_iSup_eNorm_martingaleTransform_le_of_weak_one hab hfb hz hv hK
    (δ := 1 / 2) (by norm_num) (by norm_num)] with ω hω
  norm_num at hω ⊢
  exact hω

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
  have hzm (x : E) : AEStronglyMeasurable (fun ω ↦ z ω x) μ :=
    ((hz x).mono (ℱ.le a)).aestronglyMeasurable
  refine (eLorentzNorm_iSup_transform_le_of_weak_one hf hab hfb hz hvk
    (hf.eLorentzNorm_transform_le_ite hab hfa hfb hzm hv hq hK) fun g hg hg₀ _ hgi ↦
      hg.eLorentzNorm_sum_le_ite_of_ae_eq_zero hab (fun j hj ↦ .of_eq (hg₀ j hj)) hgi hzm hv hq
        hK).trans_eq ?_
  split_ifs <;> push_cast <;> ring

end TauCeti.MartingaleOnCover
