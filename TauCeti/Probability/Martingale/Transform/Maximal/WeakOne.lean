/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Transform.Maximal.WeakOne.TwoSided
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

The first bound is the case `a = 0`, `b = n` of the bound on windows of `ℤ`,
`TauCeti.MartingaleOnCover.eLorentzNorm_iSup_transform_le_of_weak_one`, for the extension
`k ↦ f k.toNat` of `f` to the filtration `k ↦ ℱ k.toNat` and the coefficients `v k.toNat`. On
the window `[0, n]` the transform of the extension is the transform of `f`. A finite test on
`[0, n]` vanishing up to time `0`, restricted to `ℕ`, is a martingale on `ℱ` starting at `0`, so
the terminal bound is only needed at `f` and at martingales starting at `0`.

The second bound combines the first with the weak `(1, 1)` bound of
`MeasureTheory.Martingale.eLorentzNorm_transform_le`, obtained from the weak `(q, q)` bound by
Gundy's decomposition.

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

variable [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]

/-- **Weak type `(1, 1)` of the maximal truncation of a martingale transform.** Let `f` be a
martingale indexed by `ℕ` with values in a real Banach space, on a filtration with σ-finite
levels, and let the coefficients be adapted: every evaluation `ω ↦ z ω x` is strongly
measurable at time `0` and every evaluation `ω ↦ v (k + 1) ω x`, `k < n`, at time `k + 1`. If the
transform at time `n`,

`Tₙ g = z (g 0) + ∑_{k < n} v (k + 1) (g (k + 1) - g k)`,

satisfies `‖Tₙ g‖_{1, ∞} ≤ K ‖g n‖₁` for `g = f` and for every martingale `g` on the same
filtration with `g 0 = 0`, then the maximal truncation `T★ f = sup_{j ≤ n} ‖Tⱼ f‖` satisfies
`‖T★ f‖_{1, ∞} ≤ 48 K ‖f n‖₁`.

It is derived from the bound on windows of `ℤ`,
`TauCeti.MartingaleOnCover.eLorentzNorm_iSup_transform_le_of_weak_one`. -/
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
  -- Extend `f` and its filtration to `ℤ` along `Int.toNat` and use the window `[0, n]`.
  have hτ : Monotone Int.toNat := fun _ _ h ↦ Int.toNat_le_toNat h
  have hr : (ℱ.comp hτ).comp Nat.mono_cast = ℱ := Filtration.ext <| funext fun n ↦ by simp
  have hIoc (F : ℤ → Y) (b : ℕ) : ∑ j ∈ Ioc (0 : ℤ) b, F j = ∑ k ∈ range b, F ((k : ℤ) + 1) := by
    simpa using sum_Ioc_add_eq_sum_range F 0 b
  have hsum (g : ℕ → Ω → E) (j : ℤ) (ω : Ω) :
      ∑ k ∈ Ioc 0 j, v k.toNat ω (g k.toNat ω - g (k - 1).toNat ω) =
        ∑ k ∈ range j.toNat, v (k + 1) ω (g (k + 1) ω - g k ω) := by
    rw [show Ioc 0 j = Ioc 0 (j.toNat : ℤ) by ext; simp; omega, hIoc]
    simp
  have h := TauCeti.MartingaleOnCover.eLorentzNorm_iSup_transform_le_of_weak_one
    (z := z) (v := fun k ↦ v k.toNat) (hf.comp hτ).martingaleOnCover (Int.natCast_nonneg n)
    (hf.integrable _) (fun x ↦ by rw [Filtration.comp_apply, Int.toNat_zero]; exact hz x)
    (fun k hk x ↦ ?_) (by simpa only [hsum, Int.toNat_zero, Int.toNat_natCast] using hKf)
    (fun g hg hg₀ hgn hgi ↦ ?_)
  · simp only [hsum, Int.toNat_zero, Int.toNat_natCast] at h
    refine le_of_eq_of_le (congrArg (eLorentzNorm · 1 ∞ μ) (funext fun ω ↦ ?_)) h
    exact le_antisymm (iSup₂_le fun j hj ↦ le_iSup₂_of_le (j : ℤ) (by exact_mod_cast hj)
      (by rw [Int.toNat_natCast]))
      (iSup₂_le fun j hj ↦ le_iSup₂_of_le j.toNat (by omega) le_rfl)
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = i + 1 := ⟨k.toNat - 1, by simp at hk; omega⟩
    have hi : ((i : ℤ) + 1).toNat = i + 1 := by omega
    rw [Filtration.comp_apply, hi]
    exact hv i (by simp at hk; omega) x
  -- Restricted to `ℕ`, a test on `[0, n]` vanishing up to time `0` is a martingale starting at `0`.
  have hint (k : ℤ) : Integrable (g k) μ := by
    rcases le_total k n with hk | hk
    · exact memLp_one_iff_integrable.1 (hg.memLp_of_le hk le_rfl (memLp_one_iff_integrable.2 hgi))
    · exact hgn k hk ▸ hgi
  have hg' : Martingale (fun k : ℕ ↦ g k) ℱ μ := by
    rw [← hr]
    exact ((martingaleOnCover_iff hint).1 hg).comp Nat.mono_cast
  have h := hK _ hg' (by simpa using hg₀ 0 le_rfl)
  simp only [hIoc]
  simpa [hg₀ 0 le_rfl] using h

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
