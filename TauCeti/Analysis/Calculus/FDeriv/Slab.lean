/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.PartialDerivatives

/-!
# `C¹` on a closed slab from an integral identity in time

Let `u : ℝ → ℝⁿ → G` satisfy `u(t, x) = u(0, x) + ∫₀ᵗ g(s, x) ds` for `t ∈ [0, T']`, and have
partial derivatives `∂ᵢ u(t, x) = wᵢ(t, x)` in space, with `g` and `wᵢ` continuous on
`[0, T'] × ℝⁿ`. Then `uncurry u` is `C¹` on the closed slab `[0, T] × ℝⁿ` for every `T < T'`,
one-sided at `t = 0` (`TauCeti.contDiffOn_uncurry_Icc_of_eq_add_integral`).

The proof reflects `u` to negative times: `v(t, x) = u(0, x) + ∫₀ᵗ g(|s|, x) ds`, which is
`2 u(0, x) − u(−t, x)` for `−T' ≤ t < 0`. Its partial derivatives `g(|t|, x)` in time and
`wᵢ(max t 0, x) + wᵢ(0, x) − wᵢ(max (−t) 0, x)` in space are continuous on the open slab
`(−T', T') × ℝⁿ`, so `v` is `C¹` there by continuous partial derivatives
(`TauCeti.contDiffOn_one_of_hasDerivAt_prod_single`), and `v = u` on `[0, T] × ℝⁿ`. This is how
the classical solution of a hyperbolic system is obtained from the limit of a difference scheme.

## References

* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Function Set

namespace TauCeti

variable {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u g : ℝ → EuclideanSpace ℝ ι → G} {T' : ℝ}

/-- For `t ≤ 0` the reflected integral `∫₀ᵗ g(|s|)` is `−∫₀^{−t} g`. -/
private theorem integral_abs_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : EuclideanSpace ℝ ι) :
    ∫ s in 0..t, g |s| x = -∫ s in 0..-t, g s x := by
  rw [intervalIntegral.integral_congr (g := fun s ↦ g (-s) x) fun s hs ↦ by
      rw [uIcc_of_ge ht] at hs
      simp only [abs_of_nonpos hs.2],
    intervalIntegral.integral_comp_neg (fun s ↦ g s x), neg_zero,
    intervalIntegral.integral_symm]

variable [CompleteSpace G]

/-- The time derivative of the reflected function `u(0, x) + ∫₀ᵗ g(|s|, x) ds` on `(−T', T')`. -/
private theorem hasDerivAt_add_integral_abs (hg : ContinuousOn (uncurry g) (Icc 0 T' ×ˢ univ))
    (x : EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ Ioo (-T') T') :
    HasDerivAt (fun τ ↦ u 0 x + ∫ s in 0..τ, g |s| x) (g |t| x) t := by
  have hc : ContinuousOn (fun s ↦ g |s| x) (Ioo (-T') T') :=
    hg.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun s : ℝ ↦ ((|s|, x) : ℝ × EuclideanSpace ℝ ι)))
      fun s (hs : s ∈ Ioo (-T') T') ↦
        ⟨⟨abs_nonneg s, abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩⟩, mem_univ _⟩
  have hsub : uIcc 0 t ⊆ Ioo (-T') T' := fun s hs ↦ by
    have hT' : 0 < T' := by linarith [ht.1, ht.2]
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    · rw [uIcc_of_ge h] at hs; exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩
  exact (intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ht))).const_add (u 0 x)

variable [Fintype ι] [DecidableEq ι] {w : ι → ℝ → EuclideanSpace ℝ ι → G} {T : ℝ}

/-- **`C¹` on a closed slab.** If `u(t, x) = u(0, x) + ∫₀ᵗ g(s, x) ds` and
`∂ᵢ u(t, x) = wᵢ(t, x)` for `t ∈ [0, T']`, with `g` and `wᵢ` continuous on `[0, T'] × ℝⁿ`, then
`uncurry u` is `C¹` on `[0, T] × ℝⁿ` for every `T < T'`. -/
theorem contDiffOn_uncurry_Icc_of_eq_add_integral (hTT : T < T')
    (hu : ∀ t ∈ Icc 0 T', ∀ x, u t x = u 0 x + ∫ s in 0..t, g s x)
    (hux : ∀ t ∈ Icc 0 T', ∀ x i,
      HasDerivAt (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single i 1)) (w i t x) 0)
    (hg : ContinuousOn (uncurry g) (Icc 0 T' ×ˢ univ))
    (hw : ∀ i, ContinuousOn (uncurry (w i)) (Icc 0 T' ×ˢ univ)) :
    ContDiffOn ℝ 1 (uncurry u) (Icc 0 T ×ˢ univ) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  have hT' : 0 < T' := hT.trans_lt hTT
  -- The reflection `v` of `u` to negative times.
  set v : ℝ → EuclideanSpace ℝ ι → G := fun t x ↦ u 0 x + ∫ s in 0..t, g |s| x
  have hpos {t : ℝ} (ht : t ∈ Icc 0 T') : v t = u t := funext fun x ↦ by
    rw [hu t ht x]
    exact congrArg (u 0 x + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      simp only [abs_of_nonneg hs.1])
  have hneg {t : ℝ} (ht : t ∈ Icc (-T') 0) : v t = fun x ↦ u 0 x - (u (-t) x - u 0 x) :=
    funext fun x ↦ by
      simp only [v, integral_abs_of_nonpos ht.2, hu (-t) ⟨neg_nonneg.2 ht.2, by linarith [ht.1]⟩]
      abel
  set O : Set (ℝ × EuclideanSpace ℝ ι) := Ioo (-T') T' ×ˢ univ
  have hmax {t : ℝ} (ht : t ∈ Ioo (-T') T') : max t 0 ∈ Icc 0 T' ∧ max (-t) 0 ∈ Icc 0 T' :=
    ⟨⟨le_max_right _ _, max_le ht.2.le hT'.le⟩,
      ⟨le_max_right _ _, max_le (by linarith [ht.1]) hT'.le⟩⟩
  have hcd := contDiffOn_one_of_hasDerivAt_prod_single (isOpen_Ioo.prod isOpen_univ)
    (f := uncurry v) (g₀ := fun p ↦ g |p.1| p.2)
    (g := fun i p ↦ w i (max p.1 0) p.2 + w i 0 p.2 - w i (max (-p.1) 0) p.2)
    (fun ⟨t, x⟩ hp ↦ (HasDerivAt.comp_const_add t 0 (by
      simpa only [add_zero] using hasDerivAt_add_integral_abs (u := u) hg x hp.1))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by simp [v]))
    (fun p hp i ↦ ?_)
    (hg.comp (f := fun p : ℝ × EuclideanSpace ℝ ι ↦ (|p.1|, p.2)) (by fun_prop)
      fun p (hp : p ∈ O) ↦
        ⟨⟨abs_nonneg _, abs_le.2 ⟨by linarith [hp.1.1], hp.1.2.le⟩⟩, mem_univ _⟩)
    (fun i ↦ (((hw i).comp (f := fun p : ℝ × EuclideanSpace ℝ ι ↦ (max p.1 0, p.2))
        (by fun_prop) fun p (hp : p ∈ O) ↦ ⟨(hmax hp.1).1, mem_univ _⟩).add
      ((hw i).comp (f := fun p : ℝ × EuclideanSpace ℝ ι ↦ ((0 : ℝ), p.2)) (by fun_prop)
        fun _ _ ↦ ⟨⟨le_rfl, hT'.le⟩, mem_univ _⟩)).sub
      ((hw i).comp (f := fun p : ℝ × EuclideanSpace ℝ ι ↦ (max (-p.1) 0, p.2)) (by fun_prop)
        fun p (hp : p ∈ O) ↦ ⟨(hmax hp.1).2, mem_univ _⟩))
  · exact (hcd.1.mono fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩)
      |>.congr fun p hp ↦ (congrFun (hpos ⟨hp.1.1, by linarith [hp.1.2]⟩) p.2).symm
  -- The space derivatives: those of `u` for `t ≥ 0`, of `2 u(0, ·) − u(−t, ·)` for `t < 0`.
  obtain ⟨t, x⟩ := p
  simp only [Prod.mk_add_mk, add_zero, uncurry_apply_pair]
  rcases le_or_gt 0 t with ht | ht
  · rw [hpos ⟨ht, hp.1.2.le⟩, max_eq_left ht, max_eq_right (neg_nonpos.2 ht), add_sub_cancel_right]
    exact hux t ⟨ht, hp.1.2.le⟩ x i
  · have h0 := hux 0 ⟨le_rfl, hT'.le⟩ x i
    have h1 := hux (-t) ⟨by linarith, by linarith [hp.1.1]⟩ x i
    rw [hneg ⟨hp.1.1.le, ht.le⟩, max_eq_right ht.le, max_eq_left (by linarith)]
    convert h0.sub (h1.sub h0) using 1
    abel

end TauCeti
