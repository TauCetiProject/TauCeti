/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.FDeriv.PartialDerivatives
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `C¹` on a closed slab from an integral identity in time

Let `u : ℝ → ℝⁿ → G` satisfy `u(t, x) = u(0, x) + ∫₀ᵗ g(s, x) ds` for `t ∈ [0, T]`, and have
partial derivatives `∂ᵢ u(t, x) = wᵢ(t, x)` in space, with `g` and `wᵢ` continuous on
`[0, T] × ℝⁿ`. Then `uncurry u` is `C¹` on the closed slab `[0, T] × ℝⁿ`, one-sided at both ends
(`TauCeti.contDiffOn_uncurry_Icc_of_eq_add_integral`).

At `t = 0` the proof reflects `u` to negative times: `v(t, x) = u(0, x) + ∫₀ᵗ g(|s|, x) ds`, which
is `2 u(0, x) − u(−t, x)` for `−T ≤ t < 0`. Its partial derivatives `g(|t|, x)` in time and
`wᵢ(max t 0, x) + wᵢ(0, x) − wᵢ(max (−t) 0, x)` in space are continuous on the open slab
`(−T, T) × ℝⁿ`, so `v` is `C¹` there by continuous partial derivatives
(`TauCeti.contDiffOn_one_of_hasDerivAt_prod_single`), and `v = u` on `[0, 3T/4] × ℝⁿ`. At `t = T`
the same argument applies to the time reversal `u(T − t, x)`, which gives `C¹` on
`[T/4, T] × ℝⁿ`, and the two pieces glue. This is how the classical solution of a hyperbolic
system is obtained from the limit of a difference scheme.

## References

* F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Function Set

namespace TauCeti

variable {ι G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u g : ℝ → EuclideanSpace ℝ ι → G} {T' : ℝ}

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
  have hT' : 0 < T' := by linarith [ht.1, ht.2]
  have hsub : uIcc 0 t ⊆ Ioo (-T') T' := ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.2 hT', hT'⟩ ht
  exact (hc.hasDerivAt_primitive (isOpen_Ioo.mem_nhds ht) hsub).const_add (u 0 x)

variable [Fintype ι] [DecidableEq ι] {w : ι → ℝ → EuclideanSpace ℝ ι → G} {T : ℝ}

/-- `C¹` on `[0, T] × ℝⁿ` from the data on a longer slab `[0, T'] × ℝⁿ`, `T < T'`: the reflection
at `t = 0`. -/
private theorem contDiffOn_uncurry_Icc_of_eq_add_integral_of_lt (hTT : T < T')
    (hu : ∀ t ∈ Icc 0 T', ∀ x, u t x = u 0 x + ∫ s in 0..t, g s x)
    (hux : ∀ t ∈ Icc 0 T', ∀ x i,
      HasDerivAt (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single i 1)) (w i t x) 0)
    (hg : ContinuousOn (uncurry g) (Icc 0 T' ×ˢ univ))
    (hw : ∀ i, ContinuousOn (uncurry (w i)) (Icc 0 T' ×ˢ univ)) :
    ContDiffOn ℝ 1 (uncurry u) (Icc 0 T ×ˢ univ) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  have hT' : 0 < T' := hT.trans_lt hTT
  -- The reflection `v` of `u` to negative times; `∫₀ᵗ g(|s|) = −∫₀^{−t} g` for `t ≤ 0`.
  set v : ℝ → EuclideanSpace ℝ ι → G := fun t x ↦ u 0 x + ∫ s in 0..t, g |s| x
  have hpos {t : ℝ} (ht : t ∈ Icc 0 T') : v t = u t := funext fun x ↦ by
    rw [hu t ht x]
    exact congrArg (u 0 x + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      simp only [abs_of_nonneg (uIcc_of_le ht.1 ▸ hs).1])
  have hneg {t : ℝ} (ht : t ∈ Icc (-T') 0) : v t = fun x ↦ u 0 x - (u (-t) x - u 0 x) :=
    funext fun x ↦ by
      simp only [v]
      rw [intervalIntegral.integral_congr (g := fun s ↦ g (-s) x) fun s hs ↦ by
          simp only [abs_of_nonpos (uIcc_of_ge ht.2 ▸ hs).2],
        intervalIntegral.integral_comp_neg (fun s ↦ g s x), neg_zero,
        intervalIntegral.integral_symm, hu (-t) ⟨neg_nonneg.2 ht.2, by linarith [ht.1]⟩]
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

/-- `C¹` near the right end `t = T` by time reversal: `u(T − t, x)` satisfies the hypotheses on
`[0, T]` with `−g(T − s, x)` and `wᵢ(T − t, x)`, so it is `C¹` on `[0, 3T/4] × ℝⁿ` and `u` is `C¹`
on `[T/4, T] × ℝⁿ`. -/
private theorem contDiffOn_uncurry_Icc_div_four (hT : 0 < T)
    (hu : ∀ t ∈ Icc 0 T, ∀ x, u t x = u 0 x + ∫ s in 0..t, g s x)
    (hux : ∀ t ∈ Icc 0 T, ∀ x i,
      HasDerivAt (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single i 1)) (w i t x) 0)
    (hg : ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ))
    (hw : ∀ i, ContinuousOn (uncurry (w i)) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ 1 (uncurry u) (Icc (T / 4) T ×ˢ univ) := by
  set σ : ℝ × EuclideanSpace ℝ ι → ℝ × EuclideanSpace ℝ ι := fun p ↦ (T - p.1, p.2)
  have hσ : ContDiff ℝ 1 σ := by fun_prop
  have hmaps : MapsTo σ (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun p hp ↦
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩
  -- `u(T − t) = u(T) − ∫_{T−t}^T g`, from the identity at `T` and at `T − t`.
  have hrevu (t : ℝ) (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ ι) :
      u (T - t) x = u (T - 0) x + ∫ s in 0..t, -g (T - s) x := by
    have hc : ContinuousOn (fun s ↦ g s x) (Icc 0 T) := hg.uncurry_right x (mem_univ x)
    have h : ((∫ s in 0..T, g s x) - ∫ s in 0..T - t, g s x) = ∫ s in T - t..T, g s x :=
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable_of_Icc hT.le)
        ((hc.mono (Icc_subset_Icc_right (by linarith [ht.1]))).intervalIntegrable_of_Icc
          (by linarith [ht.2]))
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (fun s ↦ g s x),
      sub_zero, hu (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ x, hu T ⟨hT.le, le_rfl⟩ x,
      ← h]
    abel
  have hrev := contDiffOn_uncurry_Icc_of_eq_add_integral_of_lt (T := 3 * T / 4) (T' := T)
    (u := fun t x ↦ u (T - t) x) (g := fun s x ↦ -g (T - s) x) (w := fun i t x ↦ w i (T - t) x)
    (by linarith) hrevu (fun t ht x i ↦ hux (T - t) ⟨by linarith [ht.2], by
      linarith [ht.1]⟩ x i) (hg.comp hσ.continuous.continuousOn hmaps).neg
    (fun i ↦ (hw i).comp hσ.continuous.continuousOn hmaps)
  refine (ContDiffOn.comp hrev hσ.contDiffOn fun p hp ↦
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩).congr fun p _ ↦ ?_
  simp [σ, uncurry_def]

/-- **`C¹` on a closed slab.** If `u(t, x) = u(0, x) + ∫₀ᵗ g(s, x) ds` and
`∂ᵢ u(t, x) = wᵢ(t, x)` for `t ∈ [0, T]`, with `g` and `wᵢ` continuous on `[0, T] × ℝⁿ`, then
`uncurry u` is `C¹` on the closed slab `[0, T] × ℝⁿ`, one-sided at both ends. -/
theorem contDiffOn_uncurry_Icc_of_eq_add_integral
    (hu : ∀ t ∈ Icc 0 T, ∀ x, u t x = u 0 x + ∫ s in 0..t, g s x)
    (hux : ∀ t ∈ Icc 0 T, ∀ x i,
      HasDerivAt (fun r : ℝ ↦ u t (x + r • EuclideanSpace.single i 1)) (w i t x) 0)
    (hg : ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ))
    (hw : ∀ i, ContinuousOn (uncurry (w i)) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ 1 (uncurry u) (Icc 0 T ×ˢ univ) := by
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · simp [Icc_eq_empty_of_lt hT]
  · -- `T = 0`: the time-constant function `u(0, x)` has the same values on `{0} × ℝⁿ`.
    refine (contDiffOn_uncurry_Icc_of_eq_add_integral_of_lt (T := 0) (T' := 1)
      (u := fun _ x ↦ u 0 x) (g := fun _ _ ↦ (0 : G)) (w := fun i _ x ↦ w i 0 x) zero_lt_one
      (fun _ _ _ ↦ by simp) (fun _ _ x i ↦ hux 0 ⟨le_rfl, le_rfl⟩ x i) continuousOn_const
      fun i ↦ (hw i).comp (f := fun p : ℝ × EuclideanSpace ℝ ι ↦ ((0 : ℝ), p.2)) (by fun_prop)
        fun _ _ ↦ ⟨⟨le_rfl, le_rfl⟩, mem_univ _⟩).congr fun p hp ↦ ?_
    simp [uncurry_def, le_antisymm hp.1.2 hp.1.1]
  have hleft := contDiffOn_uncurry_Icc_of_eq_add_integral_of_lt (T := 3 * T / 4) (by linarith)
    hu hux hg hw
  have hright := contDiffOn_uncurry_Icc_div_four hT hu hux hg hw
  refine contDiffOn_of_locally_contDiffOn fun p _ ↦ ?_
  rcases lt_or_ge p.1 (3 * T / 4) with h | h
  · exact ⟨Iio (3 * T / 4) ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨h, mem_univ _⟩,
      hleft.mono fun q hq ↦ ⟨⟨hq.1.1.1, hq.2.1.le⟩, mem_univ _⟩⟩
  · exact ⟨Ioi (T / 4) ×ˢ univ, isOpen_Ioi.prod isOpen_univ,
      ⟨show T / 4 < p.1 by linarith, mem_univ _⟩,
      hright.mono fun q hq ↦ ⟨⟨hq.2.1.le, hq.1.1.2⟩, mem_univ _⟩⟩

end TauCeti
