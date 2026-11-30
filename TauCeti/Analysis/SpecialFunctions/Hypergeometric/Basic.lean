/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.Complex.HalfPlaneIdentity
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Holomorphy
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The Gauss hypergeometric function on the cut plane

This file defines `Complex.regularizedGaussHypergeometric` (`𝐅(a, b; c; z)`) and
`Complex.gaussHypergeometric` (`F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`) on the cut plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane}` for all complex parameters `a`, `b`, `c`, by analytic
continuation of Euler's normalized integral `Complex.eulerIntegral`.

At each fixed `z` with `1 - z ∈ slitPlane`, a continuation `G` (`Complex.IsEulerContinuation G`)
is entire in `b` and in `c` and agrees with `eulerIntegral` on the strip `0 < Re b < Re c`.
Two applications of the one-variable identity principle show that any two continuations agree on
the cut plane (`Complex.IsEulerContinuation.eq`). Repeated application of the contiguous parameter
shifts in `c` (DLMF 15.5.15) and `b` (DLMF 15.5.16_5) constructs a global continuation
`Complex.exists_isEulerContinuation` that is jointly holomorphic on
`ℂ × ℂ × ℂ × {z | 1 - z ∈ slitPlane}`. Off the cut plane, both functions take `0`.

From uniqueness and joint holomorphy we obtain:
* the shift relations `Complex.regularizedGaussHypergeometric_shift_c` and
  `Complex.regularizedGaussHypergeometric_shift_b`, and Euler's integral representation
  `Complex.regularizedGaussHypergeometric_eq_eulerIntegral` (DLMF 15.6.1);
* joint holomorphy of `𝐅` and `F` (`Complex.analyticOnNhd_regularizedGaussHypergeometric`,
  `Complex.differentiableOn_regularizedGaussHypergeometric`,
  `Complex.analyticOnNhd_gaussHypergeometric`, `Complex.differentiableOn_gaussHypergeometric`).

Series expansions, nonpositive-integer reductions, terminating polynomial formulas, and
parameter/conjugation symmetries appear in
`TauCeti.Analysis.SpecialFunctions.Hypergeometric.Series`.

## References

* NIST Digital Library of Mathematical Functions, §15.2, §15.5 (15.5.15, 15.5.16_5), §15.6.
* N. N. Lebedev, *Special Functions and Their Applications*, Ch. 9 (§§9.1–9.4).
* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5 (§9).
* N. M. Temme, *Special Functions*, Ch. 5 (§5.1).
-/

public section

noncomputable section

open Complex Filter Set
open scoped Nat Topology

namespace Complex

/-! ### Euler continuations and uniqueness -/

/-- A function `G : ℂ → ℂ → ℂ → ℂ → ℂ` continues Euler's integral on the cut plane
`{z | 1 - z ∈ slitPlane}` if at every `z` in the cut plane it is entire in `b` and in `c` (with
the other arguments fixed), and agrees with `Complex.eulerIntegral` wherever `0 < Re b < Re c`. -/
def IsEulerContinuation (G : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  (∀ a c z, 1 - z ∈ slitPlane → Differentiable ℂ fun b => G a b c z) ∧
  (∀ a b z, 1 - z ∈ slitPlane → Differentiable ℂ fun c => G a b c z) ∧
  (∀ a b c z, 1 - z ∈ slitPlane → 0 < b.re → b.re < c.re →
    G a b c z = eulerIntegral a b c z)

/-- Characterization of `Complex.IsEulerContinuation`. -/
theorem isEulerContinuation_iff (G : ℂ → ℂ → ℂ → ℂ → ℂ) :
    IsEulerContinuation G ↔
      (∀ a c z, 1 - z ∈ slitPlane → Differentiable ℂ fun b => G a b c z) ∧
      (∀ a b z, 1 - z ∈ slitPlane → Differentiable ℂ fun c => G a b c z) ∧
      (∀ a b c z, 1 - z ∈ slitPlane → 0 < b.re → b.re < c.re →
        G a b c z = eulerIntegral a b c z) :=
  Iff.rfl

theorem IsEulerContinuation.differentiable_b {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (h : IsEulerContinuation G) (a c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    Differentiable ℂ fun b => G a b c z :=
  h.1 a c z hz

theorem IsEulerContinuation.differentiable_c {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (h : IsEulerContinuation G) (a b : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    Differentiable ℂ fun c => G a b c z :=
  h.2.1 a b z hz

theorem IsEulerContinuation.eq_eulerIntegral {G : ℂ → ℂ → ℂ → ℂ → ℂ}
    (h : IsEulerContinuation G) (a : ℂ) {b c z : ℂ} (hz : 1 - z ∈ slitPlane)
    (hb : 0 < b.re) (hbc : b.re < c.re) :
    G a b c z = eulerIntegral a b c z :=
  h.2.2 a b c z hz hb hbc

/-- **Uniqueness of the Euler continuation**: any two functions continuing
`Complex.eulerIntegral` agree at every point `(a, b, c, z)` with `1 - z ∈ slitPlane`. -/
theorem IsEulerContinuation.eq {G₁ G₂ : ℂ → ℂ → ℂ → ℂ → ℂ} (h₁ : IsEulerContinuation G₁)
    (h₂ : IsEulerContinuation G₂) {a b c z : ℂ} (hz : 1 - z ∈ slitPlane) :
    G₁ a b c z = G₂ a b c z := by
  have step1 {b' : ℂ} (hb' : 0 < b'.re) (c' : ℂ) : G₁ a b' c' z = G₂ a b' c' z :=
    (h₁.differentiable_c a b' hz).differentiableOn.eqOn_of_eqOn_re_gt
      (h₂.differentiable_c a b' hz).differentiableOn (a := c'.re - 1) (b := b'.re)
      (fun w hw => by
        dsimp only
        rw [h₁.eq_eulerIntegral a hz hb' hw, h₂.eq_eulerIntegral a hz hb' hw])
      (by simp only [mem_ofPred_eq]; linarith)
  exact (h₁.differentiable_b a c hz).differentiableOn.eqOn_of_eqOn_re_gt
    (h₂.differentiable_b a c hz).differentiableOn (a := b.re - 1) (b := 0)
    (fun w hw => step1 hw c) (by simp only [mem_ofPred_eq]; linarith)

/-! ### Existence by contiguous shifts of Euler's integral -/

private theorem eulerIntegral_shift_c (a : ℂ) {b c z : ℂ}
    (hb : 0 < b.re) (hbc : b.re < c.re) (hz : 1 - z ∈ slitPlane) :
    eulerIntegral a b c z =
      (c - a) * eulerIntegral a b (c + 1) z + a * eulerIntegral (a + 1) b (c + 1) z := by
  have hbc1 : b.re < (c + 1).re := by simp only [add_re, one_re]; linarith
  have hL : AnalyticOnNhd ℂ (fun ζ => eulerIntegral a b c ζ) {ζ | 1 - ζ ∈ slitPlane} :=
    (analyticOnNhd_eulerIntegral hb hbc).comp (analyticOnNhd_const.prod analyticOnNhd_id)
      fun _ h => h
  have hR : AnalyticOnNhd ℂ (fun ζ => (c - a) * eulerIntegral a b (c + 1) ζ +
      a * eulerIntegral (a + 1) b (c + 1) ζ) {ζ | 1 - ζ ∈ slitPlane} :=
    (analyticOnNhd_const.mul ((analyticOnNhd_eulerIntegral hb hbc1).comp
      (analyticOnNhd_const.prod analyticOnNhd_id) fun _ h => h)).add
      (analyticOnNhd_const.mul ((analyticOnNhd_eulerIntegral hb hbc1).comp
        (analyticOnNhd_const.prod analyticOnNhd_id) fun _ h => h))
  refine hL.eqOn_one_sub_slitPlane_of_eqOn_ball hR (fun ζ hζ => ?_) hz
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  dsimp only
  rw [← regularizedGaussHGFun_eq_eulerIntegral a hb hbc hζ',
    ← regularizedGaussHGFun_eq_eulerIntegral a hb hbc1 hζ',
    ← regularizedGaussHGFun_eq_eulerIntegral (a + 1) hb hbc1 hζ',
    regularizedGaussHGFun_eq_sub_mul_add_mul a b c hζ']

private theorem eulerIntegral_shift_b (a : ℂ) {b c z : ℂ}
    (hb : 0 < b.re) (hbc : (b + 1).re < c.re) (hz : 1 - z ∈ slitPlane) :
    eulerIntegral a b c z =
      eulerIntegral a (b + 1) c z - a * z * eulerIntegral (a + 1) (b + 1) (c + 1) z := by
  have hb1 : 0 < (b + 1).re := by simp only [add_re, one_re]; linarith
  have hbc0 : b.re < c.re := by simp only [add_re, one_re] at hbc; linarith
  have hbc1 : (b + 1).re < (c + 1).re := by simp only [add_re, one_re] at hbc ⊢; linarith
  have hL : AnalyticOnNhd ℂ (fun ζ => eulerIntegral a b c ζ) {ζ | 1 - ζ ∈ slitPlane} :=
    (analyticOnNhd_eulerIntegral hb hbc0).comp (analyticOnNhd_const.prod analyticOnNhd_id)
      fun _ h => h
  have hR : AnalyticOnNhd ℂ (fun ζ => eulerIntegral a (b + 1) c ζ -
      a * ζ * eulerIntegral (a + 1) (b + 1) (c + 1) ζ) {ζ | 1 - ζ ∈ slitPlane} :=
    ((analyticOnNhd_eulerIntegral hb1 hbc).comp
      (analyticOnNhd_const.prod analyticOnNhd_id) fun _ h => h).sub
      ((analyticOnNhd_const.mul analyticOnNhd_id).mul
        ((analyticOnNhd_eulerIntegral hb1 hbc1).comp
          (analyticOnNhd_const.prod analyticOnNhd_id) fun _ h => h))
  refine hL.eqOn_one_sub_slitPlane_of_eqOn_ball hR (fun ζ hζ => ?_) hz
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  dsimp only
  rw [← regularizedGaussHGFun_eq_eulerIntegral a hb hbc0 hζ',
    ← regularizedGaussHGFun_eq_eulerIntegral a hb1 hbc hζ',
    ← regularizedGaussHGFun_eq_eulerIntegral (a + 1) hb1 hbc1 hζ',
    regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hζ']

private def eulerShift : ℕ → ℕ → ℂ → ℂ → ℂ → ℂ → ℂ
  | 0, 0, a, b, c, z => eulerIntegral a b c z
  | 0, q + 1, a, b, c, z =>
    (c - a) * eulerShift 0 q a b (c + 1) z + a * eulerShift 0 q (a + 1) b (c + 1) z
  | p + 1, q, a, b, c, z =>
    eulerShift p q a (b + 1) c z - a * z * eulerShift p q (a + 1) (b + 1) (c + 1) z

private def eulerShiftRegion (p q : ℕ) : Set (ℂ × ℂ × ℂ × ℂ) :=
  {x | -(p : ℝ) < x.2.1.re ∧ (p : ℝ) - q < (x.2.2.1 - x.2.1).re ∧ 1 - x.2.2.2 ∈ slitPlane}

private theorem isOpen_eulerShiftRegion (p q : ℕ) : IsOpen (eulerShiftRegion p q) := by
  have heq : eulerShiftRegion p q =
      {x : ℂ × ℂ × ℂ × ℂ | -(p : ℝ) < x.2.1.re} ∩
        ({x : ℂ × ℂ × ℂ × ℂ | (p : ℝ) - q < (x.2.2.1 - x.2.1).re} ∩
          {x : ℂ × ℂ × ℂ × ℂ | 1 - x.2.2.2 ∈ slitPlane}) := rfl
  rw [heq]
  exact (isOpen_lt continuous_const
      (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ × ℂ => x.2.1.re)).inter
    ((isOpen_lt continuous_const
        (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ × ℂ => (x.2.2.1 - x.2.1).re)).inter
      (isOpen_slitPlane.preimage
        (by fun_prop : Continuous fun x : ℂ × ℂ × ℂ × ℂ => 1 - x.2.2.2)))

private theorem analyticOnNhd_eulerShift_zero (q : ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ × ℂ × ℂ × ℂ => eulerShift 0 q x.1 x.2.1 x.2.2.1 x.2.2.2)
      (eulerShiftRegion 0 q) := by
  induction q with
  | zero =>
    rintro ⟨a, b, c, z⟩ ⟨hb, hcb, hz⟩
    have hcb' : b.re < c.re := by
      simp only [Nat.cast_zero, sub_zero, sub_re] at hcb; linarith
    simpa [eulerShift] using analyticOnNhd_eulerIntegral_joint (a, b, c, z)
      ⟨by simpa using hb, hcb', hz⟩
  | succ q ih =>
    rintro ⟨a, b, c, z⟩ ⟨hb, hcb, hz⟩
    have ha : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.1) (a, b, c, z) :=
      analyticAt_fst
    have hb_at : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.2.1) (a, b, c, z) :=
      analyticAt_fst.comp analyticAt_snd
    have hc : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.2.2.1) (a, b, c, z) :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    have hz_at : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.2.2.2) (a, b, c, z) :=
      analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
    have hmem : ∀ a', (a', b, c + 1, z) ∈ eulerShiftRegion 0 q := fun a' => by
      dsimp only [eulerShiftRegion, mem_ofPred_eq] at hb hcb ⊢
      simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_sub, sub_re, add_re,
        one_re] at hb hcb ⊢
      exact ⟨by simpa using hb, by linarith, hz⟩
    have h₁ := (ih _ (hmem a)).comp_of_eq
      (ha.prod (hb_at.prod ((hc.add analyticAt_const).prod hz_at))) rfl
    have h₂ := (ih _ (hmem (a + 1))).comp_of_eq
      ((ha.add analyticAt_const).prod (hb_at.prod ((hc.add analyticAt_const).prod hz_at))) rfl
    simp only [eulerShift]
    convert ((hc.sub ha).mul h₁).add (ha.mul h₂)
    rfl

private theorem analyticOnNhd_eulerShift (p q : ℕ) :
    AnalyticOnNhd ℂ (fun x : ℂ × ℂ × ℂ × ℂ => eulerShift p q x.1 x.2.1 x.2.2.1 x.2.2.2)
      (eulerShiftRegion p q) := by
  induction p with
  | zero => exact analyticOnNhd_eulerShift_zero q
  | succ p ih =>
    rintro ⟨a, b, c, z⟩ ⟨hb, hcb, hz⟩
    have ha : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.1) (a, b, c, z) :=
      analyticAt_fst
    have hb_at : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.2.1) (a, b, c, z) :=
      analyticAt_fst.comp analyticAt_snd
    have hc : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.2.2.1) (a, b, c, z) :=
      analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
    have hz_at : AnalyticAt ℂ (fun x : ℂ × ℂ × ℂ × ℂ => x.2.2.2) (a, b, c, z) :=
      analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
    have hmem₁ : (a, b + 1, c, z) ∈ eulerShiftRegion p q := by
      dsimp only [eulerShiftRegion, mem_ofPred_eq] at hb hcb ⊢
      simp only [Nat.cast_add, Nat.cast_one, add_re, one_re, sub_re] at hb hcb ⊢
      exact ⟨by linarith, by linarith, hz⟩
    have hmem₂ : (a + 1, b + 1, c + 1, z) ∈ eulerShiftRegion p q := by
      dsimp only [eulerShiftRegion, mem_ofPred_eq] at hb hcb ⊢
      simp only [Nat.cast_add, Nat.cast_one, add_re, one_re, sub_re] at hb hcb ⊢
      exact ⟨by linarith, by linarith, hz⟩
    have h₁ := (ih _ hmem₁).comp_of_eq
      (ha.prod ((hb_at.add analyticAt_const).prod (hc.prod hz_at))) rfl
    have h₂ := (ih _ hmem₂).comp_of_eq ((ha.add analyticAt_const).prod
      ((hb_at.add analyticAt_const).prod ((hc.add analyticAt_const).prod hz_at))) rfl
    simp only [eulerShift]
    convert h₁.sub ((ha.mul hz_at).mul h₂)
    rfl

private theorem eulerShift_eq_eulerIntegral_of_lt (p q : ℕ) {a b c z : ℂ}
    (hb : 0 < b.re) (hcb : (p : ℝ) < (c - b).re) (hz : 1 - z ∈ slitPlane) :
    eulerShift p q a b c z = eulerIntegral a b c z := by
  induction p generalizing a b c with
  | zero =>
    induction q generalizing a c with
    | zero => simp [eulerShift]
    | succ q ih =>
      have hcb0 : b.re < c.re := by simp only [Nat.cast_zero, sub_re] at hcb; linarith
      have hcb1 : ((0 : ℕ) : ℝ) < (c + 1 - b).re := by
        simp only [Nat.cast_zero, sub_re, add_re, one_re] at hcb ⊢; linarith
      rw [eulerShift, ih hcb1, ih hcb1, ← eulerIntegral_shift_c a hb hcb0 hz]
  | succ p ih =>
    have hb1 : 0 < (b + 1).re := by simp only [add_re, one_re]; linarith
    have hcb1 : (p : ℝ) < (c - (b + 1)).re := by
      simp only [Nat.cast_add, Nat.cast_one, sub_re, add_re, one_re] at hcb ⊢; linarith
    have hcb2 : (p : ℝ) < (c + 1 - (b + 1)).re := by
      simp only [Nat.cast_add, Nat.cast_one, sub_re, add_re, one_re] at hcb ⊢; linarith
    have hbc' : (b + 1).re < c.re := by
      simp only [Nat.cast_add, Nat.cast_one, sub_re] at hcb
      simp only [add_re, one_re]
      linarith [(p.cast_nonneg : (0 : ℝ) ≤ p)]
    rw [eulerShift, ih hb1 hcb1, ih hb1 hcb2, ← eulerIntegral_shift_b a hb hbc' hz]

private theorem eulerShift_eq_eulerIntegral (p q : ℕ) {a b c z : ℂ}
    (hb : 0 < b.re) (hcb0 : 0 < (c - b).re) (hcb : (p : ℝ) - q < (c - b).re)
    (hz : 1 - z ∈ slitPlane) :
    eulerShift p q a b c z = eulerIntegral a b c z := by
  let M : ℝ := max 0 ((p : ℝ) - q) + b.re
  have hshift_an : AnalyticOnNhd ℂ (fun w => eulerShift p q a b w z) {w | M < w.re} := by
    refine (analyticOnNhd_eulerShift p q).comp
      (analyticOnNhd_const.prod (analyticOnNhd_const.prod
        (analyticOnNhd_id.prod analyticOnNhd_const))) fun w hw => ?_
    have hwb : max 0 ((p : ℝ) - q) < (w - b).re := by
      rw [sub_re]; exact lt_sub_iff_add_lt.mpr hw
    exact ⟨by linarith [p.cast_nonneg (α := ℝ)], lt_of_le_of_lt (le_max_right _ _) hwb, hz⟩
  have heul_an : AnalyticOnNhd ℂ (fun w => eulerIntegral a b w z) {w | M < w.re} := by
    refine analyticOnNhd_eulerIntegral_joint.comp
      (analyticOnNhd_const.prod (analyticOnNhd_const.prod
        (analyticOnNhd_id.prod analyticOnNhd_const))) fun w hw => ⟨hb, ?_, hz⟩
    have hw0 : 0 < (w - b).re := lt_of_le_of_lt (le_max_left _ _) (lt_sub_iff_add_lt.mpr hw)
    rw [sub_re] at hw0; linarith
  refine hshift_an.differentiableOn.eqOn_of_eqOn_re_gt heul_an.differentiableOn
    (b := (p : ℝ) + b.re) (fun w hw => ?_) ?_
  · exact eulerShift_eq_eulerIntegral_of_lt p q hb
      (by rw [sub_re]; exact lt_sub_iff_add_lt.mpr hw) hz
  · simp only [mem_ofPred_eq, M, ← lt_sub_iff_add_lt]
    exact max_lt (by simpa [sub_re] using hcb0) (by simpa [sub_re] using hcb)

private theorem eulerShift_compat_fixed_u {p q p' q' : ℕ} {a u d z : ℂ}
    (hu : 0 < u.re) (hd : max ((p : ℝ) - q) ((p' : ℝ) - q') < d.re) (hz : 1 - z ∈ slitPlane) :
    eulerShift p q a u (u + d) z = eulerShift p' q' a u (u + d) z := by
  let mD : ℝ := max ((p : ℝ) - q) ((p' : ℝ) - q')
  have han₁ : AnalyticOnNhd ℂ (fun w => eulerShift p q a u (u + w) z) {w | mD < w.re} :=
    (analyticOnNhd_eulerShift p q).comp
      (analyticOnNhd_const.prod (analyticOnNhd_const.prod
        ((analyticOnNhd_const.add analyticOnNhd_id).prod analyticOnNhd_const)))
      fun w hw => ⟨lt_of_le_of_lt (neg_nonpos.mpr p.cast_nonneg) hu,
        by simpa [mD] using lt_of_le_of_lt (le_max_left _ _) hw, hz⟩
  have han₂ : AnalyticOnNhd ℂ (fun w => eulerShift p' q' a u (u + w) z) {w | mD < w.re} :=
    (analyticOnNhd_eulerShift p' q').comp
      (analyticOnNhd_const.prod (analyticOnNhd_const.prod
        ((analyticOnNhd_const.add analyticOnNhd_id).prod analyticOnNhd_const)))
      fun w hw => ⟨lt_of_le_of_lt (neg_nonpos.mpr p'.cast_nonneg) hu,
        by simpa [mD] using lt_of_le_of_lt (le_max_right _ _) hw, hz⟩
  refine han₁.differentiableOn.eqOn_of_eqOn_re_gt han₂.differentiableOn
    (b := max 0 mD) (fun w hw => ?_) hd
  have hw0 : 0 < (u + w - u).re := by simpa using lt_of_le_of_lt (le_max_left _ _) hw
  have hwD : mD < (u + w - u).re := by simpa using lt_of_le_of_lt (le_max_right _ _) hw
  dsimp only
  rw [eulerShift_eq_eulerIntegral p q hu hw0 (lt_of_le_of_lt (le_max_left _ _) hwD) hz,
    eulerShift_eq_eulerIntegral p' q' hu hw0 (lt_of_le_of_lt (le_max_right _ _) hwD) hz]

private theorem eulerShift_compat {p q p' q' : ℕ} {x : ℂ × ℂ × ℂ × ℂ}
    (hx : x ∈ eulerShiftRegion p q) (hx' : x ∈ eulerShiftRegion p' q') :
    eulerShift p q x.1 x.2.1 x.2.2.1 x.2.2.2 = eulerShift p' q' x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rcases x with ⟨a, b, c, z⟩
  rcases hx with ⟨hb, hcb, hz⟩
  rcases hx' with ⟨hb', hcb', -⟩
  let mB : ℝ := max (-(p : ℝ)) (-(p' : ℝ))
  let d : ℂ := c - b
  have hd : max ((p : ℝ) - q) ((p' : ℝ) - q') < d.re := max_lt hcb hcb'
  have han₁ : AnalyticOnNhd ℂ (fun w => eulerShift p q a w (w + d) z) {u | mB < u.re} :=
    (analyticOnNhd_eulerShift p q).comp
      (analyticOnNhd_const.prod (analyticOnNhd_id.prod
        ((analyticOnNhd_id.add analyticOnNhd_const).prod analyticOnNhd_const)))
      fun w hw => ⟨lt_of_le_of_lt (le_max_left _ _) hw,
        by simpa [d] using lt_of_le_of_lt (le_max_left _ _) hd, hz⟩
  have han₂ : AnalyticOnNhd ℂ (fun w => eulerShift p' q' a w (w + d) z) {u | mB < u.re} :=
    (analyticOnNhd_eulerShift p' q').comp
      (analyticOnNhd_const.prod (analyticOnNhd_id.prod
        ((analyticOnNhd_id.add analyticOnNhd_const).prod analyticOnNhd_const)))
      fun w hw => ⟨lt_of_le_of_lt (le_max_right _ _) hw,
        by simpa [d] using lt_of_le_of_lt (le_max_right _ _) hd, hz⟩
  simpa [d] using han₁.differentiableOn.eqOn_of_eqOn_re_gt han₂.differentiableOn
    (b := 0) (fun w hw => eulerShift_compat_fixed_u hw hd hz) (max_lt hb hb')

private def eulerGlue (a b c z : ℂ) : ℂ :=
  let p := Nat.floor (max 0 (-b.re)) + 1
  let q := Nat.floor (max 0 ((p : ℝ) - (c - b).re)) + 1
  eulerShift p q a b c z

private theorem mem_eulerShiftRegion_glue {a b c z : ℂ} (hz : 1 - z ∈ slitPlane) :
    (a, b, c, z) ∈ eulerShiftRegion
      (Nat.floor (max 0 (-b.re)) + 1)
      (Nat.floor (max 0 (((Nat.floor (max 0 (-b.re)) + 1 : ℕ) : ℝ) - (c - b).re)) + 1) := by
  set p := Nat.floor (max 0 (-b.re)) + 1
  set q := Nat.floor (max 0 ((p : ℝ) - (c - b).re)) + 1
  have hp : -b.re < (p : ℝ) :=
    (le_max_right 0 (-b.re)).trans_lt (by simpa [p] using Nat.lt_floor_add_one (max 0 (-b.re)))
  have hq : (p : ℝ) - (c - b).re < (q : ℝ) :=
    (le_max_right 0 ((p : ℝ) - (c - b).re)).trans_lt
      (by simpa [q] using Nat.lt_floor_add_one (max 0 ((p : ℝ) - (c - b).re)))
  exact ⟨by linarith, by linarith, hz⟩

private theorem analyticOnNhd_eulerGlue :
    AnalyticOnNhd ℂ (fun x : ℂ × ℂ × ℂ × ℂ => eulerGlue x.1 x.2.1 x.2.2.1 x.2.2.2)
      {x | 1 - x.2.2.2 ∈ slitPlane} := by
  rintro ⟨a₀, b₀, c₀, z₀⟩ hz₀
  set p₀ := Nat.floor (max 0 (-b₀.re)) + 1
  set q₀ := Nat.floor (max 0 ((p₀ : ℝ) - (c₀ - b₀).re)) + 1
  have hx₀ : (a₀, b₀, c₀, z₀) ∈ eulerShiftRegion p₀ q₀ :=
    mem_eulerShiftRegion_glue hz₀
  refine (analyticOnNhd_eulerShift p₀ q₀ (a₀, b₀, c₀, z₀) hx₀).congr ?_
  filter_upwards [(isOpen_eulerShiftRegion p₀ q₀).mem_nhds hx₀] with ⟨a, b, c, z⟩ hx
  exact (eulerShift_compat hx (mem_eulerShiftRegion_glue hx.2.2))

private theorem isEulerContinuation_eulerGlue : IsEulerContinuation eulerGlue := by
  refine ⟨?_, ?_, ?_⟩
  · intro a c z hz w
    have hcomp : AnalyticAt ℂ (fun b' : ℂ => (a, b', c, z)) w :=
      analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
    exact ((analyticOnNhd_eulerGlue (a, w, c, z) hz).comp_of_eq hcomp rfl).differentiableAt
  · intro a b z hz w
    have hcomp : AnalyticAt ℂ (fun c' : ℂ => (a, b, c', z)) w :=
      analyticAt_const.prod (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
    exact ((analyticOnNhd_eulerGlue (a, b, w, z) hz).comp_of_eq hcomp rfl).differentiableAt
  · intro a b c z hz hb hbc
    exact eulerShift_eq_eulerIntegral _ _ hb (by simpa [sub_re] using sub_pos.mpr hbc)
      (mem_eulerShiftRegion_glue (a := a) (b := b) (c := c) hz).2.1 hz

/-- **Existence of the Euler continuation**: there exists a function
`G : ℂ → ℂ → ℂ → ℂ → ℂ` continuing `Complex.eulerIntegral` across
`{z | 1 - z ∈ slitPlane}`. -/
theorem exists_isEulerContinuation : ∃ G, IsEulerContinuation G :=
  ⟨eulerGlue, isEulerContinuation_eulerGlue⟩

/-! ### Principal branch definitions and shift relations -/

open scoped Classical in
/-- The principal branch of Olver's regularized hypergeometric function `𝐅(a, b; c; z)`
(DLMF 15.2.2), defined for all complex parameters `a`, `b`, `c` and `1 - z ∈ Complex.slitPlane`
as the unique analytic continuation of Euler's integral in `b` and `c`
(`exists_isEulerContinuation`, `IsEulerContinuation.eq`). Off the cut plane it takes the junk
value `0`. -/
def regularizedGaussHypergeometric (a b c z : ℂ) : ℂ :=
  if h : ∃ G, IsEulerContinuation G then
    if 1 - z ∈ slitPlane then h.choose a b c z else 0
  else 0

/-- The principal branch of the Gauss hypergeometric function
`F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)` (DLMF 15.2.1); the value `0` at `c ∈ {0, -1, -2, …}`
reflects Mathlib's convention `Γ(-n) = 0`, and off `{z | 1 - z ∈ Complex.slitPlane}` it takes
the junk value `0`. -/
def gaussHypergeometric (a b c z : ℂ) : ℂ :=
  Gamma c * regularizedGaussHypergeometric a b c z

/-- Defining formula for `Complex.gaussHypergeometric`. -/
theorem gaussHypergeometric_def (a b c z : ℂ) :
    gaussHypergeometric a b c z = Gamma c * regularizedGaussHypergeometric a b c z :=
  (rfl)

/-- Any Euler continuation agrees with `Complex.regularizedGaussHypergeometric` on the cut plane
`{z | 1 - z ∈ slitPlane}`. -/
theorem IsEulerContinuation.eq_regularizedGaussHypergeometric
    {G : ℂ → ℂ → ℂ → ℂ → ℂ} (hG : IsEulerContinuation G) {a b c z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    G a b c z = regularizedGaussHypergeometric a b c z := by
  have hex : ∃ H, IsEulerContinuation H := exists_isEulerContinuation
  unfold regularizedGaussHypergeometric
  simp only [hex, hz, ↓reduceDIte, ↓reduceIte]
  exact hG.eq hex.choose_spec hz

/-- `Complex.regularizedGaussHypergeometric` is an Euler continuation. -/
theorem isEulerContinuation_regularizedGaussHypergeometric :
    IsEulerContinuation regularizedGaussHypergeometric := by
  refine ⟨?_, ?_, ?_⟩
  · intro a c z hz
    have hfun : (fun b => regularizedGaussHypergeometric a b c z) = fun b => eulerGlue a b c z :=
      funext fun b => (isEulerContinuation_eulerGlue.eq_regularizedGaussHypergeometric hz).symm
    rw [hfun]
    exact isEulerContinuation_eulerGlue.differentiable_b a c hz
  · intro a b z hz
    have hfun : (fun c => regularizedGaussHypergeometric a b c z) = fun c => eulerGlue a b c z :=
      funext fun c => (isEulerContinuation_eulerGlue.eq_regularizedGaussHypergeometric hz).symm
    rw [hfun]
    exact isEulerContinuation_eulerGlue.differentiable_c a b hz
  · intro a b c z hz hb hbc
    rw [← isEulerContinuation_eulerGlue.eq_regularizedGaussHypergeometric hz]
    exact isEulerContinuation_eulerGlue.eq_eulerIntegral a hz hb hbc

/-- Off the cut plane `{z | 1 - z ∈ slitPlane}`, `regularizedGaussHypergeometric` takes the
junk value `0`. -/
@[simp]
theorem regularizedGaussHypergeometric_of_not_one_sub_mem_slitPlane (a b c : ℂ) {z : ℂ}
    (hz : 1 - z ∉ slitPlane) : regularizedGaussHypergeometric a b c z = 0 := by
  unfold regularizedGaussHypergeometric
  simp [hz]

/-- At `z = 1` (off the cut plane), `regularizedGaussHypergeometric` takes the junk value `0`. -/
theorem regularizedGaussHypergeometric_one (a b c : ℂ) :
    regularizedGaussHypergeometric a b c 1 = 0 :=
  regularizedGaussHypergeometric_of_not_one_sub_mem_slitPlane a b c (by simp)

/-- Off the cut plane `{z | 1 - z ∈ slitPlane}`, `gaussHypergeometric` takes the junk value
`0`. -/
@[simp]
theorem gaussHypergeometric_of_not_one_sub_mem_slitPlane (a b c : ℂ) {z : ℂ}
    (hz : 1 - z ∉ slitPlane) : gaussHypergeometric a b c z = 0 := by
  simp [gaussHypergeometric_def, hz]

/-- At `z = 1` (off the cut plane), `gaussHypergeometric` takes the junk value `0`. -/
theorem gaussHypergeometric_one (a b c : ℂ) :
    gaussHypergeometric a b c 1 = 0 := by
  simp

/-- At nonpositive integer third parameters, `gaussHypergeometric` vanishes by Mathlib's
convention `Γ(-n) = 0`. -/
@[simp]
theorem gaussHypergeometric_neg_natCast (a b z : ℂ) (n : ℕ) :
    gaussHypergeometric a b (-n) z = 0 := by
  rw [gaussHypergeometric_def, Gamma_neg_nat_eq_zero, zero_mul]

/-- Outside the poles of `Γ`,
`regularizedGaussHypergeometric a b c z = gaussHypergeometric a b c z / Γ(c)`. -/
theorem regularizedGaussHypergeometric_eq_gaussHypergeometric_div_Gamma (a b : ℂ) {c : ℂ}
    (hc : ∀ k : ℕ, c ≠ -k) (z : ℂ) :
    regularizedGaussHypergeometric a b c z = gaussHypergeometric a b c z / Gamma c := by
  rw [gaussHypergeometric_def, mul_div_cancel_left₀ _ (Gamma_ne_zero hc)]

/-- **Euler's integral representation** (DLMF 15.6.1): for `0 < Re b < Re c` and
`1 - z ∈ slitPlane`, `regularizedGaussHypergeometric a b c z` equals
`Complex.eulerIntegral a b c z`. -/
theorem regularizedGaussHypergeometric_eq_eulerIntegral {a b c z : ℂ} (hz : 1 - z ∈ slitPlane)
    (hb : 0 < b.re) (hbc : b.re < c.re) :
    regularizedGaussHypergeometric a b c z = eulerIntegral a b c z :=
  isEulerContinuation_regularizedGaussHypergeometric.eq_eulerIntegral a hz hb hbc

/-- **Shift relation in `c`** (regularized form of DLMF 15.5.15; Lebedev (9.2.5)):
`𝐅(a, b; c; z) = (c - a) 𝐅(a, b; c + 1; z) + a 𝐅(a + 1, b; c + 1; z)` for all complex
parameters `a`, `b`, `c` and `z : ℂ`. -/
theorem regularizedGaussHypergeometric_shift_c (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      (c - a) * regularizedGaussHypergeometric a b (c + 1) z +
        a * regularizedGaussHypergeometric (a + 1) b (c + 1) z := by
  by_cases hz : 1 - z ∈ slitPlane
  · let G₁ : ℂ → ℂ → ℂ → ℂ → ℂ := fun a' b' c' z' =>
      (c' - a') * regularizedGaussHypergeometric a' b' (c' + 1) z' +
        a' * regularizedGaussHypergeometric (a' + 1) b' (c' + 1) z'
    have hG₁ : IsEulerContinuation G₁ := by
      have hreg := isEulerContinuation_regularizedGaussHypergeometric
      refine ⟨fun a' c' z' hz' => ?_, fun a' b' z' hz' => ?_, fun a' b' c' z' hz' hb hbc => ?_⟩
      · exact ((hreg.differentiable_b a' (c' + 1) hz').const_mul _).add
          ((hreg.differentiable_b (a' + 1) (c' + 1) hz').const_mul _)
      · exact ((differentiable_id.sub_const a').mul
          ((hreg.differentiable_c a' b' hz').comp (differentiable_id.add_const 1))).add
          (((hreg.differentiable_c (a' + 1) b' hz').comp
            (differentiable_id.add_const 1)).const_mul a')
      · have hbc1 : b'.re < (c' + 1).re := by simp only [add_re, one_re]; linarith
        dsimp only [G₁]
        rw [hreg.eq_eulerIntegral a' hz' hb hbc1, hreg.eq_eulerIntegral (a' + 1) hz' hb hbc1,
          ← eulerIntegral_shift_c a' hb hbc hz']
    exact isEulerContinuation_regularizedGaussHypergeometric.eq hG₁ hz
  · simp [hz]

/-- **Shift relation in `b`** (regularized form of DLMF 15.5.16_5; Lebedev (9.2.13)):
`𝐅(a, b; c; z) = 𝐅(a, b + 1; c; z) - a z 𝐅(a + 1, b + 1; c + 1; z)` for all complex
parameters `a`, `b`, `c` and `z : ℂ`. -/
theorem regularizedGaussHypergeometric_shift_b (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      regularizedGaussHypergeometric a (b + 1) c z -
        a * z * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z := by
  by_cases hz : 1 - z ∈ slitPlane
  · have hreg := isEulerContinuation_regularizedGaussHypergeometric
    have hb1 (b' : ℂ) (hb : 0 < b'.re) : 0 < (b' + 1).re := by
      simp only [add_re, one_re]; linarith
    let G₁ : ℂ → ℂ → ℂ → ℂ → ℂ := fun a' b' c' z' =>
      regularizedGaussHypergeometric a' (b' + 1) c' z' -
        a' * z' * regularizedGaussHypergeometric (a' + 1) (b' + 1) (c' + 1) z'
    have hd_b : Differentiable ℂ fun b' => G₁ a b' c z :=
      ((hreg.differentiable_b a c hz).comp (differentiable_id.add_const 1)).sub
        (((hreg.differentiable_b (a + 1) (c + 1) hz).comp
          (differentiable_id.add_const 1)).const_mul _)
    have hd_c (b' : ℂ) : Differentiable ℂ fun c' => G₁ a b' c' z :=
      (hreg.differentiable_c a (b' + 1) hz).sub
        (((hreg.differentiable_c (a + 1) (b' + 1) hz).comp
          (differentiable_id.add_const 1)).const_mul _)
    have step_c {b' : ℂ} (hb' : 0 < b'.re) (c' : ℂ) :
        regularizedGaussHypergeometric a b' c' z = G₁ a b' c' z := by
      refine (hreg.differentiable_c a b' hz).differentiableOn.eqOn_of_eqOn_re_gt
        (hd_c b').differentiableOn (a := c'.re - 1) (b := (b' + 1).re)
        (fun w hw => ?_) (by simp only [mem_ofPred_eq]; linarith)
      have hbw : (b' + 1).re < w.re := hw
      have hw0 : b'.re < w.re := by simp only [add_re, one_re] at hbw; linarith
      have hw1 : (b' + 1).re < (w + 1).re := by simp only [add_re, one_re] at hbw ⊢; linarith
      dsimp only [G₁]
      rw [hreg.eq_eulerIntegral a hz hb' hw0, hreg.eq_eulerIntegral a hz (hb1 b' hb') hbw,
        hreg.eq_eulerIntegral (a + 1) hz (hb1 b' hb') hw1,
        ← eulerIntegral_shift_b a hb' hbw hz]
    exact (hreg.differentiable_b a c hz).differentiableOn.eqOn_of_eqOn_re_gt
      hd_b.differentiableOn (a := b.re - 1) (b := 0) (fun w hw => step_c hw c)
      (by simp only [mem_ofPred_eq]; linarith)
  · simp [hz]

/-! ### Joint holomorphy and the cut-plane analyticity API -/

/-- **Joint holomorphy of `𝐅`** in `(a, b, c, z)` on
`ℂ × ℂ × ℂ × {z | 1 - z ∈ slitPlane}`. -/
theorem analyticOnNhd_regularizedGaussHypergeometric :
    AnalyticOnNhd ℂ
      (fun q : ℂ × ℂ × ℂ × ℂ => regularizedGaussHypergeometric q.1 q.2.1 q.2.2.1 q.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) := by
  rintro ⟨a₀, b₀, c₀, z₀⟩ ⟨-, -, -, hz₀⟩
  have heq : (fun q : ℂ × ℂ × ℂ × ℂ => eulerGlue q.1 q.2.1 q.2.2.1 q.2.2.2) =ᶠ[
      𝓝 (a₀, b₀, c₀, z₀)]
      fun q => regularizedGaussHypergeometric q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    have ho : IsOpen {q : ℂ × ℂ × ℂ × ℂ | 1 - q.2.2.2 ∈ slitPlane} :=
      isOpen_slitPlane.preimage (by fun_prop)
    filter_upwards [ho.mem_nhds hz₀] with q hq
    exact isEulerContinuation_eulerGlue.eq_regularizedGaussHypergeometric hq
  exact (analyticOnNhd_eulerGlue (a₀, b₀, c₀, z₀) hz₀).congr heq

/-- `Complex.regularizedGaussHypergeometric` is complex-differentiable jointly in `(a, b, c, z)`
on `ℂ³` times the cut plane `{z | 1 - z ∈ slitPlane}`. -/
theorem differentiableOn_regularizedGaussHypergeometric :
    DifferentiableOn ℂ
      (fun q : ℂ × ℂ × ℂ × ℂ => regularizedGaussHypergeometric q.1 q.2.1 q.2.2.1 q.2.2.2)
      (univ ×ˢ univ ×ˢ univ ×ˢ {z | 1 - z ∈ slitPlane}) :=
  analyticOnNhd_regularizedGaussHypergeometric.differentiableOn

/-- Composition of `Complex.regularizedGaussHypergeometric` with four analytic maps is analytic
wherever the argument avoids `[1, ∞)`. -/
theorem _root_.AnalyticAt.regularizedGaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E} (ha : AnalyticAt ℂ fa x)
    (hb : AnalyticAt ℂ fb x) (hc : AnalyticAt ℂ fc x) (hz : AnalyticAt ℂ fz x)
    (hz_cut : 1 - fz x ∈ slitPlane) :
    AnalyticAt ℂ
      (fun w => Complex.regularizedGaussHypergeometric (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticOnNhd_regularizedGaussHypergeometric _
    ⟨mem_univ _, mem_univ _, mem_univ _, hz_cut⟩).comp (ha.prod (hb.prod (hc.prod hz)))

/-- Composition of `Complex.regularizedGaussHypergeometric` with four differentiable maps at `x`
is complex-differentiable at `x` when `1 - fz x ∈ slitPlane`. -/
theorem _root_.DifferentiableAt.regularizedGaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E} (ha : DifferentiableAt ℂ fa x)
    (hb : DifferentiableAt ℂ fb x) (hc : DifferentiableAt ℂ fc x)
    (hz : DifferentiableAt ℂ fz x) (hz_cut : 1 - fz x ∈ slitPlane) :
    DifferentiableAt ℂ
      (fun w => Complex.regularizedGaussHypergeometric (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticOnNhd_regularizedGaussHypergeometric _
    ⟨mem_univ _, mem_univ _, mem_univ _, hz_cut⟩).differentiableAt.comp x
    (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- Composition of `Complex.regularizedGaussHypergeometric` with four maps differentiable within `s`
at `x` is differentiable within `s` at `x` when `1 - fz x ∈ slitPlane`. -/
theorem _root_.DifferentiableWithinAt.regularizedGaussHypergeometric {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E} {x : E}
    (ha : DifferentiableWithinAt ℂ fa s x) (hb : DifferentiableWithinAt ℂ fb s x)
    (hc : DifferentiableWithinAt ℂ fc s x) (hz : DifferentiableWithinAt ℂ fz s x)
    (hz_cut : 1 - fz x ∈ slitPlane) :
    DifferentiableWithinAt ℂ
      (fun w => Complex.regularizedGaussHypergeometric (fa w) (fb w) (fc w) (fz w)) s x :=
  (analyticOnNhd_regularizedGaussHypergeometric _
    ⟨mem_univ _, mem_univ _, mem_univ _, hz_cut⟩).differentiableAt.comp_differentiableWithinAt x
    (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- Composition of `Complex.regularizedGaussHypergeometric` with four maps differentiable on `s`
is differentiable on `s` when `1 - fz w ∈ slitPlane` for all `w ∈ s`. -/
theorem _root_.DifferentiableOn.regularizedGaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E} (ha : DifferentiableOn ℂ fa s)
    (hb : DifferentiableOn ℂ fb s) (hc : DifferentiableOn ℂ fc s)
    (hz : DifferentiableOn ℂ fz s) (hz_cut : ∀ w ∈ s, 1 - fz w ∈ slitPlane) :
    DifferentiableOn ℂ
      (fun w => Complex.regularizedGaussHypergeometric (fa w) (fb w) (fc w) (fz w)) s :=
  fun w hw => (ha w hw).regularizedGaussHypergeometric (hb w hw) (hc w hw) (hz w hw) (hz_cut w hw)

/-- For fixed parameters `a`, `b`, `c`, `z ↦ 𝐅(a, b; c; z)` is analytic on the cut plane
`{z | 1 - z ∈ slitPlane}`. -/
theorem analyticOnNhd_regularizedGaussHypergeometric_arg (a b c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHypergeometric a b c) {z | 1 - z ∈ slitPlane} :=
  fun _ hz => analyticAt_const.regularizedGaussHypergeometric analyticAt_const analyticAt_const
    analyticAt_id hz

/-- For fixed parameters `a`, `b`, `c`, `z ↦ 𝐅(a, b; c; z)` is holomorphic on the cut plane
`{z | 1 - z ∈ slitPlane}`. -/
theorem differentiableOn_regularizedGaussHypergeometric_arg (a b c : ℂ) :
    DifferentiableOn ℂ (regularizedGaussHypergeometric a b c) {z | 1 - z ∈ slitPlane} :=
  (analyticOnNhd_regularizedGaussHypergeometric_arg a b c).differentiableOn

/-- **Joint holomorphy of `F`** in `(a, b, c, z)` away from the poles `c ∈ {0, -1, -2, …}` and
the branch cut `[1, ∞)`. -/
theorem analyticOnNhd_gaussHypergeometric :
    AnalyticOnNhd ℂ
      (fun q : ℂ × ℂ × ℂ × ℂ => gaussHypergeometric q.1 q.2.1 q.2.2.1 q.2.2.2)
      (univ ×ˢ univ ×ˢ {c | ∀ k : ℕ, c ≠ -(k : ℂ)} ×ˢ {z | 1 - z ∈ slitPlane}) := by
  rintro q ⟨-, -, hc, hz⟩
  have hΓ : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ => Gamma q.2.2.1) q :=
    AnalyticAt.comp (g := Gamma) (analyticAt_Gamma hc)
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
  exact hΓ.mul (analyticOnNhd_regularizedGaussHypergeometric q
    ⟨mem_univ _, mem_univ _, mem_univ _, hz⟩)

/-- `Complex.gaussHypergeometric` is jointly complex-differentiable on
`ℂ × ℂ × {c | c ∉ -ℕ} × {z | 1 - z ∈ slitPlane}`. -/
theorem differentiableOn_gaussHypergeometric :
    DifferentiableOn ℂ
      (fun q : ℂ × ℂ × ℂ × ℂ => gaussHypergeometric q.1 q.2.1 q.2.2.1 q.2.2.2)
      (univ ×ˢ univ ×ˢ {c | ∀ k : ℕ, c ≠ -(k : ℂ)} ×ˢ {z | 1 - z ∈ slitPlane}) :=
  analyticOnNhd_gaussHypergeometric.differentiableOn

/-- Composition of `Complex.gaussHypergeometric` with four analytic maps is analytic wherever the
third parameter avoids `{0, -1, -2, …}` and the argument avoids `[1, ∞)`. -/
theorem _root_.AnalyticAt.gaussHypergeometric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {fa fb fc fz : E → ℂ} {x : E} (ha : AnalyticAt ℂ fa x) (hb : AnalyticAt ℂ fb x)
    (hc : AnalyticAt ℂ fc x) (hz : AnalyticAt ℂ fz x) (hc_pole : ∀ k : ℕ, fc x ≠ -(k : ℂ))
    (hz_cut : 1 - fz x ∈ slitPlane) :
    AnalyticAt ℂ
      (fun w => Complex.gaussHypergeometric (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticOnNhd_gaussHypergeometric _
    ⟨mem_univ _, mem_univ _, hc_pole, hz_cut⟩).comp (ha.prod (hb.prod (hc.prod hz)))

/-- Composition of `Complex.gaussHypergeometric` with four differentiable maps at `x` is
complex-differentiable at `x` when `fc x ∉ -ℕ` and `1 - fz x ∈ slitPlane`. -/
theorem _root_.DifferentiableAt.gaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E} (ha : DifferentiableAt ℂ fa x)
    (hb : DifferentiableAt ℂ fb x) (hc : DifferentiableAt ℂ fc x)
    (hz : DifferentiableAt ℂ fz x) (hc_pole : ∀ k : ℕ, fc x ≠ -(k : ℂ))
    (hz_cut : 1 - fz x ∈ slitPlane) :
    DifferentiableAt ℂ
      (fun w => Complex.gaussHypergeometric (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticOnNhd_gaussHypergeometric _
    ⟨mem_univ _, mem_univ _, hc_pole, hz_cut⟩).differentiableAt.comp x
    (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- Composition of `Complex.gaussHypergeometric` with four maps differentiable within `s` at `x`
is differentiable within `s` at `x` when `fc x ∉ -ℕ` and `1 - fz x ∈ slitPlane`. -/
theorem _root_.DifferentiableWithinAt.gaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E} {x : E}
    (ha : DifferentiableWithinAt ℂ fa s x) (hb : DifferentiableWithinAt ℂ fb s x)
    (hc : DifferentiableWithinAt ℂ fc s x) (hz : DifferentiableWithinAt ℂ fz s x)
    (hc_pole : ∀ k : ℕ, fc x ≠ -(k : ℂ)) (hz_cut : 1 - fz x ∈ slitPlane) :
    DifferentiableWithinAt ℂ
      (fun w => Complex.gaussHypergeometric (fa w) (fb w) (fc w) (fz w)) s x :=
  (analyticOnNhd_gaussHypergeometric _
    ⟨mem_univ _, mem_univ _, hc_pole, hz_cut⟩).differentiableAt.comp_differentiableWithinAt x
    (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- Composition of `Complex.gaussHypergeometric` with four maps differentiable on `s` is
differentiable on `s` when `fc w ∉ -ℕ` and `1 - fz w ∈ slitPlane` for all `w ∈ s`. -/
theorem _root_.DifferentiableOn.gaussHypergeometric {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E} (ha : DifferentiableOn ℂ fa s)
    (hb : DifferentiableOn ℂ fb s) (hc : DifferentiableOn ℂ fc s)
    (hz : DifferentiableOn ℂ fz s) (hc_pole : ∀ w ∈ s, ∀ k : ℕ, fc w ≠ -(k : ℂ))
    (hz_cut : ∀ w ∈ s, 1 - fz w ∈ slitPlane) :
    DifferentiableOn ℂ
      (fun w => Complex.gaussHypergeometric (fa w) (fb w) (fc w) (fz w)) s :=
  fun w hw => (ha w hw).gaussHypergeometric (hb w hw) (hc w hw) (hz w hw)
    (hc_pole w hw) (hz_cut w hw)

/-- For fixed parameters `a`, `b`, `c`, `z ↦ F(a, b; c; z)` is analytic on the cut plane
`{z | 1 - z ∈ slitPlane}` for every `c` (vanishing identically at `c ∈ -ℕ`). -/
theorem analyticOnNhd_gaussHypergeometric_arg (a b c : ℂ) :
    AnalyticOnNhd ℂ (gaussHypergeometric a b c) {z | 1 - z ∈ slitPlane} :=
  fun _ hz => analyticAt_const.mul (analyticOnNhd_regularizedGaussHypergeometric_arg a b c _ hz)

/-- For fixed parameters `a`, `b`, `c`, `z ↦ F(a, b; c; z)` is holomorphic on the cut plane
`{z | 1 - z ∈ slitPlane}`. -/
theorem differentiableOn_gaussHypergeometric_arg (a b c : ℂ) :
    DifferentiableOn ℂ (gaussHypergeometric a b c) {z | 1 - z ∈ slitPlane} :=
  (analyticOnNhd_gaussHypergeometric_arg a b c).differentiableOn

end Complex
