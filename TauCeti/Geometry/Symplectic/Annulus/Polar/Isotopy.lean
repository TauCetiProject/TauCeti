/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.Polar.Chart
public import TauCeti.Geometry.Symplectic.Annulus.Strip.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Stage
import TauCeti.Geometry.Symplectic.Annulus.Polar.Lift

/-!
# From isotopies of the plane to isotopies of the closed strip

Let `g` be a map of `ℝ × ℝ` equal to the identity off the open strip `0 < y < 1`, and let `k t`,
`t ∈ [0, 1]`, be an isotopy of the plane from the identity to `g` read in the polar coordinates
`P (x, y) = exp (2 π i (x + i y))`. The maps `k t` are only required to be the identity far from
the origin and to preserve the norm near the origin, as an isotopy of rotations does; they need
not preserve the round annulus `P (ℝ × [0, 1])`. This file produces from it an isotopy from the
identity to `g` through maps which do preserve the closed strip `ℝ × [0, 1]`, that is, through
lifts of diffeomorphisms of the closed annulus (`TauCeti.IsStripDiffeomorph`).

The lift `K t` of `k t` preserves the height off a band `a < y < b` with `a ≤ 0` and `1 ≤ b`, so
its conjugate by an affine change of height carrying `[0, 1]` to `[a, b]`
(`TauCeti.heightConj`) preserves the closed strip. This is an isotopy from the identity to the
conjugate of `g`, and moving the band `[a, b]` back to `[0, 1]` joins that conjugate to `g`, since
`g` is the identity off every band in between.

## Main results

* `TauCeti.exists_isotopy_strip_of_isotopy_plane`: the isotopy of the closed strip.
-/

public section

noncomputable section

open Complex Function Set
open scoped ContDiff Manifold Real

namespace TauCeti

variable {n : ℕ∞}

/-- A lift through the polar coordinates of a map preserving the norm at `stripPolar p` preserves
the height of `p`. -/
private theorem snd_eq_of_norm_stripPolar_eq {p q : ℝ × ℝ}
    (h : ‖stripPolar q‖ = ‖stripPolar p‖) : q.2 = p.2 := by
  rw [norm_stripPolar, norm_stripPolar, Real.exp_eq_exp, neg_inj] at h
  exact mul_left_cancel₀ (by positivity) h

/-- The lift `K t` through the polar coordinates of the isotopy `k t` of
`TauCeti.exists_isotopy_strip_of_isotopy_plane`, reparametrized in time: it runs from the identity
to `g`, and there is a band `a < y < b` containing the open strip off which every `K t` preserves
the height. -/
private theorem exists_lift_isotopy_eq (hn : 1 ≤ n) {g : ℝ × ℝ → ℝ × ℝ} (hgc : Continuous g)
    (hg : ∀ p : ℝ × ℝ, p.2 ∉ Ioo 0 1 → g p = p)
    {k : ℝ → ℂ ≃ₘ^n⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} (hk : ContDiff ℝ n fun q : ℝ × ℂ ↦ k q.1 q.2)
    (hk0 : ∀ w, k 0 w = w) (hk1 : ∀ p, k 1 (stripPolar p) = stripPolar (g p)) {r ε : ℝ}
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, r ≤ ‖w‖ → k t w = w) (hε : 0 < ε)
    (hkε : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ ε → ‖k t w‖ = ‖w‖) :
    ∃ K : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ K q.1 q.2) ∧ K 0 = id ∧ K 1 = g ∧
      (∀ t (p : ℝ × ℝ) (j : ℤ), K t (p + ((j : ℝ), 0)) = K t p + ((j : ℝ), 0)) ∧
      (∀ t, Bijective (K t)) ∧ (∀ t p, (fderiv ℝ (K t) p).IsInvertible) ∧
      ∃ a ≤ 0, ∃ b ≥ 1, ∀ t, ∀ p : ℝ × ℝ, p.2 ∉ Ioo a b → (K t p).2 = p.2 := by
  -- Reparametrize the isotopy so that the hypotheses hold at all times.
  have hσ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hσ1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  obtain ⟨K, hKc, hK, hK0, hdeck, hbij, hinv, hfix⟩ :=
    exists_lift_stripPolar (k := fun t ↦ k (Real.smoothTransition t)) (by exact_mod_cast hn)
      (hk.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
      (by simpa [hσ0] using hk0)
      (fun t ↦ norm_eq_zero.1 ((hkε _ (hσ t) 0 (by simpa using hε.le)).trans norm_zero))
  -- Below the height `-|r|` the isotopy is stationary.
  have hlow (p : ℝ × ℝ) (hp : p.2 ≤ -|r|) : r ≤ ‖stripPolar p‖ := by
    rw [norm_stripPolar]
    refine (le_abs_self r).trans ((?_ : |r| ≤ _).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    nlinarith [Real.two_le_pi, abs_nonneg r]
  refine ⟨K, hKc, funext hK0, ?_, hdeck, hbij, hinv, -|r|, by simp,
    max 1 (-Real.log ε / (2 * π)), le_max_left _ _, fun t p hp ↦ ?_⟩
  · have hp : r ≤ ‖stripPolar (0, -|r|)‖ := hlow _ le_rfl
    refine eq_of_stripPolar_comp_eq (hKc.continuous.comp (Continuous.prodMk_right 1)) hgc
      (fun p ↦ by rw [hK, hσ1, hk1]) (x₀ := (0, -|r|)) ?_
    rw [hfix _ (fun t ↦ hr _ (hσ t) _ hp), hg _ (by simp)]
  · refine snd_eq_of_norm_stripPolar_eq ?_
    rw [hK]
    rcases le_or_gt p.2 (-|r|) with h | h
    · rw [hr _ (hσ t) _ (hlow p h)]
    · have hb : -Real.log ε / (2 * π) ≤ p.2 :=
        (le_max_right _ _).trans (not_lt.1 fun h' ↦ hp ⟨h, h'⟩)
      refine hkε _ (hσ t) _ ?_
      rw [norm_stripPolar, ← Real.le_log_iff_exp_le hε]
      rw [div_le_iff₀ (by positivity)] at hb
      linarith

/-- **Transfer of an isotopy of the plane to the closed strip.** Let `g` be a continuous map of
`ℝ × ℝ` equal to the identity off the open strip `0 < y < 1`. Let `k t` be `C^n` diffeomorphisms of
the plane, `1 ≤ n`, jointly `C^n` in `(t, w)`, with `k 0 = id` and `k 1 (P p) = P (g p)` for the
polar coordinates `P`. Suppose that for `t ∈ [0, 1]` the map `k t` is the identity at the points of
norm at least `r` and preserves the norm at the points of norm at most `ε`, for some `ε > 0`.
Then there are maps `F t` of `ℝ × ℝ`, jointly `C^n` in `(t, p)`, with `F 0 = id` and `F 1 = g`,
each of which restricts to a lift of a diffeomorphism of the closed annulus preserving each
boundary circle. -/
theorem exists_isotopy_strip_of_isotopy_plane (hn : 1 ≤ n) {g : ℝ × ℝ → ℝ × ℝ}
    (hgc : Continuous g) (hg : ∀ p : ℝ × ℝ, p.2 ∉ Ioo 0 1 → g p = p)
    {k : ℝ → ℂ ≃ₘ^n⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} (hk : ContDiff ℝ n fun q : ℝ × ℂ ↦ k q.1 q.2)
    (hk0 : ∀ w, k 0 w = w) (hk1 : ∀ p, k 1 (stripPolar p) = stripPolar (g p)) {r ε : ℝ}
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, r ≤ ‖w‖ → k t w = w) (hε : 0 < ε)
    (hkε : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ ε → ‖k t w‖ = ‖w‖) :
    ∃ F : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) ∧ F 0 = id ∧ F 1 = g ∧
      ∀ t, IsStripDiffeomorph (F t) := by
  obtain ⟨K, hKc, hK0, hK1, hdeck, hbij, hinv, a, ha, b, hb, hout⟩ :=
    exists_lift_isotopy_eq hn hgc hg hk hk0 hk1 hr hε hkε
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  have hKt (t : ℝ) : ContDiff ℝ n (K t) := hKc.comp (contDiff_const.prodMk contDiff_id)
  have hgK : ContDiff ℝ n g := hK1 ▸ hKt 1
  have hc : 0 < b - a := by linarith
  -- The heights `a s = (1 - σ(s)) a` and `a s + c s = 1 + (1 - σ(s)) (b - 1)` move to `0` and `1`.
  have hσ (s : ℝ) : 0 ≤ 1 - Real.smoothTransition s := sub_nonneg.2 (Real.smoothTransition.le_one s)
  have hσc : ContDiff ℝ n fun s ↦ 1 - Real.smoothTransition s :=
    contDiff_const.sub Real.smoothTransition.contDiff
  have hcs (s : ℝ) : 0 < 1 + (1 - Real.smoothTransition s) * (b - a - 1) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hσ s) (by linarith))
  have hgS (a c : ℝ) (hc : 0 < c) (ha : a ≤ 0) (hac : 1 ≤ a + c) :
      IsStripDiffeomorph (heightConj a c g) :=
    .heightConj (hgK.differentiable hn0) (hK1 ▸ hdeck 1) (hK1 ▸ hbij 1) (hK1 ▸ hinv 1) hc
      fun p hp ↦ by rw [hg p fun h ↦ hp ⟨ha.trans_lt h.1, h.2.trans_le hac⟩]
  obtain ⟨F, hFc, hF0, hF1, hF⟩ := exists_contDiff_join_three (Q := IsStripDiffeomorph)
    (A := fun s ↦ heightConj a (b - a) (K s))
    (B := fun s ↦ heightConj ((1 - Real.smoothTransition s) * a)
      (1 + (1 - Real.smoothTransition s) * (b - a - 1)) g) (C := fun _ ↦ g)
    (contDiff_const.heightConj contDiff_const (fun _ ↦ hc.ne') hKc)
    ((hσc.mul contDiff_const).heightConj (F := fun _ ↦ g)
      (contDiff_const.add (hσc.mul contDiff_const)) (fun s ↦ (hcs s).ne') (hgK.comp contDiff_snd))
    (hgK.comp contDiff_snd) (by simp [hK1, Real.smoothTransition.zero_of_nonpos])
    (by simp [Real.smoothTransition.one_of_one_le])
    (fun s _ ↦ .heightConj ((hKt s).differentiable hn0) (hdeck s) (hbij s) (hinv s) hc
      (by simpa using hout s))
    (fun s _ ↦ hgS _ _ (hcs s) (mul_nonpos_of_nonneg_of_nonpos (hσ s) ha)
      (by nlinarith [mul_nonneg (hσ s) (sub_nonneg.2 hb)]))
    (fun s _ ↦ heightConj_zero_one g ▸ hgS 0 1 one_pos le_rfl (by simp))
  exact ⟨F, hFc, by rw [hF0, hK0, heightConj_id _ hc.ne'], hF1, hF⟩

end TauCeti
