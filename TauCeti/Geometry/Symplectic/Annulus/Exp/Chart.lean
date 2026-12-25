/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The exponential covering of the punctured plane by the strip

The map `P (x, y) = exp (2 π i (x + i y))` is the universal covering of the punctured plane
`ℂ ∖ {0}`, with the deck translations `(x, y) ↦ (x + k, y)`, `k ∈ ℤ`. It maps the horizontal line
at height `y` onto the circle of radius `exp (-2 π y)`, so it identifies the closed annulus
`(ℝ / ℤ) × [0, 1]` with the round annulus `exp (-2 π) ≤ |w| ≤ 1`, the lower boundary line covering
the unit circle.

This file proves the basic properties of `P` (`TauCeti.stripExp`, the map `Periodic.qParam 1` read
on `ℝ × ℝ`) and descends diffeomorphisms: a `C^n` diffeomorphism of `ℝ × ℝ` commuting with the
deck translations and equal to the identity at all large heights is, through `P`, a `C^n`
diffeomorphism of the whole plane, equal to the identity near the origin
(`TauCeti.exists_diffeomorph_stripExp_eq`).

## Main definitions

* `TauCeti.stripExp`: the exponential covering `(x, y) ↦ exp (2 π i (x + i y))`.
* `TauCeti.stripLog`: the linear equivalence `(x, y) ↦ 2 π i (x + i y)`, whose exponential is
  `TauCeti.stripExp`.

## Main results

* `TauCeti.norm_stripExp`: the norm of `stripExp (x, y)` is `exp (-2 π y)`, so it determines the
  height (`TauCeti.norm_stripExp_inj`, `TauCeti.norm_stripExp_le_exp_iff`).
* `TauCeti.stripExp_eq_iff`: the fibres are the orbits of the deck translations.
* `TauCeti.isLocalDiffeomorph_stripExp`: the exponential covering is a local diffeomorphism.
* `TauCeti.exists_diffeomorph_stripExp_eq`: descending a deck-equivariant diffeomorphism.
-/

public section

noncomputable section

open Complex Function Set Topology
open scoped ContDiff Manifold Real

namespace TauCeti

/-! ### The exponential covering -/

/-- The **exponential covering** `(x, y) ↦ exp (2 π i (x + i y))` of the punctured plane by
`ℝ × ℝ`. -/
def stripExp (p : ℝ × ℝ) : ℂ :=
  Periodic.qParam 1 (p.1 + p.2 * I)

/-- The defining formula of the exponential covering. -/
theorem stripExp_def (p : ℝ × ℝ) : stripExp p = cexp (2 * π * I * (p.1 + p.2 * I)) := by
  simp [stripExp, Periodic.qParam]

/-- The linear equivalence `(x, y) ↦ 2 π i (x + i y)`, a logarithm of the exponential covering
(`TauCeti.cexp_stripLog`). -/
def stripLog : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  equivRealProdCLM.symm.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π * I) two_pi_I_ne_zero))

/-- The defining formula of `TauCeti.stripLog`. -/
theorem stripLog_apply (p : ℝ × ℝ) : stripLog p = 2 * π * I * (p.1 + p.2 * I) := by
  rw [stripLog, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.smulLeft_apply_apply (R₁ := ℝ), Units.smul_def, Units.val_mk0,
    equivRealProdCLM_symm_apply, smul_eq_mul]

/-- The exponential of `TauCeti.stripLog` is the exponential covering. -/
@[simp]
theorem cexp_stripLog (p : ℝ × ℝ) : cexp (stripLog p) = stripExp p := by
  rw [stripLog_apply, stripExp_def]

/-- The distance to the origin is `exp (-2 π y)`. -/
@[simp]
theorem norm_stripExp (p : ℝ × ℝ) : ‖stripExp p‖ = Real.exp (-(2 * π * p.2)) := by
  simp [stripExp, Periodic.norm_qParam]

/-- The norm of the exponential covering determines the height. -/
theorem norm_stripExp_inj {p q : ℝ × ℝ} : ‖stripExp p‖ = ‖stripExp q‖ ↔ p.2 = q.2 := by
  rw [norm_stripExp, norm_stripExp, Real.exp_eq_exp, neg_inj,
    mul_right_inj' (by positivity : 2 * π ≠ 0)]

/-- The exponential covering maps the half-plane `b ≤ y` onto the punctured disc of radius
`exp (-2 π b)`. -/
theorem norm_stripExp_le_exp_iff {p : ℝ × ℝ} {b : ℝ} :
    ‖stripExp p‖ ≤ Real.exp (-(2 * π * b)) ↔ b ≤ p.2 := by
  rw [stripExp_def]
  exact Periodic.norm_exp_two_pi_mul_I_mul_le_iff.trans (by simp)

/-- The exponential covering maps the half-plane `y ≤ b` onto the complement of the open disc of
radius `exp (-2 π b)`. -/
theorem exp_le_norm_stripExp_iff {p : ℝ × ℝ} {b : ℝ} :
    Real.exp (-(2 * π * b)) ≤ ‖stripExp p‖ ↔ p.2 ≤ b := by
  rw [norm_stripExp, Real.exp_le_exp, neg_le_neg_iff,
    mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * π)]

/-- The exponential covering avoids the origin. -/
@[simp]
theorem stripExp_ne_zero (p : ℝ × ℝ) : stripExp p ≠ 0 :=
  Periodic.qParam_ne_zero _

/-- The exponential covering is smooth. -/
theorem contDiff_stripExp {n : WithTop ℕ∞} : ContDiff ℝ n stripExp :=
  ((Periodic.contDiff_qParam n).restrict_scalars ℝ).comp
    ((ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

/-- Two points have the same image if and only if they differ by a deck translation. -/
theorem stripExp_eq_iff {p q : ℝ × ℝ} :
    stripExp p = stripExp q ↔ ∃ k : ℤ, p = q + ((k : ℝ), 0) := by
  rw [stripExp_def, stripExp_def, exp_eq_exp_iff_exists_int]
  refine exists_congr fun k ↦ ?_
  rw [show (2 * π * I * (q.1 + q.2 * I) + k * (2 * π * I) : ℂ) =
    2 * π * I * ((q.1 + k) + q.2 * I) by ring, mul_right_inj' two_pi_I_ne_zero]
  simp [Complex.ext_iff, Prod.ext_iff]

/-- The exponential covering is invariant under the deck translations. -/
@[simp]
theorem stripExp_add_int (p : ℝ × ℝ) (k : ℤ) : stripExp (p + ((k : ℝ), 0)) = stripExp p :=
  stripExp_eq_iff.2 ⟨k, rfl⟩

/-- A point of `ℝ × ℝ` with given nonzero image under the exponential covering. -/
private def invStripExp (w : ℂ) : ℝ × ℝ :=
  ((Periodic.invQParam 1 w).re, (Periodic.invQParam 1 w).im)

private theorem stripExp_invStripExp {w : ℂ} (hw : w ≠ 0) :
    stripExp (invStripExp w) = w := by
  simp only [stripExp, invStripExp, re_add_im]
  exact_mod_cast Periodic.qParam_right_inv one_ne_zero hw

/-- Every nonzero complex number is in the image of the exponential covering. -/
theorem exists_stripExp_eq {w : ℂ} (hw : w ≠ 0) : ∃ p, stripExp p = w :=
  ⟨_, stripExp_invStripExp hw⟩

/-- The differential of the exponential covering is invertible at every point. -/
theorem isInvertible_fderiv_stripExp (p : ℝ × ℝ) : (fderiv ℝ stripExp p).IsInvertible := by
  have hq := (Periodic.hasDerivAt_qParam 1 (equivRealProdCLM.symm p)).complexToReal_fderiv.comp p
    equivRealProdCLM.symm.hasFDerivAt
  have hP : stripExp = Periodic.qParam 1 ∘ equivRealProdCLM.symm := by
    funext p
    simp [stripExp, equivRealProdCLM_symm_apply]
  rw [hP, hq.fderiv, ContinuousLinearMap.isInvertible_comp_equiv]
  -- The complex derivative is multiplication by a nonzero number.
  have hc : Periodic.qParam 1 (equivRealProdCLM.symm p) * (2 * π * I / (1 : ℝ)) ≠ 0 :=
    mul_ne_zero (Periodic.qParam_ne_zero _) (by simp [Real.pi_ne_zero])
  generalize Periodic.qParam 1 (equivRealProdCLM.symm p) * (2 * π * I / (1 : ℝ)) = c at hc ⊢
  exact ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 c hc), by ext z; simp [Units.smul_def]⟩

/-- The exponential covering is a local diffeomorphism. -/
theorem isLocalDiffeomorph_stripExp {n : WithTop ℕ∞} (hn : 1 ≤ n) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) n stripExp := fun p ↦ by
  obtain ⟨e, he⟩ := isInvertible_fderiv_stripExp p
  exact isLocalDiffeomorphAt_of_fderiv_eq contDiff_stripExp.contDiffOn isOpen_univ
    (mem_univ p) hn he

/-! ### Descending deck-equivariant maps to the plane -/

/-- The map of the plane fixing the origin and given by `g` through the exponential covering. -/
private def stripExpDescent (g : ℝ × ℝ → ℝ × ℝ) (w : ℂ) : ℂ :=
  open Classical in if w = 0 then 0 else stripExp (g (invStripExp w))

private theorem stripExpDescent_stripExp {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0)) (p : ℝ × ℝ) :
    stripExpDescent g (stripExp p) = stripExp (g p) := by
  obtain ⟨k, hk⟩ := stripExp_eq_iff.1 (stripExp_invStripExp (stripExp_ne_zero p))
  rw [stripExpDescent, ite_eq_right (stripExp_ne_zero p), hk, hg, stripExp_add_int]

private theorem stripExpDescent_eq_self {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0)) {b : ℝ}
    (hb : ∀ p : ℝ × ℝ, b ≤ p.2 → g p = p) {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-(2 * π * b))) :
    stripExpDescent g w = w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [stripExpDescent]
  obtain ⟨p, rfl⟩ := exists_stripExp_eq hw0
  rw [stripExpDescent_stripExp hg, hb p (norm_stripExp_le_exp_iff.1 hw)]

private theorem contDiff_stripExpDescent {n : WithTop ℕ∞} (hn : 1 ≤ n) {g : ℝ × ℝ → ℝ × ℝ}
    (hgc : ContDiff ℝ n g)
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0)) {b : ℝ}
    (hb : ∀ p : ℝ × ℝ, b ≤ p.2 → g p = p) : ContDiff ℝ n (stripExpDescent g) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · -- Near the origin the map is the identity.
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (Real.exp_pos (-(2 * π * b)))] with w hw
    exact stripExpDescent_eq_self hg hb (by simpa using hw)
  -- Elsewhere it is `g` read through a local inverse of the exponential covering.
  obtain ⟨p, rfl⟩ := exists_stripExp_eq hw
  have h := isLocalDiffeomorph_stripExp hn p
  have hinv : ContDiffAt ℝ n h.localInverse (stripExp p) :=
    h.contMDiffAt_localInverse.contDiffAt
  refine ((contDiff_stripExp.comp hgc).contDiffAt.comp _ hinv).congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with w hw
  have hw' : stripExp (h.localInverse w) = w := hw
  conv_lhs => rw [← hw', stripExpDescent_stripExp hg]
  rfl

/-- **Descending a deck-equivariant diffeomorphism to the plane.** Let `g` be a `C^n`
diffeomorphism of `ℝ × ℝ`, `1 ≤ n`, commuting with the deck translations `(x, y) ↦ (x + k, y)` and
equal to the identity at heights `y ≥ b`. Then there is a `C^n` diffeomorphism `φ` of the plane
which is `g` through the exponential covering `P`, `φ (P p) = P (g p)`, and is the identity on the
disc of radius `exp (-2 π b)` about the origin. -/
theorem exists_diffeomorph_stripExp_eq {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ))
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0)) {b : ℝ}
    (hb : ∀ p : ℝ × ℝ, b ≤ p.2 → g p = p) :
    ∃ φ : ℂ ≃ₘ^n⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ p, φ (stripExp p) = stripExp (g p)) ∧
      ∀ w, ‖w‖ ≤ Real.exp (-(2 * π * b)) → φ w = w := by
  have hg' (p : ℝ × ℝ) (k : ℤ) : g.symm (p + ((k : ℝ), 0)) = g.symm p + ((k : ℝ), 0) :=
    (g.symm_apply_eq).2 ((hg _ k).trans (by rw [g.apply_symm_apply])).symm
  have hb' (p : ℝ × ℝ) (hp : b ≤ p.2) : g.symm p = p :=
    (g.symm_apply_eq).2 (hb p hp).symm
  have hinv {g₁ g₂ : ℝ × ℝ → ℝ × ℝ}
      (h₁ : ∀ (p : ℝ × ℝ) (k : ℤ), g₁ (p + ((k : ℝ), 0)) = g₁ p + ((k : ℝ), 0))
      (h₂ : ∀ (p : ℝ × ℝ) (k : ℤ), g₂ (p + ((k : ℝ), 0)) = g₂ p + ((k : ℝ), 0))
      (h : ∀ p, g₁ (g₂ p) = p) (w : ℂ) : stripExpDescent g₁ (stripExpDescent g₂ w) = w := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [stripExpDescent]
    obtain ⟨p, rfl⟩ := exists_stripExp_eq hw
    rw [stripExpDescent_stripExp h₂, stripExpDescent_stripExp h₁, h]
  exact ⟨{ toFun := stripExpDescent g
           invFun := stripExpDescent g.symm
           left_inv := hinv hg' hg g.symm_apply_apply
           right_inv := hinv hg hg' g.apply_symm_apply
           contMDiff_toFun := (contDiff_stripExpDescent hn g.contMDiff.contDiff hg hb).contMDiff
           contMDiff_invFun :=
            (contDiff_stripExpDescent hn g.symm.contMDiff.contDiff hg' hb').contMDiff },
    stripExpDescent_stripExp hg, fun _ ↦ stripExpDescent_eq_self hg hb⟩

end TauCeti
