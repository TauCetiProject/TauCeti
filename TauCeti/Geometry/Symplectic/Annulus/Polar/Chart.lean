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
# Polar coordinates from the universal cover of the annulus

The map `P (x, y) = exp (2 π i (x + i y))` is the universal covering of the punctured plane
`ℂ ∖ {0}`, with the deck translations `(x, y) ↦ (x + k, y)`, `k ∈ ℤ`. It maps the horizontal line
at height `y` onto the circle of radius `exp (-2 π y)`, so it identifies the closed annulus
`(ℝ / ℤ) × [0, 1]` with the round annulus `exp (-2 π) ≤ |w| ≤ 1`, the lower boundary line covering
the unit circle.

This file proves the basic properties of `P` (`TauCeti.stripPolar`) and descends diffeomorphisms:
a `C^n` diffeomorphism of `ℝ × ℝ` commuting with the deck translations and equal to the identity
at all large heights is, in polar coordinates, a `C^n` diffeomorphism of the whole plane, equal to
the identity near the origin (`TauCeti.exists_diffeomorph_stripPolar_eq`).

## Main definitions

* `TauCeti.stripPolar`: the polar coordinates `(x, y) ↦ exp (2 π i (x + i y))`.

## Main results

* `TauCeti.norm_stripPolar`: the norm of `stripPolar (x, y)` is `exp (-2 π y)`.
* `TauCeti.stripPolar_eq_iff`: the fibres are the orbits of the deck translations.
* `TauCeti.isLocalDiffeomorph_stripPolar`: the polar coordinates are a local diffeomorphism.
* `TauCeti.exists_diffeomorph_stripPolar_eq`: descending a deck-equivariant diffeomorphism.
-/

public section

noncomputable section

open Complex Function Set Topology
open scoped ContDiff Manifold Real

namespace TauCeti

/-! ### The polar coordinates -/

/-- The **polar coordinates** `(x, y) ↦ exp (2 π i (x + i y))` on the punctured plane. -/
def stripPolar (p : ℝ × ℝ) : ℂ :=
  Periodic.qParam 1 (p.1 + p.2 * I)

/-- The defining formula of the polar coordinates. -/
theorem stripPolar_def (p : ℝ × ℝ) : stripPolar p = cexp (2 * π * I * (p.1 + p.2 * I)) := by
  simp [stripPolar, Periodic.qParam]

/-- The distance to the origin is `exp (-2 π y)`. -/
@[simp]
theorem norm_stripPolar (p : ℝ × ℝ) : ‖stripPolar p‖ = Real.exp (-(2 * π * p.2)) := by
  simp [stripPolar, Periodic.norm_qParam]

/-- The polar coordinates avoid the origin. -/
@[simp]
theorem stripPolar_ne_zero (p : ℝ × ℝ) : stripPolar p ≠ 0 :=
  Periodic.qParam_ne_zero _

/-- The polar coordinates are smooth. -/
theorem contDiff_stripPolar {n : WithTop ℕ∞} : ContDiff ℝ n stripPolar :=
  ((Periodic.contDiff_qParam n).restrict_scalars ℝ).comp
    ((ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

/-- Two points have the same image if and only if they differ by a deck translation. -/
theorem stripPolar_eq_iff {p q : ℝ × ℝ} :
    stripPolar p = stripPolar q ↔ ∃ k : ℤ, p = q + ((k : ℝ), 0) := by
  rw [stripPolar_def, stripPolar_def, exp_eq_exp_iff_exists_int]
  refine exists_congr fun k ↦ ?_
  rw [show (2 * π * I * (q.1 + q.2 * I) + k * (2 * π * I) : ℂ) =
    2 * π * I * ((q.1 + k) + q.2 * I) by ring, mul_right_inj' two_pi_I_ne_zero]
  simp [Complex.ext_iff, Prod.ext_iff]

/-- The polar coordinates are invariant under the deck translations. -/
@[simp]
theorem stripPolar_add_int (p : ℝ × ℝ) (k : ℤ) : stripPolar (p + ((k : ℝ), 0)) = stripPolar p :=
  stripPolar_eq_iff.2 ⟨k, rfl⟩

/-- A point of the plane with given nonzero polar image. -/
private def invStripPolar (w : ℂ) : ℝ × ℝ :=
  ((Periodic.invQParam 1 w).re, (Periodic.invQParam 1 w).im)

private theorem stripPolar_invStripPolar {w : ℂ} (hw : w ≠ 0) :
    stripPolar (invStripPolar w) = w := by
  simp only [stripPolar, invStripPolar, re_add_im]
  exact_mod_cast Periodic.qParam_right_inv one_ne_zero hw

/-- Every nonzero complex number has polar coordinates. -/
theorem exists_stripPolar_eq {w : ℂ} (hw : w ≠ 0) : ∃ p, stripPolar p = w :=
  ⟨_, stripPolar_invStripPolar hw⟩

/-- The differential of the polar coordinates is invertible at every point. -/
theorem isInvertible_fderiv_stripPolar (p : ℝ × ℝ) : (fderiv ℝ stripPolar p).IsInvertible := by
  have hq := (Periodic.hasDerivAt_qParam 1 (equivRealProdCLM.symm p)).complexToReal_fderiv.comp p
    equivRealProdCLM.symm.hasFDerivAt
  have hP : stripPolar = Periodic.qParam 1 ∘ equivRealProdCLM.symm := by
    funext p
    simp [stripPolar, equivRealProdCLM_symm_apply]
  rw [hP, hq.fderiv, ContinuousLinearMap.isInvertible_comp_equiv]
  -- The complex derivative is multiplication by a nonzero number.
  have hc : Periodic.qParam 1 (equivRealProdCLM.symm p) * (2 * π * I / (1 : ℝ)) ≠ 0 :=
    mul_ne_zero (Periodic.qParam_ne_zero _) (by simp [Real.pi_ne_zero])
  generalize Periodic.qParam 1 (equivRealProdCLM.symm p) * (2 * π * I / (1 : ℝ)) = c at hc ⊢
  exact ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 c hc), by ext z; simp [Units.smul_def]⟩

/-- The polar coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_stripPolar {n : WithTop ℕ∞} (hn : 1 ≤ n) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) n stripPolar := fun p ↦ by
  obtain ⟨e, he⟩ := isInvertible_fderiv_stripPolar p
  exact isLocalDiffeomorphAt_of_fderiv_eq contDiff_stripPolar.contDiffOn isOpen_univ
    (mem_univ p) hn he

/-! ### Descending deck-equivariant maps to the plane -/

/-- The map of the plane fixing the origin and given by `g` in polar coordinates. -/
private def polarDescent (g : ℝ × ℝ → ℝ × ℝ) (w : ℂ) : ℂ :=
  open Classical in if w = 0 then 0 else stripPolar (g (invStripPolar w))

private theorem polarDescent_stripPolar {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0)) (p : ℝ × ℝ) :
    polarDescent g (stripPolar p) = stripPolar (g p) := by
  obtain ⟨k, hk⟩ := stripPolar_eq_iff.1 (stripPolar_invStripPolar (stripPolar_ne_zero p))
  rw [polarDescent, ite_eq_right (stripPolar_ne_zero p), hk, hg, stripPolar_add_int]

private theorem polarDescent_eq_self {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0)) {b : ℝ}
    (hb : ∀ p : ℝ × ℝ, b ≤ p.2 → g p = p) {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-(2 * π * b))) :
    polarDescent g w = w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [polarDescent]
  obtain ⟨p, rfl⟩ := exists_stripPolar_eq hw0
  rw [polarDescent_stripPolar hg, hb]
  simpa [Real.pi_pos] using hw

private theorem contDiff_polarDescent {n : WithTop ℕ∞} (hn : 1 ≤ n) {g : ℝ × ℝ → ℝ × ℝ}
    (hgc : ContDiff ℝ n g)
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0)) {b : ℝ}
    (hb : ∀ p : ℝ × ℝ, b ≤ p.2 → g p = p) : ContDiff ℝ n (polarDescent g) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · -- Near the origin the map is the identity.
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (Real.exp_pos (-(2 * π * b)))] with w hw
    exact polarDescent_eq_self hg hb (by simpa using hw)
  -- Elsewhere it is `g` read through a local inverse of the polar coordinates.
  obtain ⟨p, rfl⟩ := exists_stripPolar_eq hw
  have h := isLocalDiffeomorph_stripPolar hn p
  have hinv : ContDiffAt ℝ n h.localInverse (stripPolar p) :=
    h.contMDiffAt_localInverse.contDiffAt
  refine ((contDiff_stripPolar.comp hgc).contDiffAt.comp _ hinv).congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with w hw
  have hw' : stripPolar (h.localInverse w) = w := hw
  conv_lhs => rw [← hw', polarDescent_stripPolar hg]
  rfl

/-- **Descending a deck-equivariant diffeomorphism to the plane.** Let `g` be a `C^n`
diffeomorphism of `ℝ × ℝ`, `1 ≤ n`, commuting with the deck translations `(x, y) ↦ (x + k, y)` and
equal to the identity at heights `y ≥ b`. Then there is a `C^n` diffeomorphism `φ` of the plane
which is `g` in the polar coordinates, `φ (P p) = P (g p)`, and is the identity on the disc of
radius `exp (-2 π b)` about the origin. -/
theorem exists_diffeomorph_stripPolar_eq {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (g : (ℝ × ℝ) ≃ₘ^n⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ))
    (hg : ∀ (p : ℝ × ℝ) (k : ℤ), g (p + ((k : ℝ), 0)) = g p + ((k : ℝ), 0)) {b : ℝ}
    (hb : ∀ p : ℝ × ℝ, b ≤ p.2 → g p = p) :
    ∃ φ : ℂ ≃ₘ^n⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ p, φ (stripPolar p) = stripPolar (g p)) ∧
      ∀ w, ‖w‖ ≤ Real.exp (-(2 * π * b)) → φ w = w := by
  have hg' (p : ℝ × ℝ) (k : ℤ) : g.symm (p + ((k : ℝ), 0)) = g.symm p + ((k : ℝ), 0) :=
    (g.symm_apply_eq).2 ((hg _ k).trans (by rw [g.apply_symm_apply])).symm
  have hb' (p : ℝ × ℝ) (hp : b ≤ p.2) : g.symm p = p :=
    (g.symm_apply_eq).2 (hb p hp).symm
  have hinv {g₁ g₂ : ℝ × ℝ → ℝ × ℝ}
      (h₁ : ∀ (p : ℝ × ℝ) (k : ℤ), g₁ (p + ((k : ℝ), 0)) = g₁ p + ((k : ℝ), 0))
      (h₂ : ∀ (p : ℝ × ℝ) (k : ℤ), g₂ (p + ((k : ℝ), 0)) = g₂ p + ((k : ℝ), 0))
      (h : ∀ p, g₁ (g₂ p) = p) (w : ℂ) : polarDescent g₁ (polarDescent g₂ w) = w := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [polarDescent]
    obtain ⟨p, rfl⟩ := exists_stripPolar_eq hw
    rw [polarDescent_stripPolar h₂, polarDescent_stripPolar h₁, h]
  exact ⟨{ toFun := polarDescent g
           invFun := polarDescent g.symm
           left_inv := hinv hg' hg g.symm_apply_apply
           right_inv := hinv hg hg' g.apply_symm_apply
           contMDiff_toFun := (contDiff_polarDescent hn g.contMDiff.contDiff hg hb).contMDiff
           contMDiff_invFun :=
            (contDiff_polarDescent hn g.symm.contMDiff.contDiff hg' hb').contMDiff },
    polarDescent_stripPolar hg, fun _ ↦ polarDescent_eq_self hg hb⟩

end TauCeti
