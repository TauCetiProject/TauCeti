/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.Polar.Chart
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Lifting isotopies of the plane through polar coordinates

Let `k t`, `t ∈ ℝ`, be an isotopy of diffeomorphisms of the plane fixing the origin, with
`k 0 = id`. This file lifts it through the polar coordinates `P (x, y) = exp (2 π i (x + i y))`
(`TauCeti.stripPolar`) to an isotopy `K t` of diffeomorphisms of `ℝ × ℝ` with `K 0 = id`, which is
again jointly `C^n` and commutes with the deck translations. The lift is a branch of
`log (k t (P p)) / (2 π i)` on the simply connected space of all `(t, p)`.

## Main results

* `TauCeti.eq_of_stripPolar_comp_eq`: two continuous lifts through the polar coordinates of the
  same map on a preconnected space are equal once they agree at a point.
* `TauCeti.exists_lift_stripPolar`: the lift of an isotopy.
-/

public section

noncomputable section

open Complex Function Set Topology
open scoped ContDiff Manifold Real

namespace TauCeti

variable {n : WithTop ℕ∞}

/-- The logarithm `2 π i (x + i y)` of the polar coordinates, as a linear equivalence. -/
private def polarLog : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  equivRealProdCLM.symm.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π * I) two_pi_I_ne_zero))

private theorem cexp_polarLog (p : ℝ × ℝ) : cexp (polarLog p) = stripPolar p := by
  have h : polarLog p = (2 * π * I) * equivRealProdCLM.symm p :=
    ContinuousLinearEquiv.smulLeft_apply_apply (R₁ := ℝ) (Units.mk0 _ two_pi_I_ne_zero) _
  simp [h, stripPolar_def, equivRealProdCLM_symm_apply]

/-- **Uniqueness of lifts through the polar coordinates.** Two continuous maps from a
preconnected space to `ℝ × ℝ` with the same polar image, which agree at a point, are equal. -/
theorem eq_of_stripPolar_comp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {F G : X → ℝ × ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x, stripPolar (F x) = stripPolar (G x)) {x₀ : X} (h₀ : F x₀ = G x₀) : F = G := by
  have := ContinuousOn.eqOn_of_eqOn_exp_comp
    (polarLog.continuous.comp hF).continuousOn (polarLog.continuous.comp hG).continuousOn
    isPreconnected_univ (fun x _ ↦ by simp [cexp_polarLog, h]) (mem_univ x₀) (by simp [h₀])
  exact funext fun x ↦ polarLog.injective (this (mem_univ x))

/-- A jointly `C^n` family `k t` of maps of the plane, preserving the punctured plane, with
`k 0 = id`, has a jointly `C^n` lift `K t` through the polar coordinates with `K 0 = id`. -/
private theorem exists_contDiff_stripPolar_eq {k : ℝ → ℂ → ℂ}
    (hk : ContDiff ℝ n fun q : ℝ × ℂ ↦ k q.1 q.2) (hne : ∀ t w, w ≠ 0 → k t w ≠ 0)
    (h0 : ∀ w, k 0 w = w) :
    ∃ K : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ K q.1 q.2) ∧
      (∀ t p, stripPolar (K t p) = k t (stripPolar p)) ∧ ∀ p, K 0 p = p := by
  obtain ⟨L, hL, hLk⟩ := exists_contDiffOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected univ_nonempty) isOpen_univ
    (hk.comp (contDiff_fst.prodMk (contDiff_stripPolar.comp contDiff_snd))).contDiffOn
    (by rintro ⟨q, -, hq⟩; exact hne _ _ (stripPolar_ne_zero q.2) hq)
  rw [contDiffOn_univ] at hL
  have hLk (t : ℝ) (p : ℝ × ℝ) : cexp (L (t, p)) = k t (stripPolar p) := hLk (mem_univ (t, p))
  -- Normalize the logarithm at one point at time `0`.
  have hc : cexp (polarLog 0 - L (0, 0)) = 1 := by
    rw [Complex.exp_sub, cexp_polarLog, hLk, h0, div_self (stripPolar_ne_zero _)]
  have hlift (t : ℝ) (p : ℝ × ℝ) :
      stripPolar (polarLog.symm (L (t, p) + (polarLog 0 - L (0, 0)))) = k t (stripPolar p) := by
    rw [← cexp_polarLog, polarLog.apply_symm_apply, Complex.exp_add, hc, mul_one, hLk]
  refine ⟨fun t p ↦ polarLog.symm (L (t, p) + (polarLog 0 - L (0, 0))),
    polarLog.symm.contDiff.comp (hL.add contDiff_const), hlift, fun p ↦ ?_⟩
  refine congrFun (eq_of_stripPolar_comp_eq (x₀ := (0 : ℝ × ℝ)) (polarLog.symm.continuous.comp
    ((hL.continuous.comp (Continuous.prodMk_right 0)).add continuous_const)) continuous_id
    (fun p ↦ (hlift 0 p).trans (h0 _)) (by simp)) p

/-- **Lifting an isotopy of the plane through the polar coordinates.** Let `k t` be `C^n`
diffeomorphisms of the plane, `1 ≤ n`, jointly `C^n` in `(t, w)`, fixing the origin, with
`k 0 = id`. Then there are maps `K t` of `ℝ × ℝ`, jointly `C^n` in `(t, p)`, with
`P (K t p) = k t (P p)` for the polar coordinates `P` and `K 0 = id`. Each `K t` is bijective with
invertible differentials and commutes with the deck translations, and `K t p = p` for all `t` when
`P p` is fixed by the whole isotopy. -/
theorem exists_lift_stripPolar (hn : 1 ≤ n) {k : ℝ → ℂ ≃ₘ^n⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hk : ContDiff ℝ n fun q : ℝ × ℂ ↦ k q.1 q.2) (h0 : ∀ w, k 0 w = w)
    (hzero : ∀ t, k t 0 = 0) :
    ∃ K : ℝ → ℝ × ℝ → ℝ × ℝ, (ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ K q.1 q.2) ∧
      (∀ t p, stripPolar (K t p) = k t (stripPolar p)) ∧ (∀ p, K 0 p = p) ∧
      (∀ t (p : ℝ × ℝ) (j : ℤ), K t (p + ((j : ℝ), 0)) = K t p + ((j : ℝ), 0)) ∧
      (∀ t, Bijective (K t)) ∧ (∀ t p, (fderiv ℝ (K t) p).IsInvertible) ∧
      ∀ p, (∀ t, k t (stripPolar p) = stripPolar p) → ∀ t, K t p = p := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hne (t : ℝ) (w : ℂ) (hw : w ≠ 0) : k t w ≠ 0 := fun h ↦
    hw ((k t).injective (h.trans (hzero t).symm))
  obtain ⟨K, hKc, hK, hK0⟩ := exists_contDiff_stripPolar_eq hk hne h0
  have hpath (p : ℝ × ℝ) : Continuous fun t ↦ K t p :=
    hKc.continuous.comp (Continuous.prodMk_left p)
  have hdeck (t : ℝ) (p : ℝ × ℝ) (j : ℤ) : K t (p + ((j : ℝ), 0)) = K t p + ((j : ℝ), 0) :=
    congrFun (eq_of_stripPolar_comp_eq (x₀ := (0 : ℝ)) (hpath _)
      ((hpath p).add continuous_const) (fun t ↦ by simp [hK]) (by simp [hK0])) t
  refine ⟨K, hKc, hK, hK0, hdeck, fun t ↦ ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩, fun t p ↦ ?_,
    fun p hp t ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := stripPolar_eq_iff.1 ((k t).injective ((hK t p).symm.trans
      ((congrArg stripPolar hpq).trans (hK t q))))
    rw [hdeck] at hpq
    simpa using hpq
  · have hw : (k t).symm (stripPolar q) ≠ 0 := fun h ↦ stripPolar_ne_zero q (by
      rw [← (k t).apply_symm_apply (stripPolar q), h, hzero])
    obtain ⟨p, hp⟩ := exists_stripPolar_eq hw
    obtain ⟨j, hj⟩ := stripPolar_eq_iff.1 (((hK t p).trans (congrArg (k t) hp)).trans
      ((k t).apply_symm_apply _)).symm
    exact ⟨p + ((j : ℝ), 0), by rw [hdeck, hj]⟩
  · -- Differentiate `stripPolar ∘ K t = k t ∘ stripPolar`.
    have hKt : DifferentiableAt ℝ (K t) p :=
      (hKc.comp (contDiff_const.prodMk contDiff_id)).differentiable hn0 p
    have hP (q : ℝ × ℝ) : DifferentiableAt ℝ stripPolar q :=
      (contDiff_stripPolar (n := 1)).differentiable one_ne_zero q
    have hkt : DifferentiableAt ℝ (k t) (stripPolar p) :=
      (k t).contMDiff.contDiff.differentiable hn0 _
    have hki : (fderiv ℝ (k t) (stripPolar p)).IsInvertible := by
      simpa [mfderiv_eq_fderiv] using (k t).isInvertible_mfderiv hn0 (x := stripPolar p)
    have h := congrArg (fun F ↦ fderiv ℝ F p) (funext (hK t) : stripPolar ∘ K t = k t ∘ stripPolar)
    simp only [fderiv_comp p (hP _) hKt, fderiv_comp p hkt (hP p)] at h
    obtain ⟨e, he⟩ := isInvertible_fderiv_stripPolar (K t p)
    rw [← he] at h
    rw [← ContinuousLinearMap.isInvertible_equiv_comp (e := e), h]
    exact hki.comp (isInvertible_fderiv_stripPolar p)
  · exact congrFun (eq_of_stripPolar_comp_eq (x₀ := (0 : ℝ)) (hpath p) continuous_const
      (fun t ↦ (hK t p).trans (hp t)) (hK0 p)) t

end TauCeti
