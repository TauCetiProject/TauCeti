/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle.Lift
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.AddCircle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Degree-one descent of a periodic local diffeomorphism

A homotopy from the angular quotient preserves the period increment of the real lift. A local
diffeomorphism at the final time then descends to a diffeomorphism of the whole quotient circle.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions),
  [`Def19_12_PositiveDegree.lean`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/CurveShortening/Ramp/Slope/Def19_12_PositiveDegree.lean).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Function Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)]

/-- A local diffeomorphism of the real line commuting with translation by a positive period
has positive derivative everywhere. -/
theorem deriv_pos_of_isLocalDiffeomorph_of_add_period
    {n : ℕ∞ω} {F : ℝ → ℝ} (hn : n ≠ 0)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) n F)
    (hper : ∀ x, F (x + p) = F x + p) : ∀ x, 0 < deriv F x := by
  have hF : ContDiff ℝ n F := contMDiff_iff_contDiff.mp hloc.contMDiff
  have hne (x : ℝ) : deriv F x ≠ 0 := by
    rw [← curveVelocity_eq_deriv]
    exact injective_mfderiv_iff_curveVelocity_ne_zero.mp
      ((hloc x).isInvertible_mfderiv hn).injective
  have hp : 0 < p := Fact.out
  obtain ⟨y, _, hderiv⟩ := exists_deriv_eq_slope F hp hF.continuous.continuousOn
    (hF.differentiable hn).differentiableOn
  have hy' : 0 < deriv F y := by
    have h₀ : F p = F 0 + p := by simpa only [zero_add] using hper 0
    rw [hderiv, h₀, sub_zero, add_sub_cancel_left, div_self hp.ne']
    exact zero_lt_one
  exact TauCeti.deriv_pos_of_deriv_ne_zero hne hy'

/-- A homotopy through periodic maps from the angular quotient preserves the period increment of
the lift. If a slice is a local diffeomorphism, it descends to a global diffeomorphism. -/
theorem exists_diffeomorph_of_periodic_homotopy
    {n : ℕ∞ω} {g : unitInterval × ℝ → AddCircle p} {t : unitInterval} (hn : n ≠ 0)
    (hg : Continuous g)
    (hper : ∀ s : unitInterval, Periodic (fun x ↦ g (s, x)) p)
    (hinit : ∀ x : ℝ, g (0, x) = (x : AddCircle p))
    (hloc : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) n (fun x ↦ g (t, x))) :
    ∃ e : AddCircle p ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle p, ∃ F : ℝ → ℝ,
      StrictMono F ∧ (∀ x, F (x + p) = F x + p) ∧
        ∀ x : ℝ, e x = g (t, x) ∧ (F x : AddCircle p) = e x := by
  -- Lift the homotopy and read its period increment at the initial time.
  let cov := isCoveringMap_coe p
  let G := cov.liftHomotopy ⟨g, hg⟩ (ContinuousMap.id ℝ) hinit
  have hlift := cov.liftHomotopy_lifts ⟨g, hg⟩ (ContinuousMap.id ℝ) hinit
  have hproj (q : unitInterval × ℝ) : g q = (G q : AddCircle p) :=
    (congr_fun hlift q).symm
  have hzero (x : ℝ) : G (0, x) = x :=
    cov.liftHomotopy_zero ⟨g, hg⟩ (ContinuousMap.id ℝ) hinit x
  have hGshift : Continuous (fun s : unitInterval × ℝ ↦ G (s.1, s.2 + p)) := by
    exact G.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  obtain ⟨d, hd⟩ := AddCircle.exists_int_forall_eq_add_mul_of_lift hGshift G.continuous
    (fun s ↦ by rw [← hproj, ← hproj]; exact hper s.1 s.2)
  have hdp : (d : ℝ) * p = p := by
    have h₀ := hd ((0 : unitInterval), (0 : ℝ))
    simp only [hzero, zero_add] at h₀
    exact h₀.symm
  let F : ℝ → ℝ := fun x ↦ G (t, x)
  have hFcont : Continuous F := G.continuous.comp (continuous_const.prodMk continuous_id)
  have hFper (x : ℝ) : F (x + p) = F x + p := by
    simpa only [F, hdp] using hd (t, x)
  have hFproj : ((↑) : ℝ → AddCircle p) ∘ F = fun x ↦ g (t, x) :=
    funext fun x ↦ (hproj (t, x)).symm
  have hq := AddCircle.isLocalDiffeomorph_coe p n
  have hFloc (x : ℝ) : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) n F x :=
    (hFproj.symm ▸ hloc x).of_comp_left (hq (F x)) hFcont.continuousAt
  have hF : ContDiff ℝ n F := contMDiff_iff_contDiff.mp
    (show IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) n F from hFloc).contMDiff
  -- The period increment forces the local diffeomorphism of the line to be increasing.
  have hpos := deriv_pos_of_isLocalDiffeomorph_of_add_period hn hFloc hFper
  refine ⟨(diffeotopyOfLift hF hFper hpos).final, F, strictMono_of_deriv_pos hpos, hFper,
    fun x ↦ ?_⟩
  have he := diffeotopyOfLift_final_apply_coe hF hFper hpos x
  exact ⟨he.trans (hproj (t, x)).symm, he.symm⟩

end AddCircle

namespace Circle

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- A periodic family starting at the circle exponential descends at any locally invertible
slice to a diffeomorphism with an increasing real lift of degree one. -/
theorem exists_diffeomorph_of_periodic_homotopy {f : ℝ → ℝ → Circle} {a b t : ℝ} {n : ℕ∞ω}
    (hn : n ≠ 0) (ht : t ∈ Icc a b) (hinit : ∀ x, f a x = Circle.exp x)
    (hperiodic : ∀ s ∈ Icc a b, Periodic (f s) (2 * Real.pi))
    (hc : ContinuousOn (uncurry f) (Icc a b ×ˢ univ))
    (hloc : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) n (f t)) :
    ∃ e : AddCircle (2 * Real.pi) ≃ₘ^n⟮𝓘(ℝ), 𝓡 1⟯ Circle, ∃ F : ℝ → ℝ,
      StrictMono F ∧ (∀ x, F (x + 2 * Real.pi) = F x + 2 * Real.pi) ∧
      ∀ x : ℝ, e x = f t x ∧ Circle.exp (F x) = e x := by
  let D := AddCircle.diffeomorphCircle (2 * Real.pi) n
  have hD (x : ℝ) : D x = Circle.exp x := by
    rw [AddCircle.diffeomorphCircle_apply_mk,
      div_self (show 2 * Real.pi ≠ 0 by positivity), one_mul]
  let A : unitInterval → ℝ := fun s ↦ AffineMap.lineMap a t (s : ℝ)
  have hA : Continuous A :=
    (AffineMap.contDiff_lineMap (n := 1) a t).continuous.comp continuous_subtypeVal
  have hAmem (s : unitInterval) : A s ∈ Icc a b :=
    (convex_Icc a b).lineMap_mem ⟨le_rfl, ht.1.trans ht.2⟩ ht s.property
  have hA0 : A 0 = a := AffineMap.lineMap_apply_zero a t
  have hA1 : A 1 = t := AffineMap.lineMap_apply_one a t
  let g : unitInterval × ℝ → AddCircle (2 * Real.pi) := fun s ↦ D.symm (f (A s.1) s.2)
  have hg : Continuous g := D.symm.continuous.comp <|
    hc.comp_continuous (hA.comp continuous_fst |>.prodMk continuous_snd)
      (fun s ↦ ⟨hAmem s.1, mem_univ _⟩)
  have hgper (s : unitInterval) : Periodic (fun x ↦ g (s, x)) (2 * Real.pi) :=
    (hperiodic (A s) (hAmem s)).comp D.symm
  have hginit (x : ℝ) : g (0, x) = (x : AddCircle (2 * Real.pi)) := by
    dsimp only [g]
    rw [hA0, hinit, ← hD, D.symm_apply_apply]
  have hg1 (x : ℝ) : g (1, x) = D.symm (f t x) := by
    dsimp only [g]
    rw [hA1]
  have hgloc : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) n (fun x ↦ g (1, x)) := by
    rw [funext hg1]
    exact fun x ↦ (hloc x).comp (hg := D.symm.isLocalDiffeomorph _)
  obtain ⟨e, F, hmF, hshift, hEF⟩ :=
    AddCircle.exists_diffeomorph_of_periodic_homotopy hn hg hgper hginit hgloc
  refine ⟨e.trans D, F, hmF, hshift, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [Diffeomorph.coe_trans, Function.comp_apply, (hEF x).1, hg1, D.apply_symm_apply]
  · rw [Diffeomorph.coe_trans, Function.comp_apply, ← hD, (hEF x).2]

end Circle
