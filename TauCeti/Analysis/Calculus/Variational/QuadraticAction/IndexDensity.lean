/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.Variational.QuadraticAction.ConnectionCommutator

/-!
# Index formula for a moving quadratic action in coordinates

The second variation of a kinetic-plus-potential density splits into the index density,
the time derivative of an acceleration pairing, and the Euler residual on that acceleration.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.43.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open ContinuousLinearMap Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {O : Set (ℝ × E)} {U : Set (ℝ × ℝ)}
  {G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ} {P : ℝ × E → ℝ}
  {Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E} {q : ℝ × ℝ → E}

/-- On an open parameter domain, the chart velocities and both covariant derivatives of
the variation velocity are `C^n` when the surface is `C^(n+2)` and the connection is `C^n`. -/
theorem _root_.IsOpen.contDiffOn_chartVelocities {n : ℕ∞ω}
    (hU : IsOpen U) (hq : ContDiffOn ℝ (n + 2) q U)
    (hΓ : ContDiffOn ℝ n Γ O) (hmap : MapsTo (fun r ↦ (r.1, q r)) U O) :
    let u := fun r : ℝ × ℝ ↦ fderiv ℝ q r (1, 0)
    let v := fun r : ℝ × ℝ ↦ fderiv ℝ q r (0, 1)
    ContDiffOn ℝ (n + 1) u U ∧ ContDiffOn ℝ (n + 1) v U ∧
      ContDiffOn ℝ n (chartTimeCovariantDerivative Γ q v) U ∧
      ContDiffOn ℝ n (chartVariationCovariantDerivative Γ q v) U := by
  dsimp only
  have hd (d : ℝ × ℝ) : ContDiffOn ℝ (n + 1) (fun r ↦ fderiv ℝ q r d) U :=
    (hq.fderiv_of_isOpen hU (by rw [add_assoc]; rfl)).clm_apply contDiffOn_const
  have hn : n ≤ n + 1 := le_self_add
  have hΓq := hΓ.comp (contDiffOn_fst.prodMk (hq.of_le le_self_add)) hmap
  have hv : ContDiffOn ℝ n (fderiv ℝ (fun r ↦ fderiv ℝ q r (0, 1))) U :=
    (hd (0, 1)).fderiv_of_isOpen hU le_rfl
  refine ⟨hd (1, 0), hd (0, 1), ?_, ?_⟩
  · simp only [funext (chartTimeCovariantDerivative_apply Γ q _)]
    exact (hv.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).add
      ((hΓq.clm_apply ((hd (1, 0)).of_le hn)).clm_apply ((hd (0, 1)).of_le hn))
  · simp only [funext (chartVariationCovariantDerivative_apply Γ q _)]
    exact (hv.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).add
      ((hΓq.clm_apply ((hd (0, 1)).of_le hn)).clm_apply ((hd (0, 1)).of_le hn))

private theorem deriv_quadraticActionDensity_eventuallyEq
    (hU : IsOpen U) (hO : IsOpen O) (hq : ContDiffOn ℝ 2 q U)
    (hG : ContDiffOn ℝ 1 G O) (hP : ContDiffOn ℝ 1 P O)
    (hmap : MapsTo (fun r ↦ (r.1, q r)) U O)
    (hsym : ∀ z ∈ O, ∀ a b, G z a b = G z b a)
    (hcomp : ∀ z ∈ O, ∀ v a b,
      spatialFDeriv (𝕜 := ℝ) G z.2 z.1 v a b = G z (Γ z v a) b + G z a (Γ z v b))
    (htor : ∀ z ∈ O, ∀ a b, Γ z a b = Γ z b a) {p : ℝ × ℝ} (hp : p ∈ U) :
    let u := fun r : ℝ × ℝ ↦ fderiv ℝ q r (1, 0)
    let v := fun r : ℝ × ℝ ↦ fderiv ℝ q r (0, 1)
    let w := chartTimeCovariantDerivative Γ q v
    let L := fun r ↦ G (p.1, q (p.1, r)) (u (p.1, r)) (u (p.1, r)) / 2 + P (p.1, q (p.1, r))
    deriv L =ᶠ[𝓝 p.2] fun r ↦ G (p.1, q (p.1, r)) (w (p.1, r)) (u (p.1, r)) +
      fderiv ℝ P (p.1, q (p.1, r)) (0, v (p.1, r)) := by
  let u := fun r : ℝ × ℝ ↦ fderiv ℝ q r (1, 0)
  let v := fun r : ℝ × ℝ ↦ fderiv ℝ q r (0, 1)
  let w := chartTimeCovariantDerivative Γ q v
  let L := fun r ↦ G (p.1, q (p.1, r)) (u (p.1, r)) (u (p.1, r)) / 2 + P (p.1, q (p.1, r))
  have hu : ContDiffOn ℝ 1 u U :=
    (hq.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hnear : ∀ᶠ r in 𝓝 p.2, (p.1, r) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
  dsimp only
  filter_upwards [hnear] with r hr
  have hq' := (hq _ hr).contDiffAt (hU.mem_nhds hr)
  have hqd := hq'.differentiableAt (by simp)
  have hud := ((hu _ hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
  have hGd := ((hG _ (hmap hr)).contDiffAt (hO.mem_nhds (hmap hr))).differentiableAt (by simp)
  have hPd := ((hP _ (hmap hr)).contDiffAt (hO.mem_nhds (hmap hr))).differentiableAt (by simp)
  have hmixed : chartVariationCovariantDerivative Γ q u (p.1, r) = w (p.1, r) :=
    chartVariationCovariantDerivative_timeVelocity_eq Γ q hq' (htor _ (hmap hr))
  have hkin := hqd.hasDerivAt_chartVariation_pairing (Γ := Γ) hud hud hGd (hcomp _ (hmap hr) _ _ _)
  have hpot := (hasFDerivAt_timeSlice hPd).comp_hasDerivAt r (hasDerivAt_slice_right hqd)
  simp only [spatialFDeriv_apply, hmixed] at hkin hpot
  have hL : HasDerivAt L _ r := (hkin.div_const 2).add hpot
  rw [hL.deriv, hsym _ (hmap hr) (u (p.1, r)) (w (p.1, r))]
  ring

/-- The index expression for a time-dependent quadratic action. Its curvature term contains
the curvature of the slice connection and its time term contains the connection variation. -/
def quadraticActionChartIndexDensity
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (P : ℝ × E → ℝ)
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (z : ℝ × E) (u v w : E) : ℝ :=
  G z w w + G z (fderiv ℝ Γ z (0, v) u v - fderiv ℝ Γ z (0, u) v v +
    Γ z v (Γ z u v) - Γ z u (Γ z v v) - fderiv ℝ Γ z (1, 0) v v) u +
    fderiv ℝ (fun x ↦ fderiv ℝ P (z.1, x)) z.2 v (0, v) -
    fderiv ℝ P z (0, Γ z v v)

/-- Evaluate the chart index expression in terms of the metric and connection coefficients. -/
theorem quadraticActionChartIndexDensity_def
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (P : ℝ × E → ℝ)
    (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E) (z : ℝ × E) (u v w : E) :
    quadraticActionChartIndexDensity G P Γ z u v w =
      G z w w + G z (fderiv ℝ Γ z (0, v) u v - fderiv ℝ Γ z (0, u) v v +
        Γ z v (Γ z u v) - Γ z u (Γ z v v) - fderiv ℝ Γ z (1, 0) v v) u +
        fderiv ℝ (fun x ↦ fderiv ℝ P (z.1, x)) z.2 v (0, v) -
        fderiv ℝ P z (0, Γ z v v) := (rfl)

/-- The second derivative of the actual quadratic density on a variation surface equals the
time derivative of the acceleration pairing plus the index expression, minus the Euler
covector evaluated on the variation acceleration. Time is the first coordinate. -/
theorem
    _root_.IsOpen.hasDerivAt_deriv_quadraticActionDensity_eq_boundary_add_index_sub_eulerResidual
    (hU : IsOpen U) (hO : IsOpen O) (hq : ContDiffOn ℝ 3 q U)
    (hG : ContDiffOn ℝ 1 G O) (hP : ContDiffOn ℝ 2 P O) (hΓ : ContDiffOn ℝ 1 Γ O)
    (hmap : MapsTo (fun r ↦ (r.1, q r)) U O)
    (hsym : ∀ z ∈ O, ∀ a b, G z a b = G z b a)
    (hcomp : ∀ z ∈ O, ∀ v a b,
      spatialFDeriv (𝕜 := ℝ) G z.2 z.1 v a b =
        G z (Γ z v a) b + G z a (Γ z v b))
    (htor : ∀ z ∈ O, ∀ a b, Γ z a b = Γ z b a) {p : ℝ × ℝ} (hp : p ∈ U) :
    let z := (p.1, q p)
    let u := fun r : ℝ × ℝ ↦ fderiv ℝ q r (1, 0)
    let v := fun r : ℝ × ℝ ↦ fderiv ℝ q r (0, 1)
    let w := chartTimeCovariantDerivative Γ q v
    let A := chartVariationCovariantDerivative Γ q v
    HasDerivAt (deriv fun r ↦ G (p.1, q (p.1, r)) (u (p.1, r)) (u (p.1, r)) / 2 +
      P (p.1, q (p.1, r)))
      (deriv (fun r ↦ G (r, q (r, p.2)) (u (r, p.2)) (A (r, p.2))) p.1 +
        quadraticActionChartIndexDensity G P Γ z (u p) (v p) (w p) -
        (G z (chartTimeCovariantDerivative Γ q u p) (A p) +
          timeFDeriv G p.1 (q p) (u p) (A p) - fderiv ℝ P z (0, A p))) p.2 := by
  let u := fun r : ℝ × ℝ ↦ fderiv ℝ q r (1, 0)
  let v := fun r : ℝ × ℝ ↦ fderiv ℝ q r (0, 1)
  let w := chartTimeCovariantDerivative Γ q v
  let A := chartVariationCovariantDerivative Γ q v
  let z := (p.1, q p)
  obtain ⟨hu, hv, hw, hA⟩ := hU.contDiffOn_chartVelocities (n := 1) hq hΓ hmap
  have hd {n : ℕ∞ω} {F : ℝ × ℝ → E} (hF : ContDiffOn ℝ n F U) (hn : n ≠ 0)
      {r : ℝ × ℝ} (hr : r ∈ U) :=
    ((hF r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt hn
  have hGd {r : ℝ × ℝ} (hr : r ∈ U) :=
    ((hG _ (hmap hr)).contDiffAt (hO.mem_nhds (hmap hr))).differentiableAt (by simp)
  have hmixed : chartVariationCovariantDerivative Γ q u p = w p :=
    chartVariationCovariantDerivative_timeVelocity_eq Γ q
      (((hq p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)) (htor _ (hmap hp))
  have hfirst := deriv_quadraticActionDensity_eventuallyEq hU hO (hq.of_le (by norm_num)) hG
    (hP.of_le (by norm_num)) hmap hsym hcomp htor hp
  have hqd := hd hq (by norm_num) hp
  have hkin := hqd.hasDerivAt_chartVariation_pairing (Γ := Γ)
    (hd hw one_ne_zero hp) (hd hu (by norm_num) hp)
    (hGd hp) (hcomp _ (hmap hp) _ _ _)
  rw [hmixed] at hkin
  have hDP : DifferentiableAt ℝ (fderiv ℝ P) z :=
    (((hP z (hmap hp)).contDiffAt (hO.mem_nhds (hmap hp))).hasFDerivAt_fderiv
      le_rfl).differentiableAt
  have hpot := hqd.hasDerivAt_fderiv_apply_zero_mk (hd hv (by norm_num) hp)
    (hDP.comp (q p) (hasFDerivAt_prodMk_right p.1 (q p)).differentiableAt)
  have hb := (hqd.hasDerivAt_chartTime_pairing (Γ := Γ)
    (hd hu (by norm_num) hp) (hd hA one_ne_zero hp)
    (hGd hp) (hcomp _ (hmap hp) _ _ _)).deriv
  have hΓd := ((hΓ z (hmap hp)).contDiffAt (hO.mem_nhds (hmap hp))).differentiableAt (by simp)
  have hc := chartVariationCovariantDerivative_chartTimeCovariantDerivative_sub Γ q v
    (((hq p hp).contDiffAt (hU.mem_nhds hp)).of_le (by norm_num))
    ((hv p hp).contDiffAt (hU.mem_nhds hp)) hΓd
  -- Name the mixed derivative and the acceleration without unfolding their outer derivative.
  change chartVariationCovariantDerivative Γ q w p - chartTimeCovariantDerivative Γ q A p = _ at hc
  rw [sub_eq_iff_eq_add] at hc
  refine ((hkin.add hpot).congr_of_eventuallyEq hfirst).congr_deriv ?_
  dsimp only
  -- Reuse the named velocities in the boundary derivative and its Euler residual.
  change _ = deriv (fun r ↦ G (r, q (r, p.2)) (u (r, p.2)) (A (r, p.2))) p.1 +
    quadraticActionChartIndexDensity G P Γ z (u p) (v p) (w p) -
      (G z (chartTimeCovariantDerivative Γ q u p) (A p) +
        timeFDeriv G p.1 (q p) (u p) (A p) - fderiv ℝ P z (0, A p))
  rw [hb, hc, hsym _ (hmap hp) (u p) (chartTimeCovariantDerivative Γ q A p)]
  simp only [add_apply, map_add, quadraticActionChartIndexDensity]
  have hsplit : ((0 : ℝ), A p) = (0, fderiv ℝ v p (0, 1)) + (0, Γ z (v p) (v p)) := by
    simp [A, chartVariationCovariantDerivative_apply, v, z]
  rw [hsplit, map_add]
  simp only [z, u, v]
  ring

end TauCeti
