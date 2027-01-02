/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicOrbitLimit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Pre-gluing a Floer cylinder to an end of a pair of pants

Let `u` be a map on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and
let `q` be one of its three ends. In the positive end chart `φ'_q`
(`TauCeti.Floer.positiveEndChart q`) the end is the half-cylinder `s > 0`, and a Floer pair of
pants is there a Floer half-cylinder `U = u ∘ φ'_q` for the cylindrical datum `H'_q(t) dt`
(`TauCeti.Floer.positiveEndHamiltonian`), converging to an orbit `x` as `s → ∞`. The boundary of
the one-dimensional moduli spaces of pairs of pants consists of pairs of pants broken at an end:
a pair of pants `u` together with a Floer cylinder `v`, read in the same coordinates, whose loops
converge to the same orbit `x` as `s → -∞`. On the input ends `0`, `1` the positive end chart is
the end chart itself and `v` is a Floer cylinder for `H_q` whose output is the input `x` of `u`; on
the output end `∞` it is `(s, t) ↦ φ_∞(-s, -t)`, and `(s, t) ↦ v(-s, -t)` is a Floer cylinder for
`H_∞` whose input is the output of `u`.

The first step of gluing such a pair is the *pre-glued pair of pants*
(`TauCeti.Floer.preglueEnd q x u v R`), the pre-glued map `TauCeti.Floer.preglueEndChart` of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart` for the positive end chart
(`TauCeti.Floer.isEndChart_positiveEndChart`). Away from the end `q`, and on the end up to the
height `R - 1`, it is `u`; further out on the end it is the pre-glued map
`TauCeti.Floer.preglue x U v R` of `TauCeti.Geometry.Symplectic.Floer.Pregluing`, moved out along
the end by `R`. Explicitly, in the positive end coordinates `(s, t)` of a point of the end, the
end coordinate of `TauCeti.ThricePuncturedSphere.Puncture.endCoord` read with the sign of the end,
its value is `preglue x U v R (s - R, t)`. It interpolates through the orbit `x` on the neck
`R - 1 ≤ s ≤ R + 1` and is the translate `v(s - 2R, t)` beyond `R + 1`, so its end `q` is the
other end of the cylinder `v`.

* **Away from the neck it is `u`.** Where the signed longitudinal coordinate of the end `q` is at
  most `R - 1`, the pre-glued pair of pants is `u` (`TauCeti.Floer.preglueEnd_of_le`), and near
  such points with coordinate less than `R - 1`, other than the center
  `TauCeti.ThricePuncturedSphere.Puncture.endCenter` of the end coordinate, it agrees with `u`
  (`TauCeti.Floer.preglueEnd_eventuallyEq_of_lt`). So it has the same perturbed
  derivative `du - X_K` there, for any perturbation `K`, by
  `TauCeti.SymplecticForm.perturbedFDeriv_congr_of_eventuallyEq`: if `u` solves the Floer
  equation, so does the pre-glued pair of pants at these points.
* **In the end chart it is the translated pre-glued cylinder.** If the orbit `x` and the cylinder
  `v` have period one in `t`, then on the end the angular coordinate is determined only up to an
  integer, which periodicity absorbs, and for `R ≥ 1` the pre-glued pair of pants read in the
  positive end chart is `y ↦ preglue x U v R (y - (R, 0))` on the whole plane
  (`TauCeti.Floer.preglueEnd_comp_positiveEndChart`). Beyond the height `R + 1` it is
  `v(s - 2R, t)` (`TauCeti.Floer.preglueEnd_positiveEndChart_of_add_one_le`). In the signed end
  coordinates `(s, t)` themselves no periodicity is needed: for `R ≥ 0` it is `v(s - 2R, t)` where
  `s ≥ R + 1` (`TauCeti.Floer.preglueEnd_of_add_one_le`), and near every point other than the
  center of the end where `s > R + 1` (`TauCeti.Floer.preglueEnd_eventuallyEq_of_add_one_lt`).
* **It is smooth.** For `R ≥ 1` the pre-glued pair of pants of `Cⁿ` data is `Cⁿ` on `S`
  (`TauCeti.Floer.contDiffOn_preglueEnd`): near each point it is the translated pre-glued
  cylinder composed with a local inverse of the end chart. For `R > 1` it is also `Cⁿ` in `R` and
  the point together (`TauCeti.Floer.contDiffOn_uncurry_preglueEnd`).
* **Its ends.** For `R > 1`, on an end `p ≠ q` it agrees with `u` near every point of positive
  longitudinal coordinate (`TauCeti.Floer.preglueEnd_eventuallyEq_of_ne`,
  `TauCeti.Floer.preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne`), and in the positive end
  chart of `q` it agrees with the translate `v(· - (2R, 0))` near every point beyond the height
  `R + 1` (`TauCeti.Floer.preglueEnd_comp_positiveEndChart_eventuallyEq`). So its end loops
  converge to those of `u` on the ends `p ≠ q` and to those of `v` as `s → ∞` on the end `q`
  (`TauCeti.Floer.tendstoUniformlyOn_preglueEnd_positiveEndChart`), with the same behaviour of the
  derivatives (`TauCeti.Floer.tendstoUniformly_fderiv_preglueEnd_comp_positiveEndChart_sub`) and of
  the slice defects (`TauCeti.Floer.tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart`),
  and if `u` solves the Floer equation of a pair-of-pants datum far out on the ends `p ≠ q` and `v`
  the equation of the end `q`, then it solves the Floer equation far out on every end
  (`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_preglueEnd`), since a map whose end
  solves the equation of the end in the positive end chart solves that of the pair of pants
  (`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_iff`). The
  statements on the end `q` alone, which assume nothing of `u` beyond regularity, are
  `TauCeti.Floer.tendstoUniformlyOn_preglueEnd_positiveEndChart_self`,
  `TauCeti.Floer.tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart_self` and
  `TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_preglueEnd_self`; they also serve
  surfaces with other ends, such as the capped surface `ℂ ∖ {1}`.
* **The pre-gluing error is exponentially small.** If `U` converges to `x` in `C¹` at an
  exponential rate `κ` and solves the cylindrical Floer equation beyond a height `T`, and `v`
  converges to `x` at the same rate at `-∞` and solves the Floer equation, then for every large
  `R` the Floer operator of the pre-glued pair of pants in the end chart is at most `C' e^{-κ R}`
  beyond the height `T`
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le`). If `v` solves
  the Floer equation only below a height `T'`, the bound holds on the neck `T < s < 2R + T'`
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_Iio`). Both
  are cases of the bound at the heights `s > T` with `s - 2R` in a set `S` on which `v` solves the
  Floer equation
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_eqOn`). The
  error is measured in the cylindrical coordinates of the end, in which the gluing estimates are
  made.
* **The pre-gluing error of a Floer pair of pants.** If `u` solves the Floer equation
  `(du - X_K)^{0,1} = 0` on all of `S`, for a perturbation `K` equal to `H_q(t) dt` beyond a height
  `T₀ > 0` on the end `q` and an almost complex structure which is `J_q(t, ·)` there, then `U`
  solves the cylindrical Floer equation beyond `T₀`, and the bound holds on `(T₀, ∞) × [0, 1]` with
  the equation of `u` on `S` as hypothesis
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_floer`).

The hypotheses on `U` are what the asymptotic analysis of the ends supplies for a finite-energy
Floer pair of pants whose almost complex structure is cylindrical on the end `q` and whose end
orbit is nondegenerate: `U` is a Floer half-cylinder for `H'_q`
(`TauCeti.SymplecticForm.floer_comp_positiveEndChart_of_cylindrical`), converging exponentially in
`C¹` (`TauCeti.SymplecticForm.`
`exists_pos_eventually_norm_fderiv_comp_positiveEndChart_sub_le_exp_of_cylindrical`).
The Sobolev setting is in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Cokernel` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Surjective`; a right inverse of the
linearized operator bounded uniformly in `R` and the Newton iteration that corrects the pre-glued
pair of pants to a solution are not treated here.

## Main definitions

* `TauCeti.Floer.preglueEnd q x u v R`: the pre-glued pair of pants of `u` and of the Floer
  cylinder `v` at the end `q`, with gluing parameter `R`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Topology Function ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-- The positive end chart of an end `q` is a cylindrical end chart, with the signed end
coordinates of `q` as end coordinates. -/
theorem isEndChart_positiveEndChart (q : Puncture) :
    IsEndChart (positiveEndChart q) fun z ↦
      (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re,
        q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im) where
  chart_endCoord _ h₀ := positiveEndChart_endSign_mul_endCoord
    (q.ne_endCenter_of_endSign_mul_re_endCoord_pos h₀)
  exists_endCoord_chart := exists_endCoord_positiveEndChart q
  chart_add_one := positiveEndChart_add_one q

/-- The positive end chart of an end of the pair of pants is a cylindrical end chart, with the
positive end coordinates. -/
theorem isEndChart_positiveEndChart_positiveEndCoord (q : Puncture) :
    IsEndChart (positiveEndChart q) (positiveEndCoord q) := by
  convert isEndChart_positiveEndChart q using 1
  funext z
  exact Prod.ext (fst_positiveEndCoord q z) (snd_positiveEndCoord q z)

/-- **The pre-glued pair of pants** of a map `u` on the pair of pants and a map `v` at the end
`q`, through the loop `x`, with gluing parameter `R`: the pre-glued map
`TauCeti.Floer.preglueEndChart` of the positive end chart `φ'_q`. At a point whose signed end
coordinates `(s, t)` on the end `q` have `s > 0` it is the pre-glued map `preglue x (u ∘ φ'_q) v R`
at `(s - R, t)`; elsewhere it is `u`. It is `u` where `s ≤ R - 1`
(`TauCeti.Floer.preglueEnd_of_le`), and `v(s - 2R, t)` where `s ≥ R + 1` when `R ≥ 0`
(`TauCeti.Floer.preglueEnd_of_add_one_le`). -/
noncomputable def preglueEnd (q : Puncture) (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ)
    (z : ℝ × ℝ) : V :=
  preglueEndChart (positiveEndChart q)
    (fun z ↦ (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re,
      q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im)) x u v R z

theorem preglueEnd_def (q : Puncture) (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ) (z : ℝ × ℝ) :
    preglueEnd q x u v R z =
      if 0 < q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re then
        preglue x (u ∘ positiveEndChart q) v R
          (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re - R,
            q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im)
      else u z := by
  rw [preglueEnd, preglueEndChart_def]

/-- The pair of pants `0` pre-glued at an end to the cylinder `0` through the orbit `0` is `0`. -/
@[simp]
theorem preglueEnd_zero (q : Puncture) (R : ℝ) :
    preglueEnd q (fun _ ↦ (0 : V)) (fun _ ↦ 0) (fun _ ↦ 0) R = fun _ ↦ 0 := by
  funext z
  rw [preglueEnd_def]
  split_ifs
  · simp [comp_def]
  · rfl

/-- The pre-glued pair of pants is the pre-glued map of the positive end chart. -/
theorem preglueEnd_eq_preglueEndChart (q : Puncture) (x : ℝ → V) (u v : ℝ × ℝ → V)
    (R : ℝ) :
    preglueEnd q x u v R = preglueEndChart (positiveEndChart q)
      (fun z ↦ (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re,
        q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im)) x u v R :=
  funext fun z ↦ by rw [preglueEnd_def, preglueEndChart_def]

variable {q : Puncture} {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ} {z : ℝ × ℝ}

/-- **Away from the neck the pre-glued pair of pants is `u`.** At a point whose signed
longitudinal coordinate on the end `q` is at most `R - 1`, the pre-glued pair of pants is `u`. -/
theorem preglueEnd_of_le (h : (positiveEndCoord q z).1 ≤ R - 1) : preglueEnd q x u v R z = u z :=
  preglueEndChart_of_le (isEndChart_positiveEndChart q) (by rwa [fst_positiveEndCoord] at h)

/-- **Beyond the neck the pre-glued pair of pants is the translated cylinder.** For `R ≥ 0`, at a
point whose signed end coordinates `(s, t)` on the end `q` have `s ≥ R + 1`, the pre-glued pair of
pants is `v(s - 2R, t)`. -/
theorem preglueEnd_of_add_one_le (hR : 0 ≤ R)
    (h : R + 1 ≤ q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re) :
    preglueEnd q x u v R z =
      v (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re - 2 * R,
        q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im) := by
  rw [preglueEnd_def, ite_eq_left (by linarith), preglue_of_one_le (by dsimp only; linarith),
    Prod.mk_sub_mk, sub_zero, sub_sub, ← two_mul]

/-- Near a point other than the center of the end `q` whose signed longitudinal coordinate on `q`
is less than `R - 1`, such as a point of `S` away from the neck, the pre-glued pair of pants agrees
with `u`. -/
theorem preglueEnd_eventuallyEq_of_lt (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (h : (positiveEndCoord q z).1 < R - 1) : preglueEnd q x u v R =ᶠ[𝓝 z] u :=
  ((continuousAt_fst_positiveEndCoord q hz).eventually_lt continuousAt_const h).mono
    fun _ hw ↦ preglueEnd_of_le hw.le

/-- Near a point other than the center of the end `q` whose signed longitudinal coordinate on `q`
is greater than `R + 1`, the pre-glued pair of pants agrees with the translated cylinder
`v(s - 2R, t)`, for `R ≥ 0`. -/
theorem preglueEnd_eventuallyEq_of_add_one_lt (hR : 0 ≤ R)
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (h : R + 1 < q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re) :
    preglueEnd q x u v R =ᶠ[𝓝 z] fun w ↦
      v (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm w)).re - 2 * R,
        q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm w)).im) := by
  have hc := continuousAt_fst_positiveEndCoord q hz
  simp only [fst_positiveEndCoord] at hc
  exact (continuousAt_const.eventually_lt hc h).mono fun _ hw ↦ preglueEnd_of_add_one_le hR hw.le

/-- At a point other than the center of the end `q`, the pre-glued pair of pants only depends on
the value of `u` at that point. -/
theorem preglueEnd_apply_eq_of_apply_eq {u' : ℝ × ℝ → V}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) (h : u z = u' z) :
    preglueEnd q x u v R z = preglueEnd q x u' v R z := by
  rw [preglueEnd_def, preglueEnd_def]
  split_ifs
  · -- The pre-glued map reads `u` only at the point itself, through the end chart.
    refine preglue_congr_left ?_
    simp only [Function.comp_apply, Prod.mk_add_mk, sub_add_cancel, add_zero,
      positiveEndChart_endSign_mul_endCoord hz, h]
  · exact h

/-- The pre-glued pair of pants only depends on the value of the cylinder `v` at the point
`(s - 2R, t)`, for the positive end coordinates `(s, t)` of the end `q`. -/
theorem preglueEnd_apply_eq_of_apply_eq_right {v' : ℝ × ℝ → V}
    (h : v (positiveEndCoord q z - (2 * R, 0)) = v' (positiveEndCoord q z - (2 * R, 0))) :
    preglueEnd q x u v R z = preglueEnd q x u v' R z := by
  have hpt : ((q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re - R,
      q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im) : ℝ × ℝ) - (R, 0) =
        positiveEndCoord q z - (2 * R, 0) := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, fst_positiveEndCoord, snd_positiveEndCoord]
    ring
  rw [preglueEnd_def, preglueEnd_def]
  split_ifs
  · -- The pre-glued map reads `v` only at the translated point.
    rw [← sub_left_inj (a := x _), preglue_sub, preglue_sub, hpt, h]
  · rfl

/-- Near a point other than the center of the end `q`, the pre-glued pair of pants only depends on
the germ of `u`. -/
theorem preglueEnd_eventuallyEq_of_eventuallyEq {u' : ℝ × ℝ → V}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) (h : u =ᶠ[𝓝 z] u') :
    preglueEnd q x u v R =ᶠ[𝓝 z] preglueEnd q x u' v R := by
  filter_upwards [h, Complex.equivRealProdCLM.symm.continuous.continuousAt.eventually_ne hz]
    with w hw hwc
  exact preglueEnd_apply_eq_of_apply_eq hwc hw

/-- **The pre-glued pair of pants on the end.** At the image under the positive end chart of a
point `(s, t)` with `s > 0`, the pre-glued pair of pants is the pre-glued map at `(s - R, t)`,
when the loop `x` and the map `v` have period one in `t`. -/
theorem preglueEnd_positiveEndChart (hx : Periodic x 1) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {s : ℝ} (hs : 0 < s) (t : ℝ) :
    preglueEnd q x u v R (positiveEndChart q (s, t)) =
      preglue x (u ∘ positiveEndChart q) v R (s - R, t) :=
  preglueEndChart_chart (isEndChart_positiveEndChart q) hx hv hs t

/-- **The pre-glued pair of pants in the end chart.** If the loop `x` and the map `v` have period
one in `t` and `R ≥ 1`, the pre-glued pair of pants read in the positive end chart of `q` is the
pre-glued map of `u ∘ φ'_q` and `v`, translated by `R`. -/
theorem preglueEnd_comp_positiveEndChart (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R) :
    preglueEnd q x u v R ∘ positiveEndChart q =
      fun y ↦ preglue x (u ∘ positiveEndChart q) v R (y - (R, 0)) :=
  preglueEndChart_comp_chart (isEndChart_positiveEndChart q) hx hv hR

/-- **Far out on the end the pre-glued pair of pants is the cylinder.** If the loop `x` and the
map `v` have period one in `t` and `R ≥ 0`, then at the image under the positive end chart of a
point `(s, t)` with `s ≥ R + 1` the pre-glued pair of pants is `v(s - 2R, t)`. -/
theorem preglueEnd_positiveEndChart_of_add_one_le (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {s : ℝ} (hs : R + 1 ≤ s) (t : ℝ) :
    preglueEnd q x u v R (positiveEndChart q (s, t)) = v (s - 2 * R, t) :=
  preglueEndChart_chart_of_add_one_le (isEndChart_positiveEndChart q) hx hv hR hs t

/-- **The cylinder in the pre-glued pair of pants.** If the loop `x` and the map `v` have period one
in `t` and `R ≥ 0`, then the pre-glued pair of pants, read in the positive end chart and translated
by `2R`, is `v` at every point `(s, t)` with `s + R ≥ 1`. -/
theorem preglueEnd_positiveEndChart_add_of_one_le (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {ζ : ℝ × ℝ} (hζ : 1 ≤ ζ.1 + R) :
    preglueEnd q x u v R (positiveEndChart q (ζ + (2 * R, 0))) = v ζ := by
  have h := preglueEnd_positiveEndChart_of_add_one_le (q := q) (u := u) hx hv hR
    (by linarith : R + 1 ≤ ζ.1 + 2 * R) ζ.2
  rw [add_sub_cancel_right] at h
  rwa [show ζ + (2 * R, 0) = (ζ.1 + 2 * R, ζ.2) from Prod.ext rfl (add_zero _)]

/-- **The pre-glued pair of pants is smooth at a point of the end chart.** If the loop `x` is `Cⁿ`,
`x` and the map `v` have period one in `t`, and `R ≥ 1`, then the pre-glued pair of pants is `Cⁿ`
at `φ'_q(y)` whenever `u` is `Cⁿ` there and `v` is `Cⁿ` at `y - (2R, 0)`. -/
theorem contDiffAt_preglueEnd_positiveEndChart {n : ℕ∞} (hx : ContDiff ℝ n x)
    (hxper : Periodic x 1) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R)
    {y : ℝ × ℝ} (hu : ContDiffAt ℝ n u (positiveEndChart q y))
    (hv : ContDiffAt ℝ n v (y - (2 * R, 0))) :
    ContDiffAt ℝ n (preglueEnd q x u v R) (positiveEndChart q y) :=
  contDiffAt_preglueEndChart (isEndChart_positiveEndChart q)
    (contDiff_positiveEndChart q _).contDiffAt (det_fderiv_positiveEndChart_pos q y).ne' hx hxper
    (hu.comp y (contDiff_positiveEndChart q _).contDiffAt) hv hvper hR

/-- **The pre-glued pair of pants is smooth.** If `u` is `Cⁿ` on `S`, the loop `x` and the map `v`
are `Cⁿ` and of period one in `t`, and `R ≥ 1`, the pre-glued pair of pants is `Cⁿ` on `S`. -/
theorem contDiffOn_preglueEnd {n : ℕ∞} (hx : ContDiff ℝ n x) (hxper : Periodic x 1)
    (hu : ContDiffOn ℝ n u thricePuncturedSphereReal) (hv : ContDiff ℝ n v)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R) :
    ContDiffOn ℝ n (preglueEnd q x u v R) thricePuncturedSphereReal := by
  intro z hz
  have hy : positiveEndChart q
      (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re,
        q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im) = z :=
    positiveEndChart_endSign_mul_endCoord (ne_endCenter hz q)
  rw [← hy] at hz ⊢
  exact (contDiffAt_preglueEnd_positiveEndChart hx hxper hvper hR
    (hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) hv.contDiffAt
    ).contDiffWithinAt

/-- **The pre-glued pair of pants is smooth in the gluing parameter and the point together.** If `u`
is `Cⁿ` on `S`, and the loop `x` and the map `v` are `Cⁿ` and of period one in `t`, then
`(R, z) ↦ preglueEnd q x u v R z` is `Cⁿ` on `(1, ∞) × S`. -/
theorem contDiffOn_uncurry_preglueEnd {n : ℕ∞} (hx : ContDiff ℝ n x) (hxper : Periodic x 1)
    (hu : ContDiffOn ℝ n u thricePuncturedSphereReal) (hv : ContDiff ℝ n v)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) :
    ContDiffOn ℝ n (uncurry (preglueEnd q x u v)) (Ioi 1 ×ˢ thricePuncturedSphereReal) := by
  rintro ⟨R, z⟩ ⟨hR, hz⟩
  have hu' := hu.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  have hy := positiveEndChart_endSign_mul_endCoord (ne_endCenter hz q)
  rw [← hy] at hu'
  have h := contDiffAt_uncurry_preglueEndChart (isEndChart_positiveEndChart q)
    (contDiff_positiveEndChart q _).contDiffAt (det_fderiv_positiveEndChart_pos q _).ne' hx hxper
    (hu'.comp _ (contDiff_positiveEndChart q _).contDiffAt) hv.contDiffAt hvper hR
  rw [hy] at h
  rw [show preglueEnd q x u v = _ from funext fun R ↦ preglueEnd_eq_preglueEndChart q x u v R]
  exact h.contDiffWithinAt

/-- **The pre-glued pair of pants is smooth on the end chart.** If `u` is `Cⁿ` on `S`, the loop `x`
and the map `v` are `Cⁿ` and of period one in `t`, and `R ≥ 1`, the pre-glued pair of pants read in
the positive end chart of `q` is `Cⁿ` on the half-plane `s > 0`. -/
theorem contDiffOn_preglueEnd_comp_positiveEndChart {n : ℕ∞} (hx : ContDiff ℝ n x)
    (hxper : Periodic x 1) (hu : ContDiffOn ℝ n u thricePuncturedSphereReal) (hv : ContDiff ℝ n v)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R) :
    ContDiffOn ℝ n (preglueEnd q x u v R ∘ positiveEndChart q) {ζ | 0 < ζ.1} := fun ζ hζ ↦
  ((contDiffAt_preglueEnd_positiveEndChart hx hxper hvper hR
    (contDiffAt_positiveEndChart_of_contDiffOn hu hζ) hv.contDiffAt).comp ζ
    (contDiff_positiveEndChart q _).contDiffAt).contDiffWithinAt

/-- **On the other ends the pre-glued pair of pants is `u`.** For `R > 1`, near a point of `S`
with positive signed longitudinal coordinate on an end `p` other than the glued end `q`, the
pre-glued pair of pants agrees with `u`. -/
theorem preglueEnd_eventuallyEq_of_ne {p : Puncture} (hpq : p ≠ q)
    (hz : z ∈ thricePuncturedSphereReal) (hp : 0 < (positiveEndCoord p z).1) (hR : 1 < R) :
    preglueEnd q x u v R =ᶠ[𝓝 z] u :=
  preglueEnd_eventuallyEq_of_lt (ne_endCenter hz q)
    ((fst_positiveEndCoord_nonpos_of_ne hpq hp).trans_lt (by linarith))

/-- For `R > 1`, the pre-glued pair of pants read in the positive end chart of an end `p` other
than the glued end `q` agrees with `u ∘ φ'_p` near every point `ζ` with `ζ.1 > 0`. -/
theorem preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne {p : Puncture} (hpq : p ≠ q)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) (hR : 1 < R) :
    preglueEnd q x u v R ∘ positiveEndChart p =ᶠ[𝓝 ζ] u ∘ positiveEndChart p :=
  (preglueEnd_eventuallyEq_of_ne hpq (positiveEndChart_mem_thricePuncturedSphereReal hζ)
    (by rwa [fst_positiveEndCoord_positiveEndChart]) hR).comp_tendsto
    ((contDiff_positiveEndChart p 0).continuous.tendsto ζ)

/-- **Far out on the glued end the pre-glued pair of pants is the translated cylinder.** If the
loop `x` and the map `v` have period one in `t` and `R ≥ 0`, the pre-glued pair of pants read in
the positive end chart of `q` agrees with `y ↦ v(y - (2R, 0))` near every point `ζ` with
`ζ.1 > R + 1`. -/
theorem preglueEnd_comp_positiveEndChart_eventuallyEq (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {ζ : ℝ × ℝ} (hζ : R + 1 < ζ.1) :
    preglueEnd q x u v R ∘ positiveEndChart q =ᶠ[𝓝 ζ] fun y ↦ v (y - (2 * R, 0)) :=
  preglueEndChart_comp_chart_eventuallyEq (isEndChart_positiveEndChart q) hx hv hR hζ

/-- **The loops of the pre-glued pair of pants on the glued end.** If the loops of `v` converge
uniformly to `y` as `s → ∞`, with `v` and the loop `x` of period one in `t`, then for `R ≥ 0` the
loops of the pre-glued pair of pants `w_R = preglueEnd q x u v R` in the positive end chart of `q`
converge uniformly to `y`: beyond the height `R + 1` they are the loops of `v` at `s - 2R`. -/
theorem tendstoUniformlyOn_preglueEnd_positiveEndChart_self {q : Puncture} {x : ℝ → V}
    (hxp : Periodic x 1) {y : ℝ → V} {u v : ℝ × ℝ → V}
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1)) {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun s t ↦ preglueEnd q x u v R (positiveEndChart q (s, t))) y atTop
      (Icc 0 1) := by
  refine (tendstoUniformlyOn_map_iff.1 ((map_sub_atTop_eq (2 * R)).symm ▸ hvy)).congr ?_
  filter_upwards [eventually_ge_atTop (R + 1)] with s hs t _
  exact (preglueEnd_positiveEndChart_of_add_one_le hxp hvp hR hs t).symm

/-- **The end loops of the pre-glued pair of pants.** Let the loops of `v` converge uniformly to
`y` as `s → ∞`, with `v` and the loop `x_q` of period one in `t`, and, if `p ≠ q`, let the loops of
`u` in the positive end chart of the end `p` converge uniformly to a loop `x_p`. Then for `R > 1`
the loops of the pre-glued pair of pants `w_R = preglueEnd q x_q u v R` in the positive end chart
of `p` converge uniformly to `x_p` if `p ≠ q` and to `y` if `p = q`. -/
theorem tendstoUniformlyOn_preglueEnd_positiveEndChart {q : Puncture} {x : Puncture → ℝ → V}
    (hxp : Periodic (x q) 1) {y : ℝ → V} {u v : ℝ × ℝ → V}
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {p : Puncture}
    (hux : p ≠ q → TendstoUniformlyOn (fun s t ↦ u (positiveEndChart p (s, t))) (x p) atTop
      (Icc 0 1))
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1)) {R : ℝ} (hR : 1 < R) :
    TendstoUniformlyOn (fun s t ↦ preglueEnd q (x q) u v R (positiveEndChart p (s, t)))
      (update x q y p) atTop (Icc 0 1) := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [update_self]
    exact tendstoUniformlyOn_preglueEnd_positiveEndChart_self hxp hvp hvy (by linarith)
  · -- On the other ends the loops are those of `u`.
    rw [update_of_ne hpq]
    refine (hux hpq).congr ?_
    filter_upwards [eventually_gt_atTop 0] with s hs t _
    exact ((preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne (x := x q) (v := v) hpq
      (ζ := (s, t)) hs hR).eq_of_nhds).symm

/-- **The derivative of the pre-glued pair of pants at the ends.** Read in the positive end charts,
let the derivative of `u` along every end `p ≠ q` be asymptotic to `A_p(t)`, uniformly in `t`, and
let the derivative of `v` be asymptotic to `B(t)` as `s → ∞`. If `v` and the loop `x` have period
one in `t`, then for `R > 1` the derivative of the pre-glued pair of pants `preglueEnd q x u v R`
is asymptotic to `A_p(t)` along every end `p ≠ q`, and to `B(t)` along the end `q`. -/
theorem tendstoUniformly_fderiv_preglueEnd_comp_positiveEndChart_sub {q : Puncture}
    {x : ℝ → V} {u v : ℝ × ℝ → V} (hxp : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {A : Puncture → ℝ → ℝ × ℝ →L[ℝ] V} {B : ℝ → ℝ × ℝ →L[ℝ] V}
    (hu : ∀ p ≠ q, TendstoUniformly
      (fun s t ↦ fderiv ℝ (u ∘ positiveEndChart p) (s, t) - A p t) (fun _ ↦ 0) atTop)
    (hv : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t) - B t) (fun _ ↦ 0) atTop) {R : ℝ}
    (hR : 1 < R) (p : Puncture) :
    TendstoUniformly (fun s t ↦ fderiv ℝ (preglueEnd q x u v R ∘ positiveEndChart p) (s, t) -
      update A q B p t) (fun _ ↦ 0) atTop := by
  rcases eq_or_ne p q with rfl | hpq
  · -- Beyond the height `R + 1` the pre-glued map is the translate of `v` by `2R`.
    have h : TendstoUniformly (fun s t ↦ fderiv ℝ v (s - 2 * R, t) - B t) (fun _ ↦ 0) atTop :=
      fun U hU ↦ (map_sub_atTop_eq (2 * R)).le (hv U hU)
    refine tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 h).congr ?_)
    filter_upwards [eventually_gt_atTop (R + 1)] with s hs t _
    beta_reduce
    rw [(preglueEnd_comp_positiveEndChart_eventuallyEq (ζ := (s, t)) hxp hvp (by linarith)
      hs).fderiv_eq, fderiv_comp_sub, update_self, Prod.mk_sub_mk, sub_zero]
  · refine tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 (hu p hpq)).congr ?_)
    filter_upwards [eventually_gt_atTop 0] with s hs t _
    beta_reduce
    rw [(preglueEnd_comp_positiveEndChart_eventuallyEq_of_ne (ζ := (s, t)) hpq hs hR).fderiv_eq,
      update_of_ne hpq]

/-- **The slice defects of the pre-glued pair of pants on the glued end.** For a family `X` of
vector fields, if the slice defects of `v` for `X` tend uniformly to zero as `s → ∞`, with `v` and
the loop `x` of period one in `t`, then for `R ≥ 0` so do the slice defects of `w_R ∘ φ'_q` for
`X`, where `w_R = preglueEnd q x u v R`: beyond the height `R + 1` they are those of `v` at
`s - 2R`. -/
theorem tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart_self {q : Puncture}
    {x : ℝ → V} (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (X : ℝ → V → V)
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect X v (s, t)) 0 atTop (Icc 0 1)) {R : ℝ}
    (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect X (preglueEnd q x u v R ∘ positiveEndChart q)
      (s, t)) 0 atTop (Icc 0 1) := by
  refine (tendstoUniformlyOn_map_iff.1 ((map_sub_atTop_eq (2 * R)).symm ▸ hδv)).congr ?_
  filter_upwards [eventually_gt_atTop (R + 1)] with s hs t _
  have heq := preglueEnd_comp_positiveEndChart_eventuallyEq (q := q) (u := u) hxp hvp hR
    (ζ := (s, t)) hs
  simp only [heq.sliceDefect_eq, sliceDefect_comp_sub_fst, Prod.mk_sub_mk, sub_zero]

/-- **The slice defects of the pre-glued pair of pants.** For families `X_p` of vector fields on
the ends, let the slice defects of `v` for `X_q` tend uniformly to zero as `s → ∞`, with `v` and
the loop `x` of period one in `t`, and, if `p ≠ q`, let those of `u ∘ φ'_p` for `X_p` tend
uniformly to zero. Then for `R > 1` the slice defects of `w_R ∘ φ'_p` for `X_p`, where
`w_R = preglueEnd q x u v R`, tend uniformly to zero. -/
theorem tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart {q : Puncture} {x : ℝ → V}
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (X : Puncture → ℝ → V → V) {p : Puncture}
    (hδ : p ≠ q → TendstoUniformlyOn (fun s t ↦ sliceDefect (X p) (u ∘ positiveEndChart p)
      (s, t)) 0 atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect (X q) v (s, t)) 0 atTop (Icc 0 1))
    {R : ℝ} (hR : 1 < R) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect (X p) (preglueEnd q x u v R ∘ positiveEndChart p)
      (s, t)) 0 atTop (Icc 0 1) := by
  rcases eq_or_ne p q with rfl | hpq
  · exact tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart_self hxp hvp _ hδv
      (zero_le_one.trans hR.le)
  · -- On the other ends the slice defects are those of `u ∘ φ'_p`.
    exact tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq (a := 0)
      (contDiff_positiveEndChart p 0).continuous
      (fun ζ hζ ↦ preglueEnd_eventuallyEq_of_ne hpq
        (positiveEndChart_mem_thricePuncturedSphereReal hζ)
        (by rwa [fst_positiveEndCoord_positiveEndChart]) hR) (hδ hpq)

variable {T₀ : ℝ}

/-- **Pre-gluing through a common stationary piece, below the neck.** Suppose that `u ∘ φ'_q`
is the loop `x` beyond the height `T₀` of the end `q`, and that `v` is `x` for `s ≤ 0`. For
`R ≥ T₀ + 1`, the pre-glued pair of pants `preglueEnd q x u v R` is `u` at every point whose
signed longitudinal coordinate on `q` is at most `2R`: on the neck both pieces are `x`. -/
theorem preglueEnd_eq_of_fst_positiveEndCoord_le (hT₀ : 0 ≤ T₀)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart q ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {z : ℝ × ℝ}
    (h : (positiveEndCoord q z).1 ≤ 2 * R) :
    preglueEnd q x u v R z = u z :=
  preglueEndChart_of_le_two_mul (isEndChart_positiveEndChart q) hT₀ hux hvx hR
    (by rwa [fst_positiveEndCoord] at h)

/-- **Pre-gluing through a common stationary piece, beyond the height `T₀`.** Suppose `T₀ > 0`,
that `u ∘ φ'_q` is the loop `x` beyond the height `T₀` of the end `q`, and that `v` has period one
in `t` and is `x` for `s ≤ 0`. For `R ≥ T₀ + 1`, the pre-glued pair of pants read in the positive
end chart of `q` is the translate `v(s - 2R, t)` at every point `(s, t)` with `s ≥ T₀`. -/
theorem preglueEnd_positiveEndChart_of_le (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hT₀ : 0 < T₀) (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart q ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    preglueEnd q x u v R (positiveEndChart q ζ) = v (ζ.1 - 2 * R, ζ.2) :=
  preglueEndChart_chart_of_le (isEndChart_positiveEndChart q) hvp hT₀ hux hvx hR hζ

end Floer

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- **The pre-gluing error at an end of a pair of pants, on the heights where `v` solves the
Floer equation.** Let `H` be a `C²` Hamiltonian and `J_t(y)` a continuous family of endomorphisms,
the cylindrical data of the end `q` in its positive end chart `φ'_q`, and let `x` be an orbit of
`X_{H_t}` of period one. Suppose that `U = u ∘ φ'_q` converges to `x` in `C¹` at the exponential
rate `κ > 0` as `s → ∞` and solves the Floer equation of the datum `H_t dt` beyond the height `T`,
and that `v`, of period one in `t`, converges to `x` in `C¹` at the rate `κ` as `s → -∞` and solves
the Floer equation on `S × [0, 1]`. Then for every large gluing parameter `R`, the Floer operator
of the pre-glued pair of pants, read in the positive end chart, is at most `C' e^{-κ R}` at every
point `(s, t)` of `(T, ∞) × [0, 1]` with `s - 2R ∈ S`. -/
theorem exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_eqOn (ω : SymplecticForm V)
    (q : Puncture) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V}
    {C κ T : ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxper : Periodic x 1)
    (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (u ∘ positiveEndChart q) (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (huF : ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ positiveEndChart q) z = 0)
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {S : Set ℝ}
    (hvF : EqOn (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) 0
      (S ×ˢ Icc (0 : ℝ) 1)) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, z.1 - 2 * R ∈ S →
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglueEnd q x u v R ∘ positiveEndChart q) z‖ ≤ C' * Real.exp (-(κ * R)) :=
  ω.exists_eventually_norm_floerOperator_preglueEndChart_comp_le_of_eqOn
    (isEndChart_positiveEndChart q) hH hJ hx hxper hκ hud hu hdu huF hvd hv hdv hvper hvF

/-- **The pre-gluing error at an end of a pair of pants is exponentially small.** Let `H` be a
`C²` Hamiltonian and `J_t(y)` a continuous family of endomorphisms, the cylindrical data of the
end `q` in its positive end chart `φ'_q`, and let `x` be an orbit of `X_{H_t}` of period one.
Suppose that `U = u ∘ φ'_q` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`
and solves the Floer equation of the datum `H_t dt` beyond the height `T`, and that `v`, of period
one in `t`, converges to `x` in `C¹` at the rate `κ` as `s → -∞` and solves the Floer equation on
`ℝ × [0, 1]`. Then for every large gluing parameter `R`, the Floer operator of the pre-glued pair
of pants, read in the positive end chart, is at most `C' e^{-κ R}` on `(T, ∞) × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueEnd_comp_le (ω : SymplecticForm V)
    (q : Puncture) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V}
    {C κ T : ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxper : Periodic x 1)
    (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (u ∘ positiveEndChart q) (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (huF : ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ positiveEndChart q) z = 0)
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglueEnd q x u v R ∘ positiveEndChart q) z‖ ≤ C' * Real.exp (-(κ * R)) :=
  ω.exists_eventually_norm_floerOperator_preglueEndChart_comp_le
    (isEndChart_positiveEndChart q) hH hJ hx hxper hκ hud hu hdu huF hvd hv hdv hvper hvF

/-- **The pre-gluing error on the neck at an end of a pair of pants is exponentially small.** Under
the hypotheses of `TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le`,
suppose that `v` solves the Floer equation only below the height `T'`, as the end of a pair of
pants does. Then for every large gluing parameter `R`, the Floer operator of the pre-glued pair of
pants, read in the positive end chart, is at most `C' e^{-κ R}` on the neck
`(T, 2R + T') × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_Iio (ω : SymplecticForm V)
    (q : Puncture) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V}
    {C κ T T' : ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxper : Periodic x 1)
    (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (u ∘ positiveEndChart q) (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (huF : ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ positiveEndChart q) z = 0)
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ Iio T' ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioo T (2 * R + T') ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglueEnd q x u v R ∘ positiveEndChart q) z‖ ≤ C' * Real.exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_eqOn q hH hJ
    hx hxper hκ hud hu hdu huF hvd hv hdv hvper fun z hz ↦ hvF z hz
  refine ⟨C', hC'.mono fun R hR z hz ↦ hR z ⟨hz.1.1, hz.2⟩ ?_⟩
  rw [mem_Iio]
  linarith [hz.1.2]

/-- **The pre-gluing error of a Floer pair of pants.** Let `K` be a perturbation equal to
`H_q(t) dt` beyond `T₀ > 0` on the end `q`, for a one-periodic `C²` Hamiltonian `H_q`, and let `u`
be differentiable on `S` and solve the Floer equation `(du - X_K)^{0,1} = 0` there for an almost
complex structure `J(z, y)` depending on the point `z` of `S` and the target point `y`, which is
`J_q(t, y)` on the part `s ≥ T₀` of the positive end chart of `q`, with `J_q` continuous. Let `x` be
a one-periodic orbit of the end Hamiltonian `H'_q` of the positive end
(`TauCeti.Floer.positiveEndHamiltonian`), and `v` a Floer cylinder for `J_q`, `H'_q`, of period
one in `t`. If `u ∘ φ'_q` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`,
and `v` as `s → -∞`, then for every large `R` the Floer operator of the pre-glued pair of pants,
read in the positive end chart, is at most `C' e^{-κR}` on `(T₀, ∞) × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_floer
    (ω : SymplecticForm V) {q : Puncture} {x : ℝ → V} {u v : ℝ × ℝ → V}
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {C κ T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q))) (hT₀ : 0 < T₀)
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap))
    (hu : DifferentiableOn ℝ u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1) (hκ : 0 < κ)
    (hu' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart q (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi T₀ ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2)
        (preglueEnd q x u v R ∘ positiveEndChart q) z‖ ≤ C' * Real.exp (-(κ * R)) := by
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  -- On the part `s > 0` of the positive end chart, `u ∘ φ'_q` is differentiable.
  have hud (ζ : ℝ × ℝ) (hζ : 0 < ζ.1) : DifferentiableAt ℝ (u ∘ positiveEndChart q) ζ := by
    have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ
    exact ((hu _ hS).differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)).comp ζ
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
  refine ω.exists_eventually_norm_floerOperator_preglueEnd_comp_le q
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
    (contDiff_uncurry_positiveEndHamiltonian hHs) hJc hx hxper hκ
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦ hud (s, t) hs) hu' hdu
    (fun ζ hζ ↦ ?_) hvd hv hdv hvper hvF
  -- The Floer equation on `S` reads, in the positive end chart, as the cylinder equation.
  have hS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (hT₀.trans hζ.1)
  exact floerOperator_comp_positiveEndChart_eq_zero (ω := ω) hKH hH hHd hζ.1.le (hJq ζ hζ.1.le)
    ((hu _ hS).differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hS)) (hfloer _ hS)

/-- **The pre-glued pair of pants solves the Floer equation far out on the glued end.** Let
`(J, K_s, K_t)` be Floer data on `S = ℂ ∖ {0, 1}` which beyond the height `R₁` of the end `q` are
the structures `J_q(t)`, read in the positive end chart, and the pair-of-pants perturbation of
Hamiltonians `H`, with `H_q` of period one and differentiable in the target point. Let `u` be `C¹`
on `S`, and let `v` be a `C¹` Floer cylinder for `J_q(t)` and `H'_q(t) dt`, of period one in `t`,
like the `C¹` loop `x`. Then for `R > 1` the pre-glued pair of pants `w_R = preglueEnd q x u v R`
solves the Floer equation at every point of `S` whose signed longitudinal coordinate on `q` is at
least `max R₁ (R + 2)`, where it is the translate `v(s - 2R, t)`. No equation is assumed for
`u`. -/
theorem isComplexLinearMap_perturbedFDeriv_preglueEnd_self (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} {q : Puncture} (hH : Periodic (H q) 1)
    (hHd : ∀ t, Differentiable ℝ (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {R : ℝ} (hR : 1 < R) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzR : max R₁ (R + 2) ≤ (positiveEndCoord q z).1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (preglueEnd q x u v R z))
      (ω.perturbedFDeriv Ks Kt (preglueEnd q x u v R) z : ℝ × ℝ →ₗ[ℝ] V) := by
  have hR₁ : R₁ ≤ (positiveEndCoord q z).1 := (le_max_left _ _).trans hzR
  have hR₂ : R + 2 ≤ (positiveEndCoord q z).1 := (le_max_right _ _).trans hzR
  -- `z` is the image under the end chart of its end coordinates `ζ`.
  set ζ := positiveEndCoord q z
  have hz' : positiveEndChart q ζ = z :=
    positiveEndChart_positiveEndCoord_of_pos_fst_positiveEndCoord (by linarith)
  -- Near `ζ`, the pre-glued pair of pants in the end chart is the translate of `v`.
  have heq := preglueEnd_comp_positiveEndChart_eventuallyEq (q := q) (u := u) hxp hvp
    (zero_le_one.trans hR.le) (show R + 1 < ζ.1 by linarith)
  -- The translate of `v` solves the translation-invariant equation of the end at `ζ`.
  have hcyl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Je ζ.2 ((preglueEnd q x u v R ∘ positiveEndChart q) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (preglueEnd q x u v R ∘ positiveEndChart q) ζ : ℝ × ℝ →ₗ[ℝ] V) :=
    ω.isComplexLinearMap_perturbedFDeriv_of_eventuallyEq_comp_sub Je _ (hvF _) heq
  -- So `w_R` solves the Floer equation of the pair-of-pants perturbation at `z`.
  have hw : DifferentiableAt ℝ (preglueEnd q x u v R) (positiveEndChart q ζ) := by
    rw [hz']
    exact ((contDiffOn_preglueEnd (n := 1) hx hxp hu hv hvp hR.le).differentiableOn one_ne_zero
      z hz).differentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)
  have hpants := (isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_iff
    (K := pairOfPantsPerturbation H) (T₀ := 2)
    (fun _ y hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw y) hH hHd
    (by linarith) hw).1 hcyl
  obtain ⟨hKs, hKt⟩ := hK z hz hR₁
  rw [comp_apply, hz', ← hJeq ζ hR₁, hz'] at hpants
  rwa [ω.perturbedFDeriv_congr (Ks' := fun z x ↦
    pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) (Kt' := fun z x ↦
    pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) _ hKs hKt]

/-- **The pre-glued pair of pants solves the Floer equation far out on every end.** Let
`(J, K_s, K_t)` be Floer data on `S = ℂ ∖ {0, 1}` which beyond the height `R₁` of the end `q` are
the structures `J_q(t)`, read in the positive end chart, and the pair-of-pants perturbation of
Hamiltonians `H`, with `H_q` of period one and differentiable in the target point. Let `u` be `C¹`
on `S` and solve the Floer equation beyond the height `R₁` on the ends other than `q`, and let `v`
be a `C¹` Floer cylinder for `J_q(t)` and `H'_q(t) dt`, of period one in `t`, like the `C¹` loop
`x`. Then for `R > 1` the pre-glued pair of pants `w_R = preglueEnd q x u v R` solves the Floer
equation at every point of `S` whose signed longitudinal coordinate on some end is at least
`max R₁ (R + 2)`: on the ends `p ≠ q` it is `u` there, and on the end `q` the translate
`v(s - 2R, t)`. -/
theorem isComplexLinearMap_perturbedFDeriv_preglueEnd (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} {q : Puncture} (hH : Periodic (H q) 1)
    (hHd : ∀ t, Differentiable ℝ (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart q ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hK : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord q z).1 →
      Ks z = (fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1) ∧
        Kt z = fun x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ p ≠ q, ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord p z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {R : ℝ} (hR : 1 < R) (p : Puncture) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzR : max R₁ (R + 2) ≤ (positiveEndCoord p z).1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (preglueEnd q x u v R z))
      (ω.perturbedFDeriv Ks Kt (preglueEnd q x u v R) z : ℝ × ℝ →ₗ[ℝ] V) := by
  rcases eq_or_ne p q with rfl | hpq
  · exact ω.isComplexLinearMap_perturbedFDeriv_preglueEnd_self hH hHd hJeq hK hx hxp hu hv hvp hvF
      hR hz hzR
  · -- On the other ends, `w_R` agrees with `u` near `z`.
    have heq := preglueEnd_eventuallyEq_of_ne (x := x) (u := u) (v := v) hpq hz
      (by linarith [le_max_right R₁ (R + 2)]) hR
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds]
    exact hF p hpq z hz ((le_max_left _ _).trans hzR)

end SymplecticForm

end TauCeti
