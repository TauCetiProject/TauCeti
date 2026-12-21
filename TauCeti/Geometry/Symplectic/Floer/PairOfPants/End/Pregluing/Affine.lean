/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Pre-gluing a Floer cylinder at a moved end of the pair of pants

The ends of a sphere whose punctures move are ends of the pair of pants `S = ℂ ∖ {0, 1}` moved by
an affine map `A(w) = c + a w`, `a ≠ 0`. The input ends of a sphere with moving input ends have
centres `c` and scales `a`, read through the end lifts `z ↦ c + a φ₀(z)`, and the output end of
the input-exchange family `TauCeti.Floer.exchangePerturbation H c` is the output end of the pair of
pants recentred at `c`, read through `z ↦ c + φ_∞(z)`. In the moved positive end chart `A ∘ φ'_q`
(`TauCeti.Floer.positiveEndChart`) such an end is the half-cylinder `s > 0`
(`TauCeti.Floer.isEndChart_realChart_add_mul_comp_positiveEndChart`), so a Floer cylinder `v`
breaking off it at an orbit `x` can be pre-glued to a map `u` there, as at an end of the pair of
pants itself (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing`). This is the first
step of gluing the broken configurations at the boundary of the one-dimensional moduli spaces of
these families.

The *pre-glued map at the moved end*, `TauCeti.Floer.preglueAffineEnd c a q x u v R`, is the
pre-glued map `TauCeti.Floer.preglueEndChart` of the moved chart. It is the pre-glued pair of pants
of `u ∘ A` at the end `q`, read back through `A⁻¹`
(`TauCeti.Floer.preglueAffineEnd_eq_preglueEnd_comp`); for a real translation `A(w) = c + w` this
is the pre-glued pair of pants of `z ↦ u(z + (c, 0))` read at `z - (c, 0)`
(`TauCeti.Floer.preglueAffineEnd_eq_preglueEnd_sub`), and for `A = id` it is the pre-glued pair of
pants itself (`TauCeti.Floer.preglueAffineEnd_zero_one`).

* **Away from the neck it is `u`.** Where the longitudinal coordinate of `A⁻¹ z` on the end `q` is
  at most `R - 1` it is `u` (`TauCeti.Floer.preglueAffineEnd_of_le`), and near such points other
  than the moved centre `c + a e_q` of the end, where the coordinate is less than `R - 1`, it agrees
  with `u` (`TauCeti.Floer.preglueAffineEnd_eventuallyEq_of_lt`).
* **It only depends on the germ of `u`**, near every point other than the moved centre of the end
  (`TauCeti.Floer.preglueAffineEnd_eventuallyEq_of_eventuallyEq`), and at the output end near every
  point (`TauCeti.Floer.preglueAffineEnd_inf_eventuallyEq_of_eventuallyEq`).
* **In the moved end chart it is the translated pre-glued cylinder** for `R ≥ 1`
  (`TauCeti.Floer.preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart`), and the
  translate `v(s - 2R, t)` beyond the height `R + 1`
  (`TauCeti.Floer.preglueAffineEnd_realChart_add_mul_positiveEndChart_of_add_one_le`), near every
  point there (`preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart_eventuallyEq` in the
  namespace `TauCeti.Floer`). So its loops and slice defects in the moved end chart are those of `v`
  at `s - 2R` (`tendstoUniformlyOn_preglueAffineEnd_realChart_add_mul_positiveEndChart` and
  `tendstoUniformlyOn_sliceDefect_preglueAffineEnd_realChart_add_mul_positiveEndChart`, in the same
  namespace),
  and where the datum read through the moved end is `H_q(t) dt` and `v` is a Floer cylinder for
  it, the pre-glued map solves the Floer equation there
  (`isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart` in
  the namespace `TauCeti.SymplecticForm`).
* **It is smooth.** For `R ≥ 1` and `Cⁿ` data it is `Cⁿ` wherever `u` is, off the moved centre of
  the end (`TauCeti.Floer.contDiffAt_preglueAffineEnd`). The centre of the output end is not a
  puncture: near it the longitudinal coordinate tends to `-∞`, so the pre-glued map agrees with `u`
  there (`TauCeti.Floer.preglueAffineEnd_inf_eventuallyEq`); so the pre-glued pair of pants at
  the output end agrees with `u` near every point below the height `R - 1`, `0` included
  (`TauCeti.Floer.preglueEnd_inf_eventuallyEq_of_lt`). Hence it is `Cⁿ` on every open set on
  which `u` is, for the output end (`TauCeti.Floer.contDiffOn_preglueAffineEnd_inf`, and unmoved
  `TauCeti.Floer.contDiffOn_preglueEnd_inf`), and for an input end on open sets avoiding its moved
  centre (`TauCeti.Floer.contDiffOn_preglueAffineEnd`).
* **The pre-gluing error is exponentially small.** If the datum `w ↦ K(A w) ∘ (a ·)` is `H_q(t) dt`
  far out on the end `q`, a solution `u` of the Floer equation for `K` there reads in the moved end
  chart as a solution of the cylindrical equation of the end
  (`TauCeti.SymplecticForm.floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero`), and
  when it converges to `x` in `C¹` at an exponential rate, the Floer operator of the pre-glued map
  in the moved end chart is at most `C' e^{-κR}` for large `R`
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer`).

## Main definitions

* `TauCeti.Floer.preglueAffineEnd c a q x u v R`: the pre-glued map of `u` and the Floer cylinder
  `v` at the end `q` of the pair of pants moved by `w ↦ c + a w`, with gluing parameter `R`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  families behind the commutativity and associativity of the product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Topology Function ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart contDiff_realChart realChart_add_mul_realChart_sub_div
  realChart_sub_div_realChart_add_mul)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-- The positive end chart of the end `q` moved by `w ↦ c + a w`, `a ≠ 0`, is a cylindrical end
chart, with the signed end coordinates of `q` read through `w ↦ (w - c) / a` as end
coordinates. -/
theorem isEndChart_realChart_add_mul_comp_positiveEndChart (q : Puncture) {c a : ℂ}
    (ha : a ≠ 0) :
    IsEndChart (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
      ((fun z ↦ (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re,
        q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im)) ∘
          realChart fun w ↦ (w - c) / a) :=
  (isEndChart_positiveEndChart q).comp_left (realChart_add_mul_realChart_sub_div ha)
    (realChart_sub_div_realChart_add_mul ha)

/-- **The pre-glued map at a moved end** of a map `u` and a map `v` at the end `q` of the pair of
pants moved by `w ↦ c + a w`, through the loop `x`, with gluing parameter `R`: the pre-glued map
`TauCeti.Floer.preglueEndChart` of the moved positive end chart. For `a ≠ 0` it is the pre-glued
pair of pants of `u ∘ (w ↦ c + a w)` read through `w ↦ (w - c) / a`
(`TauCeti.Floer.preglueAffineEnd_eq_preglueEnd_comp`). -/
noncomputable def preglueAffineEnd (c a : ℂ) (q : Puncture) (x : ℝ → V) (u v : ℝ × ℝ → V)
    (R : ℝ) : ℝ × ℝ → V :=
  preglueEndChart (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
    ((fun z ↦ (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re,
      q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im)) ∘
        realChart fun w ↦ (w - c) / a) x u v R

theorem preglueAffineEnd_eq_preglueEndChart (c a : ℂ) (q : Puncture) (x : ℝ → V)
    (u v : ℝ × ℝ → V) (R : ℝ) :
    preglueAffineEnd c a q x u v R =
      preglueEndChart (realChart (fun w ↦ c + a * w) ∘ positiveEndChart q)
        ((fun z ↦ (q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).re,
          q.endSign * (q.endCoord (Complex.equivRealProdCLM.symm z)).im)) ∘
            realChart fun w ↦ (w - c) / a) x u v R :=
  (rfl)

variable {c a : ℂ} {q : Puncture} {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ} {z : ℝ × ℝ}

/-- At the identity `w ↦ 0 + 1 w` the pre-glued map at the moved end is the pre-glued pair of
pants. -/
@[simp]
theorem preglueAffineEnd_zero_one : preglueAffineEnd 0 1 q x u v R = preglueEnd q x u v R := by
  have hid' : realChart (fun w : ℂ ↦ (w - 0) / 1) = id := funext fun z ↦ by
    simp [TauCeti.Complex.realChart_apply]
  rw [preglueAffineEnd_eq_preglueEndChart, TauCeti.Complex.realChart_zero_add_one_mul_eq_id, hid',
    id_comp, comp_id, preglueEnd_eq_preglueEndChart]

/-- **The pre-glued map at a moved end is a moved pre-glued pair of pants.** For `a ≠ 0` it is the
pre-glued pair of pants of `u ∘ A`, `A(w) = c + a w`, at the end `q`, read through `A⁻¹`. -/
theorem preglueAffineEnd_eq_preglueEnd_comp (ha : a ≠ 0) :
    preglueAffineEnd c a q x u v R =
      preglueEnd q x (u ∘ realChart fun w ↦ c + a * w) v R ∘ realChart fun w ↦ (w - c) / a := by
  rw [preglueAffineEnd_eq_preglueEndChart,
    preglueEndChart_comp_left (realChart_add_mul_realChart_sub_div ha),
    preglueEnd_eq_preglueEndChart]

/-- Read through `A(w) = c + a w`, `a ≠ 0`, the pre-glued map at the end `q` moved by `A` is the
pre-glued pair of pants of `u ∘ A` at the end `q`. -/
theorem preglueAffineEnd_comp_realChart_add_mul (ha : a ≠ 0) :
    preglueAffineEnd c a q x u v R ∘ realChart (fun w ↦ c + a * w) =
      preglueEnd q x (u ∘ realChart fun w ↦ c + a * w) v R := by
  funext z
  rw [preglueAffineEnd_eq_preglueEnd_comp ha, comp_apply, comp_apply,
    realChart_sub_div_realChart_add_mul ha]

/-- **The pre-glued map at a translated end is a translated pre-glued pair of pants.** For the
translation `A(w) = c + w` by a real `c`, the pre-glued map at the end `q` moved by `A` is the
pre-glued pair of pants of the translate `z ↦ u(z + (c, 0))`, read at `z - (c, 0)`. -/
theorem preglueAffineEnd_eq_preglueEnd_sub (c : ℝ) :
    preglueAffineEnd c 1 q x u v R z =
      preglueEnd q x (fun z ↦ u (z + (c, 0))) v R (z - (c, 0)) := by
  rw [preglueAffineEnd_eq_preglueEnd_comp one_ne_zero, comp_apply,
    TauCeti.Complex.realChart_sub_ofReal_div_one]
  congr 1
  ext1 y
  rw [comp_apply, TauCeti.Complex.realChart_ofReal_add_one_mul]

/-- **Away from the neck the pre-glued map at a moved end is `u`.** If the longitudinal coordinate
on the end `q` of `A⁻¹ z = (z - c) / a` is at most `R - 1`, the pre-glued map at the end moved by
`A(w) = c + a w` is `u` at `z`. -/
theorem preglueAffineEnd_of_le (ha : a ≠ 0)
    (h : (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) z)).1 ≤ R - 1) :
    preglueAffineEnd c a q x u v R z = u z := by
  rw [preglueAffineEnd_eq_preglueEnd_comp ha, comp_apply, preglueEnd_of_le h, comp_apply,
    realChart_add_mul_realChart_sub_div ha]

/-- Away from the moved centre `c + a e_q` of the end `q`, the inverse `w ↦ (w - c) / a` of the
affine map avoids the centre `e_q`. -/
theorem equivRealProdCLM_symm_realChart_sub_div_ne (ha : a ≠ 0)
    (hz : Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter) :
    Complex.equivRealProdCLM.symm (realChart (fun w ↦ (w - c) / a) z) ≠ q.endCenter := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
  intro h
  rw [div_eq_iff ha] at h
  exact hz (by linear_combination h)

/-- Near a point other than the moved centre `c + a e_q` of the end `q`, at which the longitudinal
coordinate of `A⁻¹ z` on `q` is less than `R - 1`, the pre-glued map at the end moved by
`A(w) = c + a w` agrees with `u`. -/
theorem preglueAffineEnd_eventuallyEq_of_lt (ha : a ≠ 0)
    (hz : Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter)
    (h : (positiveEndCoord q (realChart (fun w ↦ (w - c) / a) z)).1 < R - 1) :
    preglueAffineEnd c a q x u v R =ᶠ[𝓝 z] u := by
  have hA : Continuous (realChart fun w ↦ (w - c) / a) :=
    (contDiff_realChart (n := 0) (by fun_prop)).continuous
  exact (((continuousAt_fst_positiveEndCoord q
    (equivRealProdCLM_symm_realChart_sub_div_ne ha hz)).comp hA.continuousAt).eventually_lt
      continuousAt_const h).mono fun w hw ↦ preglueAffineEnd_of_le ha hw.le

/-- Near a point other than the moved centre `c + a e_q` of the end `q`, the pre-glued map at the
end moved by `A(w) = c + a w` only depends on the germ of `u`. -/
theorem preglueAffineEnd_eventuallyEq_of_eventuallyEq (ha : a ≠ 0)
    (hz : Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter) {u' : ℝ × ℝ → V}
    (h : u =ᶠ[𝓝 z] u') :
    preglueAffineEnd c a q x u v R =ᶠ[𝓝 z] preglueAffineEnd c a q x u' v R := by
  have hA : Continuous (realChart fun w ↦ (w - c) / a) :=
    (contDiff_realChart (n := 0) (by fun_prop)).continuous
  have hB : Tendsto (realChart fun w ↦ c + a * w) (𝓝 (realChart (fun w ↦ (w - c) / a) z))
      (𝓝 z) := by
    have h := ((contDiff_realChart (n := 0) (f := fun w ↦ c + a * w)
      (by fun_prop)).continuous.tendsto (realChart (fun w ↦ (w - c) / a) z))
    rwa [realChart_add_mul_realChart_sub_div ha] at h
  rw [preglueAffineEnd_eq_preglueEnd_comp ha, preglueAffineEnd_eq_preglueEnd_comp ha]
  exact (preglueEnd_eventuallyEq_of_eventuallyEq (equivRealProdCLM_symm_realChart_sub_div_ne ha hz)
    (h.comp_tendsto hB)).comp_tendsto hA.continuousAt

/-- **The pre-glued map at a moved end in the moved end chart.** At the image under the moved end
chart `A ∘ φ'_q`, `A(w) = c + a w`, of a point `(s, t)` with `s > 0`, the pre-glued map is the
pre-glued map of `u ∘ A ∘ φ'_q` and `v` at `(s - R, t)`, when the loop `x` and the map `v` have
period one in `t`. -/
theorem preglueAffineEnd_realChart_add_mul_positiveEndChart (ha : a ≠ 0) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    preglueAffineEnd c a q x u v R (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) =
      preglue x (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) v R (s - R, t) := by
  rw [preglueAffineEnd_eq_preglueEndChart]
  exact preglueEndChart_chart (isEndChart_realChart_add_mul_comp_positiveEndChart q ha) hx hv hs t

/-- **The pre-glued map at a moved end, read in the moved end chart.** If the loop `x` and the map
`v` have period one in `t` and `R ≥ 1`, the pre-glued map read in the moved end chart `A ∘ φ'_q` is
the pre-glued map of `u ∘ A ∘ φ'_q` and `v`, translated by `R`. -/
theorem preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart (ha : a ≠ 0)
    (hx : Periodic x 1) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R) :
    preglueAffineEnd c a q x u v R ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q =
      fun y ↦ preglue x (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) v R
        (y - (R, 0)) := by
  rw [preglueAffineEnd_eq_preglueEndChart]
  exact preglueEndChart_comp_chart (isEndChart_realChart_add_mul_comp_positiveEndChart q ha) hx hv
    hR

/-- **Far out on a moved end the pre-glued map is the cylinder.** If the loop `x` and the map `v`
have period one in `t` and `R ≥ 0`, then at the image under the moved end chart `A ∘ φ'_q` of a
point `(s, t)` with `s ≥ R + 1` the pre-glued map is `v(s - 2R, t)`. -/
theorem preglueAffineEnd_realChart_add_mul_positiveEndChart_of_add_one_le (ha : a ≠ 0)
    (hx : Periodic x 1) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {s : ℝ}
    (hs : R + 1 ≤ s) (t : ℝ) :
    preglueAffineEnd c a q x u v R (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) =
      v (s - 2 * R, t) := by
  rw [preglueAffineEnd_eq_preglueEndChart]
  exact preglueEndChart_chart_of_add_one_le
    (isEndChart_realChart_add_mul_comp_positiveEndChart q ha) hx hv hR hs t

/-- **The pre-glued map at a moved end is smooth off the moved centre.** If the loop `x` and the
map `v` are `Cⁿ` and of period one in `t`, and `R ≥ 1`, the pre-glued map at the end `q` moved by
`w ↦ c + a w` is `Cⁿ` at every point other than the moved centre `c + a e_q` at which `u` is
`Cⁿ`. -/
theorem contDiffAt_preglueAffineEnd {n : ℕ∞} (ha : a ≠ 0) (hx : ContDiff ℝ n x)
    (hxper : Periodic x 1) (hv : ContDiff ℝ n v) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hR : 1 ≤ R) (hz : Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter)
    (hu : ContDiffAt ℝ n u z) :
    ContDiffAt ℝ n (preglueAffineEnd c a q x u v R) z := by
  set w := realChart (fun w ↦ (w - c) / a) z with hw_def
  have hy : positiveEndChart q (positiveEndCoord q w) = w :=
    positiveEndChart_positiveEndCoord q (equivRealProdCLM_symm_realChart_sub_div_ne ha hz)
  rw [preglueAffineEnd_eq_preglueEnd_comp ha]
  refine ContDiffAt.comp z ?_ (contDiff_realChart (by fun_prop)).contDiffAt
  rw [← hw_def, ← hy]
  refine contDiffAt_preglueEnd_positiveEndChart hx hxper hvper hR ?_ hv.contDiffAt
  rw [hy]
  refine ContDiffAt.comp w ?_ (contDiff_realChart (by fun_prop)).contDiffAt
  rwa [hw_def, realChart_add_mul_realChart_sub_div ha]

/-- **Near the moved centre of the output end the pre-glued map is `u`.** The centre of the output
end is not a puncture: approaching it, the longitudinal coordinate of the output end tends to
`-∞`. So for `R ≥ 1` the pre-glued map at the output end moved by `w ↦ c + a w` agrees with `u`
near the moved centre `c`. -/
theorem preglueAffineEnd_inf_eventuallyEq (ha : a ≠ 0) (hR : 1 ≤ R) :
    preglueAffineEnd c a inf x u v R =ᶠ[𝓝 (Complex.equivRealProdCLM c)] u := by
  have hA : Continuous (realChart fun w ↦ (w - c) / a) :=
    (contDiff_realChart (n := 0) (by fun_prop)).continuous
  have h0 : realChart (fun w ↦ (w - c) / a) (Complex.equivRealProdCLM c) = 0 := by
    rw [TauCeti.Complex.realChart_equivRealProdCLM, sub_self, zero_div, map_zero]
  -- Near the moved centre, `A⁻¹ z` lies in the disc `‖w‖ < 2`, on which the longitudinal
  -- coordinate of the output end is at most `0`.
  have hnhds : {w : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm w‖ < 2} ∈
      𝓝 (realChart (fun w ↦ (w - c) / a) (Complex.equivRealProdCLM c)) := by
    rw [h0]
    exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [hA.continuousAt.preimage_mem_nhds hnhds] with z hz
  refine preglueAffineEnd_of_le ha ?_
  by_cases hz0 : Complex.equivRealProdCLM.symm (realChart (fun w ↦ (w - c) / a) z) = 0
  · rw [fst_positiveEndCoord, hz0, ← endCenter_inf, re_endCoord_endCenter, mul_zero]
    linarith
  · refine (not_lt.1 fun hlt ↦ ?_).trans (by linarith : (0 : ℝ) ≤ R - 1)
    have h2 := (lt_fst_positiveEndCoord_inf_iff hz0).1 hlt
    rw [mul_zero, Real.exp_zero, mul_one] at h2
    exact absurd hz (not_lt.2 h2.le)

/-- For `R ≥ 1`, the pre-glued map at the output end moved by `w ↦ c + a w` only depends on the
germ of `u`, at every point, including the moved centre `c`. -/
theorem preglueAffineEnd_inf_eventuallyEq_of_eventuallyEq (ha : a ≠ 0) (hR : 1 ≤ R)
    {u' : ℝ × ℝ → V} (h : u =ᶠ[𝓝 z] u') :
    preglueAffineEnd c a inf x u v R =ᶠ[𝓝 z] preglueAffineEnd c a inf x u' v R := by
  by_cases hzc : Complex.equivRealProdCLM.symm z = c + a * inf.endCenter
  · rw [endCenter_inf, mul_zero, add_zero] at hzc
    have hz' : z = Complex.equivRealProdCLM c := by
      rw [← hzc, ContinuousLinearEquiv.apply_symm_apply]
    subst hz'
    exact (preglueAffineEnd_inf_eventuallyEq ha hR).trans
      (h.trans (preglueAffineEnd_inf_eventuallyEq ha hR).symm)
  · exact preglueAffineEnd_eventuallyEq_of_eventuallyEq ha hzc h

/-- **Below the neck the pre-glued map at the output end is `u`.** Near a point whose longitudinal
coordinate on the output end is less than `R - 1`, for `R ≥ 1`, the pre-glued map at the output
end agrees with `u`; this includes `0`, where the coordinate is not continuous. -/
theorem preglueEnd_inf_eventuallyEq_of_lt (hR : 1 ≤ R) (hz : (positiveEndCoord inf z).1 < R - 1) :
    preglueEnd inf x u v R =ᶠ[𝓝 z] u := by
  by_cases hz0 : Complex.equivRealProdCLM.symm z = 0
  · have hz' : z = Complex.equivRealProdCLM 0 := by
      rw [← hz0, ContinuousLinearEquiv.apply_symm_apply]
    rw [hz', ← preglueAffineEnd_zero_one]
    exact preglueAffineEnd_inf_eventuallyEq one_ne_zero hR
  · exact preglueEnd_eventuallyEq_of_lt (by rwa [endCenter_inf]) hz

/-- **The pre-glued map at a moved end is smooth.** If `u` is `Cⁿ` on an open set `U` avoiding the
moved centre `c + a e_q` of the end `q`, the loop `x` and the map `v` are `Cⁿ` and of period one in
`t`, and `R ≥ 1`, the pre-glued map at the end `q` moved by `w ↦ c + a w` is `Cⁿ` on `U`. -/
theorem contDiffOn_preglueAffineEnd {n : ℕ∞} (ha : a ≠ 0) (hx : ContDiff ℝ n x)
    (hxper : Periodic x 1) (hv : ContDiff ℝ n v) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hR : 1 ≤ R) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : ∀ z ∈ U, Complex.equivRealProdCLM.symm z ≠ c + a * q.endCenter)
    (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ n (preglueAffineEnd c a q x u v R) U := fun z hz ↦
  (contDiffAt_preglueAffineEnd ha hx hxper hv hvper hR (hUc z hz)
    (hu.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt

/-- **The pre-glued map at a moved output end is smooth.** If `u` is `Cⁿ` on an open set `U`, the
loop `x` and the map `v` are `Cⁿ` and of period one in `t`, and `R ≥ 1`, the pre-glued map at the
output end moved by `w ↦ c + a w` is `Cⁿ` on `U`, including at the moved centre `c` when it lies in
`U`. -/
theorem contDiffOn_preglueAffineEnd_inf {n : ℕ∞} (ha : a ≠ 0) (hx : ContDiff ℝ n x)
    (hxper : Periodic x 1) (hv : ContDiff ℝ n v) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hR : 1 ≤ R) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ n (preglueAffineEnd c a inf x u v R) U := fun z hz ↦ by
  have huz := hu.contDiffAt (hU.mem_nhds hz)
  by_cases hzc : Complex.equivRealProdCLM.symm z = c + a * inf.endCenter
  · rw [endCenter_inf, mul_zero, add_zero] at hzc
    have hz' : z = Complex.equivRealProdCLM c := by
      rw [← hzc, ContinuousLinearEquiv.apply_symm_apply]
    subst hz'
    exact (huz.congr_of_eventuallyEq (preglueAffineEnd_inf_eventuallyEq ha hR)).contDiffWithinAt
  · exact (contDiffAt_preglueAffineEnd ha hx hxper hv hvper hR hzc huz).contDiffWithinAt

/-- **The pair of pants pre-glued at its output end is smooth.** If `u` is `Cⁿ` on an open set
`U`, the loop `x` and the map `v` are `Cⁿ` and of period one in `t`, and `R ≥ 1`, the pre-glued map
`preglueEnd ∞ x u v R` is `Cⁿ` on `U`, including at `0` when it lies in `U`. -/
theorem contDiffOn_preglueEnd_inf {n : ℕ∞} (hx : ContDiff ℝ n x) (hxper : Periodic x 1)
    (hv : ContDiff ℝ n v) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ n (preglueEnd inf x u v R) U := by
  rw [← preglueAffineEnd_zero_one]
  exact contDiffOn_preglueAffineEnd_inf one_ne_zero hx hxper hv hvper hR hU hu

/-- **Far out on a moved end the pre-glued map is locally the translated cylinder.** If the loop
`x` and the map `v` have period one in `t` and `R ≥ 0`, then near a point `ζ` with `ζ.1 > R + 1`
the pre-glued map at the end `q` moved by `A(w) = c + a w`, read in the moved end chart `A ∘ φ'_q`,
is `y ↦ v(y - (2R, 0))`. -/
theorem preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart_eventuallyEq (ha : a ≠ 0)
    (hx : Periodic x 1) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {ζ : ℝ × ℝ}
    (hζ : R + 1 < ζ.1) :
    preglueAffineEnd c a q x u v R ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q =ᶠ[𝓝 ζ]
      fun y ↦ v (y - (2 * R, 0)) := by
  rw [preglueAffineEnd_eq_preglueEndChart]
  exact preglueEndChart_comp_chart_eventuallyEq
    (isEndChart_realChart_add_mul_comp_positiveEndChart q ha) hx hv hR hζ

/-- **The loops of the pre-glued map on the moved end.** If the loops of `v` converge uniformly to
`y` as `s → ∞`, with `v` and the loop `x` of period one in `t`, then for `R ≥ 0` the loops of the
pre-glued map at the end `q` moved by `A(w) = c + a w`, read in the moved end chart `A ∘ φ'_q`,
converge uniformly to `y`: beyond the height `R + 1` they are the loops of `v` at `s - 2R`. -/
theorem tendstoUniformlyOn_preglueAffineEnd_realChart_add_mul_positiveEndChart (ha : a ≠ 0)
    (hx : Periodic x 1) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {y : ℝ → V}
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1)) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun s t ↦ preglueAffineEnd c a q x u v R
      (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t)))) y atTop (Icc 0 1) := by
  refine (tendstoUniformlyOn_map_iff.1 ((map_sub_atTop_eq (2 * R)).symm ▸ hvy)).congr ?_
  filter_upwards [eventually_ge_atTop (R + 1)] with s hs t _
  exact (preglueAffineEnd_realChart_add_mul_positiveEndChart_of_add_one_le ha hx hv hR hs t).symm

/-- **The slice defects of the pre-glued map on the moved end.** If the slice defects of `v` for a
family `X` of vector fields tend uniformly to zero as `s → ∞`, with `v` and the loop `x` of period
one in `t`, then for `R ≥ 0` so do those of the pre-glued map at the end `q` moved by
`A(w) = c + a w`, read in the moved end chart `A ∘ φ'_q`. -/
theorem tendstoUniformlyOn_sliceDefect_preglueAffineEnd_realChart_add_mul_positiveEndChart
    (ha : a ≠ 0) (hx : Periodic x 1) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (X : ℝ → V → V)
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect X v (s, t)) 0 atTop (Icc 0 1)) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun s t ↦ sliceDefect X
      (preglueAffineEnd c a q x u v R ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) (s, t))
      0 atTop (Icc 0 1) := by
  refine (tendstoUniformlyOn_map_iff.1 ((map_sub_atTop_eq (2 * R)).symm ▸ hδv)).congr ?_
  filter_upwards [eventually_gt_atTop (R + 1)] with s hs t _
  have heq := preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart_eventuallyEq
    (c := c) (q := q) (u := u) ha hx hv hR (ζ := (s, t)) hs
  simp only [heq.sliceDefect_eq, sliceDefect_comp_sub_fst, Prod.mk_sub_mk, sub_zero]

end Floer

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V]

/-- **The pre-gluing error at a moved end.** Let `A(w) = c + a w`, `a ≠ 0`, and let the datum
`w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T₀` on the end `q`, for a one-periodic `C²` Hamiltonian
`H_q`. Let `u` be differentiable and solve the Floer equation `(du - X_K)^{0,1} = 0` at the points
of the moved end chart `A ∘ φ'_q` beyond `T₀`, for an almost complex structure `J(z, y)` which is
`J_q(t, y)` there, with `J_q` continuous. Let `x` be a one-periodic orbit of the end Hamiltonian
`H'_q` of the positive end, and `v` a Floer cylinder for `J_q`, `H'_q`, of period one in `t`. If
`u ∘ A ∘ φ'_q` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as
`s → -∞`, then for every large `R` the Floer operator of the pre-glued map at the moved end, read
in the moved end chart, is at most `C' e^{-κR}` on `(T₀, ∞) × [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer
    (ω : SymplecticForm V) {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {x : ℝ → V} {u v : ℝ × ℝ → V}
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {C κ T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    (hJq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Jq ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap))
    (hu : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 →
      DifferentiableAt ℝ u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)))
    (hfloer : ∀ ζ : ℝ × ℝ, T₀ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))
        (u (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) : ℝ × ℝ →ₗ[ℝ] V))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxper : Periodic x 1) (hκ : 0 < κ)
    (hu' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) - x t‖ ≤
        C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) (s, t) -
        (snd ℝ ℝ ℝ).smulRight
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
        (preglueAffineEnd c a q x u v R ∘ realChart (fun w ↦ c + a * w) ∘ positiveEndChart q) z‖ ≤
          C' * Real.exp (-(κ * R)) := by
  have hHd (t : ℝ) : Differentiable ℝ (H q t) :=
    (hHs.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  have hA : Differentiable ℝ ((realChart fun w ↦ c + a * w) ∘ positiveEndChart q) :=
    (contDiff_realChart (n := 1) (by fun_prop)).differentiable one_ne_zero |>.comp
      ((contDiff_positiveEndChart q 1).differentiable one_ne_zero)
  simp only [preglueAffineEnd_eq_preglueEndChart]
  refine ω.exists_eventually_norm_floerOperator_preglueEndChart_comp_le
    (isEndChart_realChart_add_mul_comp_positiveEndChart q ha)
    (J := fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)
    (contDiff_uncurry_positiveEndHamiltonian hHs) hJc hx hxper hκ
    ((eventually_gt_atTop T₀).mono fun s hs t _ ↦ (hu (s, t) hs).comp (s, t) (hA (s, t))) hu' hdu
    (fun ζ hζ ↦ ?_) hvd hv hdv hvper hvF
  -- The Floer equation of `u` reads, in the moved end chart, as the cylinder equation.
  exact floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero ω ha hKH hH hHd
    hζ.1.le (hJq ζ hζ.1.le) (hu ζ hζ.1) (hfloer ζ hζ.1)

/-- **Far out on a moved end the pre-glued map solves the Floer equation.** Let `A(w) = c + a w`,
`a ≠ 0`, and let the datum `w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T₀` on the end `q`, for a
period-one Hamiltonian `H_q` differentiable in the target point. Let the loop `x` and the map `v`
have period one in `t`, with `v` a Floer cylinder for `J_q(t)` and the end Hamiltonian `H'_q(t)`
of the positive end, and let `R ≥ 0`. At the image under the moved end chart `A ∘ φ'_q` of a point
`ζ` with `ζ.1 ≥ T₀` and `ζ.1 > R + 1`, where the almost complex structure is `J_q(ζ.2)` and the
pre-glued map `w_R = preglueAffineEnd c a q x u v R` is differentiable, `w_R` solves the Floer
equation `(dw_R - X_K)^{0,1} = 0`: there it is the translate `v(s - 2R, t)` read in the chart. -/
theorem isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart
    (ω : SymplecticForm V) {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {q : Puncture}
    {c a : ℂ} (ha : a ≠ 0) {T₀ : ℝ}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, Differentiable ℝ (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {x : ℝ → V} (hx : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {R : ℝ} (hR : 0 ≤ R) {ζ : ℝ × ℝ} (hT₀ : T₀ ≤ ζ.1) (hζ : R + 1 < ζ.1)
    (hJq : J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) = Jq ζ.2)
    (hw : DifferentiableAt ℝ (preglueAffineEnd c a q x u v R)
      (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))
        (preglueAffineEnd c a q x u v R (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ))))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c a q x u v R)
        (realChart (fun w ↦ c + a * w) (positiveEndChart q ζ)) : ℝ × ℝ →ₗ[ℝ] V) := by
  refine (ω.floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero_iff ha hKH hH hHd
    hT₀ hJq hw).1 ?_
  -- Near `ζ`, the pre-glued map read in the moved end chart is the translate of `v`.
  rw [ω.floerOperator_congr_of_eventuallyEq _ _ _
    (preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart_eventuallyEq ha hx hvp hR hζ),
    floerOperator_comp_sub ω (fun t y ↦ (Jq t y).toLinearMap.toContinuousLinearMap)]
  exact hvF _

end SymplecticForm

end TauCeti
