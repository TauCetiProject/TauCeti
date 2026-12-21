/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence.BandChart

/-!
# Near a broken PSS plane, the orthonormal jets of `w_k - w_{R_k}` tend to zero

Let `u` be a map of the PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose end, read in the
end lift `φ(s, t) = exp (2π (s + i t))` of the positive plane, converges to a loop `x`, and let `v`
be a map of the cylinder converging to `x` as `s → -∞` and to a loop `x₊` as `s → ∞`, all
exponentially in `C¹`. Their pre-glued plane with gluing parameter `R` is
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`: it is `u` up to the height `R - 1` of the end
and `v(s - 2R, t)` beyond the height `R + 1`, read in `φ`. The gluing theorem for PSS planes
describes the solutions of the Floer equation within an `R`-independent distance of `w_R` in
`W^{1,p}(ℂ)`, the Sobolev space of the metric `ρ |dw|²` for the cylindrical weight
`ρ(w) = (1 + |w|²)⁻¹`, normed by the `Lᵖ(ℂ, ρ ds dt)` norm of the orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)`, as glued solutions. So Floer planes `w_k` for which the
orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ(ℂ, ρ ds dt)` are eventually glued solutions
(`TauCeti.Floer.PSSPlane.`
`exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueEnd`).
To apply this to a sequence of planes converging to the broken configuration, one needs an a
priori estimate placing them within that distance of `w_R` for suitable `R`. This file proves the
analytic core of that estimate, the counterpart for PSS planes of
`TauCeti.Floer.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd` for pairs of
pants.

Let `w_k` be `C¹` maps of the plane and `R_k → ∞` gluing parameters such that `w_k → u` in `C¹`
locally uniformly, the translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly,
and, with constants independent of `k`, `w_k` read in `φ` is exponentially close to the stationary
cylinders over `x` on the neck and over `x₊` beyond it. Then for `1 ≤ p < ∞` the orthonormal jets
of `w_k - w_{R_k}` eventually lie in `Lᵖ(ℂ, ρ ds dt)`, and their `Lᵖ` norms tend to zero
(`TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`).

The proof splits the plane into the disc `|w| ≤ e^{2π}` and the part of the end beyond the
height `1`, which together cover it
(`TauCeti.Floer.PSSPlane.eLpNorm_le_indicator_disc_add_indicator_end`).

* **The disc.** On the disc the pre-glued plane is `u` once `R_k > 2`, the convergence `w_k → u`
  is uniform in `C¹`, the weight `ρ` is bounded below and the area is finite, so the `Lᵖ` norms over
  the disc tend to zero.
* **The end.** Read in `φ`, the pre-glued plane is the pre-glued cylinder
  `TauCeti.Floer.preglue x (u ∘ φ) v R_k` translated by `R_k`
  (`TauCeti.Floer.PSSPlane.preglueEnd_comp_realChart`), and the conformal factor `r √ρ` of the end
  lift as a band chart (`TauCeti.Floer.PSSPlane.endLiftBandChart`) lies between `1` and `2π`. So
  beyond the height `1` the orthonormal jets tend to zero as on the glued end of any conformal band
  chart (`TauCeti.ConformalBandChart.`
  `tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_chart_eq_preglue`): their `Lᵖ(ℂ)` norms are
  bounded by the `Lᵖ` norms on the strip of the jets read in `φ`, which tend to zero by the estimate
  along a broken end (`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub_preglue`).

The exponential bounds are assumed here; for Floer planes they are the decay estimates of
half-cylinders of small energy near a nondegenerate orbit. The target is a normed space `V`.

## Main results

* `TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`:
  the orthonormal jets of `w_k - w_{R_k}` eventually lie in `Lᵖ(ℂ, ρ ds dt)`, and their norms tend
  to zero.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Topology Function ContinuousLinearMap MeasureTheory Real
open TauCeti.Complex (realChart contDiff_realChart)
open TauCeti.StripSobolev (jet stripMeasure)
open TauCeti.ConformalSobolev (orthonormalJet orthonormalJet_apply areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The disc and the end -/

/-- **On the disc, the orthonormal jets of `w_k - w_{R_k}` tend to zero.** If `w_k → u` in `C¹`
locally uniformly on the plane and `R_k → ∞`, then on the disc `|w| ≤ e^{2π T₀}`, `T₀ ≥ 0`, the
pre-glued plane is eventually `u`, and the `Lᵖ(ℂ, ρ ds dt)` norms of the orthonormal jets of
`w_k - w_{R_k}` over that disc tend to zero. -/
private theorem tendsto_eLpNorm_indicator_disc_orthonormalJet {ι : Type*} {l : Filter ι}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (p : ℝ≥0∞) (hR : Tendsto R l atTop) (hu : ContDiff ℝ 1 u) (hw : ∀ k, ContDiff ℝ 1 (w k))
    (hm : ∀ᶠ k in l, AEStronglyMeasurable
      (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k)))
      (areaMeasure univ cylindricalWeight))
    (hwu : TendstoLocallyUniformly w u l)
    (hdwu : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l) :
    Tendsto (fun k ↦ eLpNorm
      ({z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ exp (2 * π * T₀)}.indicator
        (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k)))) p
      (areaMeasure univ cylindricalWeight)) l (𝓝 0) := by
  refine isWeight_cylindricalWeight.tendsto_eLpNorm_indicator_orthonormalJet_sub
    (isCompact_setOf_norm_equivRealProdCLM_symm_le _) (subset_univ _) p hu.contDiffOn
    (fun k ↦ (hw k).contDiffOn) hm (tendstoLocallyUniformlyOn_univ.2 hwu)
    (tendstoLocallyUniformlyOn_univ.2 hdwu) ?_
  -- On the disc, every height is at most `T₀ < R_k - 1`, so the pre-glued plane is `u`.
  filter_upwards [hR.eventually (eventually_gt_atTop (T₀ + 1))] with k hRk z hz
  exact preglueEnd_eventuallyEq_of_lt
    ((re_endCoord_positive_le_of_norm_le hT₀ hz).trans_lt (by linarith))

/-! ### The orthonormal jets near a broken plane -/

/-- **Near a broken PSS plane, the orthonormal jets of `w_k - w_{R_k}` tend to zero in
`Lᵖ(ℂ, ρ ds dt)`.** Let `u` be a `C¹` map of the plane converging exponentially in `C¹` along its
end, read in the end lift `φ` of the positive plane, to a loop `x` of period one. Let `v` be a
`C¹` cylinder of period one in `t`, converging exponentially to `x` as `s → -∞` and to a loop `x₊`
as `s → ∞`. Let `w_k` be `C¹` maps of the plane and `R_k → ∞` gluing parameters such that

* **the levels converge**: `w_k → u` in `C¹` locally uniformly on the plane, and read in `φ`, the
  translates `w_k(φ(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly;
* **the neck is exponentially thin**: read in `φ`, `w_k` is within `C e^{-κ (R_k - |s - R_k|)}` of
  the stationary cylinder over `x` for `|s - R_k| ≤ R_k - T₁`;
* **the end is exponentially thin**: read in `φ`, `w_k` is within `C e^{-κ (s - 2R_k)}` of the
  stationary cylinder over `x₊` for `s ≥ 2R_k + T₁`,

all in `C¹` and with constants independent of `k`. Then for `1 ≤ p < ∞` the orthonormal jets of
`w_k - w_{R_k}`, for the pre-glued planes `w_{R_k} = preglueEnd x u v R_k`, eventually lie in
`Lᵖ(ℂ, ρ ds dt)` for the cylindrical weight `ρ` of the plane, and their `Lᵖ` norms tend to zero.
All bounds are only required for `t ∈ [0, 1]`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd {ι : Type*}
    {l : Filter ι} {x xp : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    {C κ T₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hκ : 0 < κ) (hR : Tendsto R l atTop)
    (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hw : ∀ k, ContDiff ℝ 1 (w k))
    (hwu : TendstoLocallyUniformly w u l)
    (hdwu : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (z + (2 * R k, 0)))
      (fderiv ℝ v) l)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (κ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * s)))
    (hwx : ∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - T₁ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
        ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv x t)‖ ≤ C * exp (-(κ * (R k - |s - R k|))))
    (hwxp : ∀ᶠ k in l, ∀ s, 2 * R k + T₁ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - xp t‖ +
        ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (deriv xp t)‖ ≤ C * exp (-(κ * (s - 2 * R k)))) :
    (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k))) p
        (areaMeasure univ cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k))) p
        (areaMeasure univ cylindricalWeight)) l (𝓝 0) := by
  set μ := areaMeasure univ cylindricalWeight
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set F : ι → ℝ × ℝ → V × V × V :=
    fun k ↦ orthonormalJet cylindricalWeight (w k - preglueEnd x u v (R k))
  -- Once `R_k ≥ 1`, the differences are `C¹`, so their orthonormal jets are measurable.
  have hfc : ∀ᶠ k in l, ContDiff ℝ 1 (w k - preglueEnd x u v (R k)) :=
    (hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦
      (hw k).sub (contDiff_preglueEnd hx hxp hu hv hvp hk)
  have hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) μ := hfc.mono fun k hk ↦
    ((ConformalSobolev.continuousOn_orthonormalJet isWeight_cylindricalWeight
      hk.contDiffOn).aestronglyMeasurable MeasurableSet.univ).mono_ac
      ConformalSobolev.areaMeasure_absolutelyContinuous
  -- On the end the `Lᵖ(ℂ)` norms tend to zero: read in the end lift as a band chart, the
  -- pre-glued plane is the translated pre-glued cylinder, and the conformal factor lies between
  -- `1` and `2π`.
  have hΦ := endLiftBandChart_chart
  have hend : Tendsto (fun k ↦
      eLpNorm ({z : ℝ × ℝ | 1 < (endLiftCoord z).1}.indicator (F k)) p μ) l (𝓝 0) :=
    ConformalBandChart.tendsto_eLpNorm_indicator_orthonormalJet_sub_of_comp_chart_eq_preglue
      endLiftBandChart isWeight_cylindricalWeight hp
      (measurableSet_lt measurable_const measurable_endLiftCoord.fst) zero_le_one
      (fun ζ ↦ by
        rw [mem_ofPred_eq, hΦ, endLiftCoord_apply, re_endCoord_realChart_cylindricalEndLift])
      (fun _ _ ↦ mem_univ _)
      (fun ζ hζ ↦ ⟨one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight
        (zero_le_one.trans hζ.le),
        endLiftBandChart_scale_mul_sqrt_cylindricalWeight_le_two_mul_pi ζ⟩)
      hκ hR (hx.differentiable one_ne_zero) hu.contDiffOn (hv.differentiable one_ne_zero)
      (fun k ↦ (hw k).contDiffOn) (hfc.mono fun k hk ↦ hk.contDiffOn)
      ((hR.eventually (eventually_ge_atTop 1)).mono fun k hk ↦ by
        rw [hΦ]; exact preglueEnd_comp_realChart hxp hvp hk)
      (tendstoLocallyUniformlyOn_univ.2 hwu) (tendstoLocallyUniformlyOn_univ.2 hdwu)
      (by rwa [hΦ]) (by rwa [hΦ]) (by rwa [hΦ]) hvx hvxp (by rwa [hΦ]) (by rwa [hΦ])
  -- On the disc they tend to zero by uniform convergence; the disc and the end cover the plane.
  have hsum : Tendsto (fun k ↦ eLpNorm
      ({z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ exp (2 * π * 1)}.indicator (F k)) p μ +
        eLpNorm ({z : ℝ × ℝ | 1 < (endLiftCoord z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    simpa using (tendsto_eLpNorm_indicator_disc_orthonormalJet zero_le_one p hR hu hw hFm hwu
      hdwu).add hend
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ bot_le)
      (.of_forall fun k ↦ eLpNorm_le_indicator_disc_add_indicator_end (F k) 1)
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

end TauCeti.Floer.PSSPlane
