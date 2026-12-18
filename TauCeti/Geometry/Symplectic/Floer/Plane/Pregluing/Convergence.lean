/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Convergence
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Complex.EquivRealProd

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
height `1`, which together cover it.

* **The disc.** On the disc the pre-glued plane is `u` once `R_k > 2`, the convergence `w_k → u`
  is uniform in `C¹`, the weight `ρ` is bounded below and the area is finite, so the `Lᵖ` norms over
  the disc tend to zero.
* **The end.** Beyond the height `1`, the `Lᵖ(ℂ)` norm of an orthonormal jet is bounded by the
  `Lᵖ` norm on the strip of the jet read in `φ`
  (`TauCeti.Floer.PSSPlane.eLpNorm_indicator_orthonormalJet_le`). Read in `φ`, the pre-glued plane
  is the pre-glued cylinder `TauCeti.Floer.preglue x (u ∘ φ) v R_k` translated by `R_k`
  (`TauCeti.Floer.PSSPlane.preglueEnd_comp_realChart`), and the jets of the differences beyond the
  height `1` tend to zero in `Lᵖ` of the strip by the estimate along a broken end
  (`TauCeti.Floer.tendsto_eLpNorm_indicator_jet_sub_preglue`), with `C¹` convergence on the
  windows of the end from the convergence on the plane
  (`TauCeti.eventually_forall_norm_comp_sub_add_norm_fderiv_comp_sub_le`).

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

/-- Off the disc `|w| ≤ e^{2π T}`, a point of the plane lies beyond the height `T` of the end. -/
private theorem lt_fst_endLiftCoord_of_notMem {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∉ {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ exp (2 * π * T)}) :
    T < (endLiftCoord z).1 := by
  have hlt : exp (2 * π * T) < ‖Complex.equivRealProdCLM.symm z‖ := not_le.1 hz
  rw [endLiftCoord_apply, re_endCoord_positive, lt_div_iff₀ two_pi_pos,
    lt_log_iff_exp_lt ((exp_pos _).trans hlt), mul_comm]
  exact hlt

/-- **The disc and the end cover the plane**: for `1 ≤ p`, the `Lᵖ(ℂ, ρ ds dt)` norm of a function
`F` is at most the sum of its norms on the disc `|w| ≤ e^{2π T}` and beyond the height `T` of the
end. -/
private theorem eLpNorm_le_indicator_add_indicator {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ → E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : ℝ)
    (hF : AEStronglyMeasurable F (areaMeasure univ cylindricalWeight)) :
    eLpNorm F p (areaMeasure univ cylindricalWeight) ≤
      eLpNorm ({z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ exp (2 * π * T)}.indicator F) p
          (areaMeasure univ cylindricalWeight) +
        eLpNorm ({z : ℝ × ℝ | T < (endLiftCoord z).1}.indicator F) p
          (areaMeasure univ cylindricalWeight) := by
  set K := {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ exp (2 * π * T)}
  set D := {z : ℝ × ℝ | T < (endLiftCoord z).1}
  have hcover : ∀ z, ‖F z‖ ≤ ‖K.indicator F z‖ + ‖D.indicator F z‖ := fun z ↦ by
    by_cases hzK : z ∈ K
    · rw [indicator_of_mem hzK]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [indicator_of_mem (show z ∈ D from lt_fst_endLiftCoord_of_notMem hzK)]
      exact le_add_of_nonneg_left (norm_nonneg _)
  refine (eLpNorm_mono_ae_real hF (.of_forall hcover)).trans ?_
  refine (eLpNorm_add_le (f := fun z ↦ ‖K.indicator F z‖) (g := fun z ↦ ‖D.indicator F z‖)
    Fact.out).trans ?_
  have hKm : MeasurableSet K :=
    (isCompact_setOf_norm_equivRealProdCLM_symm_le _).isClosed.measurableSet
  have hDm : MeasurableSet D := measurableSet_lt measurable_const measurable_endLiftCoord.fst
  exact add_le_add (eLpNorm_norm _ (hF.indicator hKm)).le (eLpNorm_norm _ (hF.indicator hDm)).le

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

/-- **On the end, the jets of `w_k - w_{R_k}` beyond the height `1` tend to zero in `Lᵖ` of the
strip**, read in the end lift `φ`, under the hypotheses of
`TauCeti.Floer.PSSPlane.eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueEnd`: read
in `φ`, the pre-glued plane is the pre-glued cylinder of `u ∘ φ` and `v` translated by `R_k`. -/
private theorem tendsto_eLpNorm_indicator_jet_comp_realChart {ι : Type*} {l : Filter ι}
    {x xp : ℝ → V} {u v : ℝ × ℝ → V} {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {C κ T₁ : ℝ}
    (p : ℝ≥0∞) (hp : p ≠ 0) (hκ : 0 < κ) (hR : Tendsto R l atTop) (hx : ContDiff ℝ 1 x)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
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
    Tendsto (fun k ↦ eLpNorm ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueEnd x u v (R k)) ∘ realChart positive.cylindricalEndLift))) p
        stripMeasure) l (𝓝 0) := by
  set φ := realChart positive.cylindricalEndLift
  have hφ : ContDiff ℝ 1 φ := contDiff_realChart positive.contDiff_cylindricalEndLift
  have hR1 : ∀ᶠ k in l, 1 ≤ R k := hR.eventually (eventually_ge_atTop 1)
  -- Read in the end lift, the differences are `w_k ∘ φ` minus the translated pre-glued cylinders.
  have he : ∀ᶠ k in l, (w k - preglueEnd x u v (R k)) ∘ φ =
      (w k ∘ φ) - fun z ↦ preglue x (u ∘ φ) v (R k) (z - (R k, 0)) :=
    hR1.mono fun k hk ↦ by
      funext ζ
      simp only [comp_apply, Pi.sub_apply]
      exact congrArg _ (congrFun (preglueEnd_comp_realChart hxp hvp hk) ζ)
  have hfφ : ∀ᶠ k in l, AEStronglyMeasurable ({ζ : ℝ × ℝ | 1 < ζ.1}.indicator
      (jet ((w k - preglueEnd x u v (R k)) ∘ φ))) stripMeasure :=
    hR1.mono fun k hk ↦ StripSobolev.aestronglyMeasurable_indicator_jet
      (isOpen_lt continuous_const continuous_fst)
      (((hw k).sub (contDiff_preglueEnd hx hxp hu hv hvp hk)).comp hφ).contDiffOn
  -- On the windows of the end, `w_k ∘ φ → u ∘ φ` in `C¹` by the convergence on the plane.
  have hWU (T : ℝ) (ε : ℝ) (hε : 0 < ε) :=
    eventually_forall_norm_comp_sub_add_norm_fderiv_comp_sub_le isOpen_univ
      (fun k ↦ (hw k).contDiffOn) hu.contDiffOn hφ (tendstoLocallyUniformlyOn_univ.2 hwu)
      (tendstoLocallyUniformlyOn_univ.2 hdwu)
      ((isCompact_Icc (a := (1 : ℝ)) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      (mapsTo_univ _ _) hε
  refine (tendsto_eLpNorm_indicator_jet_sub_preglue p hp hκ zero_le_one hR
    (hx.differentiable one_ne_zero) (fun ζ _ ↦ (hu.comp hφ).differentiable one_ne_zero ζ)
    (hv.differentiable one_ne_zero) (fun k ζ _ ↦ ((hw k).comp hφ).differentiable one_ne_zero ζ)
    (hfφ.congr (he.mono fun k hk ↦ by rw [hk])) hWU hwv hdwv hux hvx hvxp hwx hwxp).congr'
    (he.mono fun k hk ↦ by simp only [hk])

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
  -- On the end the `Lᵖ(ℂ)` norms tend to zero, by the transfer along the end lift.
  have hend : Tendsto (fun k ↦
      eLpNorm ({z : ℝ × ℝ | 1 < (endLiftCoord z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    have hc := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_indicator_jet_comp_realChart p hp₀ hκ hR
      hx hxp hu hv hvp hw hwu hdwu hwv hdwv hux hvx hvxp hwx hwxp)
      (Or.inr (ENNReal.ofReal_ne_top (r := 2 * π * (2 * π + 2))))
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hfc, hFm] with k hk hkm
    exact eLpNorm_indicator_orthonormalJet_le hp zero_le_one hkm fun ζ _ ↦
      hk.differentiable one_ne_zero _
  -- On the disc they tend to zero by uniform convergence; the disc and the end cover the plane.
  have hsum : Tendsto (fun k ↦ eLpNorm
      ({z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ exp (2 * π * 1)}.indicator (F k)) p μ +
        eLpNorm ({z : ℝ × ℝ | 1 < (endLiftCoord z).1}.indicator (F k)) p μ) l (𝓝 0) := by
    simpa using (tendsto_eLpNorm_indicator_disc_orthonormalJet zero_le_one p hR hu hw hFm hwu
      hdwu).add hend
  have htend : Tendsto (fun k ↦ eLpNorm (F k) p μ) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ ↦ bot_le) (hFm.mono fun k hkm ↦ eLpNorm_le_indicator_add_indicator 1 hkm)
  refine ⟨?_, htend⟩
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact (memLp_iff_eLpNorm_of_ne_zero hp₀).2 (hk.trans ENNReal.one_lt_top)

end TauCeti.Floer.PSSPlane
