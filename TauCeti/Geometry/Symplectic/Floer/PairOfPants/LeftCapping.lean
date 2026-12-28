/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Analysis.Complex.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# Capping the input at `0` along the input-exchange family

The unit of the pair-of-pants product is the count of negative PSS planes, and it is a unit on
either side: gluing a negative plane into the input at `1` or into the input at `0` of the pair of
pants `ℂ ∖ {0, 1}` gives a cylinder, whose counts compare with continuation maps. The capping
family at `1` is a datum on the standard cylinder in the end coordinates of the remaining input `0`
(`TauCeti.Floer.cappedCylinderComponent`), because the output end at `∞` is centred at `0` too,
so the two end coordinates differ by a translation. Capping the input at `0` instead leaves
`ℂ ∖ {1}`, whose remaining input end is centred at `1` while the output end is still centred at
`0`, and the two end coordinates differ by more than a translation.

This file joins the capping family at `0` to a Floer cylinder by moving the output end. For
`c ∈ ℝ`, the datum `TauCeti.Floer.cappedExchangePerturbation H L c` plumbs the negative plane with
Hamiltonian `H_0` into the end at `0` of the input-exchange family
`TauCeti.Floer.exchangePerturbation H c`, whose output end has the end lift `z ↦ c + φ_∞(z)`.
Since the translated output datum vanishes near the inputs, this is the capping datum at `0` plus
the output datum translated by `c`. For `0 ≤ c ≤ 1`:

* near the capped puncture `0` it is the capping datum at `0`
  (`TauCeti.Floer.cappedExchangePerturbation_of_lt_re_endCoord`), and it vanishes on the image of
  the pole disc of the plane (`TauCeti.Floer.cappedExchangePerturbation_eq_zero`); elsewhere it is
  the input-exchange datum (`TauCeti.Floer.cappedExchangePerturbation_of_re_endCoord_le`). For
  `L > 2` and `R ≥ L - 1`, outside the truncation
  `TauCeti.ThricePuncturedSphere.exchangeTruncation c R` the capped datum is the input-exchange
  datum with `H_0` replaced by `0`
  (`TauCeti.Floer.cappedExchangePerturbation_of_notMem_exchangeTruncation`). The
  translated output datum and the capped part have disjoint supports: the datum is the capped part
  near `c` (`TauCeti.Floer.cappedExchangePerturbation_of_norm_sub_le`) and the translated output
  datum away from it (`TauCeti.Floer.cappedExchangePerturbation_of_le_norm_sub`);
* on the end at `0` the first positive end coordinate is the longitudinal coordinate `s`
  (`TauCeti.Floer.fst_positiveEndCoord_zero`), so the parts `s > 0` of the input end at `1` and of
  the output end lie off the disc `‖w‖ < 1/2` (`TauCeti.Floer.half_le_norm_positiveEndChart`), as
  does the part `s ≥ 0` of the output end recentred at `c`, `|c| ≤ 1`
  (`TauCeti.Floer.half_le_norm_positiveEndChart_inf_add`), and so do neighbourhoods of the points
  with `s > 0` of these ends (`TauCeti.Floer.eventually_half_le_norm_positiveEndChart`,
  `TauCeti.Floer.eventually_half_le_norm_positiveEndChart_inf_add`), while the part `s > 1` of the
  end at `0` lies in the disc `‖w‖ < 1/4`
  (`TauCeti.Floer.norm_lt_of_one_lt_fst_positiveEndCoord_zero`). So for `T ≥ 1`, `ℂ ∖ {1}` is
  covered by the truncation `S_T`, the disc `‖w‖ ≤ 1/4` and the bands `s > T` of the input end
  at `1` and of the output end
  (`TauCeti.Floer.subset_preimage_truncation_union_union_image_positiveEndChart`); the part
  `s > 0` of the input end at `1` lies in the disc `|w - 1| < 1/2`
  (`TauCeti.Floer.norm_sub_one_lt_of_pos_fst_positiveEndCoord_one`), the part `s > 0` of the
  output end recentred at `c` lies off the disc `|w - c| ≤ 2`
  (`TauCeti.Floer.two_lt_norm_sub_of_pos_fst_positiveEndCoord_inf_sub`), hence off the point `1`
  for `0 ≤ c ≤ 1` (`TauCeti.Floer.equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one`), and the
  coordinate of that end is bounded above on every compact set
  (`TauCeti.Floer.exists_forall_fst_positiveEndCoord_inf_sub_le`), so a compact subset of `ℂ ∖ {1}`
  lies below some height of the input end and of the recentred output end
  (`TauCeti.Floer.exists_forall_notMem_of_isCompact_capped`);
* off the disc `‖w‖ < 3/2` its member `c` at `w + c` is the pair-of-pants datum at `w`
  (`TauCeti.Floer.cappedExchangePerturbation_add`); in real coordinates, it is the pair-of-pants
  datum on the part `s > 0` of the input end at `1`
  (`TauCeti.Floer.cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one`) and, translated
  by `c`, beyond the height `1` of the output end
  (`TauCeti.Floer.cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord`);
* it is `H_1(t) dt` far out on the input end at `1`
  (`TauCeti.Floer.cappedExchangePerturbation_cylindricalEndLift`) and `H_∞(t) dt` far out on the
  output end recentred at `c`
  (`TauCeti.Floer.cappedExchangePerturbation_add_cylindricalEndLift_inf`). In the end coordinates
  of `S = ℂ ∖ {0, 1}`, with the Hamiltonian of the capped end set to `0`, it is cylindrical with
  data independent of `c` on all three ends: beyond the height `L` of an input end it is
  `H_1(t) dt` on the end at `1` and vanishes on the end at `0`
  (`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm`); beyond the height `2` of
  the input end at `1` it is already `H_1(t) dt`
  (`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm_one`), and beyond the height
  `2` of the output end its translate by `c` is `H_∞(t) dt`
  (`TauCeti.Floer.cappedExchangePerturbation_add_eq_smul_endAngularForm`);
* it is jointly `C^n` in `c`, the point of the capped domain `ℂ ∖ {1}` and the target point
  (`TauCeti.Floer.contMDiffAt_cappedExchangePerturbation`), and so are its components in real
  coordinates (`TauCeti.Floer.contMDiffAt_uncurry_cappedExchangePerturbation_apply`); for `C^n`
  Hamiltonians on a normed space, each member is `C^n` jointly in the point of `ℂ ∖ {1}`, in real
  coordinates, and the target point (`TauCeti.Floer.contDiffAt_uncurry_cappedExchangePerturbation`);
* for a manifold target with a two-form `ω` and `|H_q| ≤ B_q`, its integrated curvature along any
  map is at most `B_0 + (B_0 + B_1 + B_∞)`, uniformly in `c` and in the neck length
  (`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le`);
  the symplectic vector space case is
  `TauCeti.SymplecticForm.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le`.
  Hence the integral of its curvature over any set has absolute value at most
  `B_0 + (B_0 + B_1 + B_∞)`
  (`TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le`);
* for a manifold target with a two-form `ω` and `R ≥ max (L - 1) 2`, its curvature vanishes on
  `ℂ ∖ {1}` outside the truncation `TauCeti.ThricePuncturedSphere.exchangeTruncation c R`
  (`TauCeti.SmoothTwoForm.hamiltonianCurvature_cappedExchangePerturbation_eq_zero`); the
  symplectic vector space case is
  `TauCeti.SymplecticForm.hamiltonianCurvature_cappedExchangePerturbation_eq_zero`.

At `c = 0` it is the capping family at `0`
(`TauCeti.Floer.cappedExchangePerturbation_zero`), which is cylindrical on all three ends: beyond
the height `L` of each end it is `H_1(t) dt`, `H_∞(t) dt` or, on the capped end at `0`, zero
(`TauCeti.Floer.cappedExchangePerturbation_zero_eq_smul_endAngularForm`). At `c = 1` it is the
pullback along the exchange `σ(w) = 1 - w` of the capping family at `1` of the pair of pants with
exchanged inputs (`TauCeti.Floer.cappedExchangePerturbation_one`), since `σ` carries the plumbing
at `0` to the plumbing at `1`. As `σ` carries the end lift of `1` to the end lift of `0`, in the
cylinder coordinates of the end lift `φ_1` the datum at `c = 1` is the capped cylinder datum of the
exchanged Hamiltonians (`TauCeti.Floer.cappedCylinderComponent_exchangeEndData`). It is
therefore `H_1(t) dt` for `s ≥ 2` and `H_∞(t + 1/2) dt` for `s ≤ -3`, like a continuation datum on
the standard cylinder, and the energy identity and action bounds of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Energy` and
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Action` apply to it. For a symplectic
vector space target, the energy identity and the action bounds of every member of the family,
uniform in `c` and in the neck length, are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.LeftCapping`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants and on the input exchange.
-/

public noncomputable section

open Set Real Manifold Function MeasureTheory Filter Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {M : Type*} {H : Puncture → ℝ → M → ℝ} {L c : ℝ}

/-- **The input-exchange family capped at `0`.** For a neck length `L` and `c ∈ ℝ`, the datum
obtained by plumbing the negative plane with Hamiltonian `H 0` into the input end at `0` of the
pair of pants whose output datum is the negative plane datum of `H ∞` translated by `c`, as in the
input-exchange family `TauCeti.Floer.exchangePerturbation`. -/
def cappedExchangePerturbation (H : Puncture → ℝ → M → ℝ) (L c : ℝ) (w : ℂ) (x : M) :
    ℂ →L[ℝ] ℝ :=
  plumbedPerturbation (Pi.single inf (H zero)) (update H inf 0) zero L w x +
    negativePlanePerturbation (H inf) (w - c) x

theorem cappedExchangePerturbation_def (H : Puncture → ℝ → M → ℝ) (L c : ℝ) (w : ℂ) (x : M) :
    cappedExchangePerturbation H L c w x =
      plumbedPerturbation (Pi.single inf (H zero)) (update H inf 0) zero L w x +
        negativePlanePerturbation (H inf) (w - c) x :=
  (rfl)

/-- The translated output datum vanishes within distance `1/2` of `0`, for `0 ≤ c ≤ 1`. -/
private theorem negativePlanePerturbation_sub_eq_zero_of_norm_le {H : ℝ → M → ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) (x : M) :
    negativePlanePerturbation H (w - c) x = 0 := by
  refine negativePlanePerturbation_sub_eq_zero ((norm_sub_le _ _).trans ?_) x
  rw [Complex.norm_real, Real.norm_of_nonneg hc₀]
  linarith

/-- **Away from the capped disc the family is the input-exchange family.** Where the longitudinal
coordinate of the end at `0` is at most `L / 2`, the capped datum is the member `c` of the
input-exchange family. -/
theorem cappedExchangePerturbation_of_re_endCoord_le {w : ℂ} (hw : (zero.endCoord w).re ≤ L / 2)
    (x : M) : cappedExchangePerturbation H L c w x = exchangePerturbation H c w x := by
  rw [cappedExchangePerturbation_def, plumbedPerturbation_def, ite_eq_right (not_lt.2 hw),
    exchangePerturbation_def]

/-- **Near the capped puncture the family is the capping family at `0`.** For `L ≥ 2` and
`0 ≤ c ≤ 1`, where the longitudinal coordinate of the end at `0` exceeds `L / 2`, the capped datum
is the datum obtained by plumbing the negative plane with Hamiltonian `H 0` into the end at `0` of
the pair of pants with Hamiltonians `H`. -/
theorem cappedExchangePerturbation_of_lt_re_endCoord (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {w : ℂ} (hw : L / 2 < (zero.endCoord w).re) (x : M) :
    cappedExchangePerturbation H L c w x =
      plumbedPerturbation (Pi.single inf (H zero)) H zero L w x := by
  have hn : ‖w‖ ≤ 1 / 2 := by
    by_contra! h
    linarith [re_endCoord_zero_le_half hL h.le]
  rw [cappedExchangePerturbation_def, negativePlanePerturbation_sub_eq_zero_of_norm_le hc₀ hc₁ hn,
    add_zero, plumbedPerturbation_def, plumbedPerturbation_def, ite_eq_left hw, ite_eq_left hw]

/-- **The start of the family is the capping family at `0`.** -/
theorem cappedExchangePerturbation_zero (hL : 2 ≤ L) :
    cappedExchangePerturbation H L 0 = plumbedPerturbation (Pi.single inf (H zero)) H zero L := by
  funext w x
  rcases le_or_gt (zero.endCoord w).re (L / 2) with hw | hw
  · rw [cappedExchangePerturbation_of_re_endCoord_le hw, exchangePerturbation_zero,
      plumbedPerturbation_def, ite_eq_right (not_lt.2 hw)]
  · exact cappedExchangePerturbation_of_lt_re_endCoord hL le_rfl zero_le_one hw x

/-- **The end of the family is the exchanged capping family at `1`.** At `c = 1` the capped datum
is the pullback along the exchange `σ(w) = 1 - w` of the datum obtained by plumbing the negative
plane with Hamiltonian `H 0` into the end at `1` of the pair of pants with exchanged Hamiltonians
(`TauCeti.Floer.exchangeEndData`). Since `dσ = -1`, this pullback is `w ↦ -K'(1 - w)`. -/
theorem cappedExchangePerturbation_one (hH : Periodic (H inf) 1) (hL : 2 ≤ L) (w : ℂ) (x : M) :
    cappedExchangePerturbation H L 1 w x =
      -plumbedPerturbation (Pi.single inf (H zero)) (exchangeEndData H) one L (1 - w) x := by
  have hre : (one.endCoord (1 - w)).re = (zero.endCoord w).re := by rw [endCoord_one_one_sub]
  rcases le_or_gt (zero.endCoord w).re (L / 2) with hw | hw
  · rw [cappedExchangePerturbation_of_re_endCoord_le hw, exchangePerturbation_one hH,
      plumbedPerturbation_def, ite_eq_right (by rw [hre]; exact not_lt.2 hw)]
  · -- In plumbing coordinates the exchange is the identity, while it reverses tangent vectors.
    have hpt : (1 - w - one.endCenter) / one.plumbingFactor L =
        (w - zero.endCenter) / zero.plumbingFactor L := by
      rw [plumbingFactor_one, endCenter_one, endCenter_zero, div_neg, ← neg_div]
      ring_nf
    rw [cappedExchangePerturbation_of_lt_re_endCoord hL zero_le_one le_rfl hw,
      plumbedPerturbation_def, plumbedPerturbation_def, ite_eq_left hw,
      ite_eq_left (by rwa [hre]), hpt, plumbingFactor_one, inv_neg]
    ext v
    simp

/-- **The end of the family on the standard cylinder.** In the cylinder coordinates of the end
lift `φ_1` of the end at `1`, the capped datum at `c = 1` is the capped cylinder datum
`TauCeti.Floer.cappedCylinderComponent` of the exchanged Hamiltonians. -/
theorem cappedCylinderComponent_exchangeEndData (hH : Periodic (H inf) 1) (hL : 2 ≤ L)
    (v : ℂ) (z : ℝ × ℝ) (x : M) :
    cappedCylinderComponent (exchangeEndData H) L v z x =
      cappedExchangePerturbation H L 1 (one.cylindricalEndLift (Complex.equivRealProdCLM.symm z)) x
        (deriv one.cylindricalEndLift (Complex.equivRealProdCLM.symm z) * v) := by
  have hd (w : ℂ) : deriv one.cylindricalEndLift w = -deriv zero.cylindricalEndLift w := by
    rw [deriv_cylindricalEndLift, deriv_cylindricalEndLift, ← one_sub_cylindricalEndLift_zero,
      endCenter_one, endCenter_zero]
    ring
  rw [cappedExchangePerturbation_one hH hL, one_sub_cylindricalEndLift_one, hd,
    cappedCylinderComponent_def, exchangeEndData_one, neg_apply, neg_mul, map_neg, neg_neg]

/-- **The end member of the family read on the cylinder.** For `L ≥ 2`, the pullback along the
positive end chart `φ'_1` of the input end at `1` of the member `c = 1` of the input-exchange family
capped at `0`, in real coordinates, is the datum `TauCeti.Floer.cappedCylinderComponent` of the
pair of pants with exchanged inputs capped at `1`. -/
theorem perturbationPullback_positiveEndChart_one_cappedExchangePerturbation_one
    (hH : Periodic (H inf) 1) (hL : 2 ≤ L) (v : ℝ × ℝ) :
    perturbationPullback (positiveEndChart one)
        (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L 1 (Complex.equivRealProdCLM.symm z) x Complex.I)
        v =
      cappedCylinderComponent (exchangeEndData H) L (Complex.equivRealProdCLM.symm v) := by
  rw [positiveEndChart_of_endSign_eq_one endSign_one,
    perturbationPullback_endChart_eq_cylindricalEndLift]
  funext z x
  rw [cappedCylinderComponent_exchangeEndData hH hL]

/-- **The family on the remaining input end.** For `L ≥ 0` and `0 ≤ c ≤ 1`, on the part `s ≥ 2`
of the input end at `1`, the pullback of the capped datum along the end lift `φ_1` sends a tangent
vector `v` of the cylinder to `Im v · H_1(Im z)`. -/
theorem cappedExchangePerturbation_cylindricalEndLift (hH : Periodic (H one) 1) (hL : 0 ≤ L)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℂ} (hz : 2 ≤ z.re) (x : M) (v : ℂ) :
    cappedExchangePerturbation H L c (one.cylindricalEndLift z) x
        (deriv one.cylindricalEndLift z * v) =
      v.im * H one z.im x := by
  have hw : (zero.endCoord (one.cylindricalEndLift z)).re ≤ L / 2 := by
    have h := endSign_mul_re_endCoord_nonpos (q := one) (r := zero) (by decide)
      (w := one.cylindricalEndLift z)
      (by rw [endSign_eq_one (by decide), one_mul, re_endCoord_cylindricalEndLift]; linarith)
    rw [endSign_eq_one (by decide), one_mul] at h
    linarith
  rw [cappedExchangePerturbation_of_re_endCoord_le hw,
    exchangePerturbation_cylindricalEndLift (by decide) hH hc₀ hc₁ hz]

/-- **The family on the output end.** For `L ≥ 2` and `0 ≤ c ≤ 1`, on the part `s ≤ -2` of the
output end recentred at `c`, the pullback of the capped datum along the end lift `z ↦ c + φ_∞(z)`
sends a tangent vector `v` of the cylinder to `Im v · H_∞(Im z)`. -/
theorem cappedExchangePerturbation_add_cylindricalEndLift_inf (hH : Periodic (H inf) 1)
    (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℂ} (hz : z.re ≤ -2) (x : M) (v : ℂ) :
    cappedExchangePerturbation H L c (c + inf.cylindricalEndLift z) x
        (deriv inf.cylindricalEndLift z * v) =
      v.im * H inf z.im x := by
  -- The end lift at `∞` stays at distance at least `2` from `0` on the part `s ≤ 0`.
  have hφ : 2 ≤ ‖inf.cylindricalEndLift z‖ := by
    rw [cylindricalEndLift_inf, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
    have : 1 ≤ Real.exp (-(2 * (π : ℂ)) * z).re := by
      rw [Real.one_le_exp_iff,
        show -(2 * (π : ℂ)) * z = ((-(2 * π) : ℝ) : ℂ) * z by push_cast; ring,
        Complex.re_ofReal_mul]
      nlinarith [Real.pi_pos]
    linarith
  have hn : 1 / 2 ≤ ‖(c : ℂ) + inf.cylindricalEndLift z‖ := by
    have h := norm_sub_norm_le (inf.cylindricalEndLift z) (-(c : ℂ))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc₀, add_comm] at h
    linarith
  rw [cappedExchangePerturbation_of_re_endCoord_le (re_endCoord_zero_le_half hL hn),
    exchangePerturbation_add_cylindricalEndLift_inf hH hc₀ hc₁ hz]

/-- **The family near the inputs.** Within distance `2 exp (2π)` of `c`, the translated output
datum vanishes, and the capped datum is the plumbing of the negative plane into the input part of
the pair-of-pants datum. -/
theorem cappedExchangePerturbation_of_norm_sub_le {w : ℂ} (hw : ‖w - c‖ ≤ 2 * Real.exp (2 * π))
    (x : M) :
    cappedExchangePerturbation H L c w x =
      plumbedPerturbation (Pi.single inf (H zero)) (update H inf 0) zero L w x := by
  rw [cappedExchangePerturbation_def, negativePlanePerturbation_eq_zero_of_norm_le hw, add_zero]

/-- **The family near the output.** For `L ≥ 2` and `0 ≤ c ≤ 1`, at distance at least `3/2` from
`c` the capped part vanishes, and the capped datum is the negative plane datum translated by `c`. -/
theorem cappedExchangePerturbation_of_le_norm_sub (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {w : ℂ} (hw : 3 / 2 ≤ ‖w - c‖) (x : M) :
    cappedExchangePerturbation H L c w x = negativePlanePerturbation (H inf) (w - c) x := by
  have hn : 1 / 2 ≤ ‖w‖ := by
    have h := norm_sub_le w (c : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at h
    linarith
  rw [cappedExchangePerturbation_of_re_endCoord_le (re_endCoord_zero_le_half hL hn),
    exchangePerturbation_def, pairOfPantsPerturbation_update_inf_eq_zero_of_le_norm_sub hc₀ hc₁ hw,
    zero_add]

/-- On the end at `0` the first positive end coordinate is the longitudinal coordinate `s`. -/
theorem fst_positiveEndCoord_zero (z : ℝ × ℝ) :
    (positiveEndCoord zero z).1 = (zero.endCoord (Complex.equivRealProdCLM.symm z)).re := by
  rw [fst_positiveEndCoord, endSign_zero, one_mul]

/-- A point of the part `s > 0` of the input end at `1` or of the output end lies off the open disc
`‖w‖ < 1/2`: the circle `s = 0` of the end at `0` bounds that disc. -/
theorem half_le_norm_positiveEndChart {q : Puncture} (hq : q ≠ zero) {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) : 1 / 2 ≤ ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ)‖ := by
  have hq₀ : 0 < (positiveEndCoord q (positiveEndChart q ζ)).1 := by
    rwa [fst_positiveEndCoord_positiveEndChart]
  have h0 := fst_positiveEndCoord_nonpos_of_ne hq hq₀
  rw [fst_positiveEndCoord_zero] at h0
  have hS := mem_thricePuncturedSphereReal_iff.1
    (positiveEndChart_mem_thricePuncturedSphereReal (q := q) hζ)
  have h := (re_endCoord_le_iff (q := zero) (by decide) (r := 0)
    (by rw [endCenter_zero]; exact hS.1)).1 h0
  simpa [endCenter_zero] using h

/-- Beyond the height `0` of the output end recentred at `c`, `|c| ≤ 1`, points lie off the open
disc `‖w‖ < 1/2`. -/
theorem half_le_norm_positiveEndChart_inf_add (hc : |c| ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    1 / 2 ≤ ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ + (c, 0))‖ := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
  have h₁ := two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf hζ
  have h₂ := norm_sub_norm_le (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) (-(c : ℂ))
  rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h₂
  linarith

/-- Near a point of the part `s > 0` of the input end at `1` or of the output end, the chart stays
off the open disc `‖w‖ < 1/2`. -/
theorem eventually_half_le_norm_positiveEndChart {q : Puncture} (hq : q ≠ zero) {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) :
    ∀ᶠ ζ' in 𝓝 ζ, 1 / 2 ≤ ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ')‖ :=
  ((isOpen_lt continuous_const continuous_fst).eventually_mem hζ).mono fun _ hζ' ↦
    half_le_norm_positiveEndChart hq hζ'

/-- Near a point beyond the height `0` of the output end recentred at `c`, `|c| ≤ 1`, the chart
stays off the open disc `‖w‖ < 1/2`. -/
theorem eventually_half_le_norm_positiveEndChart_inf_add (hc : |c| ≤ 1) {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) :
    ∀ᶠ ζ' in 𝓝 ζ, 1 / 2 ≤ ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ' + (c, 0))‖ :=
  ((isOpen_lt continuous_const continuous_fst).eventually_mem hζ).mono fun _ hζ' ↦
    half_le_norm_positiveEndChart_inf_add hc (le_of_lt hζ')

/-- Beyond the height `0` of the input end at `1`, points lie in the disc `|w - 1| < 1/2`. -/
theorem norm_sub_one_lt_of_pos_fst_positiveEndCoord_one {z : ℝ × ℝ}
    (hz : 0 < (positiveEndCoord one z).1) : ‖Complex.equivRealProdCLM.symm z - 1‖ < 1 / 2 := by
  refine not_le.1 fun h ↦ (not_le.2 hz) ?_
  rw [fst_positiveEndCoord, endSign_one, one_mul]
  exact re_endCoord_nonpos_of_le_norm_sub_endCenter (by decide) (by rwa [endCenter_one])

/-- Beyond the height `0` of the output end recentred at `c`, points lie off the closed disc
`|w - c| ≤ 2` bounded by the circle `s = 0` of that end. -/
theorem two_lt_norm_sub_of_pos_fst_positiveEndCoord_inf_sub {z : ℝ × ℝ}
    (hz : 0 < (positiveEndCoord inf (z - (c, 0))).1) :
    2 < ‖Complex.equivRealProdCLM.symm z - c‖ := by
  have h0 : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ 0 := fun h0 ↦ by
    rw [fst_positiveEndCoord, h0, ← endCenter_inf, re_endCoord_endCenter, mul_zero] at hz
    exact lt_irrefl _ hz
  have h := (lt_fst_positiveEndCoord_inf_iff h0).1 hz
  rwa [mul_zero, exp_zero, mul_one, TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero] at h

/-- Beyond the height `0` of the output end recentred at `c ∈ [0, 1]`, points lie in the capped
surface `ℂ ∖ {1}`: the chart `c + φ'_∞` maps the part `s > 0` off the point `1`. -/
theorem equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    Complex.equivRealProdCLM.symm (positiveEndChart inf ζ + (c, 0)) ≠ 1 := by
  have h := two_lt_norm_sub_of_pos_fst_positiveEndCoord_inf_sub (c := c)
    (z := positiveEndChart inf ζ + (c, 0)) (by
      rw [add_sub_cancel_right, fst_positiveEndCoord_positiveEndChart]
      exact hζ)
  have h₂ := Complex.norm_sub_ofReal_le_norm_sub_one_add_one hc₀ (by linarith)
    (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ + (c, 0)))
  intro h1
  rw [h1] at h h₂
  rw [sub_self, norm_zero] at h₂
  linarith

/-- **A compact subset of the capped surface stays below some height of its ends.** For a compact
set `K` of the capped surface `ℂ ∖ {1}` and any `c`, there is a positive height `R` such that no
point of the pair of pants beyond `R` on the input end at `1` lies in `K`, and every point beyond
`R` on the output end, moved by `c`, lies in `ℂ ∖ {1}` but not in `K`. -/
theorem exists_forall_notMem_of_isCompact_capped {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1}) (c : ℝ) :
    ∃ R, 0 < R ∧
      (∀ z ∈ thricePuncturedSphereReal, R ≤ (positiveEndCoord one z).1 → z ∉ K) ∧
      ∀ z : ℝ × ℝ, R ≤ (positiveEndCoord inf z).1 →
        Complex.equivRealProdCLM.symm (z + (c, 0)) ≠ 1 ∧ z + (c, 0) ∉ K := by
  -- The coordinate of the input end is continuous on `ℂ ∖ {1}`, so it is bounded on `K`.
  obtain ⟨N₁, hN₁⟩ := hK.exists_bound_of_continuousOn (f := fun z ↦ (positiveEndCoord one z).1)
    fun z hz ↦ (continuousAt_fst_positiveEndCoord one
      (by rw [endCenter_one]; exact hKU hz)).continuousWithinAt
  -- The coordinate of the output end recentred at `c` is bounded on `K ∪ {1}`.
  obtain ⟨N, hN⟩ := exists_forall_fst_positiveEndCoord_inf_sub_le (c := c)
    (hK.union (isCompact_singleton (x := ((1 : ℝ), (0 : ℝ)))))
  refine ⟨max (max N₁ N + 1) 1, lt_max_of_lt_right one_pos, fun z _ hR hzK ↦ ?_, fun z hR ↦ ?_⟩
  · linarith [(Real.le_norm_self _).trans (hN₁ z hzK), le_max_left N₁ N,
      le_max_left (max N₁ N + 1) 1]
  -- On the output end, a point beyond the height `N` moved by `c` lies off `K ∪ {1}`.
  · have hnot : z + (c, 0) ∉ K ∪ {((1 : ℝ), (0 : ℝ))} := fun h ↦ by
      have := hN _ h
      rw [add_sub_cancel_right] at this
      linarith [le_max_right N₁ N, le_max_left (max N₁ N + 1) 1]
    refine ⟨fun h ↦ hnot (Or.inr ?_), fun h ↦ hnot (Or.inl h)⟩
    rw [mem_singleton_iff, ← Complex.equivRealProdCLM.symm.injective.eq_iff, h]
    simp [Complex.ext_iff]

/-- Beyond the height `1` of the end at `0`, points lie in the disc `|w| < 1/4`. -/
theorem norm_lt_of_one_lt_fst_positiveEndCoord_zero {z : ℝ × ℝ}
    (hz : 1 < (positiveEndCoord zero z).1) : ‖Complex.equivRealProdCLM.symm z‖ < 1 / 4 := by
  refine lt_of_not_ge fun h ↦ ?_
  have hexp : Real.exp (-(2 * π)) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (2 * π), Real.two_le_pi]
  have h1 := re_endCoord_zero_le_one (by linarith : Real.exp (-(2 * π)) / 2 ≤
    ‖Complex.equivRealProdCLM.symm z‖)
  rw [fst_positiveEndCoord_zero] at hz
  linarith

/-- **The capped surface is covered by a compact core and two bands.** For `T ≥ 1`, the capped
surface `ℂ ∖ {1}` is covered by the truncation `S_T` of the pair of pants, the disc `|w| ≤ 1/4`,
and the images of the band `(T, ∞) × [0, 1)` under the positive end charts of the input end at `1`
and of the output end. -/
theorem subset_preimage_truncation_union_union_image_positiveEndChart {T : ℝ} (hT : 1 ≤ T) :
    {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 1} ⊆
      (Complex.equivRealProdCLM.symm ⁻¹' truncation T ∪
          {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ 1 / 4}) ∪
        (positiveEndChart one '' (Ioi T ×ˢ Ico 0 1) ∪
          positiveEndChart inf '' (Ioi T ×ˢ Ico 0 1)) := by
  intro z hz
  by_cases h0 : Complex.equivRealProdCLM.symm z = 0
  · exact Or.inl (Or.inr (by simp [h0]))
  have hS : z ∈ thricePuncturedSphereReal := mem_thricePuncturedSphereReal_iff.2 ⟨h0, hz⟩
  rcases subset_preimage_truncation_union_iUnion_image_positiveEndChart T hS with h | h
  · exact Or.inl (Or.inl h)
  obtain ⟨q, hq⟩ := mem_iUnion.1 h
  match q with
  | zero =>
    obtain ⟨ζ, hζ, rfl⟩ := hq
    refine Or.inl (Or.inr (le_of_lt (norm_lt_of_one_lt_fst_positiveEndCoord_zero ?_)))
    rw [fst_positiveEndCoord_positiveEndChart]
    linarith [mem_Ioi.1 hζ.1]
  | one => exact Or.inr (Or.inl hq)
  | inf => exact Or.inr (Or.inr hq)

/-- **The family near the output is a translate.** For `L ≥ 2` and `0 ≤ c ≤ 1`, off the disc
`‖w‖ < 3/2`, the member `c` of the family at `w + c` is the pair-of-pants datum at `w`. -/
theorem cappedExchangePerturbation_add (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {w : ℂ}
    (hw : 3 / 2 ≤ ‖w‖) (x : M) :
    cappedExchangePerturbation H L c (w + c) x = pairOfPantsPerturbation H w x := by
  rw [cappedExchangePerturbation_of_le_norm_sub hL hc₀ hc₁ (by simpa using hw),
    add_sub_cancel_right, pairOfPantsPerturbation_eq_update_inf_add_negativePlanePerturbation,
    pairOfPantsPerturbation_update_inf_eq_zero_of_le_norm_sub le_rfl zero_le_one
      (by simpa using hw), zero_add]

/-- **The family far out on the input end at `1`.** For `L ≥ 0` and `0 ≤ c ≤ 1`, on the part
`s > 0` of the input end at `1`, every member of the family is the pair-of-pants datum. -/
theorem cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one (hL : 0 ≤ L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {z : ℝ × ℝ} (hz : 0 < (positiveEndCoord one z).1) (x : M) :
    cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x := by
  have h0 := fst_positiveEndCoord_nonpos_of_ne (by decide : one ≠ zero) hz
  rw [fst_positiveEndCoord_zero] at h0
  rw [cappedExchangePerturbation_of_re_endCoord_le (by linarith),
    exchangePerturbation_eq_of_pos_fst_positiveEndCoord hc₀ hc₁ (by decide : one ≠ inf) hz]

/-- **The family far out on the output end.** For `L ≥ 2` and `0 ≤ c ≤ 1`, beyond the height `1`
of the output end, the member `c` of the family at `z + (c, 0)` is the pair-of-pants datum at
`z`. -/
theorem cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord (hL : 2 ≤ L)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1) (x : M) :
    cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm (z + (c, 0))) x =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x := by
  rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero, cappedExchangePerturbation_add hL hc₀
    hc₁ (by linarith [eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf hz])]

/-- **The capped disc.** For `L > 2` and `0 ≤ c ≤ 1`, the capped datum vanishes on the disc of
radius `exp (-2π(L - 1)) / 2` about the capped puncture `0`, the image under the plumbing map of
the pole disc of the plane. -/
theorem cappedExchangePerturbation_eq_zero (hL : 2 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {w : ℂ}
    (hw : ‖w‖ ≤ Real.exp (-(2 * π * (L - 1))) / 2) (x : M) :
    cappedExchangePerturbation H L c w x = 0 := by
  have hn : ‖w‖ ≤ 1 / 2 := hw.trans <| by
    have : Real.exp (-(2 * π * (L - 1))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith
  rw [cappedExchangePerturbation_def,
    plumbedPerturbation_single_inf_eq_zero (by decide) hL (by simpa using hw),
    negativePlanePerturbation_sub_eq_zero_of_norm_le hc₀ hc₁ hn, add_zero]

/-- For `L ≥ 0`, away from the disc of radius `1/2` about `0`, the capped datum is the
input-exchange datum of the Hamiltonians with `H_0` replaced by `0`: the component of the
input-exchange datum on the end at `0` is switched off there. -/
theorem cappedExchangePerturbation_of_le_norm (hL : 0 ≤ L) {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) (x : M) :
    cappedExchangePerturbation H L c w x = exchangePerturbation (update H zero 0) c w x := by
  have hre : (zero.endCoord w).re ≤ 0 :=
    re_endCoord_nonpos_of_le_norm_sub_endCenter (by decide) (by rwa [endCenter_zero, sub_zero])
  have hcut : smoothTransition ((zero.endCoord w).re - 1) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  have hinf : inf ≠ zero := by decide
  rw [cappedExchangePerturbation_of_re_endCoord_le (by linarith), exchangePerturbation_def,
    exchangePerturbation_def, update_of_ne hinf]
  simp [pairOfPantsPerturbation_def, Puncture.sum_univ, hcut]

/-- **Off the truncation the capped datum is an input-exchange datum.** For `L > 2`,
`0 ≤ c ≤ 1` and `R ≥ L - 1`, outside the truncation with recentred output end the capped datum is
the input-exchange datum of the Hamiltonians with `H_0` replaced by `0`: near the capped puncture
both vanish, and away from it the plumbed plane does not reach. -/
theorem cappedExchangePerturbation_of_notMem_exchangeTruncation (hL : 2 < L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {R : ℝ} (hR : L - 1 ≤ R) {w : ℂ} (hw : w ∉ exchangeTruncation c R) (x : M) :
    cappedExchangePerturbation H L c w x = exchangePerturbation (update H zero 0) c w x := by
  have hρ : Real.exp (-(2 * π * R)) ≤ Real.exp (-(2 * π * (L - 1))) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hρ₁ : Real.exp (-(2 * π * (L - 1))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h₁ : 1 ≤ Real.exp (2 * π * R) := Real.one_le_exp (by nlinarith [Real.pi_pos])
  simp only [mem_exchangeTruncation, not_and_or, not_le] at hw
  by_cases hw₀ : ‖w‖ < Real.exp (-(2 * π * R)) / 2
  -- Near the capped puncture both data vanish.
  · rw [cappedExchangePerturbation_eq_zero (by linarith) hc₀ hc₁ (by linarith),
      exchangePerturbation_update_zero_eq_zero hc₀ hc₁ (by linarith)]
  -- Elsewhere off the truncation the point is at distance at least `1/2` from `0`.
  · refine cappedExchangePerturbation_of_le_norm (by linarith) ?_ x
    rcases hw with hw | hw | hw
    · exact absurd hw hw₀
    · have h := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, norm_sub_rev] at h
      linarith
    · have h := norm_sub_le w (c : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at h
      linarith

/-- **The capping datum at `0` is cylindrical on the three ends.** For `L > 2`, beyond the height
`L` of each end `q` of `ℂ ∖ {0, 1}`, the capping datum at `0` is `H_q(t) dt` for the Hamiltonians
`H` with the end at `0` set to `0`: it is `H_1(t) dt` and `H_∞(t) dt` on the ends at `1` and `∞`,
and it vanishes on the end at `0`, the capped one. -/
theorem cappedExchangePerturbation_zero_eq_smul_endAngularForm (hL : 2 < L)
    (q : Puncture) (w : ℂ) (x : M) (hw : L ≤ q.endSign * (q.endCoord w).re) :
    cappedExchangePerturbation H L 0 w x = update H zero 0 q (q.endCoord w).im x •
      q.endAngularForm w := by
  rcases eq_or_ne q zero with rfl | hq
  · -- Beyond the height `L` of the end at `0` lies the pole disc of the plane.
    rw [update_self, Pi.zero_apply, Pi.zero_apply, zero_smul]
    rw [endSign_zero, one_mul] at hw
    refine cappedExchangePerturbation_eq_zero (by linarith) le_rfl zero_le_one ?_ x
    rcases eq_or_ne w zero.endCenter with rfl | hw₀
    · rw [endCenter_zero, norm_zero]
      positivity
    · have h := (re_endCoord_le_iff (q := zero) (by decide) (r := L - 1) hw₀).not.1
        (by linarith)
      rw [endCenter_zero, sub_zero] at h
      exact (not_le.1 h).le
  · -- On the other ends the longitudinal coordinate of the end at `0` is nonpositive, where the
    -- datum is the pair-of-pants datum.
    have hre : (zero.endCoord w).re ≤ L / 2 := by
      have h := endSign_mul_re_endCoord_nonpos (q := q) (r := zero) hq (w := w) (by linarith)
      rw [endSign_zero, one_mul] at h
      linarith
    rw [cappedExchangePerturbation_of_re_endCoord_le hre, exchangePerturbation_zero,
      pairOfPantsPerturbation_eq_smul_endAngularForm (by linarith), update_of_ne hq]

/-- **The family is cylindrical on the input ends.** For `L > 2` and `0 ≤ c ≤ 1`, beyond the
height `L` of an input end `q`, every member of the family is `H_q(t) dt` for the Hamiltonians
with the end at `0` set to `0`: it is `H_1(t) dt` on the end at `1` and it vanishes on the capped
end at `0`. -/
theorem cappedExchangePerturbation_eq_smul_endAngularForm (hL : 2 < L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {q : Puncture} (hq : q ≠ inf) {w : ℂ}
    (hw : L ≤ q.endSign * (q.endCoord w).re) (x : M) :
    cappedExchangePerturbation H L c w x = update H zero 0 q (q.endCoord w).im x •
      q.endAngularForm w := by
  -- Such points lie within distance `3/2` of `0` and of `c`, where the family does not depend
  -- on the parameter.
  have hz : L ≤ (positiveEndCoord q (Complex.equivRealProdCLM w)).1 := by
    rwa [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply]
  have hc : ‖(c : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hc₀]; exact hc₁
  have hn : ‖w‖ ≤ 3 / 2 ∧ ‖w - c‖ ≤ 3 / 2 := by
    match q, hq with
    | zero, _ =>
      have h := norm_lt_of_one_lt_fst_positiveEndCoord_zero (by linarith)
      rw [ContinuousLinearEquiv.symm_apply_apply] at h
      exact ⟨by linarith, (norm_sub_le _ _).trans (by linarith)⟩
    | one, _ =>
      have h := norm_sub_one_lt_of_pos_fst_positiveEndCoord_one (by linarith)
      rw [ContinuousLinearEquiv.symm_apply_apply] at h
      have h₁ : ‖w‖ ≤ 3 / 2 := by
        have := norm_le_norm_add_norm_sub' w 1
        rw [norm_one] at this
        linarith
      refine ⟨h₁, ?_⟩
      have := norm_sub_le_norm_sub_add_norm_sub w 1 (c : ℂ)
      have h₂ : ‖(1 : ℂ) - c‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      linarith
  have hexp : 3 / 2 ≤ 2 * Real.exp (2 * π) := by
    linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * π)]
  rw [cappedExchangePerturbation_of_norm_sub_le (hn.2.trans hexp),
    ← cappedExchangePerturbation_of_norm_sub_le (c := 0) (by
      rw [Complex.ofReal_zero, sub_zero]; exact hn.1.trans hexp),
    cappedExchangePerturbation_zero_eq_smul_endAngularForm hL q w x hw]

/-- **The family is cylindrical on the output end recentred at the parameter.** For `L ≥ 2` and
`0 ≤ c ≤ 1`, beyond the height `2` of the output end, the member `c` of the family at `w + c` is
`H_∞(t) dt` in the end coordinates at `w`. -/
theorem cappedExchangePerturbation_add_eq_smul_endAngularForm (hL : 2 ≤ L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {w : ℂ} (hw : 2 ≤ -(inf.endCoord w).re) (x : M) :
    cappedExchangePerturbation H L c (w + c) x =
      H inf (inf.endCoord w).im x • inf.endAngularForm w := by
  -- The point is far from `0`, so off the disc on which the capped part and the inputs live.
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [← endCenter_inf, re_endCoord_endCenter, neg_zero] at hw
    norm_num at hw
  have hnorm : 3 / 2 ≤ ‖w‖ := by
    have h := (lt_neg_re_endCoord_inf_iff (r := 1) hw0).1 (by linarith)
    linarith [Real.add_one_le_exp (2 * π * 1), Real.pi_pos]
  rw [cappedExchangePerturbation_add hL hc₀ hc₁ hnorm,
    pairOfPantsPerturbation_eq_smul_endAngularForm (r := inf) (by simpa using hw)]

/-- Far out on the output end recentred at `c`, the capped input-exchange datum, read through
`w ↦ c + 1 w`, is `H_∞(t) dt`: the form of
`TauCeti.Floer.cappedExchangePerturbation_add_eq_smul_endAngularForm` taken by the results at a
moved end, for `L ≥ 2` and `0 ≤ c ≤ 1`. -/
theorem cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm (hL : 2 ≤ L)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (w : ℂ) (x : M) (hw : 2 ≤ inf.endSign * (inf.endCoord w).re) :
    (cappedExchangePerturbation H L c (c + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
      H inf (inf.endCoord w).im x • inf.endAngularForm w := by
  rw [endSign_inf, neg_one_mul] at hw
  rw [one_mul, add_comm, ← cappedExchangePerturbation_add_eq_smul_endAngularForm hL hc₀ hc₁ hw x]
  ext v
  simp

/-- **The family is cylindrical on the input end.** For `L ≥ 0` and `0 ≤ c ≤ 1`, beyond the height
`2` of the input end at `1`, the member `c` of the family is `H_1(t) dt` in the end coordinates:
there it is the pair-of-pants datum, which is cylindrical. -/
theorem cappedExchangePerturbation_eq_smul_endAngularForm_one (hL : 0 ≤ L) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {w : ℂ} (hw : 2 ≤ one.endSign * (one.endCoord w).re) (x : M) :
    cappedExchangePerturbation H L c w x = H one (one.endCoord w).im x • one.endAngularForm w := by
  have h0 : 0 < (positiveEndCoord one (Complex.equivRealProdCLM w)).1 := by
    rw [fst_positiveEndCoord, ContinuousLinearEquiv.symm_apply_apply]
    linarith
  have h := cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one (H := H) hL hc₀ hc₁ h0 x
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, pairOfPantsPerturbation_eq_smul_endAngularForm hw x]

/-- Far out on the input end at `1`, the capped input-exchange datum, read through `w ↦ 0 + 1 w`,
is `H_1(t) dt`: the form of `TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm_one`
taken by the results at an unmoved end, for `L ≥ 0` and `0 ≤ c ≤ 1`. -/
theorem cappedExchangePerturbation_zero_add_one_mul_comp_eq_smul_endAngularForm_one (hL : 0 ≤ L)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (w : ℂ) (x : M) (hw : 2 ≤ one.endSign * (one.endCoord w).re) :
    (cappedExchangePerturbation H L c (0 + 1 * w) x).comp (ContinuousLinearMap.mul ℝ ℂ 1) =
      H one (one.endCoord w).im x • one.endAngularForm w := by
  rw [zero_add, one_mul, ← cappedExchangePerturbation_eq_smul_endAngularForm_one hL hc₀ hc₁ hw x]
  ext v
  simp

/-- The inserted Hamiltonian of the capped part is the value at `0` of its receiving Hamiltonians
`update H inf 0`, the form used by the capping-family API. -/
private theorem update_inf_zero : update H inf 0 zero = H zero :=
  update_of_ne (by decide) _ _

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- **The family is smooth.** For period-one Hamiltonians of class `C^n` on `ℝ × M` and neck length
`L > 4`, the capped datum is `C^n` jointly in the parameter `c ∈ ℝ`, the point of the capped domain
`ℂ ∖ {1}` and the target point. -/
theorem contMDiffAt_cappedExchangePerturbation {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (hL : 4 < L) (c : ℝ)
    {w : ℂ} (hw : w ≠ 1) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℝ × (ℂ × M) => cappedExchangePerturbation H L p.1 p.2.1 p.2.2) (c, (w, x)) := by
  -- The capped part does not depend on the parameter.
  have hw' : w = zero.endCenter ∨ w ≠ 0 ∧ w ≠ 1 := by
    rcases eq_or_ne w 0 with rfl | h₀
    · exact Or.inl endCenter_zero.symm
    · exact Or.inr ⟨h₀, hw⟩
  have hcap := contMDiffAt_plumbedPerturbation_single_inf (Hb := update H inf 0) (by decide)
    (forall_update_zero (P := fun f => Periodic f 1) (fun _ => rfl) hH inf)
    (forall_update_zero (P := fun f => ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry f))
      contMDiff_const hHs inf) hL hw' x
  rw [update_inf_zero] at hcap
  -- The plane part is the smooth plane datum composed with the translation by the parameter.
  exact (hcap.comp (c, (w, x)) contMDiffAt_snd).add
    (contMDiffAt_negativePlanePerturbation_sub (hH inf) (hHs inf) _)

/-- **Each member of the family is smooth on `S`.** For period-one Hamiltonians of class `C^n` on
`ℝ × M` and neck length `L > 4`, the member `c` of the family is `C^n` jointly in the domain point
and the target point at every point of the thrice-punctured sphere `S = ℂ ∖ {0, 1}`, given in real
coordinates. -/
theorem contMDiffAt_cappedExchangePerturbation_apply {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q))) (hL : 4 < L) (c : ℝ) :
    ∀ z ∈ thricePuncturedSphereReal, ∀ x, ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M ↦ cappedExchangePerturbation H L c p.1 p.2)
      (Complex.equivRealProdCLM.symm z, x) :=
  fun _ hz x ↦ (contMDiffAt_cappedExchangePerturbation hH hHs hL c
    (mem_thricePuncturedSphereReal_iff.1 hz).2 x).comp
      (f := fun p : ℂ × M ↦ (c, p)) _ (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **The components of the family are smooth in the parameter.** For period-one Hamiltonians of
class `C^n` on `ℝ × M` and neck length `L > 4`, each component of the family is `C^n` jointly in
the parameter `c`, the point of the capped domain `ℂ ∖ {1}`, in real coordinates, and the target
point. -/
theorem contMDiffAt_uncurry_cappedExchangePerturbation_apply {n : ℕ∞}
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q)))
    (hL : 4 < L) (v : ℂ) {p : ℝ × (ℝ × ℝ)} (hp : Complex.equivRealProdCLM.symm p.2 ≠ 1) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ × (ℝ × ℝ)).prod I) 𝓘(ℝ) n
      (uncurry fun (p : ℝ × (ℝ × ℝ)) x ↦
        cappedExchangePerturbation H L p.1 (Complex.equivRealProdCLM.symm p.2) x v) (p, x) :=
  ((contMDiffAt_cappedExchangePerturbation hH hHs hL p.1 hp x).comp (p, x)
    contMDiff_prodMk_equivRealProdCLM_symm.contMDiffAt).clm_apply contMDiffAt_const

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Puncture → ℝ → V → ℝ}

/-- **The family is `C^n` in real coordinates.** For period-one `C^n` Hamiltonians on a normed
space and neck length `L > 4`, the member `c` of the family is `C^n` jointly in the domain point of
the capped domain `ℂ ∖ {1}`, in real coordinates, and the target point. -/
theorem contDiffAt_uncurry_cappedExchangePerturbation {n : ℕ∞} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ n (uncurry (H q))) (hL : 4 < L) (c : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 1) (x : V) (v : ℂ) :
    ContDiffAt ℝ n
      (uncurry fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x v)
      (z, x) := by
  have hz' : Complex.equivRealProdCLM.symm z = zero.endCenter ∨
      Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1 := by
    rcases eq_or_ne (Complex.equivRealProdCLM.symm z) 0 with h | h
    · exact Or.inl (h.trans endCenter_zero.symm)
    · exact Or.inr ⟨h, hz⟩
  -- The capped part, which does not depend on `c`.
  have hin := contDiffAt_uncurry_plumbedPerturbation_single_inf (q := zero)
    (Hb := update H inf 0) (by decide)
    (forall_update_zero (P := fun f => Periodic f 1) (fun _ => rfl) hH inf)
    (forall_update_zero (P := fun f => ContDiff ℝ n (uncurry f)) contDiff_const hHs inf) hL hz' x v
  rw [update_inf_zero] at hin
  -- The output part, the negative plane datum translated by `c`.
  have hpl :=
    (contDiff_uncurry_negativePlanePerturbation_sub (hH inf) (hHs inf) c v).contDiffAt (x := (z, x))
  exact (hin.add hpl).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
    simp [cappedExchangePerturbation_def, uncurry])

end VectorSpace

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer Topology

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {H : Puncture → ℝ → M → ℝ} {L : ℝ}

/-- **The integrated curvature of the capped input-exchange family is bounded uniformly**, for a
manifold target. Let `K` be the member `c ∈ [0, 1]` of the input-exchange family capped at `0`
along a neck of length `L > 4`, for period-one `C¹` Hamiltonians `H_q` on a manifold `M` with a
two-form `ω`, with `|H_q| ≤ B_q`, and write its components in the global coordinate `z = s + i t`
of `ℂ` as `K_s(z) = K(z)(1)` and `K_t(z) = K(z)(i)`. Then for every map `u` into `M`, the integral
of `|R_K(z, u(z))|` over the plane is at most `B_0 + ∑ q, B_q`, which depends neither on `c` nor
on `L`. -/
theorem lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le (ω : SmoothTwoForm I M)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hL : 4 < L)
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (u : ℝ × ℝ → M) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal (B zero) + ∑ q, ENNReal.ofReal (B q) := by
  -- The capped part, with bounds `B₀`, `B₁`, `0`, vanishes away from `c`; the plane part has `B_∞`.
  have hBin := ω.lintegral_enorm_hamiltonianCurvature_plumbedPerturbation_single_inf_le
    (q := zero) (Hb := update H inf 0) (by decide)
    (forall_update_zero (P := fun f => Periodic f 1) (fun _ => rfl) hH inf)
    (forall_update_zero (P := fun f => ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry f))
      contMDiff_const hHs inf) hL
    (Bb := update B inf 0) (fun q t x => by
      rcases eq_or_ne q inf with rfl | hq
      · simp
      · simpa [update_of_ne hq] using hB q t x) u
  have hK (w : ℂ) (hw : 3 ≤ ‖w - c‖) (x : M) :
      plumbedPerturbation (Pi.single inf (H zero)) (update H inf 0) zero L w x = 0 := by
    have h := cappedExchangePerturbation_of_le_norm_sub (H := H) (L := L) (by linarith) hc₀ hc₁
      (by linarith : 3 / 2 ≤ ‖w - c‖) x
    rwa [cappedExchangePerturbation_def, add_eq_right] at h
  simp only [cappedExchangePerturbation_def]
  refine (ω.lintegral_enorm_hamiltonianCurvature_add_negativePlanePerturbation_sub_le
    (hH inf) (hHs inf) (hB inf) hK u).trans ?_
  calc _ ≤ (ENNReal.ofReal (B zero) + ∑ q, ENNReal.ofReal (update B inf 0 q)) +
          ENNReal.ofReal (B inf) := by
        gcongr
        simpa only [update_inf_zero, update_of_ne (show zero ≠ inf by decide)] using hBin
    _ = ENNReal.ofReal (B zero) + ∑ q, ENNReal.ofReal (B q) := by
        simp [Puncture.sum_univ, add_assoc]

/-- **The integrated curvature of the input-exchange family capped at `0` is bounded uniformly.**
For bounded period-one `C¹` Hamiltonians, `|H_q| ≤ B_q`, `L > 4` and `0 ≤ c ≤ 1`, the integral over
any set of the curvature of the member `c` along any map is at most `B_0 + (B_0 + B_1 + B_∞)` in
absolute value. -/
theorem abs_setIntegral_hamiltonianCurvature_cappedExchangePerturbation_le
    (ω : SmoothTwoForm I M) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {B : Puncture → ℝ}
    (hB : ∀ q t x, |H q t x| ≤ B q) (hL : 4 < L) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (u : ℝ × ℝ → M) (s : Set (ℝ × ℝ)) :
    |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) z (u z)| ≤
      B zero + ∑ q, B q := by
  have hB₀ (q : Puncture) : 0 ≤ B q := (abs_nonneg _).trans (hB q 0 (u 0))
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (hB₀ zero) (Finset.sum_nonneg fun q _ ↦ hB₀ q)),
    ← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_add (hB₀ zero) (Finset.sum_nonneg fun q _ ↦ hB₀ q),
    ENNReal.ofReal_sum_of_nonneg fun q _ ↦ hB₀ q]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans
    (ω.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le hH hHs hL hB hc₀ hc₁ u))

/-- **The curvature of the capped family vanishes outside the truncation.** For period-one `C¹`
Hamiltonians `H_q` on a manifold `M` with a two-form `ω`, `L > 2`, `0 ≤ c ≤ 1` and
`R ≥ max (L - 1) 2`, the curvature of the member `c` of the capped family vanishes on the capped
domain `ℂ ∖ {1}` outside the truncation with recentred output end: near the capped puncture `0`
the datum vanishes, and elsewhere there it is the input-exchange datum with `H_0` replaced by
`0`. -/
theorem hamiltonianCurvature_cappedExchangePerturbation_eq_zero (ω : SmoothTwoForm I M)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (hL : 2 < L)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {R : ℝ} (hR : L - 1 ≤ R) (hR₂ : 2 ≤ R) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 1)
    (hzT : Complex.equivRealProdCLM.symm z ∉ exchangeTruncation c R) (x : M) :
    ω.hamiltonianCurvature
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      z x = 0 := by
  set e := Complex.equivRealProdCLM
  rcases eq_or_ne (e.symm z) 0 with h₀ | h₀
  -- Near the capped puncture the datum vanishes.
  · have hz₀ : ‖e.symm z‖ < Real.exp (-(2 * π * (L - 1))) / 2 := by
      rw [h₀, norm_zero]
      positivity
    have hev := (continuous_norm.comp e.symm.continuous).continuousAt.eventually (gt_mem_nhds hz₀)
    refine ω.hamiltonianCurvature_eq_zero_of_eventuallyEq_zero ?_ ?_ x <;>
      exact hev.mono fun y hy ↦ funext fun x ↦ by
        simp [cappedExchangePerturbation_eq_zero (H := H) hL hc₀ hc₁ hy.le x]
  -- Near `z` the point stays outside the truncation, where the capped datum is the input-exchange
  -- datum with `H_0` replaced by `0`.
  have hn : ∀ᶠ y in 𝓝 z, e.symm y ∉ exchangeTruncation c R :=
    ((isClosed_exchangeTruncation c R).preimage e.symm.continuous).isOpen_compl.mem_nhds hzT
  have hK (v : ℂ) : (fun y x ↦ cappedExchangePerturbation H L c (e.symm y) x v) =ᶠ[𝓝 z]
      fun y x ↦ exchangePerturbation (update H zero 0) c (e.symm y) x v :=
    hn.mono fun y hy ↦ funext fun x ↦ by
      beta_reduce
      rw [cappedExchangePerturbation_of_notMem_exchangeTruncation hL hc₀ hc₁ hR hy x]
  rw [ω.hamiltonianCurvature_congr_of_eventuallyEq (hK 1) (hK Complex.I)]
  exact ω.hamiltonianCurvature_exchangePerturbation_eq_zero
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH zero)
    (forall_update_zero (P := fun f ↦ ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry f))
      contMDiff_const hHs zero) hc₀ hc₁ hR₂ ⟨h₀, hz⟩ hzT x

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

open Floer Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {L : ℝ}

/-- **The integrated curvature of the capped input-exchange family is bounded uniformly.** This is
the vector-space case of
`TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le`: for
the member `c ∈ [0, 1]` of the input-exchange family capped at `0` along a neck of length `L > 4`,
for period-one `C¹` Hamiltonians `H_q` on a symplectic vector space with `|H_q| ≤ B_q`, and every
map `u` into it, the integral of `|R_K(z, u(z))|` over the plane is at most `B_0 + ∑ q, B_q`. -/
theorem lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) (hL : 4 < L)
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (u : ℝ × ℝ → V) :
    ∫⁻ z, ‖ω.hamiltonianCurvature
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I)
        z (u z)‖ₑ ≤ ENNReal.ofReal (B zero) + ∑ q, ENNReal.ofReal (B q) := by
  simpa using ω.constSmooth.lintegral_enorm_hamiltonianCurvature_cappedExchangePerturbation_le hH
    (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hL hB hc₀ hc₁ u

/-- **The curvature of the capped family vanishes outside the truncation.** This is the
vector-space case of
`TauCeti.SmoothTwoForm.hamiltonianCurvature_cappedExchangePerturbation_eq_zero`: for period-one
`C¹` Hamiltonians, `L > 2`, `0 ≤ c ≤ 1` and `R ≥ max (L - 1) 2`, the curvature of the member `c`
of the capped family vanishes on the capped domain `ℂ ∖ {1}` outside the truncation with recentred
output end. -/
theorem hamiltonianCurvature_cappedExchangePerturbation_eq_zero (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) (hL : 2 < L)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {R : ℝ} (hR : L - 1 ≤ R) (hR₂ : 2 ≤ R) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 1)
    (hzT : Complex.equivRealProdCLM.symm z ∉ exchangeTruncation c R) (x : V) :
    ω.hamiltonianCurvature
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      z x = 0 := by
  simpa using ω.constSmooth.hamiltonianCurvature_cappedExchangePerturbation_eq_zero hH
    (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hL hc₀ hc₁ hR hR₂ hz
    hzT x

end TauCeti.SymplecticForm
