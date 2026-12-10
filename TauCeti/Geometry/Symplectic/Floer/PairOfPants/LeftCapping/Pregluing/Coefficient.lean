/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.InputEnd
import TauCeti.MeasureTheory.Function.Holder

/-!
# The coefficient field along the capped input-exchange family pre-glued at its input end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), in the real
coordinates `ℝ × ℝ ≃ ℂ`, with the cylindrical weight `ρ_c` of the capped surface
(`TauCeti.Floer.cappedCylindricalWeight`). Let `u` solve the Floer equation of `K_c`, converging
along the input end at `1` to an orbit `x` of `H_1`, and let `v` be a Floer cylinder breaking off
there. The broken configuration is pre-glued by `w_R = preglueEnd 1 x u v R`
(`TauCeti.Floer.preglueEnd`), which is `u` up to the height `R - 1` of the input end and the
translate of `v` beyond `R + 1`.

This file checks that the coefficient field on conformal jets of `D_{w_R}`, for the weight `ρ_c`,
is *glued* from those of `D_u` and of `D_v`: for every `δ > 0` and every large `R`, it is
essentially bounded independently of `R` on the capped surface, within `δ` of that of `D_u` below
the height `R` of the input end, and, read along the band chart of the capped surface
(`TauCeti.Floer.cappedBandChart`), within `δ` of the rotated coefficient field of `D_v`
translated by `2R` beyond it
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedExchange`, in the
namespace `TauCeti.SymplecticForm`).
These are the hypotheses on the glued operator of the linear gluing theorems at the input end of
the capped surface
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq`), together
with the convergence of both coefficient fields to the end model of `x`, which they also need.

The statement reduces to the gluing of a Floer cylinder at an end of the pair of pants
(`TauCeti.SymplecticForm.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`).

* **The data.** Beyond the height `0` of the input end the capped datum is the pair-of-pants
  datum (`TauCeti.Floer.cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one`), and the
  capped surface contains the pair of pants `S = ℂ ∖ {0, 1}`, which misses only the point `0`.
* **The weights.** The weight `ρ_c(w) = max(|w|², 1/4)⁻¹ + |w - 1|⁻²` is at most the cylindrical
  weight `ρ(w) = |w|⁻² + |w - 1|⁻²` of the pair of pants, so on `S` the coefficient field for `ρ`
  is at most that for `ρ_c`; this turns the bound on `D_u` for `ρ_c` into the one for `ρ` which
  the pair-of-pants statement takes. The two weights agree off the disc `|w| < 1/2`
  (`TauCeti.Floer.cappedCylindricalWeight_eq_cylindricalWeight`), which contains the part of the
  input end beyond the height `0`, so there the coefficient fields and the jet coefficients of the
  transfer of the two weights agree.
* **The disc `|w| < 1/2`.** It lies below the height `0` of the input end, where `w_R` is `u`
  near every point for `R > 1`, so there the coefficient fields of `D_{w_R}` and of `D_u` are
  equal.

Fed into the linear gluing theorems, this gives the linear input of the Newton iteration that
glues the broken configuration: if `D_u` and `D_v` have bounded right inverses, then for every
large `R` the operator `D_{w_R}` has a right inverse bounded independently of `R`, and if they are
Fredholm, then `D_{w_R}` is Fredholm with `ind D_{w_R} = ind D_u + ind D_v`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedExchange`: the
  coefficient field along the capped input-exchange family pre-glued at its input end is glued.
* `exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_cappedExchange`
  gives uniformly bounded right inverses along it.
* `eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_cappedExchange`: the
  additivity of the index along it.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {c : ℝ}

/-! ### Comparing the two weights -/

/-- On the pair of pants, the cylindrical weight of the capped surface is at most the cylindrical
weight of the pair of pants. -/
private theorem cappedCylindricalWeight_le_cylindricalWeight {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) : cappedCylindricalWeight z ≤ cylindricalWeight z := by
  rw [cappedCylindricalWeight_apply, cylindricalWeight_apply]
  exact add_le_add_left (inv_anti₀ (Complex.normSq_pos.2 (mem_thricePuncturedSphereReal_iff.1 hz).1)
    (le_max_left _ _)) _

/-- **The coefficient field for the larger weight is the smaller one.** On the pair of pants, the
coefficient field of the linearized Floer operator on the conformal jets of its cylindrical weight
is at most that on the conformal jets of the cylindrical weight of the capped surface: the two
differ only in the factor `ρ^{-1/2}` of the zeroth-order part. -/
private theorem norm_floerConformalJetCoeff_cylindricalWeight_le (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤
      ‖ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt u z‖ := by
  have hρc : 0 < √(cappedCylindricalWeight z) := Real.sqrt_pos.2
    (isWeight_cappedCylindricalWeight.pos z
      (mem_cappedDomain.1 (thricePuncturedSphereReal_subset_cappedDomain hz)))
  have hρ : 0 < √(cylindricalWeight z) := Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos z hz)
  set l := √(cappedCylindricalWeight z) / √(cylindricalWeight z) with hl
  have hl1 : l ≤ 1 :=
    div_le_one_of_le₀ (Real.sqrt_le_sqrt (cappedCylindricalWeight_le_cylindricalWeight hz))
      hρ.le
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  -- Rescaling the value of the jet by `l` turns the weight `ρ_c` into `ρ`.
  have hw : ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z w =
      ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt u z (l • w.1, w.2) := by
    rw [floerConformalJetCoeff_apply, floerConformalJetCoeff_apply, map_smul, smul_smul, hl,
      inv_mul_eq_div, div_div_cancel_left₀ hρc.ne']
  have hn : ‖((l • w.1, w.2) : V × V × V)‖ ≤ ‖w‖ := by
    rw [Prod.norm_def, Prod.norm_def w]
    refine max_le_max ?_ le_rfl
    rw [norm_smul, Real.norm_of_nonneg (by rw [hl]; positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) hl1
  rw [hw]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

omit [FiniteDimensional ℝ V] in
/-- Beyond the height `0` of the input end, the jet coefficient of the transfer along the band
chart of the capped surface, for its cylindrical weight, is that along the positive end chart of
the input end of the pair of pants, for the cylindrical weight of the pair of pants. -/
private theorem transferCoeff_cappedBandChart_eq {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) (β : ℝ × ℝ → ℝ) :
    cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight β ζ =
      (positiveEndBandChart one).transferCoeff cylindricalWeight β ζ := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [cappedBandChart.transferCoeff_apply, (positiveEndBandChart one).transferCoeff_apply,
    cappedBandChart_chart, cappedBandChart_scale, positiveEndBandChart_chart,
    positiveEndBandChart_scale, cappedCylindricalWeight_positiveEndChart (by decide) hζ]

/-- **The disc `|w| < 1/2` lies below the input end.** At a point of the capped surface in the disc
`|w| < 1/2`, for `R > 1`, the coefficient field on conformal jets along the pre-glued map
`w_R = preglueEnd 1 x u v R` is that along `u`, for any weight and data. -/
private theorem floerConformalJetCoeff_preglueEnd_one_eq_of_norm_lt (ω : SymplecticForm V)
    (ρ : ℝ × ℝ → ℝ) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {x : ℝ → V}
    {u v : ℝ × ℝ → V} {R : ℝ} (hR : 1 < R) {z : ℝ × ℝ} (hz : z ∈ cappedDomain)
    (hz2 : ‖Complex.equivRealProdCLM.symm z‖ < 1 / 2) :
    ω.floerConformalJetCoeff ρ J Ks Kt (preglueEnd one x u v R) z =
      ω.floerConformalJetCoeff ρ J Ks Kt u z := by
  -- Beyond the height `0` of the input end, `|w - 1| < 1/2`, so `|w| > 1/2`.
  have h0 : (positiveEndCoord one z).1 ≤ 0 := not_lt.1 fun h ↦ by
    have h₁ := norm_sub_one_lt_of_pos_fst_positiveEndCoord_one h
    have h₂ := norm_sub_norm_le (1 : ℂ) (Complex.equivRealProdCLM.symm z)
    rw [norm_one, norm_sub_rev] at h₂
    linarith
  exact ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ J Ks Kt
    (preglueEnd_eventuallyEq_of_lt (ne_endCenter_one_of_mem_cappedDomain hz) (by linarith))

/-- Beyond the height `0` of the input end, the coefficient field on the conformal jets of the
cylindrical weight of the capped surface, read along its band chart, is that of the cylindrical
weight of the pair of pants, read along the positive end chart of the input end. -/
private theorem floerConformalJetCoeff_cappedCylindricalWeight_comp_transferCoeff
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (f : ℝ × ℝ → V)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    (ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt f (positiveEndChart one ζ)).comp
        (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) =
      (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt f (positiveEndChart one ζ)).comp
        ((positiveEndBandChart one).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) := by
  rw [ω.floerConformalJetCoeff_congr_weight J Ks Kt f
    (cappedCylindricalWeight_positiveEndChart (by decide) hζ), transferCoeff_cappedBandChart_eq hζ]

/-- Beyond the height `0` of the input end, read along its positive end chart, the capped
input-exchange datum is the pair-of-pants datum. -/
private theorem cappedExchangePerturbation_positiveEndChart_one {X : Type*}
    {H : Puncture → ℝ → X → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) (e : ℂ) :
    (fun y ↦ cappedExchangePerturbation H L c
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y e) =
      fun y ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y e
    := by
  have hpos : 0 < (positiveEndCoord one (positiveEndChart one ζ)).1 := by
    rwa [fst_positiveEndCoord_positiveEndChart]
  simp only [cappedExchangePerturbation_eq_of_pos_fst_positiveEndCoord_one (H := H) hL hc₀ hc₁ hpos]

/-- **The bound on `D_u` for the weight of the pair of pants.** On the pair of pants, the
coefficient field on the conformal jets of its cylindrical weight, of a `C¹` map along `C¹` data,
is essentially bounded if that of the cylindrical weight of the capped surface is essentially
bounded on the capped surface. -/
private theorem memLp_floerConformalJetCoeff_cylindricalWeight (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, u z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt u) ∞
      (volume.restrict cappedDomain)) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u) ∞
      (volume.restrict thricePuncturedSphereReal) := by
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  refine memLp_top_of_bound ((ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight hJ
    hKs hKt hu).aestronglyMeasurable hS)
    (lpNorm (ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt u) ∞
      (volume.restrict cappedDomain)) ?_
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae_restrict_of_subset
    thricePuncturedSphereReal_subset_cappedDomain (ae_le_lpNorm_exponent_top hM)] with z hz hzM
  exact (norm_floerConformalJetCoeff_cylindricalWeight_le ω J Ks Kt u hz).trans hzM

/-- **From the weight of the pair of pants to that of the capped surface.** For `R > 1`, let `M'`
and `M` be the coefficient fields on conformal jets along `w_R = preglueEnd 1 x u v R` and along
`u`. Essential bounds on the pair of pants, for its cylindrical weight, on `M'` and on `M' - M`
below the height `R` of the input end, together with an essential bound on `M` for the
cylindrical weight of the capped surface, give the same bounds on the capped surface for its
cylindrical weight. Off the disc `|w| < 1/2` the two weights agree, and on it `M' = M`. -/
private theorem ae_floerConformalJetCoeff_preglueEnd_one_cappedCylindricalWeight
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {x : ℝ → V}
    {u v : ℝ × ℝ → V} {R : ℝ} (hR : 1 < R) {B BM δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueEnd one x u v R) z‖ ≤ B)
    (hclose : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord one z).1 < R →
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueEnd one x u v R) z -
        ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ δ)
    (hM : ∀ᵐ z ∂volume.restrict cappedDomain,
      ‖ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt u z‖ ≤ BM) :
    (∀ᵐ z ∂volume.restrict cappedDomain,
      ‖ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt (preglueEnd one x u v R) z‖ ≤
        max B BM) ∧
    (∀ᵐ z ∂volume.restrict cappedDomain, (positiveEndCoord one z).1 < R →
      ‖ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt (preglueEnd one x u v R) z -
        ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt u z‖ ≤ δ) := by
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  have hU := isOpen_cappedDomain.measurableSet
  -- Both statements hold at almost every point of the capped surface, which lies in `S`.
  have hpt : ∀ᵐ z, z ∈ cappedDomain →
      ‖ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt (preglueEnd one x u v R) z‖ ≤
        max B BM ∧
      ((positiveEndCoord one z).1 < R →
        ‖ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt (preglueEnd one x u v R) z -
          ω.floerConformalJetCoeff cappedCylindricalWeight J Ks Kt u z‖ ≤ δ) := by
    filter_upwards [(ae_restrict_iff' hS).1 hB, (ae_restrict_iff' hS).1 hclose,
      (ae_restrict_iff' hU).1 hM, ae_mem_thricePuncturedSphereReal] with z hzB hzc hzM hzS hz
    rcases le_or_gt (1 / 2) ‖Complex.equivRealProdCLM.symm z‖ with h | h
    · have hρ := cappedCylindricalWeight_eq_cylindricalWeight h
      rw [ω.floerConformalJetCoeff_congr_weight J Ks Kt _ hρ,
        ω.floerConformalJetCoeff_congr_weight J Ks Kt u hρ]
      exact ⟨(hzB hzS).trans (le_max_left _ _), hzc hzS⟩
    · rw [floerConformalJetCoeff_preglueEnd_one_eq_of_norm_lt ω _ J Ks Kt hR hz h, sub_self,
        norm_zero]
      exact ⟨(hzM hz).trans (le_max_right _ _), fun _ ↦ hδ⟩
  refine ⟨?_, ?_⟩ <;> filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hpt] with z hz hzp
  exacts [(hzp hz).1, (hzp hz).2]

/-! ### The glued coefficient field -/

/-- **The linearized operator along the capped input-exchange family pre-glued at its input end is
glued.** For `L > 4`, `0 ≤ c ≤ 1` and one-periodic jointly `C²` Hamiltonians `H`, let `K_c` be the
capped input-exchange datum `TauCeti.Floer.cappedExchangePerturbation H L c` on the capped surface
`ℂ ∖ {1}`, and `J` structures `C¹` along the capped surface which are `J_1(t)` at the points of the
positive end chart `φ'_1` of the input end beyond the height `T₀ ≥ 2`, for a `C¹` family `J_1` of
period one. Let `x` be a one-periodic orbit of `H_1`, let `u` be `C¹` on the capped surface and a
solution of the Floer equation of `(J, K_c)` beyond the height `T₀` of the input end, and let `v`
be a `C¹` Floer cylinder for `J_1(t)` and `H_1(t) dt`, of period one in `t`, with bounded
coefficients. Suppose that `u ∘ φ'_1` converges to `x` in `C¹` at the exponential rate `κ > 0` as
`s → ∞`, and `v` as `s → -∞`, and that the coefficient field `M` of `D_u` on the conformal jets
of the cylindrical weight `ρ_c` of the capped surface is essentially bounded there.

Then the rotated coefficient field `N` of `D_v` is essentially bounded, `M` read along the band
chart of the capped surface and `N` converge to the end model of `x` as `s → +∞` and `s → -∞`,
and there is a bound `B` such that, for every `δ > 0` and every large `R`, the coefficient field of
`D_{w_R}` for the pre-glued map `w_R = TauCeti.Floer.preglueEnd 1 x u v R` is essentially bounded
by `B` on the capped surface, within `δ` of `M` below the height `R` of the input end, and, read
along the band chart, within `δ` of the translate `N(s - 2R, t)` beyond it. These are the
hypotheses of the linear gluing theorems at the input end of the capped surface
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq`). -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₁p : Periodic J₁ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀) (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = J₁ ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
      u) ∞ (volume.restrict cappedDomain)) :
    MemLp (fun ζ ↦ (endModelRotation one (fun t ↦ J₁ t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H one p.2) v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart one (s, t))).comp
          (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff one (fun t ↦ J₁ t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H one t)) (x t)) (0, t)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation one (fun t ↦ J₁ t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H one p.2) v ζ))
      (fun t ↦ endModelCoeff one (fun t ↦ J₁ t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H one t)) (x t)) (0, t)) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y
            Complex.I)
          (preglueEnd one x u v R)) ∞ (volume.restrict cappedDomain) ∧
      (∀ᵐ z ∂volume.restrict cappedDomain,
        ‖ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y
            Complex.I)
          (preglueEnd one x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict cappedDomain, (positiveEndCoord one z).1 < R →
        ‖ω.floerConformalJetCoeff cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y
              Complex.I)
            (preglueEnd one x u v R) z -
          ω.floerConformalJetCoeff cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y
              Complex.I)
            u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y
              Complex.I)
            (preglueEnd one x u v R) (positiveEndChart one ζ)).comp
              (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation one (fun t ↦ J₁ t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ H one p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  set Jl : ℝ × ℝ → V → V →L[ℝ] V := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap
  set Ks : ℝ × ℝ → V → ℝ :=
    fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1
  set Kt : ℝ × ℝ → V → ℝ :=
    fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I
  -- On the input end at `1` the end Hamiltonian is `H_1` itself.
  have hHe : positiveEndHamiltonian H one = H one :=
    positiveEndHamiltonian_of_endSign_eq_one _ endSign_one
  have hSU := thricePuncturedSphereReal_subset_cappedDomain
  have hJ' (z : ℝ × ℝ) (hz : z ∈ cappedDomain) (y : V) : ContDiffAt ℝ 1 (uncurry Jl) (z, y) := by
    simpa only [uncurry_def] using hJ z hz y
  have hK (z : ℝ × ℝ) (hz : z ∈ cappedDomain) (y : V) (e : ℂ) :=
    contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c (mem_cappedDomain.1 hz) y e
  -- The gluing of a Floer cylinder at the end `1` of the pair of pants.
  obtain ⟨hN, hMG, hNG, B, hB⟩ :=
    ω.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued hH one (hHs one) hJ₁
      hJ₁p (fun z hz y ↦ hJ z (hSU hz) y) hT₀ hJeq (fun z hz y ↦ hK z (hSU hz) y 1)
      (fun z hz y ↦ hK z (hSU hz) y Complex.I)
      (fun ζ hζ ↦ ⟨cappedExchangePerturbation_positiveEndChart_one (by linarith) hc₀ hc₁
        (by linarith) 1, cappedExchangePerturbation_positiveEndChart_one (by linarith) hc₀ hc₁
        (by linarith) Complex.I⟩) (by simpa only [hHe] using hx) hxp
      (hu.mono hSU) hF hv hvp (by simpa only [hHe] using hvF) (by simpa only [hHe] using hvB) hκ
      hux (by simpa only [hHe] using hdux) hvx (by simpa only [hHe] using hdvx)
      (memLp_floerConformalJetCoeff_cylindricalWeight ω (fun z hz ↦ hJ' z (hSU hz) _)
        (fun z hz ↦ hK z (hSU hz) _ 1) (fun z hz ↦ hK z (hSU hz) _ Complex.I) (hu.mono hSU) hM)
  simp only [hHe] at hN hMG hNG hB
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict cappedDomain,
      ‖ω.floerConformalJetCoeff cappedCylindricalWeight Jl Ks Kt u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  refine ⟨hN, hMG.congr ?_, hNG, max B BM, fun δ hδ ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with s hs t _
    exact (floerConformalJetCoeff_cappedCylindricalWeight_comp_transferCoeff ω Jl Ks Kt u hs).symm
  filter_upwards [hB δ hδ, eventually_ge_atTop 2] with R hR' hR
  obtain ⟨-, hBR, hclose, hchart⟩ := hR'
  obtain ⟨hBc, hclosec⟩ := ae_floerConformalJetCoeff_preglueEnd_one_cappedCylindricalWeight ω Jl
    Ks Kt (by linarith) hδ.le hBR hclose hMae
  -- The coefficient field along `w_R` is continuous on the capped surface.
  have hw₁ : ContDiffOn ℝ 1 (preglueEnd one x u v R) cappedDomain :=
    contDiffOn_preglueEnd_one_cappedDomain
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hHs one).of_le one_le_two) hx) hxp
      hv hvp (by linarith) hu
  have hcont := ω.continuousOn_floerConformalJetCoeff isWeight_cappedCylindricalWeight
    (fun z hz ↦ hJ' z (mem_cappedDomain.2 hz) _) (fun z hz ↦ hK z (mem_cappedDomain.2 hz) _ 1)
    (fun z hz ↦ hK z (mem_cappedDomain.2 hz) _ Complex.I)
    (by simpa only [← mem_cappedDomain, ofPred_mem_eq] using hw₁)
  simp only [← mem_cappedDomain, ofPred_mem_eq] at hcont
  refine ⟨memLp_top_of_bound (hcont.aestronglyMeasurable isOpen_cappedDomain.measurableSet) _ hBc,
    hBc, hclosec, ?_⟩
  filter_upwards [hchart] with ζ hζ hζR
  rw [floerConformalJetCoeff_cappedCylindricalWeight_comp_transferCoeff ω Jl Ks Kt _ (by linarith)]
  exact hζ hζR

/-- **Uniformly bounded right inverses along the capped input-exchange family pre-glued at its input
end.** Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedExchange`, if the
linearized operators `D_u : W^{1,2}_0(ℂ ∖ {1}) → L²(ℂ ∖ {1})` of the cylindrical weight of the
capped surface and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses, then there is a
constant `C₁` such that for every large gluing parameter `R` the linearized operator along the
pre-glued map `w_R = TauCeti.Floer.preglueEnd 1 x u v R` has a right inverse of norm at most
`C₁`. -/
theorem
    exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₁p : Periodic J₁ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀) (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = J₁ ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
      u) ∞ (volume.restrict cappedDomain))
    {Qu : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
        ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight,
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd one x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedExchange ω hH
      hHs hL hc₀ hc₁ hJ₁ hJ₁p hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx hdvx hM
  have hHv : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) (y : V) ↦ H one p.2 y) :=
    (hHs one).comp ((contDiff_fst.snd).prodMk contDiff_snd)
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB
  -- The linear gluing estimate, with the right inverse of `D_v` after the inverse rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing
    hM (hRot.clm_comp ∞ hFv) hMG hNG (Q₁ := Qu) (by rwa [floerConformalSobolevOperator_def] at hQu)
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg one _ ζ)
      (by rwa [floerSobolevOperator_def] at hQv)) B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hM'B hcore hend
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

/-- **The index along the capped input-exchange family pre-glued at its input end is additive.**
Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedExchange`, if the
linearized operators `D_u : W^{1,2}_0(ℂ ∖ {1}) → L²(ℂ ∖ {1})` of the cylindrical weight of the
capped surface and `D_v : W^{1,2}(ℝ × S¹) → L²` are Fredholm, then for every large gluing
parameter `R` the linearized operator `D_{w_R}` along the pre-glued map
`w_R = TauCeti.Floer.preglueEnd 1 x u v R` is Fredholm, and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₁p : Periodic J₁ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀) (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = J₁ ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
      u) ∞ (volume.restrict cappedDomain))
    (hDu : (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y
            Complex.I)
          (preglueEnd one x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y
              Complex.I)
            (preglueEnd one x u v R)).index =
          (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y
              Complex.I) u).index +
            (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ H one p.2) v).index := by
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedExchange ω hH
      hHs hL hc₀ hc₁ hJ₁ hJ₁p hJ hT₀ hJeq hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx hdvx hM
  have hHv : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) (y : V) ↦ H one p.2 y) :=
    (hHs one).comp ((contDiff_fst.snd).prodMk contDiff_snd)
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation `a' + b' J_t(v)` is invertible, so rotating `D_v` keeps it Fredholm of the same
  -- index.
  obtain ⟨hDv', hindv⟩ :=
    isFredholm_and_index_jetOperator_endModelRotation_comp one hRot hRot' hFv hDv
  -- The index additivity of the linear gluing at the input end of the capped surface.
  obtain ⟨δ, hδ, R₀, hglue⟩ := exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq
    hM (hRot.clm_comp ∞ hFv) hMG hNG hDu hDv' B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B hcore hend
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

end TauCeti.SymplecticForm
