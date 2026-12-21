/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Uniformly bounded right inverses on `W^{1,p}` at the recentred output end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`, and its one-dimensional moduli spaces break off Floer cylinders at the
output end recentred at `c`, in the chart `ζ ↦ φ'_∞(ζ) + (c, 0)`. Let `u` solve the Floer equation
there and converge along the recentred output end to an orbit `x`, and let `v` be a Floer cylinder
breaking off there. Gluing the broken configuration starts from the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end
(`TauCeti.Floer.preglueAffineEnd`). The Newton iteration that corrects `w_R` to a solution works on
`W^{1,p}`, `p > 2`, and takes as its hypothesis a right inverse of the linearized operator
`D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) whose norm does not depend on `R` (in the
namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange`).

This file proves that if the realizations `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then so does `D_{w_R}` for every large
`R`, with a bound independent of `R`, for `2 ≤ p < ∞`
(`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`, in the
namespace `TauCeti.SymplecticForm`). It is the `W^{1,p}` counterpart of the right inverses on
`W^{1,2}` there,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`, and the
counterpart at the recentred output end of the right inverses on `W^{1,p}` at a fixed end of the
pair of pants, `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`, both in
the same namespace.

* **The far-end transfer on `W^{1,p}`.** On the part `s ≥ 0` of the recentred end the conformal
  factor `r √ρ` of the cylindrical metric read in the chart is at least `π`
  (`TauCeti.Floer.pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight`), and below
  it the end cutoff at the height `2` moved by `(c, 0)` vanishes to first order. So for `p ≥ 2` the
  `W^{1,p}` jet coefficient of the transfer with that cutoff is at most the jet coefficient of the
  `W^{1,2}` transfer (`TauCeti.Floer.norm_areaTransferCoeff_translate_endCutoff_le`), and the
  `W^{1,p}` transfer along the recentred end is a far-end transfer
  (`TauCeti.Floer.recenteredFarEndTransferW1p`), the counterpart of
  `TauCeti.Floer.recenteredFarEndTransfer` on `W^{1,2}`.
* **The conformal factor far out.** The cylindrical weight and its translate by `(c, 0)` have a
  ratio tending to `1` at infinity
  (`TauCeti.Floer.tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add`), so along the
  recentred end the conformal factor `r √ρ` tends to `2π √2`, its limit along the standard output
  end (`TauCeti.Floer.tendsto_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight`).
* **The coefficient fields.** The coefficient field along `w_R` is glued from those of `D_u` and of
  the rotated operator of `D_v`, compared through the jet coefficient of the `W^{1,2}` transfer
  along the recentred chart (in the namespace `TauCeti.SymplecticForm`,
  `exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued`).
  The `W^{1,p}` jet coefficient is that one times `(r √ρ) ^ (2 / p - 1)`, so through it the fields
  are glued from that of `D_u` and `(2π √2) ^ (2 / p - 1)` times the rotated field of `D_v`
  (`TauCeti.ConformalBandChart.tendstoUniformlyOn_comp_areaTransferCoeff`,
  `TauCeti.ConformalBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le`),
  and the linear gluing estimate on `W^{1,p}` at the recentred output end applies
  (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_recenteredEndGluing_w1p`). That
  estimate is the linear gluing estimate for an `Lᵖ` scale (in the namespace
  `TauCeti.ConformalBandChart.IsLpScale`,
  `exists_forall_ge_exists_rightInverse_jetOperator_endGluing`) for the area scale of the recentred
  chart and the far-end transfer on `W^{1,p}`.

For the input-exchange datum itself, which is `C²` on `S` and far out on the recentred output end
the translated pair-of-pants datum, the hypotheses on the data reduce to the regularity of the
Hamiltonians and of the structures
(`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_exchange`, in
the namespace `TauCeti.SymplecticForm`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the family
  behind the commutativity of the product.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-! ### The far-end transfer on `W^{1,p}` along the recentred output end -/

section FarEndTransferW1p

variable {p : ℝ≥0∞} {c : ℝ}

/-- Below the height `1` of the output end chart moved by `(c, 0)`, the jet coefficient of the
transfer with the end cutoff at the height `2` moved by `(c, 0)` vanishes. -/
theorem transferCoeff_translate_endCutoff_of_le_one {ζ : ℝ × ℝ} (hζ : ζ.1 ≤ 1) :
    ((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V) cylindricalWeight
      (fun z ↦ endCutoff inf 2 (z - (c, 0))) ζ = 0 := by
  rw [ConformalBandChart.transferCoeff_translate]
  simp only [add_sub_cancel_right]
  refine (positiveEndBandChart inf).transferCoeff_eq_zero_of_eq_zero ?_ ?_
  · rw [positiveEndBandChart_chart]
    exact endCutoff_positiveEndChart_eq_zero inf (by linarith)
  · rw [positiveEndBandChart_chart]
    exact fderiv_endCutoff_positiveEndChart_eq_zero inf (Or.inl (by linarith))

/-- For `p ≥ 2` and `|c| ≤ 1`, the `W^{1,p}` jet coefficient of the transfer along the output end
chart moved by `(c, 0)`, with the end cutoff at the height `2` moved by `(c, 0)`, is at most the
jet coefficient of the transfer: where the cutoff does not vanish, the conformal factor of the
cylindrical metric read in the chart is at least `π`. -/
theorem norm_areaTransferCoeff_translate_endCutoff_le (hc : |c| ≤ 1) (hp : 2 ≤ p)
    (ζ : ℝ × ℝ) :
    ‖((positiveEndBandChart inf).translate (c, 0)).areaTransferCoeff (V := V) p
        cylindricalWeight (fun z ↦ endCutoff inf 2 (z - (c, 0))) ζ‖ ≤
      ‖((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V) cylindricalWeight
        (fun z ↦ endCutoff inf 2 (z - (c, 0))) ζ‖ := by
  rcases le_or_gt 0 ζ.1 with hζ | hζ
  · have h := ConformalBandChart.norm_areaTransferCoeff_le_mul_norm_transferCoeff
      ((positiveEndBandChart inf).translate (c, 0)) (V := V) hp
      (fun z ↦ endCutoff inf 2 (z - (c, 0))) one_pos
      ((by linarith [Real.two_le_pi] : (1 : ℝ) ≤ π).trans
        (pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight hc hζ))
    rwa [Real.one_rpow, one_mul] at h
  · rw [ConformalBandChart.areaTransferCoeff_def,
      transferCoeff_translate_endCutoff_of_le_one (by linarith), smul_zero]

/-- For `p ≥ 2` and `0 ≤ c ≤ 1`, the `W^{1,p}` jet coefficient of the transfer along the output end
chart moved by `(c, 0)`, with the end cutoff at the height `2` moved by `(c, 0)`, is essentially
bounded. -/
theorem memLp_areaTransferCoeff_translate_endCutoff (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hp : 2 ≤ p) :
    MemLp (((positiveEndBandChart inf).translate (c, 0)).areaTransferCoeff (V := V) p
      cylindricalWeight fun z ↦ endCutoff inf 2 (z - (c, 0))) ∞ StripSobolev.stripMeasure := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_translate_endCutoff_le (V := V) hc₀ hc₁
  exact memLp_top_of_bound
    (((positiveEndBandChart inf).translate (c, 0)).aestronglyMeasurable_areaTransferCoeff
      isWeight_cylindricalWeight
      (memLp_transferCoeff_translate_endCutoff hc₀ hc₁).aestronglyMeasurable) τ
    (.of_forall fun ζ ↦ (norm_areaTransferCoeff_translate_endCutoff_le
      ((abs_of_nonneg hc₀).trans_le hc₁) hp ζ).trans (hτ ζ))

/-- Beyond the height `3` of the output end chart moved by `(c, 0)`, the `W^{1,p}` jet coefficient
of the transfer with the end cutoff at the height `2` moved by `(c, 0)` is that of the cutoff
`1`. -/
theorem areaTransferCoeff_translate_endCutoff_of_three_le {ζ : ℝ × ℝ} (hζ : 3 ≤ ζ.1) :
    ((positiveEndBandChart inf).translate (c, 0)).areaTransferCoeff (V := V) p cylindricalWeight
        (fun z ↦ endCutoff inf 2 (z - (c, 0))) ζ =
      ((positiveEndBandChart inf).translate (c, 0)).areaTransferCoeff p cylindricalWeight
        (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.areaTransferCoeff_def, ConformalBandChart.areaTransferCoeff_def,
    transferCoeff_translate_endCutoff_of_three_le hζ]

variable [Fact (1 ≤ p)]

/-- **The far-end transfer on `W^{1,p}` along the recentred output end.** For `0 ≤ c ≤ 1` and
`2 ≤ p < ∞`, the `W^{1,p}` transfer `W^{1,p}(ℝ × S¹) → W^{1,p}_0(S)` for the cylindrical metric
along the output end chart moved by `(c, 0)`, `ζ ↦ φ'_∞(ζ) + (c, 0)`, with the end cutoff of the
output end at the height `2` moved by `(c, 0)`, which vanishes below the height `1` of the recentred
end and is `1` beyond its height `3`. It is the counterpart on `W^{1,p}` of
`TauCeti.Floer.recenteredFarEndTransfer`. -/
noncomputable def recenteredFarEndTransferW1p (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hp : 2 ≤ p)
    (hpt : p ≠ ∞) :
    CylinderSobolev.W1p V p →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p :=
  ((positiveEndBandChart inf).translate (c, 0)).transferW1p isWeight_cylindricalWeight hpt
    (fun _ hξ hξp _ hz ↦ contDiffAt_comp_positiveEndBandChart_translate_bandCoord hξ hξp hz)
    ((contDiff_endCutoff inf 2).comp (contDiff_id.sub contDiff_const))
    (fun _ hz hzc ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff_two_sub hc₀ hc₁ hz hzc)
    (memLp_areaTransferCoeff_translate_endCutoff hc₀ hc₁ hp)

/-- As an `Lᵖ` jet, the far-end transfer on `W^{1,p}` along the recentred output end is the
`W^{1,p}` transfer along the output end chart moved by `(c, 0)` with the end cutoff at the height
`2` moved by `(c, 0)`. -/
@[simp]
theorem coe_recenteredFarEndTransferW1p (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hp : 2 ≤ p) (hpt : p ≠ ∞)
    (x : CylinderSobolev.W1p V p) :
    (recenteredFarEndTransferW1p hc₀ hc₁ hp hpt x : Lp (V × V × V) p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight)) =
      ((positiveEndBandChart inf).translate (c, 0)).areaTransfer isWeight_cylindricalWeight hpt
        (fun z ↦ endCutoff inf 2 (z - (c, 0))) (x : Lp (V × V × V) p StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferW1p _ _ _ _ _ _ _ x

end FarEndTransferW1p

/-! ### Gluing a cylinder operator into the recentred output end on `W^{1,p}` -/

/-- **Gluing a cylinder operator into the recentred output end, on `W^{1,p}`.** Let `0 ≤ c ≤ 1`
and `2 ≤ p < ∞`. Let `D` be a first-order operator on the pair of pants `S = ℂ ∖ {0, 1}`, realized
from `W^{1,p}_0(S, V)` to `Lᵖ(S, W)` of the cylindrical metric through a coefficient field `M` on
orthonormal jets, essentially bounded for the area measure, and let `D_N` be a first-order operator
on the cylinder `ℝ × S¹`, realized from `W^{1,p}(ℝ × S¹, V)` to `Lᵖ` through an essentially bounded
coefficient field `N`. Suppose that their ends match at the output end recentred at `c`: read along
the chart `ζ ↦ φ'_∞(ζ) + (c, 0)` with the `W^{1,p}` jet coefficient of the transfer with the cutoff
`1`, the coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to
`G(t)` as `s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` have bounded linear right inverses
`Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on `S` whose coefficient field `M'` is bounded by `B`, is within `δ` of
`M` where the height `s` on the recentred end is below `R`, and, read along the recentred chart, is
within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a bounded linear
right inverse `Lᵖ(S, W) → W^{1,p}_0(S, V)` of norm at most `C`. This is the counterpart at the
recentred output end of `exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_recenteredEndGluing_w1p
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ StripSobolev.stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦
      (M (((positiveEndBandChart inf).translate (c, 0)).chart (s, t))).comp
        (((positiveEndBandChart inf).translate (c, 0)).areaTransferCoeff p cylindricalWeight
          (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQ₁ : ((jetOperator p
      (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).comp Q₁ =
          ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p StripSobolev.stripMeasure N).comp
      (CylinderSobolev.W1p V p).subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (((positiveEndBandChart inf).translate (c, 0)).bandCoord z).1 < R →
          ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(M' (((positiveEndBandChart inf).translate (c, 0)).chart ζ)).comp
            (((positiveEndBandChart inf).translate (c, 0)).areaTransferCoeff p cylindricalWeight
              (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
        ((jetOperator p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M').comp
            (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).comp
              Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_translate_endCutoff_le (V := V) hc₀ hc₁
  have ha := ((positiveEndBandChart inf).translate (c, 0)).isLpScale_areaScale
    isWeight_cylindricalWeight (zero_lt_one.trans_le Fact.out).ne' hpt
  exact ha.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (Tr := recenteredFarEndTransferW1p hc₀ hc₁ hp hpt)
    (fun x ↦ by rw [coe_recenteredFarEndTransferW1p, ConformalBandChart.areaTransfer_apply,
      ConformalBandChart.areaLpEquiv_def])
    (memLp_areaTransferCoeff_translate_endCutoff hc₀ hc₁ hp)
    (fun ζ ↦ (norm_areaTransferCoeff_translate_endCutoff_le
      ((abs_of_nonneg hc₀).trans_le hc₁) hp ζ).trans (hτ ζ))
    (fun _ hζ ↦ areaTransferCoeff_translate_endCutoff_of_three_le hζ) hM hN hMG hNG hQ₁ hQ₂ B

end Floer

namespace SymplecticForm

open Floer ContinuousLinearMap

variable [FiniteDimensional ℝ V]

/-- **Uniformly bounded right inverses on `W^{1,p}` along the pair of pants pre-glued at a recentred
output end.** Let `2 ≤ p < ∞`. Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`, with the
linearized operators `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` of the cylindrical metric and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` having bounded right inverses instead of their `W^{1,2}`
realizations, there is a constant `C₁` such that for every large gluing parameter `R` the
linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end has a right inverse of
norm at most `C₁`. For `p > 2` these are the right inverses that the Newton iteration of gluing at
the output end of the input-exchange family takes as its hypothesis
(`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange`). -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ C₁ := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued ω hH hHs hc₀ hc₁
      hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  set Φc := (positiveEndBandChart inf).translate (c, 0)
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  have hNB := norm_endModelRotation_comp_floerJetCoeff_le ω (q := inf) hvB
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous (U := thricePuncturedSphereReal)
    (ρ := cylindricalWeight)
  -- The conformal factor `r √ρ` tends to `2π √2` along the recentred end, so the `W^{1,p}` jet
  -- coefficient of the transfer is eventually close to `l = (2π √2) ^ (2 / p - 1)` times that of
  -- the `W^{1,2}` one.
  have hlim := tendsto_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight c
  have hc : (0 : ℝ) < 2 * π * √2 := by positivity
  set l := (2 * π * √2) ^ (2 / p.toReal - 1)
  -- The limit of the coefficient fields is bounded on `[0, 1]`, as a uniform limit of the bounded
  -- rotated field.
  have hGB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := le_of_tendsto
    ((continuous_norm.tendsto _).comp (hNG.tendsto_at ht)) (.of_forall fun s ↦ hNB (s, t))
  have hMG' := Φc.tendstoUniformlyOn_comp_areaTransferCoeff (p := p) hc hlim hGB hMG
  -- The linear gluing estimate on `W^{1,p}` at the recentred end, with the cylinder piece `l`
  -- times the rotated field.
  obtain ⟨Q₂, hQ₂⟩ := exists_jetOperator_smul_endModelRotation_comp_floerJetCoeff_comp_eq_id ω inf
    (Hv := fun p ↦ positiveEndHamiltonian H inf p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    hJe hv hvB (Real.rpow_pos_of_pos hc _).ne' hQv
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ :=
    exists_forall_ge_exists_rightInverse_jetOperator_recenteredEndGluing_w1p hc₀ hc₁ hp hpt
      (hM.mono_ac_top hac) ((hRot.const_smul l).clm_comp ∞ hFv) hMG'
      (((uniformContinuous_const_smul l).comp_tendstoUniformlyOn hNG).congr
        (.of_forall fun s t _ ↦ by simp [smul_comp]))
      (Q₁ := Qu) (by rwa [floerConformalW1pOperator_def] at hQu) hQ₂ B
  -- Far out, fields within `η` of the rotated field through the `W^{1,2}` jet coefficient are
  -- within `δ` of `l` times it through the `W^{1,p}` jet coefficient.
  obtain ⟨η, hη, S, hS⟩ := Φc.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le
    (p := p) (V := V) (W := V) hc hlim (fun _ ↦ 1) ((1 + Bv) * Bv) hδ
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued (min η δ) (lt_min hη hδ), eventually_ge_atTop R₀, eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hR hRS
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ (hM'.mono_ac_top hac) (hac.ae_le hM'B)
    (hac.ae_le (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right _ _)))
    (hend.mono fun ζ h hζ ↦ by
      rw [Pi.smul_apply, smul_comp]
      exact hS ζ (hRS.trans hζ) _ _ (hNB _) ((h hζ).trans (min_le_left _ _)))
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

/-- **Uniformly bounded right inverses along the input-exchange family from regular pieces.** Let
`2 ≤ p < ∞` and `0 ≤ c ≤ 1`, let the Hamiltonians `H_q` be of period one and `C²`, and let the
structures `J` be `C¹` on `S = ℂ ∖ {0, 1}` and equal, at the points `ψ(ζ) = φ'_∞(ζ) + (c, 0)` of
the output end recentred at `c` with `ζ.1 ≥ R₁`, to a family `J_e(t)` of period one, which is
then `C¹` as `J` is. Let `u` solve on `S` the Floer equation of the member
`K_c = exchangePerturbation H c` of the input-exchange family and `v` be a Floer cylinder of the
end data `(J_e, H'_∞)`, converging in `C¹` at an exponential rate to the orbit `x` along `ψ` and as
`s → -∞`, as in
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`. If the
linearized operators `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have
bounded right inverses, then there is a constant `C₁` such that for every large `R` the linearized
operator along `w_R = preglueAffineEnd c 1 ∞ x u v R` has a right inverse of norm at most `C₁`.

This is that theorem for the input-exchange datum, which is `C²` on `S`
(`TauCeti.Floer.contDiffOn_uncurry_exchangePerturbation`) and far out on the recentred output end
the translated pair-of-pants datum
(`TauCeti.Floer.exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord`). -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_exchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V} (hJep : Periodic Je 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {R₁ : ℝ} (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ C₁ := by
  have hS (z) (hz : z ∈ thricePuncturedSphereReal) (y : V) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, y) :=
    prod_mem_nhds (isOpen_thricePuncturedSphereReal.mem_nhds hz) univ_mem
  -- The input-exchange datum is `C²` on `S`.
  have hK₂ (w : ℂ) := contDiffOn_uncurry_exchangePerturbation (n := 2) hH hHs c w
  -- Beyond the height `max R₁ 2` of the recentred output end, the recentred chart stays in `S`,
  -- where `u` solves the Floer equation, and the data are the translated pair-of-pants data.
  have hmem {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) :
      positiveEndChart inf ζ + (c, 0) ∈ thricePuncturedSphereReal :=
    positiveEndChart_inf_add_mem_thricePuncturedSphereReal ((abs_of_nonneg hc₀).trans_le hc₁)
      (by linarith [le_max_right R₁ 2])
  -- The end structures are `J` there, so they are `C¹` as `J` is on `S`.
  have hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap :=
    contDiff_uncurry_of_eq_positiveEndChart_inf_add
      (g := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJ (fun _ ↦ hmem)
      fun ζ hζ ↦ congrArg (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap)
        (hJeq ζ ((le_max_left R₁ 2).trans hζ))
  exact exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd ω hH
    (hHs inf) hc₀ hc₁ hJe hJep (fun z hz y ↦ hJ.contDiffAt (hS z hz y)) (le_max_right R₁ 2)
    (fun ζ hζ ↦ hJeq ζ ((le_max_left R₁ 2).trans hζ))
    (fun z hz y ↦ (hK₂ 1).contDiffAt (hS z hz y))
    (fun z hz y ↦ (hK₂ Complex.I).contDiffAt (hS z hz y))
    (fun ζ hζ ↦ exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord hc₀ hc₁
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith [le_max_right R₁ 2]))
    hx hxp hu (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _ (hmem hζ))) hv hvp hvF
    hvB hκ hux hdux hvx hdvx hM hp hpt hQu hQv

end SymplecticForm

end TauCeti
