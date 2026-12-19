/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.EndLinearization.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transfer
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.BandChart
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Linear gluing at an input end of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c j` of its input ends, of nonzero
scales `a j`, with an output end at `∞`; the associativity family of the pair-of-pants product
lives on such spheres. Its linearized Floer operators are realized on `W^{1,2}_0` of the cylindrical
weight `ρ = TauCeti.Floer.movingEndsWeight c`. The input end `i` is the end `0` of the pair of
pants moved by `A(w) = c i + a i w`, read in the chart `ψ_i = A ∘ φ'_0`
(`TauCeti.Floer.movingEndChart c a (some i)`). Let `u` solve the Floer equation far out on the input
end `i`, where the datum reads as `H(t) dt` with the structures `J_i(t)`, and converge there to an
orbit `x`, and let `v` be a Floer cylinder breaking off there. Gluing the broken configuration
starts from the map `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` pre-glued at the input end
(`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height `R - 1` of the end and the
translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration that corrects `w_R` to a solution
needs a right inverse of the linearized operator `D_{w_R}` whose norm does not depend on `R`.

This file proves that if `D_u` and the linearized operator `D_v` of the end datum along `v` have
bounded right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`:
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_movingEnds`
in the namespace `TauCeti.SymplecticForm`. It applies the linear gluing estimate at an end of a
sphere with moving input ends,
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`, whose hypotheses
on the coefficient fields are checked here: the coefficient field of `D_{w_R}` is *glued* from
those of `D_u` and of `D_v`
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`).

* **The rotation of the chart.** The derivative of `ψ_i` along `∂s`, divided by the conformal
  scale, is the unit tangent `|a i|⁻¹ a i τ₀` of the end, read as a complex number
  (`TauCeti.Floer.movingEndsInputUnitTangent`,
  `TauCeti.Floer.inv_scale_smul_fderiv_movingEndBandChart_chart`), for the unit tangent `τ₀` of
  `φ'_0` (`TauCeti.Floer.endUnitTangent`). So the cylinder operator glued in is `D_v` followed by
  the rotation of `J_i(t)` by this unit tangent, which depends only on the angular coordinate.
* **The operator read in the chart.** The chart `ψ_i` is holomorphic and pulls the datum back to
  `H(t) dt` beyond the height where the datum reads so, and the zeroth-order part of the linearized
  operator of the end datum along `f ∘ ψ_i` is `a C - b J C - b (dJ(·)) F(f)`
  (`TauCeti.SymplecticForm.floerLinearizationCoeff_comp_of_chart_eq_sub`). So the coefficient field
  on conformal jets along any map `f`, read in the chart, is the rotated coefficient field of the
  end datum along `f ∘ ψ_i`, up to `(1 + ‖J‖)² ‖dJ‖` times the Floer operator of the end datum
  (`norm_floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_sub_le`, in the namespace
  `TauCeti.SymplecticForm`), with equality along solutions. On the neck that Floer operator is the
  pre-gluing error, which is exponentially small
  (`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer`),
  and the coefficient field of the end datum along the pre-glued cylinder is close to the glued one
  (`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le`).
* **Back on the sphere.** Closeness in the chart becomes closeness on the sphere through the
  inverse of the jet coefficient of the transfer, of norm at most `2` where `r √ρ ≥ 1`, as on the
  part `s > 0` of every end (`TauCeti.Floer.one_le_movingEndBandChart_scale_mul_sqrt`).

The target is a symplectic vector space. These are the counterparts at an input end of the
statements at the output end in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Linearization`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal
open TauCeti.Complex (realChart)

namespace TauCeti

namespace Floer

/-- **The unit tangent of an input end of a sphere with moving input ends.** The input end of
scale `a` is the end `0` of the pair of pants moved by `w ↦ c + a w`, so the derivative of its
chart along `∂s` is `a` times that of the positive end chart `φ'_0`, read as complex numbers. Its
unit tangent at `ζ` is the unit tangent of `φ'_0` (`TauCeti.Floer.endUnitTangent`) rotated by the
argument of `a`: `|a|⁻¹ a τ₀(ζ)`. -/
noncomputable def movingEndsInputUnitTangent (a : ℂ) (ζ : ℝ × ℝ) : ℝ × ℝ :=
  ‖a‖⁻¹ • Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm (endUnitTangent zero ζ))

theorem movingEndsInputUnitTangent_def (a : ℂ) (ζ : ℝ × ℝ) :
    movingEndsInputUnitTangent a ζ =
      ‖a‖⁻¹ •
        Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm (endUnitTangent zero ζ)) :=
  (rfl)

/-- The unit tangent of an input end depends only on the angular coordinate. -/
theorem movingEndsInputUnitTangent_eq_of_snd_eq (a : ℂ) {ζ ζ' : ℝ × ℝ} (h : ζ.2 = ζ'.2) :
    movingEndsInputUnitTangent a ζ = movingEndsInputUnitTangent a ζ' := by
  rw [movingEndsInputUnitTangent_def, movingEndsInputUnitTangent_def,
    endUnitTangent_eq_of_snd_eq zero h]

/-- The unit tangent of an input end is continuous. -/
theorem continuous_movingEndsInputUnitTangent (a : ℂ) :
    Continuous (movingEndsInputUnitTangent a) := by
  have := continuous_endUnitTangent zero
  unfold movingEndsInputUnitTangent
  fun_prop

/-- **The unit tangent of an input end is a unit vector**, for a nonzero scale. -/
theorem fst_movingEndsInputUnitTangent_sq_add_snd_sq {a : ℂ} (ha : a ≠ 0) (ζ : ℝ × ℝ) :
    (movingEndsInputUnitTangent a ζ).1 ^ 2 + (movingEndsInputUnitTangent a ζ).2 ^ 2 = 1 := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hsq (z : ℂ) : (Complex.equivRealProdCLM z).1 ^ 2 + (Complex.equivRealProdCLM z).2 ^ 2 =
      ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.equivRealProdCLM_apply]
    ring
  have he : ‖Complex.equivRealProdCLM.symm (endUnitTangent zero ζ)‖ ^ 2 = 1 := by
    rw [← hsq, ContinuousLinearEquiv.apply_symm_apply, fst_endUnitTangent_sq_add_snd_sq]
  simp only [movingEndsInputUnitTangent_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow,
    ← mul_add, hsq, norm_mul, he, inv_pow]
  field_simp

/-- **The rotation part of the chart of an input end.** For a nonzero scale `a i`, the derivative
of the chart `ψ_i` of the input end `i` along `∂s`, divided by the conformal scale of its band
chart, is the unit tangent of the input end. -/
theorem inv_scale_smul_fderiv_movingEndBandChart_chart {ι : Type*} [Finite ι] {c a : ι → ℂ}
    {i : ι} (ha : ∀ j, some i = some j → a j ≠ 0) (ζ : ℝ × ℝ) :
    ((movingEndBandChart c a (some i) ha).scale ζ)⁻¹ •
        fderiv ℝ (movingEndBandChart c a (some i) ha).chart ζ (1, 0) =
      movingEndsInputUnitTangent (a i) ζ := by
  have := Fintype.ofFinite ι
  have hai : a i ≠ 0 := ha i rfl
  -- The conformal scale is `|a i|` times that of `φ'_0`.
  have hs :
      (movingEndBandChart c a (some i) ha).scale ζ = ‖a i‖ * positiveEndChartScale zero ζ := by
    rw [movingEndBandChart_scale, movingEndCenter_some, ← movingEndsInputBandChart_scale_eq hai,
      movingEndsInputBandChart_scale]
  -- The chart is `φ'_0` moved by `w ↦ c i + a i w`, whose derivative is multiplication by `a i`.
  have hd : fderiv ℝ (movingEndBandChart c a (some i) ha).chart ζ (1, 0) =
      Complex.equivRealProdCLM
        (a i * Complex.equivRealProdCLM.symm (fderiv ℝ (positiveEndChart zero) ζ (1, 0))) := by
    rw [movingEndBandChart_chart, movingEndChart_some,
      ← realChart_add_mul_comp_positiveEndChart_zero,
      fderiv_realChart_add_mul_comp_positiveEndChart,
      ContinuousLinearMap.comp_apply,
      TauCeti.Complex.fderiv_realChart_apply ((hasDerivAt_const_mul (a i)).const_add (c i))]
  rw [hs, hd, movingEndsInputUnitTangent_def, endUnitTangent_def]
  simp only [smul_apply, map_smul, mul_smul_comm, smul_smul, mul_inv]

/-- The chart of the input end `i` is the positive end chart `φ'_0` moved by `w ↦ c i + a i w`, at
every point. -/
private theorem movingEndChart_some_apply_eq {ι : Type*} {c a : ι → ℂ} (i : ι) (ζ : ℝ × ℝ) :
    movingEndChart c a (some i) ζ =
      realChart (fun w ↦ c i + a i * w) (positiveEndChart zero ζ) := by
  rw [movingEndChart_some, realChart_add_mul_positiveEndChart_zero]

/-- The chart of the input end `i` avoids the moved centre `c i + a i e_0` of the end. -/
private theorem equivRealProdCLM_symm_movingEndChart_some_ne {ι : Type*} {c a : ι → ℂ} {i : ι}
    (hai : a i ≠ 0) (ζ : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) ≠ c i + a i * zero.endCenter :=
  equivRealProdCLM_symm_ne_add_mul_endCenter hai (by
    rw [movingEndChart_some_apply_eq, TauCeti.Complex.realChart_sub_div_realChart_add_mul hai]
    exact equivRealProdCLM_symm_positiveEndChart_ne_endCenter zero ζ)

end Floer

namespace SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- **The linearized operator on an input end of a sphere with moving input ends, read in its
chart, off solutions.** Let the scales `a j` be nonzero and let the datum `w ↦ K(c i + a i w) ∘
(a i ·)` be `H(t) dt` beyond the height `T₀` of the end `0` of the pair of pants, for a period-one
`C²` Hamiltonian `H`, so that `K` reads as `H(t) dt` beyond the height `T₀` of the input end `i`;
let the structures be `J_i(t)` at the point `ψ_i(ζ)` of its chart, `ζ.1 ≥ T₀`, and let the weight
`ρ` be positive there. For a map `f` differentiable at `ψ_i(ζ)`, the coefficient field on conformal
jets at `ψ_i(ζ)`, composed with the jet coefficient of the transfer along the band chart of the
input end, differs from the coefficient field on jets of the end datum `(J_i(t), 0, H(t))` along
`f ∘ ψ_i` at `ζ`, followed by the rotation of `J_i(t)` by the unit tangent of the input end, by at
most `(1 + ‖J‖)² ‖dJ‖` times the Floer operator of the end datum along `f ∘ ψ_i` at `ζ`. -/
theorem norm_floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_sub_le [Finite ι]
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0) (i : ι) {ρ : ℝ × ℝ → ℝ}
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ji : ℝ → V → AlmostComplexStructure V}
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hJi : J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    (hρ : 0 < ρ (movingEndChart c a (some i) ζ)) {f : ℝ × ℝ → V}
    (hf : DifferentiableAt ℝ f (movingEndChart c a (some i) ζ)) :
    ‖(ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) f
          (movingEndChart c a (some i) ζ)).comp
            ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff ρ (fun _ ↦ 1) ζ) -
        ((Ji ζ.2 (f (movingEndChart c a (some i) ζ))).rotation
            (movingEndsInputUnitTangent (a i) ζ)).comp
          (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) (f ∘ movingEndChart c a (some i)) ζ)‖ ≤
      (1 + ‖(Ji ζ.2 (f (movingEndChart c a (some i) ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Ji ζ.2 y).toLinearMap.toContinuousLinearMap)
          (f (movingEndChart c a (some i) ζ))‖ *
        ‖ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (f ∘ movingEndChart c a (some i)) ζ‖ := by
  set Ψ := movingEndBandChart c a (some i) fun j _ ↦ ha j
  have hΨ : Ψ.chart = realChart (fun w ↦ c i + a i * w) ∘ positiveEndChart zero := by
    rw [movingEndBandChart_chart, movingEndChart_some, realChart_add_mul_comp_positiveEndChart_zero]
  -- On the end `0` the end Hamiltonian is `H` itself.
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ H) zero = H :=
    positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero
  -- The moved chart is holomorphic with nonzero derivative, and pulls `K` back to `H(t) dt`.
  have hψd : DifferentiableAt ℝ (realChart (fun w ↦ c i + a i * w) ∘ positiveEndChart zero) ζ := by
    rw [← hΨ]
    exact Ψ.differentiable_chart ζ
  have hψJ := isComplexLinearMap_fderiv_realChart_add_mul_comp_positiveEndChart zero (c i) (a i) ζ
  have hψ₀ := fderiv_realChart_add_mul_comp_positiveEndChart_ne_zero zero (c i) (ha i) ζ
  have hKs := perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineReal_of_le
    (K := K) (H := fun _ ↦ H) hKH hζ
  have hKt := perturbationPullback_realChart_add_mul_comp_positiveEndChart_stdComplexLineImag_of_le
    (K := K) (H := fun _ ↦ H) hKH hH hζ
  rw [hHe] at hKt
  rw [← movingEndBandChart_chart (some i) fun j _ ↦ ha j] at hJi hρ hf ⊢
  rw [hΨ] at hJi hf
  have hC := ω.floerLinearizationCoeff_comp_of_chart_eq_sub hHs hψd hψJ hψ₀ hJi hKs hKt hf
  have hFe := ω.floerOperator_comp_of_chart hHs hψd hψJ hψ₀ hJi hKs hKt hf
  rw [← hΨ] at hC hFe hJi hf
  rw [stdComplexLineReal] at hC hFe
  -- The Floer operator in the chart is `a F - b J F`, so `r ‖F‖ ≤ (1 + ‖J‖) ‖F_end‖`.
  have hF : Ψ.scale ζ * ‖ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) f (Ψ.chart ζ)‖ ≤
      (1 + ‖(J (Ψ.chart ζ) (f (Ψ.chart ζ))).toLinearMap.toContinuousLinearMap‖) *
        ‖ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (f ∘ Ψ.chart) ζ‖ := by
    rw [hFe]
    exact (J _ _).mul_norm_le_mul_norm_smul_sub_smul (Ψ.sq_scale ζ).symm (Ψ.scale_pos ζ) _
  have h := ω.norm_floerConformalJetCoeff_chart_comp_transferCoeff_sub_le Ψ
    (Je := fun p ↦ Ji p.2) hρ hJi.symm hC hF
  -- The rotation `r⁻¹ (a + b J)` of the chart is the rotation of `J` by the unit tangent.
  have hrot : (Ψ.scale ζ)⁻¹ • ((fderiv ℝ Ψ.chart ζ (1, 0)).1 • ContinuousLinearMap.id ℝ V +
      (fderiv ℝ Ψ.chart ζ (1, 0)).2 •
        (J (Ψ.chart ζ) (f (Ψ.chart ζ))).toLinearMap.toContinuousLinearMap) =
      (J (Ψ.chart ζ) (f (Ψ.chart ζ))).rotation (movingEndsInputUnitTangent (a i) ζ) := by
    rw [← inv_scale_smul_fderiv_movingEndBandChart_chart (c := c) (fun j _ ↦ ha j) ζ,
      AlmostComplexStructure.rotation_def]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul, Ψ]
  rw [hrot, hJi] at h
  exact h

omit [Fintype ι] in
/-- **A solution read in the chart of an input end.** Where the datum `K` reads as `H(t) dt` beyond
the height `T₀` of the input end `i`, a map `u` solving the Floer equation of `K` at `ψ_i(ζ)`,
`ζ.1 ≥ T₀`, for structures equal to `J_i(t)` there, reads in the chart as a solution of the end
equation of `(J_i(t), 0, H(t))` at `ζ`. -/
private theorem floerOperator_comp_movingEndChart_some_eq_zero (ω : SymplecticForm V)
    {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0) (i : ι) {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ji : ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hJeq : J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    (hu : DifferentiableAt ℝ u (movingEndChart c a (some i) ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (u ∘ movingEndChart c a (some i)) ζ = 0 := by
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ H) zero = H :=
    positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero
  have hHd (t : ℝ) : Differentiable ℝ (H t) :=
    (hHs.differentiable two_ne_zero).comp ((differentiable_const t).prodMk differentiable_id)
  rw [movingEndChart_some_apply_eq] at hJeq hu hF
  have h := ω.floerOperator_comp_realChart_add_mul_comp_positiveEndChart_eq_zero (ha i)
    (H := fun _ ↦ H) hKH hH hHd hζ hJeq hu hF
  rwa [hHe, realChart_add_mul_comp_positiveEndChart_zero, ← movingEndChart_some] at h

omit [Fintype ι] in
/-- **Exponential bounds on `[0, 1]` give uniform convergence at an input end.** If `u` read in the
chart `ψ_i` of the input end `i` and a map `v` of period one in `t` converge in `C¹` to the orbit
`x` of `H` at the exponential rate `κ > 0` on `t ∈ [0, 1]`, as `s → ∞` and `s → -∞`
respectively, then they and their derivatives converge uniformly in `t ∈ ℝ`. -/
private theorem tendstoUniformly_movingEndChart_some_and_cylinder_of_exp_bounds
    (ω : SymplecticForm V) {c a : ι → ℂ} (i : ι) {H : ℝ → V → ℝ} (hH : Periodic H 1)
    {x : ℝ → V} (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s)) :
    TendstoUniformly (fun s t ↦ (u ∘ movingEndChart c a (some i)) (s, t)) x atTop ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t))
        (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop ∧
      TendstoUniformly (fun s t ↦ v (s, t)) x atBot ∧
      TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
        (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot := by
  have hUp : ∀ s, Periodic (fun t ↦ (u ∘ movingEndChart c a (some i)) (s, t)) 1 := fun s t ↦ by
    simp only [Function.comp_apply, movingEndChart_add_one]
  have hgp : Periodic (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) 1 :=
    fun t ↦ by simp only [hH t, hxp t]
  have hctop := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hcbot := Real.tendsto_const_mul_exp_mul_atBot C hκ
  exact ⟨Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hUp hxp hctop hux,
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos
      (fderiv_add_snd_of_periodic_snd hUp) hgp hctop hdux,
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos hvp hxp hcbot hvx,
    Periodic.tendstoUniformly_of_forall_mem_Icc_norm_sub_le one_pos
      (fderiv_add_snd_of_periodic_snd hvp) hgp hcbot hdvx⟩

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- **The pre-glued map read in the chart of an input end.** For `R ≥ 1`, the map
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` read in the chart `ψ_i` of the input end `i` is the
pre-glued cylinder of `u ∘ ψ_i` and `v`, translated by `R`. -/
private theorem preglueAffineEnd_comp_movingEndChart_some {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0)
    (i : ι) {x : ℝ → V} (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R : ℝ} (hR : 1 ≤ R) :
    preglueAffineEnd (c i) (a i) zero x u v R ∘ movingEndChart c a (some i) =
      fun y ↦ preglue x (u ∘ movingEndChart c a (some i)) v R (y - (R, 0)) := by
  rw [movingEndChart_some, ← realChart_add_mul_comp_positiveEndChart_zero]
  exact preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart (ha i) hxp hvp hR

omit [Fintype ι] in
/-- **The linearized operator along a solution, read in the chart of an input end.** Where the
datum `K` reads as `H(t) dt` beyond the height `T₀` of the input end `i`, with structures `J_i(t)`
there, and `u` solves the Floer equation at `ψ_i(ζ)`, `ζ.1 ≥ T₀`, the coefficient field on
conformal jets along `u` at `ψ_i(ζ)`, composed with the jet coefficient of the transfer, is the
coefficient field of the end datum along `u ∘ ψ_i` at `ζ` followed by the rotation of `J_i(t)` by
the unit tangent of the input end. -/
private theorem floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_eq [Finite ι]
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0) (i : ι) {ρ : ℝ × ℝ → ℝ}
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ji : ℝ → V → AlmostComplexStructure V}
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hJi : J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    (hρ : 0 < ρ (movingEndChart c a (some i) ζ)) {u : ℝ × ℝ → V}
    (hu : DifferentiableAt ℝ u (movingEndChart c a (some i) ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ)).comp
          ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff ρ (fun _ ↦ 1) ζ) =
      ((Ji ζ.2 (u (movingEndChart c a (some i) ζ))).rotation
          (movingEndsInputUnitTangent (a i) ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (u ∘ movingEndChart c a (some i)) ζ) := by
  have h := ω.norm_floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_sub_le ha i hKH
    hH hHs hζ hJi hρ hu
  rw [floerOperator_comp_movingEndChart_some_eq_zero ω ha i hKH hH hHs hζ hJi hu hF, norm_zero,
    mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

omit [Fintype ι] in
/-- **Comparing rotated coefficient fields of the end datum.** Let `X` be within `e` of the
coefficient field on jets of the datum `(J_i(t), 0, H(t))` along `w` at `ζ`, followed by the
rotation of `J_i(t)` along `w` by a unit vector `τ`, and let `Y` be within `e'` of the same for `w'`
at a point `ζ'` with the same angular coordinate. If the two coefficient fields are within
`η ≤ 1` of each other and the second is bounded by `B`, then `X` and `Y` are within
`e + e' + (2 B + 2) η`. -/
private theorem norm_sub_le_of_rotation_comp_floerJetCoeff (ω : SymplecticForm V)
    {Ji : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} {w w' : ℝ × ℝ → V} {ζ ζ' : ℝ × ℝ}
    (ht : ζ.2 = ζ'.2) {τ : ℝ × ℝ} (hτ : τ.1 ^ 2 + τ.2 ^ 2 = 1) {X Y : V × V × V →L[ℝ] V}
    {e e' η B : ℝ}
    (hX : ‖X - ((Ji ζ.2 (w ζ)).rotation τ).comp
      (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w ζ)‖ ≤ e)
    (hY : ‖((Ji ζ'.2 (w' ζ')).rotation τ).comp
      (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w' ζ') - Y‖ ≤ e')
    (hδ : ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w ζ -
      ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w' ζ'‖ ≤ η) (hη : η ≤ 1)
    (hB : ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) w' ζ'‖ ≤ B) :
    ‖X - Y‖ ≤ e + e' + (2 * B + 2) * η :=
  norm_sub_le_of_comp_firstOrderJetCoeff (ω.floerJetCoeff_def _ _ _ _ _)
    (ω.floerJetCoeff_def _ _ _ _ _) (by
      rw [← ht]
      exact (Ji ζ.2 (w ζ)).norm_rotation_comp_sub_comp_le (Ji ζ.2 (w' ζ')) hτ _ _) hX hY hδ hη hB

/-- **The linearized operator along the pre-glued map on the neck of an input end, read in the
chart.** Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`, for
every `ε > 0` and every large `R`, at every point `ζ = (s, t)` with `s ≥ R - 1` and
`t ∈ [0, 1]`, the coefficient field on conformal jets along
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` at `ψ_i(ζ)`, composed with the jet coefficient of the
transfer, is within `ε` of the coefficient field of the end datum along the pre-glued cylinder of
`u ∘ ψ_i` and `v` at `(s - R, t)`, followed by the rotation of `J_i(t)` by the unit tangent: the
pre-gluing error read in the chart is exponentially small. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_preglueAffineEnd_comp_sub_le_of_neck
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 1 u (movingEndChart c a (some i) ζ))
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ s t : ℝ, R - 1 ≤ s → t ∈ Icc (0 : ℝ) 1 →
      ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) (s, t))).comp
            ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
              (movingEndsWeight c) (fun _ ↦ 1) (s, t)) -
        ((Ji t (preglue x (u ∘ movingEndChart c a (some i)) v R (s - R, t))).rotation
            (movingEndsInputUnitTangent (a i) (s, t))).comp
          (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x (u ∘ movingEndChart c a (some i)) v R)
            (s - R, t))‖ ≤ ε := by
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ H) zero = H :=
    positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero
  have hx1 : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le one_le_two) hx
  have hud (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : DifferentiableAt ℝ u (movingEndChart c a (some i) ζ) :=
    (hu ζ hζ).differentiableAt one_ne_zero
  obtain ⟨hUx, -, hvxu, -⟩ :=
    tendstoUniformly_movingEndChart_some_and_cylinder_of_exp_bounds ω i hH hxp hvp hκ hux hdux hvx
      hdvx
  -- The pre-gluing error read in the moved end chart is exponentially small beyond `T₀`.
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer
    (q := zero) (ha i) (H := fun _ ↦ H) (J := J) (Jq := Ji) hKH hH hHs
    (fun ζ hζ ↦ by rw [← movingEndChart_some_apply_eq]; exact hJeq ζ hζ) hJi.continuous
    (fun ζ hζ ↦ by rw [← movingEndChart_some_apply_eq]; exact hud ζ hζ.le)
    (fun ζ hζ ↦ by rw [← movingEndChart_some_apply_eq]; exact hF ζ hζ.le)
    (by rw [hHe]; exact hx) hxp hκ (by simpa only [movingEndChart_some_apply_eq] using hux)
    (by rw [hHe, realChart_add_mul_comp_positiveEndChart_zero, ← movingEndChart_some]; exact hdux)
    (.of_forall fun s t _ ↦ hv.differentiable one_ne_zero _) hvx (by rw [hHe]; exact hdvx) hvp
    (fun z _ ↦ by rw [hHe]; exact hvF z)
  rw [hHe, realChart_add_mul_comp_positiveEndChart_zero, ← movingEndChart_some] at hC'
  have hC'' : ∀ᶠ R in atTop, ∀ z ∈ Ioi T₀ ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ (fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap) p.2)
          (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (fun y ↦ preglue x (u ∘ movingEndChart c a (some i)) v R (y - (R, 0))) z‖ ≤
        C' * Real.exp (-(κ * R)) := by
    filter_upwards [hC', eventually_ge_atTop 1] with R hR hR1 z hz
    rw [← preglueAffineEnd_comp_movingEndChart_some ha i hxp hvp hR1]
    exact hR z hz
  filter_upwards [ω.eventually_forall_mul_norm_floerOperator_preglue_comp_sub_le
    (J := fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap) (H := H)
    (u := u ∘ movingEndChart c a (some i)) hJi hx1.continuous hvF hUx hvxu hκ hC'' hε,
    eventually_ge_atTop (T₀ + 2), eventually_ge_atTop 1] with R hRE hR hR1 s t hs ht
  have hW := preglueAffineEnd_comp_movingEndChart_some (c := c) ha i hxp hvp (u := u) hR1
  have hWst := congrFun hW (s, t)
  simp only [Function.comp_apply, Prod.mk_sub_mk, sub_zero] at hWst
  -- Off solutions, the chart estimate bounds the difference by the pre-gluing error.
  have hEw := ω.norm_floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_sub_le ha i
    hKH hH hHs (by dsimp only; linarith) (hJeq (s, t) (by dsimp only; linarith))
    (movingEndsWeight_pos c _) ((contDiffAt_preglueAffineEnd (n := 1) (ha i) hx1 hxp hv hvp
      hR1 (equivRealProdCLM_symm_movingEndChart_some_ne (ha i) (s, t))
      (hu (s, t) (by dsimp only; linarith))).differentiableAt one_ne_zero)
  have hFW : ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2)
      (fun y ↦ preglue x (u ∘ movingEndChart c a (some i)) v R (y - (R, 0))) (s, t) =
      ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x (u ∘ movingEndChart c a (some i)) v R)
        (s - R, t) :=
    ω.floerJetCoeff_comp_sub_eq (fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap) H _ R s t
  rw [hWst, hW, hFW] at hEw
  exact hEw.trans (hRE s t hs ht)

/-- **The coefficient field on the neck of an input end of a sphere with moving input ends.** Under
the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`, for
every `ε > 0` and every large `R`, at every point `ζ = (s, t)` of the neck `R - 1 ≤ s ≤ R + 1` of
the input end `i` with `t ∈ [0, 1]`, the coefficient field on conformal jets along the pre-glued
map `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` at `ψ_i(ζ)`, composed with the jet coefficient of
the transfer, is within `ε` of that along `u` if `s < R`, and of the rotated coefficient field of
`D_v` at `(s - 2R, t)` if `s ≥ R`. -/
private theorem eventually_forall_norm_floerConformalJetCoeff_preglueAffineEnd_comp_sub_le
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJip : Periodic Ji 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 1 u (movingEndChart c a (some i) ζ))
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.1 ≤ R + 1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
            (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ)‖ ≤ ε) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          ((Ji ζ.2 (v (ζ.1 - 2 * R, ζ.2))).rotation
              (movingEndsInputUnitTangent (a i) (ζ.1 - 2 * R, ζ.2))).comp
            (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤ ε) := by
  set ψ := movingEndChart c a (some i)
  obtain ⟨hUx, hdUx, hvxu, hdvxu⟩ :=
    tendstoUniformly_movingEndChart_some_and_cylinder_of_exp_bounds ω i hH hxp hvp hκ hux hdux hvx
      hdvx
  -- Far out the coefficient field along `U = u ∘ ψ_i` is bounded by `BU`, that along `v` by `B_v`.
  obtain ⟨BU, hBU⟩ := exists_eventually_forall_norm_floerJetCoeff_le ω hH hHs hJi hJip
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le one_le_two) hx).continuous hxp
    hUx hdUx
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hBU
  set BF := |BU| + |Bv|
  have hBF0 : 0 ≤ BF := by positivity
  obtain ⟨ε₁, hε₁, hε₁1, hε₁e⟩ : ∃ ε₁ > 0, ε₁ ≤ 1 ∧ (2 * BF + 2) * ε₁ ≤ ε / 2 :=
    ⟨min 1 (ε / (2 * (2 * BF + 2))), lt_min one_pos (by positivity), min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)⟩
  -- Along `w_R` the field read in the chart is the rotated coefficient field of the pre-glued
  -- cylinder, which is `ε₁`-close to the glued coefficient field of `U` and `v`.
  have hcl := ω.eventually_forall_norm_floerJetCoeff_preglue_sub_le
    (J := fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap) (H := H) hJi hHs
    (fun t ↦ funext fun y ↦ by simp only [hJip t]) hH hx hxp
    ((eventually_ge_atTop T₀).mono fun s hs t ↦ ((hu (s, t) hs).differentiableAt one_ne_zero).comp
      (s, t) ((contDiff_movingEndChart c a (some i) (n := 1)).differentiable one_ne_zero _))
    hUx hdUx (.of_forall fun s t ↦ hv.differentiable one_ne_zero _) hvxu hdvxu hε₁
  beta_reduce at hcl
  filter_upwards [hcl,
    eventually_forall_norm_floerConformalJetCoeff_preglueAffineEnd_comp_sub_le_of_neck ω ha i hKH
      hH hHs hJi hJeq hx hxp hu hF hv hvp hvF hκ hux hdux hvx hdvx (half_pos hε),
    eventually_ge_atTop (T₀ + 2), eventually_ge_atTop (s₀ + 1)] with R hRcl hEw hRT hRs
  rintro ⟨s, t⟩ hs hsN ht
  dsimp only at hs hsN ht ⊢
  have hcl' := hRcl (s - R, t)
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i) (s, t)
  refine ⟨fun hsR ↦ ?_, fun hsR ↦ ?_⟩
  · -- Below the height `R` the glued coefficient field is that along `U`, which is bounded; along
    -- `u` the field read in the chart is the rotated coefficient field of `U`.
    rw [uncurry_apply_pair, gluedCoeff_of_neg _ _ _ (by linarith : s - R < 0), curry_apply,
      sub_add_cancel] at hcl'
    have hEu := floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_eq ω ha i hKH hH hHs
      (by dsimp only; linarith) (hJeq (s, t) (by dsimp only; linarith))
      (movingEndsWeight_pos c _) ((hu (s, t) (by dsimp only; linarith)).differentiableAt
        one_ne_zero) (hF (s, t) (by dsimp only; linarith))
    have h := norm_sub_le_of_rotation_comp_floerJetCoeff ω (w := preglue x (u ∘ ψ) v R)
      (w' := u ∘ ψ) (ζ := (s - R, t)) (ζ' := (s, t)) rfl hτ (hEw s t hs ht)
      ((congrArg norm (sub_eq_zero.2 hEu.symm)).le.trans norm_zero.le) hcl' hε₁1 (B := BF)
      ((hs₀ s (by linarith) t ht).trans (by linarith [le_abs_self BU, abs_nonneg Bv]))
    linarith
  · -- Beyond the height `R` it is the translate of the coefficient field along `v`.
    rw [uncurry_apply_pair, gluedCoeff_of_nonneg _ _ _ (by linarith : 0 ≤ s - R), curry_apply,
      show s - R - R = s - 2 * R by ring] at hcl'
    rw [movingEndsInputUnitTangent_eq_of_snd_eq (a i) (show (s - 2 * R, t).2 = (s, t).2 from rfl)]
    have h := norm_sub_le_of_rotation_comp_floerJetCoeff ω (w := preglue x (u ∘ ψ) v R) (w' := v)
      (ζ := (s - R, t)) (ζ' := (s - 2 * R, t)) rfl hτ
      (hEw s t hs ht) (by rw [sub_self, norm_zero]) hcl' hε₁1 (B := BF)
      ((hvB (s - 2 * R, t)).trans (by linarith [le_abs_self Bv, abs_nonneg BU]))
    linarith

/-- **Closeness on the sphere from closeness in the chart of an input end.** Let `R > 1` and
`ε ≥ 0`, and suppose that at every point `ζ = (s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]` the
coefficient field on conformal jets along `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` at
`ψ_i(ζ)`, composed with the jet coefficient of the transfer along the band chart of the input end
`i`, is within `ε` of that along `u` if `s < R`, and of `N(s - 2R, t)` if `s ≥ R`, where
`‖N‖ ≤ B`. Then at a point `z` of the plane other than the center `c i`, below the height `R` of
the input end the two coefficient fields along `w_R` and along `u` are within `2 ε` of each
other, and beyond that height the one along `w_R` has norm at most `2 (B + ε)`. -/
private theorem norm_floerConformalJetCoeff_preglueAffineEnd_le_of_movingEndChart
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0) (i : ι)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {N : ℝ × ℝ → V × V × V →L[ℝ] V} {R ε B : ℝ} (hR : 1 < R) (hε : 0 ≤ ε)
    (hRn : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ)‖ ≤ ε) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ ε))
    (hNb : ∀ ζ, ‖N ζ‖ ≤ B) {z : ℝ × ℝ} (hzc : Complex.equivRealProdCLM.symm z ≠ c i) :
    (movingEndCoord c a (some i) z < R →
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd (c i) (a i) zero x u v R) z -
        ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ 2 * ε) ∧
    (R ≤ movingEndCoord c a (some i) z →
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd (c i) (a i) zero x u v R) z‖ ≤ 2 * (B + ε)) := by
  set Ψ := movingEndBandChart c a (some i) fun j _ ↦ ha j
  -- Read `z` in the chart of the input end, at a point `ζ` with angular coordinate in `[0, 1)`.
  set z' := realChart (fun w ↦ (w - c i) / a i) z
  have hz' : Complex.equivRealProdCLM.symm z' ≠ zero.endCenter := by
    rw [TauCeti.Complex.equivRealProdCLM_symm_realChart, endCenter_zero]
    exact div_ne_zero (sub_ne_zero.2 hzc) (ha i)
  set ζ := endBandCoord zero z' with hζdef
  have hζz : movingEndChart c a (some i) ζ = z := by
    rw [movingEndChart_some_apply_eq, positiveEndChart_endBandCoord zero hz',
      TauCeti.Complex.realChart_add_mul_realChart_sub_div (ha i)]
  have hζ1 : ζ.1 = movingEndCoord c a (some i) z := by
    rw [hζdef, endBandCoord_apply, movingEndCoord_some_eq_fst_positiveEndCoord]
  have hζ2 : ζ.2 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (endBandCoord_mem zero z').2
  -- Beyond the height `R - 1`, the jet coefficient of the transfer has an inverse of norm at
  -- most `2`.
  have h2 (A : V × V × V →L[ℝ] V) (hζ : R - 1 ≤ ζ.1) :
      ‖A‖ ≤ 2 * ‖A.comp (Ψ.transferCoeff (movingEndsWeight c) (fun _ ↦ 1) ζ)‖ :=
    Ψ.norm_le_two_mul_norm_comp_transferCoeff_one (by
      rw [movingEndBandChart_chart]
      exact one_le_movingEndBandChart_scale_mul_sqrt (some i) _ (by linarith)) A
  refine ⟨fun hzR ↦ ?_, fun hzR ↦ ?_⟩
  · rcases lt_or_ge (movingEndCoord c a (some i) z) (R - 1) with h | h
    · -- Below the height `R - 1` the map `w_R` is `u` near `z`.
      rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
        (preglueAffineEnd_eventuallyEq_of_lt (ha i)
          (by rwa [endCenter_zero, mul_zero, add_zero])
          (by rwa [← movingEndCoord_some_eq_fst_positiveEndCoord])), sub_self, norm_zero]
      linarith
    · rw [← hζz]
      refine (h2 _ (by rw [hζ1]; exact h)).trans ?_
      rw [sub_comp]
      linarith [(hRn ζ (by rw [hζ1]; exact h) hζ2).1 (by rw [hζ1]; exact hzR)]
  · rw [← hζz]
    refine (h2 _ (by rw [hζ1]; linarith)).trans ?_
    have h := (hRn ζ (by rw [hζ1]; linarith) hζ2).2 (by rw [hζ1]; exact hzR)
    have hN' := hNb (ζ.1 - 2 * R, ζ.2)
    have := norm_le_norm_add_norm_sub' ((ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
        (Ψ.transferCoeff (movingEndsWeight c) (fun _ ↦ 1) ζ)) (N (ζ.1 - 2 * R, ζ.2))
    linarith

/-- **The glued coefficient field on a sphere with moving input ends, from closeness in the chart
of an input end.** Let `(J, K_s, K_t)` be data on the sphere minus the centers, `J` of class `C¹`
and `K_s`, `K_t` of class `C²`, let `R > 1`, let the map
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` be `C¹` on the sphere minus the centers, let the
coefficient field along `u` be essentially bounded by `B_M`, and let `‖N‖ ≤ B_N`. If at every
point `ζ = (s, t)` with `s ≥ R - 1` and `t ∈ [0, 1]` the coefficient field along `w_R` read in the
chart of the input end `i` is within `min δ 1 / 2` of that along `u` if `s < R` and of
`N(s - 2R, t)` if `s ≥ R`, then the former is essentially bounded by
`max (B_M + 1) (2 (B_N + 1))`, within `δ` of the latter below the height `R` of the input end, and
within `δ` of `N(s - 2R, t)` in the chart beyond it. -/
private theorem memLp_and_ae_floerConformalJetCoeff_preglueAffineEnd_of_movingEndChart
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0) (i : ι)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    {R : ℝ} (hR : 1 < R) {x : ℝ → V} {u v : ℝ × ℝ → V}
    (hw : ContDiffOn ℝ 1 (preglueAffineEnd (c i) (a i) zero x u v R)
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    {N : ℝ × ℝ → V × V × V →L[ℝ] V} {BN : ℝ} (hNb : ∀ ζ, ‖N ζ‖ ≤ BN)
    {BM : ℝ} (hMae : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ BM)
    {δ : ℝ} (hδ : 0 < δ)
    (hRn : ∀ ζ : ℝ × ℝ, R - 1 ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      (ζ.1 < R →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          (ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ)‖ ≤ min δ 1 / 2) ∧
      (R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ min δ 1 / 2)) :
    MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueAffineEnd (c i) (a i) zero x u v R)) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) ∧
    (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueAffineEnd (c i) (a i) zero x u v R) z‖ ≤ max (BM + 1) (2 * (BN + 1))) ∧
    (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      movingEndCoord c a (some i) z < R →
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd (c i) (a i) zero x u v R) z -
        ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
    (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
      ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
            ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
              (movingEndsWeight c) (fun _ ↦ 1) ζ) -
        N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) := by
  have hΩ := isWeight_movingEndsWeight c
  have hUm := hΩ.isOpen.measurableSet
  have hpt (z : ℝ × ℝ) (hz : z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) :=
    norm_floerConformalJetCoeff_preglueAffineEnd_le_of_movingEndChart ω ha i hR
      (by positivity : 0 ≤ min δ 1 / 2) hRn hNb (hz i)
  -- The coefficient field along `w_R` is continuous on the sphere minus the centers, and bounded.
  have hM'B : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueAffineEnd (c i) (a i) zero x u v R) z‖ ≤ max (BM + 1) (2 * (BN + 1)) := by
    filter_upwards [ae_restrict_mem hUm, hMae] with z hz hMz
    rcases lt_or_ge (movingEndCoord c a (some i) z) R with h | h
    · refine le_max_of_le_left ?_
      linarith [norm_le_norm_add_norm_sub' (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueAffineEnd (c i) (a i) zero x u v R) z)
        (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z),
        (hpt z hz).1 h, min_le_right δ 1]
    · exact le_max_of_le_right (((hpt z hz).2 h).trans (by linarith [min_le_right δ 1]))
  have hM'c := ω.continuousOn_floerConformalJetCoeff hΩ
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks := Ks) (Kt := Kt)
    (u := preglueAffineEnd (c i) (a i) zero x u v R) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _) hw
  refine ⟨memLp_top_of_bound (hM'c.aestronglyMeasurable hUm) _ hM'B, hM'B, ?_,
    (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun ζ hζ hζR ↦
      ((hRn ζ (by linarith) hζ.2).2 hζR).trans (by linarith [min_le_left δ 1])⟩
  filter_upwards [ae_restrict_mem hUm] with z hz hzR
  exact ((hpt z hz).1 hzR).trans (by linarith [min_le_left δ 1])

/-- **Beyond the neck the glued coefficient field is the translated cylinder field.** Where the
datum `K` reads as `H(t) dt` beyond the height `T₀` of the input end `i`, with structures `J_i(t)`
there, and `v` is a Floer cylinder of `(J_i(t), 0, H(t))`, then for `R ≥ 1` at every point `ζ` with
`ζ.1 ≥ T₀` and `ζ.1 > R + 1` the coefficient field along
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` read in the chart of the input end is the rotated
coefficient field of `D_v` at `(ζ.1 - 2R, ζ.2)`. -/
private theorem floerConformalJetCoeff_preglueAffineEnd_comp_eq_of_add_one_lt
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Ji : ℝ → V → AlmostComplexStructure V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx1 : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 1 u (movingEndChart c a (some i) ζ))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {R : ℝ} (hR1 : 1 ≤ R) {ζ : ℝ × ℝ} (hζT : T₀ ≤ ζ.1) (hζN : R + 1 < ζ.1) :
    (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
          ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
            (movingEndsWeight c) (fun _ ↦ 1) ζ) =
      ((Ji ζ.2 (v (ζ.1 - 2 * R, ζ.2))).rotation
          (movingEndsInputUnitTangent (a i) (ζ.1 - 2 * R, ζ.2))).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ.1 - 2 * R, ζ.2)) := by
  have hwd : DifferentiableAt ℝ (preglueAffineEnd (c i) (a i) zero x u v R)
      (movingEndChart c a (some i) ζ) :=
    (contDiffAt_preglueAffineEnd (n := 1) (ha i) hx1 hxp hv hvp hR1
      (equivRealProdCLM_symm_movingEndChart_some_ne (ha i) ζ) (hu ζ hζT)).differentiableAt
        one_ne_zero
  have h := ω.norm_floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_sub_le ha i
    hKH hH hHs hζT (hJeq ζ hζT) (movingEndsWeight_pos c _) hwd
  -- Near `ζ`, the pre-glued map read in the chart is the translate of `v`.
  have hev : preglueAffineEnd (c i) (a i) zero x u v R ∘ movingEndChart c a (some i) =ᶠ[𝓝 ζ]
      fun y ↦ v (y - (2 * R, 0)) := by
    rw [movingEndChart_some, ← realChart_add_mul_comp_positiveEndChart_zero]
    exact preglueAffineEnd_comp_realChart_add_mul_comp_positiveEndChart_eventuallyEq (ha i) hxp hvp
      (by linarith) hζN
  have hJ' : ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglueAffineEnd (c i) (a i) zero x u v R ∘
        movingEndChart c a (some i)) ζ =
      ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ.1 - 2 * R, ζ.2) :=
    (ω.floerJetCoeff_congr_of_eventuallyEq _ _ _ hev).trans
      (ω.floerJetCoeff_translate_comp_sub (fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap)
        (fun p ↦ H p.2) v (2 * R) ζ)
  have hF' : ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglueAffineEnd (c i) (a i) zero x u v R ∘
        movingEndChart c a (some i)) ζ = 0 :=
    ((ω.floerOperator_congr_of_eventuallyEq _ _ _ hev).trans
      (ω.floerOperator_translate_comp_sub (fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap)
        (fun p ↦ H p.2) v (2 * R) ζ)).trans (hvF _)
  rw [hJ', hF', norm_zero, mul_zero] at h
  -- The structures along `w_R` there are those along the translate of `v`.
  have hwv : preglueAffineEnd (c i) (a i) zero x u v R (movingEndChart c a (some i) ζ) =
      v (ζ.1 - 2 * R, ζ.2) := by
    rw [movingEndChart_some_apply_eq]
    exact preglueAffineEnd_realChart_add_mul_positiveEndChart_of_add_one_le (ha i) hxp hvp
      (by linarith) hζN.le ζ.2
  rw [hwv, movingEndsInputUnitTangent_eq_of_snd_eq (a i)
    (show ζ.2 = (ζ.1 - 2 * R, ζ.2).2 from rfl)] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **The ends of `D_u` and of the rotated `D_v` at an input end.** Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`, the
coefficient field of `D_u` read in the chart of the input end `i` converges as `s → ∞`, and the
coefficient field of `D_v` followed by the rotation of `J_i(t)` along `v` by the unit tangent of
the input end converges as `s → -∞`, uniformly for `t ∈ [0, 1]`, to the same limit: the end model of
`x` rotated by the unit tangent. -/
private theorem tendstoUniformlyOn_floerConformalJetCoeff_movingEndChart_some_and_rotation
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJip : Periodic Ji 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ContDiffAt ℝ 1 u (movingEndChart c a (some i) ζ))
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s)) :
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) (s, t))).comp
          ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff (movingEndsWeight c)
            (fun _ ↦ 1) (s, t)))
      (fun t ↦ ((Ji t (x t)).rotation (movingEndsInputUnitTangent (a i) (0, t))).comp
        (stationaryJetCoeff (fun t ↦ Ji t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
          (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ))
      (fun t ↦ ((Ji t (x t)).rotation (movingEndsInputUnitTangent (a i) (0, t))).comp
        (stationaryJetCoeff (fun t ↦ Ji t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) atBot (Icc 0 1) := by
  have hxc : Continuous x :=
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le one_le_two) hx).continuous
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  obtain ⟨hUx, hdUx, hvxu, hdvxu⟩ :=
    tendstoUniformly_movingEndChart_some_and_cylinder_of_exp_bounds ω i hH hxp hvp hκ hux hdux hvx
      hdvx
  refine ⟨(ω.tendstoUniformlyOn_rotation_comp_floerJetCoeff hH hHs hJi hJip hxc hxp
    (c := fun t ↦ movingEndsInputUnitTangent (a i) (0, t)) (fun t ↦ hτ _) hUx hdUx).congr ?_,
    (ω.tendstoUniformlyOn_rotation_comp_floerJetCoeff hH hHs hJi hJip hxc hxp
      (c := fun t ↦ movingEndsInputUnitTangent (a i) (0, t)) (fun t ↦ hτ _) hvxu hdvxu).congr
      (.of_forall fun s t _ ↦ ?_)⟩
  · -- Along `u`, which solves the Floer equation, the field read in the chart is the rotated
    -- coefficient field of the end datum.
    filter_upwards [eventually_ge_atTop T₀] with s hs t _
    dsimp only
    rw [floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_eq ω ha i hKH hH hHs hs
      (hJeq (s, t) hs) (movingEndsWeight_pos c _) ((hu (s, t) hs).differentiableAt one_ne_zero)
      (hF (s, t) hs), movingEndsInputUnitTangent_eq_of_snd_eq (a i)
        (show (s, t).2 = (0, t).2 from rfl), Function.comp_apply]
  · rw [Function.curry_apply, movingEndsInputUnitTangent_eq_of_snd_eq (a i)
      (show (s, t).2 = (0, t).2 from rfl)]

/-- **The linearized operator along a sphere with moving input ends pre-glued at an input end is
glued.** Let the scales `a j` be nonzero and the discs `|w - c j| < |a j| / 2` pairwise disjoint.
Let `(J, K_s, K_t)`, with `K_s = K(·)(1)` and `K_t = K(·)(i)`, be data on the sphere minus the
centers, `J` of class `C¹` and `K_s`, `K_t` of class `C²`, such that beyond the height `T₀ > 0` of
the input end `i` the structures are `J_i(t)`, for a `C¹` family `J_i` of period one, and the datum
`w ↦ K(c i + a i w) ∘ (a i ·)` is `H(t) dt` on the end `0` of the pair of pants, for a period-one
`C²` Hamiltonian `H`. Let `u`, `C¹` on the sphere minus the centers, solve the Floer equation
beyond the height `T₀` of the input end, and let `v` be a `C¹` Floer cylinder of
`(J_i(t), 0, H(t))`, of period one in `t`, with bounded coefficients. Suppose that `u` read in the
chart `ψ_i` of the input end converges in `C¹` to an orbit `x` of `H` at the exponential rate
`κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that the coefficient field of `D_u` for the weight
`ρ = movingEndsWeight c` is essentially bounded.

Let `N` be the coefficient field of `D_v` followed by the rotation of `J_i(t)` along `v` by the
unit tangent of the input end. Then `N` is essentially bounded, the coefficient field of `D_u`
read in the chart and `N` at `s = -∞` converge to the same limit, the end model of `x` rotated by
the unit tangent, and there is a bound `B` such that, for every `δ > 0` and every large `R`, the
coefficient field of `D_{w_R}` along `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` is
essentially bounded by `B`, within `δ` of that of `D_u` below the height `R` of the input end, and,
read in the chart, within `δ` of the translate `N(s - 2R, t)` beyond it: the hypotheses of the
linear gluing estimate at the input end `i`
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`). -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJip : Periodic Ji 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) (z, y))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})) :
    MemLp (fun ζ ↦ ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) (s, t))).comp
          ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff (movingEndsWeight c)
            (fun _ ↦ 1) (s, t)))
      (fun t ↦ ((Ji t (x t)).rotation (movingEndsInputUnitTangent (a i) (0, t))).comp
        (stationaryJetCoeff (fun t ↦ Ji t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
          (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ))
      (fun t ↦ ((Ji t (x t)).rotation (movingEndsInputUnitTangent (a i) (0, t))).comp
        (stationaryJetCoeff (fun t ↦ Ji t (x t))
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) (0, t))) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R)) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) ∧
      (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
        ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
        movingEndCoord c a (some i) z < R →
        ‖ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (c i) (a i) zero x u v R) z -
          ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          ((Ji ζ.2 (v (ζ.1 - 2 * R, ζ.2))).rotation
              (movingEndsInputUnitTangent (a i) (ζ.1 - 2 * R, ζ.2))).comp
            (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ H p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ) := by
  have hΩ := isWeight_movingEndsWeight c
  have hx1 : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le one_le_two) hx
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  -- Beyond the height `0` the chart of the input end lands in the sphere minus the centers.
  have hu' (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) : ContDiffAt ℝ 1 u (movingEndChart c a (some i) ζ) := by
    refine hu.contDiffAt (hΩ.isOpen.mem_nhds fun j ↦ ?_)
    have h := equivRealProdCLM_symm_movingEndsInputBandChart_chart_ne (ha i) hsep
      (hT₀.trans_le hζ) j
    rwa [movingEndsInputBandChart_chart] at h
  obtain ⟨hRot, -, hFv⟩ := ω.memLp_rotation_and_floerJetCoeff (Hv := fun p ↦ H p.2)
    (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) hτ hvB
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  obtain ⟨hMG, hNG⟩ := tendstoUniformlyOn_floerConformalJetCoeff_movingEndChart_some_and_rotation ω
    ha i hKH hH hHs hJi hJip hJeq hx hxp hu' hF hvp hκ hux hdux hvx hdvx
  refine ⟨hRot.clm_comp ∞ hFv, hMG, hNG, max (BM + 1) (2 * ((1 + Bv) * Bv + 1)),
    fun δ hδ ↦ ?_⟩
  filter_upwards [eventually_forall_norm_floerConformalJetCoeff_preglueAffineEnd_comp_sub_le ω ha i
    hKH hH hHs hJi hJip hJeq hx hxp hu' hF hv hvp hvF hvB hκ hux hdux hvx hdvx
    (by positivity : 0 < min δ 1 / 2), eventually_ge_atTop (T₀ + 2)] with R hRn hRbig
  have hR1 : 1 < R := by linarith
  refine memLp_and_ae_floerConformalJetCoeff_preglueAffineEnd_of_movingEndChart ω ha i hJ hKs hKt
    hR1 (contDiffOn_preglueAffineEnd (ha i) hx1 hxp hv hvp hR1.le hΩ.isOpen
      (fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) hu)
    (N := fun ζ ↦ ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
      (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v ζ))
    (fun ζ ↦ ω.norm_rotation_comp_floerJetCoeff_le (hτ ζ) (hvB ζ)) hMae hδ fun ζ hζ ht ↦ ?_
  -- On the neck the estimates in the chart apply; beyond it `w_R` is the translate of `v`.
  rcases le_or_gt ζ.1 (R + 1) with hζN | hζN
  · exact hRn ζ hζ hζN ht
  · refine ⟨fun h ↦ absurd h (by linarith), fun _ ↦ ?_⟩
    rw [floerConformalJetCoeff_preglueAffineEnd_comp_eq_of_add_one_lt ω ha i hKH hH hHs hJeq hx1
      hxp hu' hv hvp hvF hR1.le (by linarith) hζN, sub_self, norm_zero]
    positivity

/-- **Uniformly bounded right inverses along a sphere with moving input ends pre-glued at an input
end.** Let the scales `a j` be nonzero and the discs `|w - c j| < |a j| / 2` pairwise disjoint and
contained in the disc `|w| ≤ 2 exp (2π)`, as along the associativity path. Let `(J, K)`, `u`, `x`
and `v` be as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`: data
on the sphere minus the centers which beyond the height `T₀ > 0` of the input end `i` read as the
end datum `H(t) dt` with the structures `J_i(t)`, a map `u` solving the Floer equation there and
converging exponentially to the orbit `x`, and a Floer cylinder `v` of the end datum breaking off
there. If the linearized operators `D_u : W^{1,2}_0 → L²` on the sphere minus the centers, for the
weight `movingEndsWeight c`, and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses, then
there is a constant `C₁` such that for every large gluing parameter `R` the linearized operator
along `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` has a right inverse of norm at most `C₁`. -/
theorem
exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_movingEnds
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJip : Periodic Ji 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) (z, y))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
        (movingEndsWeight c)}
    (hQu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) →L[ℝ]
        ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
          (movingEndsWeight c),
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (c i) (a i) zero x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ C₁ := by
  obtain ⟨hNm, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds ω ha
      hsep i hT₀ hKH hH hHs hJi hJip hJ hJeq hKs hKt hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx
      hdvx hM
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff (Hv := fun p ↦ H p.2)
    (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) hτ hvB
  -- The linear gluing estimate at the input end `i`, with the right inverse of `D_v` after the
  -- inverse rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing
    ha hsep hout (some i) hM hNm hMG hNG (Q₁ := Qu)
    (by rwa [floerConformalSobolevOperator_def] at hQu)
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_comp_rotation_neg (hτ ζ))
      (by rwa [floerSobolevOperator_def] at hQv)) B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hM'B hcore hend
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

end SymplecticForm

end TauCeti
