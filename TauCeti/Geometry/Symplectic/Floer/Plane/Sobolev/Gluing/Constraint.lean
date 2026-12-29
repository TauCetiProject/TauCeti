/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Constraint
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.W1p

/-!
# Gluing a cylinder operator into the end of a PSS plane, with one constraint

Let `D` be a first-order operator on the plane, realized from `W^{1,p}(ℂ, V)` to `Lᵖ(ℂ, W)` of the
cylindrical metric of a PSS plane, and `D_N` a first-order operator on the cylinder `ℝ × S¹`, whose
coefficient fields match along the end lift `φ(s, t) = exp (2π (s + i t))`. Suppose that `D` is
invertible and that `D_N` is onto and its kernel is a line, as for a rigid regular PSS plane and a
regular Floer cylinder of index one. The operators `D'` glued from them along a neck of length `2R`
are then onto but not injective, and one scalar condition completes them.

For a point `z₀` of the cylinder and a functional `l` on `V`, the **end constraint** of a section
`ξ` is the number `l (ξ (φ(z₀ + (2R, 0))))` (`TauCeti.Floer.PSSPlane.endConstraint`): the point is
where the glued cylinder has its point `z₀`. For `2 < p < ∞` it depends continuously on `R`
(`TauCeti.Floer.PSSPlane.continuous_endConstraint`). If moreover `l` does not vanish at `z₀` on the
kernel of `D_N`, then the operator `(D', end constraint)` onto `Lᵖ(ℂ, W) × ℝ` has an inverse
bounded independently of `R`
(`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint`).

This is the gluing theorem with one constraint of any conformal band chart
(`TauCeti.ConformalBandChart.exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint`), for
the end lift as a band chart of the plane (`TauCeti.Floer.PSSPlane.endLiftBandChart`) and the
far-end transfer `TauCeti.Floer.PSSPlane.farEndTransferW1p`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on uniform right inverses along long necks.
-/

public section

open Set Function Filter MeasureTheory
open TauCeti.Complex (realChart)
open TauCeti.StripSobolev (stripMeasure)
open TauCeti.ConformalSobolev (areaMeasure)
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end constraint.** For a point `z₀` of the cylinder (in band coordinates), a functional
`l` on `V` and a gluing parameter `R`, the linear condition `ξ ↦ l (ξ (φ(z₀ + (2R, 0))))` on
`W^{1,p}(ℂ, V)`, read through the continuous representative, where `φ` is the end lift of the
positive plane: at this point of the end a map pre-glued from a cylinder `v` has the value `v z₀`.
It is the end constraint `TauCeti.ConformalBandChart.endConstraint` of the end lift as a band
chart. -/
noncomputable def endConstraint (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ) :
    ConformalSobolev.W1p V univ cylindricalWeight p →L[ℝ] ℝ :=
  endLiftBandChart.endConstraint hasBoundedGeometry_cylindricalWeight p z₀ l R

/-- The end constraint is that of the end lift as a band chart. -/
theorem endConstraint_def (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ) :
    endConstraint p z₀ l R =
      endLiftBandChart.endConstraint hasBoundedGeometry_cylindricalWeight p z₀ l R :=
  (rfl)

/-- The end constraint reads the continuous representative at `φ(z₀ + (2R, 0))`. -/
@[simp]
theorem endConstraint_apply (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ)
    (ξ : ConformalSobolev.W1p V univ cylindricalWeight p) :
    endConstraint p z₀ l R ξ =
      l (ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight ξ
        (realChart positive.cylindricalEndLift (z₀ + (2 * R, 0)))) := by
  rw [endConstraint_def, ConformalBandChart.endConstraint_apply, endLiftBandChart_chart]

/-- **The end constraint is continuous in the gluing parameter.** For `2 < p < ∞` the end
constraints depend continuously on `R` in the operator norm. -/
theorem continuous_endConstraint (hp : 2 < p) (hpt : p ≠ ∞) (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) :
    Continuous (endConstraint p z₀ l) :=
  continuousOn_univ.1 ((endLiftBandChart.continuousOn_endConstraint
    hasBoundedGeometry_cylindricalWeight hp hpt z₀ l).mono fun _ _ ↦ mem_univ _)

/-- **Gluing a cylinder operator with a one-dimensional kernel into the end of a PSS plane, with one
constraint.** Let `2 < p < ∞`, and let the operators `D` on the plane, with coefficient field `M`,
and `D_N` on the cylinder, with coefficient field `N`, match along the end lift `φ` and have right
inverses `Q₁` and `Q₂`, as in
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`. Suppose
that `D` is injective, that the kernel of `D_N` is one-dimensional, and that `l (y z₀) ≠ 0` for some
`y` in it.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
operator `D'` on the plane whose coefficient field is glued from `M` and `N` along a neck of length
`2R` with error `δ`, and bounded by `B`, the operator
`(D', ℓ_R) : W^{1,p}(ℂ, V) → Lᵖ(ℂ, W) × ℝ`, where `ℓ_R` is the end constraint
`TauCeti.Floer.PSSPlane.endConstraint` of `l` at `z₀`, has a two-sided inverse of norm at most
`C`. -/
theorem exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint [CompleteSpace W]
    (hp : 2 < p) (hpt : p ≠ ∞) {M N : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (areaMeasure univ cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V univ cylindricalWeight p}
    (hQ₁ : ((jetOperator p (areaMeasure univ cylindricalWeight) M).comp
      (ConformalSobolev.W1p V univ cylindricalWeight p).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    (hinj : ((jetOperator p (areaMeasure univ cylindricalWeight) M).comp
      (ConformalSobolev.W1p V univ cylindricalWeight p).subtypeL).ker = ⊥)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (hker : Module.finrank ℝ
      ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).ker = 1)
    {y : CylinderSobolev.W1p V p}
    (hy : jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure) = 0)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (CylinderSobolev.continuousValue p y z₀) ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (areaMeasure univ cylindricalWeight) →
      (∀ᵐ z ∂areaMeasure univ cylindricalWeight, ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂areaMeasure univ cylindricalWeight, (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ S : Lp W p (areaMeasure univ cylindricalWeight) × ℝ →L[ℝ]
          ConformalSobolev.W1p V univ cylindricalWeight p,
        (((jetOperator p (areaMeasure univ cylindricalWeight) M').comp
          (ConformalSobolev.W1p V univ cylindricalWeight p).subtypeL).prod
            (endConstraint p z₀ l R)).comp S = ContinuousLinearMap.id ℝ _ ∧
        S.comp (((jetOperator p (areaMeasure univ cylindricalWeight) M').comp
          (ConformalSobolev.W1p V univ cylindricalWeight p).subtypeL).prod
            (endConstraint p z₀ l R)) = ContinuousLinearMap.id ℝ _ ∧
        ‖S‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endConstraint_def, endLiftBandChart_chart, endLiftBandChart_bandCoord,
    endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint
      hasBoundedGeometry_cylindricalWeight hp hpt contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      (coe_farEndTransferW1p hp.le hpt)
      (fun y ζ hζ ↦ by
        rw [endLiftBandChart_chart, continuousValue_farEndTransferW1p_realChart hp hpt y
          (one_add_one_eq_two.symm.trans_le hζ)])
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith))
      (memLp_areaTransferCoeff_endCutoff hp.le le_rfl)
      (fun ζ ↦ (norm_areaTransferCoeff_endCutoff_le hp.le le_rfl ζ).trans (hτ 1 ζ))
      (fun _ hζ ↦ areaTransferCoeff_endCutoff_of_add_one_le hζ)
      (by rwa [endLiftBandChart_chart]) hNG hQ₁ hinj hQ₂ hker hy hl B

end TauCeti.Floer.PSSPlane
