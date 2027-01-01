/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Constraint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Gluing a cylinder operator with a one-dimensional kernel into an end, with one constraint

Let `D` be a first-order operator on the pair of pants `S = ℂ ∖ {0, 1}`, realized from
`W^{1,p}_0(S, V)` to `Lᵖ(S, W)` of the cylindrical metric, and `D_N` a first-order operator on the
cylinder `ℝ × S¹`, whose coefficient fields match at the end `q` of `S`. Gluing the cylinder into
the end along a neck of length `2R` gives operators `D'` on `S`, with right inverses bounded
independently of `R` when `D` and `D_N` have right inverses
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`).

Suppose now that `D` is invertible and that the kernel of `D_N` is a line, as for a rigid regular
pair of pants and a regular Floer cylinder of index one. Then `D'` is onto but not injective, and
this file completes it by one scalar condition. For a point `z₀` of the cylinder and a functional
`l` on `V`, the **end constraint** of a section `ξ` is the number `l (ξ (φ'_q(z₀ + (2R, 0))))`
(`TauCeti.Floer.endConstraint`), where `φ'_q` is the positive end chart: the point is where the
glued cylinder has its point `z₀`. It depends continuously on `R` in the operator norm
(`TauCeti.Floer.continuousOn_endConstraint`). If `l` does not vanish at `z₀` on the kernel of
`D_N`, then for `2 < p < ∞` the operator `(D', end constraint)` onto `Lᵖ(S, W) × ℝ` has an inverse
bounded independently of `R`
(`TauCeti.Floer.exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint`).

The same holds when `D` is only invertible after stabilization by a linear map `ι : P → Lᵖ(S, W)`
whose values vanish far out on the end: if `(ξ, σ) ↦ D ξ + ι σ` is invertible, the operators
`(ξ, σ) ↦ (D' ξ + ι σ, end constraint of ξ)` have inverses bounded independently of `R`
(`TauCeti.Floer.exists_forall_ge_exists_inverse_coprod_jetOperator_prod_endConstraint`). For a
family of Floer data, `ι` is the derivative of the Floer operator in the parameters.

The stabilized statement is the gluing theorem with one constraint of any conformal band chart
(`TauCeti.ConformalBandChart.exists_forall_ge_exists_inverse_coprod_jetOperator_prod_endConstraint`),
for the band chart of the end `q` and the far-end transfer `TauCeti.Floer.farEndTransferW1p`. The
statement for invertible `D` is its case of the zero space `P`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on uniform right inverses along long necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end constraint.** For a point `z₀` of the cylinder (in band coordinates), a functional
`l` on `V` and a gluing parameter `R`, the linear condition `ξ ↦ l (ξ (φ'_q(z₀ + (2R, 0))))`
on `W^{1,p}_0(S, V)`, read through the continuous representative, where `φ'_q` is the positive end
chart of the end `q`: at this point of the end a map pre-glued from a cylinder `v` has the value
`v z₀`. It is the end constraint `TauCeti.ConformalBandChart.endConstraint` of the band chart of
the end. -/
noncomputable def endConstraint (q : Puncture) (p : ℝ≥0∞) [Fact (1 ≤ p)] (z₀ : ℝ × ℝ)
    (l : V →L[ℝ] ℝ) (R : ℝ) :
    ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p →L[ℝ] ℝ :=
  (positiveEndBandChart q).endConstraint hasBoundedGeometry_cylindricalWeight p z₀ l R

/-- The end constraint is that of the band chart of the end `q`. -/
theorem endConstraint_def (q : Puncture) (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ) :
    endConstraint q p z₀ l R =
      (positiveEndBandChart q).endConstraint hasBoundedGeometry_cylindricalWeight p z₀ l R :=
  (rfl)

/-- The end constraint reads the continuous representative at `φ'_q(z₀ + (2R, 0))`. -/
@[simp]
theorem endConstraint_apply (q : Puncture) (z₀ : ℝ × ℝ) (l : V →L[ℝ] ℝ) (R : ℝ)
    (ξ : ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p) :
    endConstraint q p z₀ l R ξ =
      l (ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight ξ
        (positiveEndChart q (z₀ + (2 * R, 0)))) := by
  rw [endConstraint_def, ConformalBandChart.endConstraint_apply, positiveEndBandChart_chart]

/-- **The end constraint is continuous in the gluing parameter.** For `2 < p < ∞` the end
constraints depend continuously on `R` in the operator norm, as long as the point `z₀ + (2R, 0)`
lies on the end. -/
theorem continuousOn_endConstraint (hp : 2 < p) (hpt : p ≠ ∞) (q : Puncture) (z₀ : ℝ × ℝ)
    (l : V →L[ℝ] ℝ) : ContinuousOn (endConstraint q p z₀ l) {R | 0 < z₀.1 + 2 * R} :=
  ((positiveEndBandChart q).continuousOn_endConstraint hasBoundedGeometry_cylindricalWeight hp hpt
    z₀ l).mono fun R hR ↦ by
      rw [mem_ofPred_eq, positiveEndBandChart_chart]
      exact positiveEndChart_mem_thricePuncturedSphereReal hR

open TauCeti.ConformalSobolev (areaMeasure W1p) in
/-- **Gluing a cylinder operator with a one-dimensional kernel into an end of a stabilized operator,
with one constraint.** Let `2 < p < ∞`, and let the operators `D` on `S`, with an essentially
bounded coefficient field `M`, and `D_N` on the cylinder match at the end `q`, as in
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`. Let
`ι : P → Lᵖ(S, W)` be a stabilizer whose values vanish beyond some height `T` of the end `q`, such
that `(ξ, σ) ↦ D ξ + ι σ` is injective with a right inverse `Q₁`. Let `D_N` have a right inverse
`Q₂` and a one-dimensional kernel, and suppose that `l (y z₀) ≠ 0` for some `y` in it.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
operator `D'` on `S` whose coefficient field is glued from `M` and `N` along a neck of length `2R`
with error `δ`, and bounded by `B`, the operator `(ξ, σ) ↦ (D' ξ + ι σ, ℓ_R ξ)` from
`W^{1,p}_0(S, V) × P` to `Lᵖ(S, W) × ℝ`, where `ℓ_R` is the end constraint
`TauCeti.Floer.endConstraint` of `l` at `z₀`, has a two-sided inverse of norm at most `C`. -/
theorem exists_forall_ge_exists_inverse_coprod_jetOperator_prod_endConstraint [CompleteSpace W]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (q : Puncture) (hp : 2 < p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hM : MemLp M ∞ (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {ι : P →L[ℝ] Lp W p (areaMeasure thricePuncturedSphereReal cylindricalWeight)}
    {T : ℝ} (hι : ∀ σ, ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
      T ≤ (positiveEndCoord q z).1 → ι σ z = 0)
    {Q₁ : Lp W p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
        W1p V thricePuncturedSphereReal cylindricalWeight p × P}
    (hQ₁ : (((jetOperator p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).coprod ι).comp
          Q₁ = ContinuousLinearMap.id ℝ _)
    (hinj : (((jetOperator p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).coprod ι).ker = ⊥)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (hker : Module.finrank ℝ
      ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).ker = 1)
    {y : CylinderSobolev.W1p V p}
    (hy : jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure) = 0)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (CylinderSobolev.continuousValue p y z₀) ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (areaMeasure thricePuncturedSphereReal cylindricalWeight) →
      (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ I : Lp W p (areaMeasure thricePuncturedSphereReal cylindricalWeight) ×
          ℝ →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p × P,
        ((((jetOperator p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) M').comp
            (W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).coprod ι).prod
              ((endConstraint q p z₀ l R).comp (ContinuousLinearMap.fst ℝ _ P))).comp I =
                ContinuousLinearMap.id ℝ _ ∧
        I.comp ((((jetOperator p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) M').comp
            (W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).coprod ι).prod
              ((endConstraint q p z₀ l R).comp (ContinuousLinearMap.fst ℝ _ P))) =
                ContinuousLinearMap.id ℝ _ ∧
        ‖I‖ ≤ C := by
  simpa only [endConstraint_def, positiveEndBandChart_chart, positiveEndBandChart_bandCoord,
    endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_exists_inverse_coprod_jetOperator_prod_endConstraint
      hasBoundedGeometry_cylindricalWeight hp hpt (contDiff_positiveEndBandChart_chart q)
      (fun K hK hKc ↦ exists_forall_le_fst_positiveEndBandChart_chart_notMem q hK hKc)
      (coe_farEndTransferW1p q hp.le hpt)
      (fun y ζ hζ ↦ by
        rw [positiveEndBandChart_chart, continuousValue_farEndTransferW1p_positiveEndChart q hp hpt
          y (one_add_one_eq_two.symm.trans_le hζ)])
      (fun ζ _ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
      (memLp_areaTransferCoeff_endCutoff q hp.le le_rfl)
      (fun _ hζ ↦ areaTransferCoeff_endCutoff_of_add_one_le hζ)
      (by rwa [positiveEndBandChart_chart]) hNG hM
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι) hQ₁ hinj
      hQ₂ hker hy hl B

/-- **Gluing a cylinder operator with a one-dimensional kernel into an end, with one constraint.**
Let `2 < p < ∞`, and let the operators `D` on `S`, with coefficient field `M`, and `D_N` on the
cylinder match at the end `q` and have right inverses `Q₁` and `Q₂`, as in
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`. Suppose that `D` is
injective, that the kernel of `D_N` is one-dimensional, and that `l (y z₀) ≠ 0` for some `y` in it.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
operator `D'` on `S` whose coefficient field is glued from `M` and `N` along a neck of length `2R`
with error `δ`, and bounded by `B`, the operator `(D', ℓ_R) : W^{1,p}_0(S, V) → Lᵖ(S, W) × ℝ`, where
`ℓ_R` is the end constraint `TauCeti.Floer.endConstraint` of `l` at `z₀`, has a two-sided inverse of
norm at most `C`. -/
theorem exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint [CompleteSpace W]
    (q : Puncture) (hp : 2 < p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQ₁ : ((jetOperator p
      (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).comp Q₁ =
          ContinuousLinearMap.id ℝ _)
    (hinj : ((jetOperator p
      (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M).comp
        (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).ker = ⊥)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (hker : Module.finrank ℝ
      ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).ker = 1)
    {y : CylinderSobolev.W1p V p}
    (hy : jetOperator p stripMeasure N (y : Lp (V × V × V) p stripMeasure) = 0)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (CylinderSobolev.continuousValue p y z₀) ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ S : Lp W p (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) ×
          ℝ →L[ℝ] ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p,
        (((jetOperator p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M').comp
            (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).prod
              (endConstraint q p z₀ l R)).comp S = ContinuousLinearMap.id ℝ _ ∧
        S.comp (((jetOperator p
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) M').comp
            (ConformalSobolev.W1p V thricePuncturedSphereReal cylindricalWeight p).subtypeL).prod
              (endConstraint q p z₀ l R)) = ContinuousLinearMap.id ℝ _ ∧
        ‖S‖ ≤ C := by
  -- The zero stabilizer on the zero space.
  have hM := memLp_of_jetOperator_comp_comp_eq_id_of_sigmaFinite hQ₁
  obtain ⟨δ, hδ, R₀, C, h⟩ :=
    exists_forall_ge_exists_inverse_coprod_jetOperator_prod_endConstraint q hp hpt hMG hNG hM
      (ι := (0 : Unit →L[ℝ] _)) (T := 0)
      (fun _ ↦ (Lp.coeFn_zero W p _).mono fun _ hz _ ↦ hz) (Q₁ := Q₁.prod 0)
      (by rw [ContinuousLinearMap.coprod_zero_comp_prod_zero, hQ₁])
      (ContinuousLinearMap.ker_coprod_zero_eq_bot hinj) hQ₂ hker hy hl B
  refine ⟨δ, hδ, R₀, C, fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  obtain ⟨I, hI₁, hI₂, hIC⟩ := h R hR M' hM' hMB hcore hend
  exact ⟨(ContinuousLinearMap.fst ℝ _ _).comp I,
    ContinuousLinearMap.prod_comp_fst_comp_eq_id_of_coprod_zero hI₁,
    ContinuousLinearMap.fst_comp_comp_prod_eq_id_of_coprod_zero hI₂,
    I.opNorm_fst_comp_le.trans hIC⟩

end TauCeti.Floer
