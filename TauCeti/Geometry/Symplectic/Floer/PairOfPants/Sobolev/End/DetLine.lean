/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model
public import TauCeti.LinearAlgebra.Determinant.Line

/-!
# The determinant line of a Floer cylinder read in an end chart

Let `v` be a `C¹` map of the cylinder whose linearized operator `D_v : W^{1,2}(ℝ × S¹) → L²` for
the end datum `H'_q(t) dt` of an end `q` of the pair of pants and the structures `J_q(t)` has
bounded coefficients. Read in the positive end chart of `q`, the operator glued into the end is
not `D_v` but `N = G ∘ D_v`, where `G = a' + b' J_t(v)` is the rotation of the chart
(`TauCeti.Floer.endModelRotation`). Multiplication by `G` is an isomorphism of `L²`, with inverse
the multiplication by `a' - b' J_t(v)`, so `N` has the kernel of `D_v` and an isomorphic
cokernel. This file records the induced isomorphism of determinant lines `det D_v ≃ det N`
(`TauCeti.SymplecticForm.detLineEndModelRotationEquiv`), through which the gluing isomorphism of
determinant lines at an end (`TauCeti.Floer.endGluingDetLineEquiv`) applies to Floer cylinders.

## Main definitions

* `TauCeti.Floer.endModelRotationLpEquiv`: the multiplication by `G` as an isomorphism of `L²`.
* `TauCeti.SymplecticForm.detLineEndModelRotationEquiv`: the isomorphism `det D_v ≃ det N`.

## Main statements

* `TauCeti.SymplecticForm.endModelRotationLpEquiv_comp_floerSobolevOperator`: `G ∘ D_v = N`.
* `TauCeti.SymplecticForm.toLinearMap_endModelRotationLpEquiv_comp_floerSobolevOperator`: the same
  identity of linear maps, the commuting square behind `det D_v ≃ det N`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section A.2
  (determinant line bundles).
-/

public section

open Function MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace TauCeti.Floer

open StripSobolev

/-- **Multiplication by the rotation of the end chart on `L²`.** Along a map `v` of the cylinder
for which the rotation `G = a' + b' J_t(v)` of the end chart of `q`
(`TauCeti.Floer.endModelRotation`) and the rotation `a' - b' J_t(v)` by `-J` are essentially
bounded, multiplication by `G` is an isomorphism of `L²`, with inverse the multiplication by the
rotation by `-J`. -/
noncomputable def endModelRotationLpEquiv (q : Puncture) (Jq : ℝ → V → AlmostComplexStructure V)
    (v : ℝ × ℝ → V)
    (hG : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure)
    (hG' : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure) :
    Lp V 2 stripMeasure ≃L[ℝ] Lp V 2 stripMeasure :=
  .ofContinuousLinearMap (Lp.operatorMultiplication 2 (hG.toLp _))
    (Lp.operatorMultiplication 2 (hG'.toLp _))
    (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id _ _
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ))
    (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id _ _
      (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ))

/-- `TauCeti.Floer.endModelRotationLpEquiv` is the multiplication by the rotation of the end
chart. -/
theorem coe_endModelRotationLpEquiv (q : Puncture) (Jq : ℝ → V → AlmostComplexStructure V)
    (v : ℝ × ℝ → V)
    (hG : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure)
    (hG' : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure) :
    (endModelRotationLpEquiv q Jq v hG hG' : Lp V 2 stripMeasure →L[ℝ] Lp V 2 stripMeasure) =
      Lp.operatorMultiplication 2 (hG.toLp _) :=
  (rfl)

/-- The inverse of `TauCeti.Floer.endModelRotationLpEquiv` is the multiplication by the rotation
`a' - b' J_t(v)` of the end chart by `-J`. -/
theorem coe_symm_endModelRotationLpEquiv (q : Puncture) (Jq : ℝ → V → AlmostComplexStructure V)
    (v : ℝ × ℝ → V)
    (hG : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure)
    (hG' : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure) :
    ((endModelRotationLpEquiv q Jq v hG hG').symm :
        Lp V 2 stripMeasure →L[ℝ] Lp V 2 stripMeasure) =
      Lp.operatorMultiplication 2 (hG'.toLp _) :=
  (rfl)

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap StripSobolev

/-- **The linearized operator of a Floer cylinder read in the end chart.** Composed with the
multiplication by the rotation `G = a' + b' J_t(v)` of the end chart, the Sobolev realization of
the linearized operator `D_v` is the operator `N = G ∘ D_v` of the rotated coefficient field. -/
theorem endModelRotationLpEquiv_comp_floerSobolevOperator (ω : SymplecticForm V) (q : Puncture)
    {Jq : ℝ → V → AlmostComplexStructure V} {v : ℝ × ℝ → V}
    (hG : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure)
    (hG' : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hM : MemLp (ω.floerJetCoeff J Ks Kt v) ∞ stripMeasure) :
    (endModelRotationLpEquiv q Jq v hG hG' : Lp V 2 stripMeasure →L[ℝ] Lp V 2 stripMeasure).comp
        (ω.floerSobolevOperator 2 J Ks Kt v) =
      (jetOperator 2 stripMeasure fun ζ ↦
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
            (ω.floerJetCoeff J Ks Kt v ζ)).comp (CylinderSobolev.H1 V).subtypeL := by
  rw [coe_endModelRotationLpEquiv, floerSobolevOperator_def,
    jetOperator_comp_eq_operatorMultiplication_comp hG hM, ContinuousLinearMap.comp_assoc]

/-- **The commuting square of the end chart, as linear maps.** The identity
`G ∘ D_v = N` of `TauCeti.SymplecticForm.endModelRotationLpEquiv_comp_floerSobolevOperator`, read
for the underlying linear maps; this is the square along which
`TauCeti.SymplecticForm.detLineEndModelRotationEquiv` transports determinant lines. -/
theorem toLinearMap_endModelRotationLpEquiv_comp_floerSobolevOperator (ω : SymplecticForm V)
    (q : Puncture) {Jq : ℝ → V → AlmostComplexStructure V} {v : ℝ × ℝ → V}
    (hG : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure)
    (hG' : MemLp (fun ζ ↦ endModelRotation q (fun t ↦ -Jq t (v (ζ.1, t))) ζ) ∞ stripMeasure)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hM : MemLp (ω.floerJetCoeff J Ks Kt v) ∞ stripMeasure) :
    (endModelRotationLpEquiv q Jq v hG hG').toLinearEquiv.toLinearMap ∘ₗ
        ((ω.floerSobolevOperator 2 J Ks Kt v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure) =
      (((jetOperator 2 stripMeasure fun ζ ↦
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
            (ω.floerJetCoeff J Ks Kt v ζ)).comp (CylinderSobolev.H1 V).subtypeL :
            CylinderSobolev.H1 V →L[ℝ] Lp V 2 stripMeasure) :
          CylinderSobolev.H1 V →ₗ[ℝ] Lp V 2 stripMeasure) := by
  rw [← endModelRotationLpEquiv_comp_floerSobolevOperator ω q hG hG' hM,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]

/-- **The determinant line of a Floer cylinder read in the end chart.** Let `v` be a `C¹` map of
the cylinder whose linearized operator `D_v : W^{1,2}(ℝ × S¹) → L²` for the end datum
`H'_q(t) dt` and the structures `J_q(t)` has bounded coefficients. Read in the positive end chart
of `q`, `D_v` becomes the operator `N` of its coefficient field followed by the rotation
`G = a' + b' J_t(v)` of the chart (`TauCeti.Floer.endModelRotation`). Multiplication by `G` is an
isomorphism of `L²`, so `N = G ∘ D_v` has the kernel of `D_v` and the cokernel of `D_v` mapped by
`G`; this is the induced isomorphism `det D_v ≃ det N` (`LinearMap.detLineCongr`). -/
noncomputable def detLineEndModelRotationEquiv (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv) :
    ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
        CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure).detLine ≃ₗ[ℝ]
      (((jetOperator 2 stripMeasure fun ζ ↦
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL :
            CylinderSobolev.H1 V →L[ℝ] Lp V 2 stripMeasure) :
        CylinderSobolev.H1 V →ₗ[ℝ] Lp V 2 stripMeasure).detLine :=
  letI hB := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  LinearMap.detLineCongr _ (LinearEquiv.refl ℝ _)
    (endModelRotationLpEquiv q Jq v hB.1 hB.2.1).toLinearEquiv
    (toLinearMap_endModelRotationLpEquiv_comp_floerSobolevOperator ω q hB.1 hB.2.1 hB.2.2).symm

/-- `TauCeti.SymplecticForm.detLineEndModelRotationEquiv` is the transport of determinant lines
along the identity of `W^{1,2}` and the multiplication by the rotation of the end chart
(`TauCeti.Floer.endModelRotationLpEquiv`). -/
theorem detLineEndModelRotationEquiv_def (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv) :
    letI hB := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
    ω.detLineEndModelRotationEquiv q hHs hJq hv hvB = LinearMap.detLineCongr _
      (LinearEquiv.refl ℝ _) (endModelRotationLpEquiv q Jq v hB.1 hB.2.1).toLinearEquiv
      (toLinearMap_endModelRotationLpEquiv_comp_floerSobolevOperator ω q hB.1 hB.2.1 hB.2.2).symm :=
  (rfl)

end TauCeti.SymplecticForm
