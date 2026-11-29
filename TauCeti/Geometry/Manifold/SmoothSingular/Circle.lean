/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Manifold.DeRham.Circle
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Obstruction

/-!
# The period of the angular form on the standard loop of the circle

The standard loop `t ↦ exp (2π i t)` of the circle, read as a smooth singular `1`-simplex
(`TauCeti.circleLoopSimplex`), is an integral smooth singular `1`-cycle: its two faces are the same
vertex. Its class `TauCeti.circleLoopClass ∈ H₁^sm(S¹; ℤ)` pairs with the de Rham class of the
angular form `dθ` to `2π`
(`TauCeti.deRhamCohomology.smoothHomologyPeriod_mk_circleAngularClosedForm_circleLoopClass`), so the
pairing `TauCeti.deRhamCohomology.smoothHomologyPeriod` of de Rham cohomology with integral smooth
singular homology is not trivial. By compatibility of periods
(`TauCeti.closedFormHomologyPeriod_homologyMap_ι`),
`TauCeti.closedFormHomologyPeriod circleAngularClosedForm` on continuous homology evaluates to
`2π` on the image of `TauCeti.circleLoopClass` under
`SSet.homologyMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ) 1`, so the
inclusion of smooth singular chains into continuous singular chains induces a nonzero map on
`H₁(S¹; ℤ)` (`TauCeti.homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero`).

Together with `TauCeti.Geometry.Manifold.SmoothSingular.Transfer.Obstruction`, this shows that for
integral singular chains (`ModuleCat.of ℤ ℤ`), the point-retract candidate `r_* ≫ s ≫ j_*`
factoring through `PUnit` cannot serve as either a left or right homotopy inverse of the
smooth-chain inclusion on `Circle` without the homotopy `j ∘ r ~ id`
(`TauCeti.isEmpty_homotopy_pointTransferCandidate_hom_inv_circle`,
`TauCeti.isEmpty_homotopy_pointTransferCandidate_inv_hom_circle`).

## Main definitions

* `TauCeti.circleLoopSimplex`, `TauCeti.circleLoopClass`: the standard loop of the circle as a
  smooth singular `1`-simplex and its class in `H₁^sm(S¹; ℤ)`.

## Main results

* `TauCeti.d_ιChainComplex_circleLoopSimplex`: the standard loop is a cycle.
* `TauCeti.deRhamCohomology.smoothHomologyPeriod_mk_circleAngularClosedForm_circleLoopClass`: the
  period of `dθ` on the standard loop of the circle is `2π`.
* `TauCeti.homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero`: the inclusion of smooth
  singular chains into continuous singular chains is nonzero on `H₁(S¹; ℤ)`.
* `TauCeti.isEmpty_homotopy_pointTransferCandidate_hom_inv_circle`,
  `TauCeti.isEmpty_homotopy_pointTransferCandidate_inv_hom_circle`: for integral singular chains
  (`ModuleCat.of ℤ ℤ`), no chain map on `PUnit` makes `pointTransferCandidate` a left or right
  homotopy inverse of the smooth-chain inclusion on `Circle`.
-/

public section

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace TauCeti

/-- The standard loop `t ↦ exp (2π i t)` of the circle, as a smooth singular `1`-simplex. -/
def circleLoopSimplex : SmoothSimplex (𝓡 1) Circle 1 :=
  SmoothSimplex.ofCurve contMDiff_circleExp_two_pi_mul

/-- The standard loop of the circle is the smooth `1`-simplex of the curve `t ↦ exp (2π i t)`. -/
theorem circleLoopSimplex_eq_ofCurve :
    circleLoopSimplex = SmoothSimplex.ofCurve contMDiff_circleExp_two_pi_mul :=
  (rfl)

/-- Read on `Δ¹`, the standard loop of the circle evaluates `t ↦ exp (2π i t)` at the unique
coordinate. -/
@[simp]
theorem toContinuousMap_circleLoopSimplex_apply (x : fullSimplex 1) :
    circleLoopSimplex.toContinuousMap x = Circle.exp (2 * Real.pi * x.val 0) :=
  SmoothSimplex.toContinuousMap_ofCurve_apply _ x

/-- The standard loop of the circle is an integral smooth singular `1`-cycle: its two faces are
the same vertex `1`. -/
theorem d_ιChainComplex_circleLoopSimplex :
    (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex (ModuleCat.of ℤ ℤ)).d 1 0).hom
      (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).ιChainComplex
        (R := ModuleCat.of ℤ ℤ) circleLoopSimplex).hom 1) = 0 := by
  rw [← ConcreteCategory.comp_apply, SSet.ιChainComplex_d]
  simp [Fin.sum_univ_two, circleLoopSimplex_eq_ofCurve]

/-- The homology class in `H₁^sm(S¹; ℤ)` of the standard loop `t ↦ exp (2π i t)`. -/
def circleLoopClass :
    ((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homology 1 :=
  (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ 1).hom
    (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex
      (ModuleCat.of ℤ ℤ)).moduleCatCyclesMk _ 0 (ChainComplex.next_nat_succ 0)
        d_ιChainComplex_circleLoopSimplex)

/-- The class of the standard loop of the circle is the homology class of the cycle
`circleLoopSimplex`. -/
theorem circleLoopClass_eq_homologyπ :
    circleLoopClass =
      (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex
        (ModuleCat.of ℤ ℤ)).homologyπ 1).hom
        (((smoothSingularSubcomplex (𝓡 1) Circle : SSet).chainComplex
          (ModuleCat.of ℤ ℤ)).moduleCatCyclesMk _ 0 (ChainComplex.next_nat_succ 0)
            d_ιChainComplex_circleLoopSimplex) :=
  (rfl)

/-- **The period of `dθ` on the standard loop of the circle is `2π`.** In particular the pairing
of de Rham cohomology with integral smooth singular homology is nonzero on the circle. -/
theorem deRhamCohomology.smoothHomologyPeriod_mk_circleAngularClosedForm_circleLoopClass :
    deRhamCohomology.smoothHomologyPeriod (deRhamCohomology.mk (𝓡 1) 1 circleAngularClosedForm)
      circleLoopClass = 2 * Real.pi := by
  rw [circleLoopClass_eq_homologyπ, deRhamCohomology.smoothHomologyPeriod_mk,
    LinearMap.toAddMonoidHom_coe, smoothHomologyPeriodHom_homologyπ
      (circleAngularClosedForm.val.isSmoothForm.of_le (by simp))
      ((mem_closedForms _ _).mp circleAngularClosedForm.property),
    HomologicalComplex.iCycles_moduleCatCyclesMk, integrationCochain_ιChainComplex]
  simpa [circleLoopSimplex_eq_ofCurve, SmoothSimplex.integral_ofCurve] using
    pathIntegral_circleAngularForm_circleExp_two_pi_mul

/-- On `Circle`, the inclusion of smooth singular chains into continuous singular chains is nonzero
on `H₁(Circle; ℤ)`: by compatibility with the smooth period
(`closedFormHomologyPeriod_homologyMap_ι`), `closedFormHomologyPeriod circleAngularClosedForm`
evaluates to `2π ≠ 0` on the image of `circleLoopClass` under
`SSet.homologyMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ) 1`. -/
theorem homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero :
    SSet.homologyMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ) 1 ≠ 0 := by
  intro hzero
  have hper :
      closedFormHomologyPeriod circleAngularClosedForm
          ((SSet.homologyMap (smoothSingularSubcomplex (𝓡 1) Circle).ι
            (ModuleCat.of ℤ ℤ) 1).hom circleLoopClass) = 0 := by
    rw [hzero, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact map_zero (closedFormHomologyPeriod circleAngularClosedForm)
  rw [closedFormHomologyPeriod_homologyMap_ι, ← LinearMap.toAddMonoidHom_coe,
    ← deRhamCohomology.smoothHomologyPeriod_mk,
    deRhamCohomology.smoothHomologyPeriod_mk_circleAngularClosedForm_circleLoopClass] at hper
  linarith [Real.pi_pos]

/-- **Failure of `r_* ≫ s ≫ j_*` without `j ∘ r ~ id_M` on `Circle` with `ℤ` coefficients (left
inverse).** For integral singular chains (`ModuleCat.of ℤ ℤ`), on `Circle`, for any point `c` and
any chain map `s` on `PUnit`, the point-retract candidate `r_* ≫ s ≫ j_*` is not a left chain
homotopy inverse of the smooth-chain inclusion. -/
theorem isEmpty_homotopy_pointTransferCandidate_hom_inv_circle (c : Circle)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).chainComplex (ModuleCat.of ℤ ℤ)) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{1}) PUnit.{1} : SSet).chainComplex
        (ModuleCat.of ℤ ℤ))) :
    IsEmpty (Homotopy
      (SSet.chainComplexMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ) ≫
        pointTransferCandidate (I := 𝓡 1) c (ModuleCat.of ℤ ℤ) s) (𝟙 _)) :=
  isEmpty_homotopy_pointTransferCandidate_hom_inv c (ModuleCat.of ℤ ℤ) s one_ne_zero fun hZ ↦
    homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero (hZ.eq_of_src _ _)

/-- **Failure of `r_* ≫ s ≫ j_*` without `j ∘ r ~ id_M` on `Circle` with `ℤ` coefficients (right
inverse).** For integral singular chains (`ModuleCat.of ℤ ℤ`), on `Circle`, for any point `c` and
any chain map `s` on `PUnit`, the point-retract candidate `r_* ≫ s ≫ j_*` is not a right chain
homotopy inverse of the smooth-chain inclusion. -/
theorem isEmpty_homotopy_pointTransferCandidate_inv_hom_circle (c : Circle)
    (s : ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).chainComplex (ModuleCat.of ℤ ℤ)) ⟶
      ((smoothSingularSubcomplex 𝓘(ℝ, PUnit.{1}) PUnit.{1} : SSet).chainComplex
        (ModuleCat.of ℤ ℤ))) :
    IsEmpty (Homotopy
      (pointTransferCandidate (I := 𝓡 1) c (ModuleCat.of ℤ ℤ) s ≫
        SSet.chainComplexMap (smoothSingularSubcomplex (𝓡 1) Circle).ι (ModuleCat.of ℤ ℤ))
      (𝟙 _)) :=
  isEmpty_homotopy_pointTransferCandidate_inv_hom c (ModuleCat.of ℤ ℤ) s one_ne_zero fun hZ ↦
    homologyMap_smoothSingularSubcomplex_ι_circle_int_ne_zero (hZ.eq_of_tgt _ _)

end TauCeti
