/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.CupProduct
public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass
import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Orthogonal
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods

/-!
# Closed forms that detect the classes of `(ℝ / pℤ) × Y` not pulled back from `Y`

Let `Y` be a closed connected oriented three-manifold and `X = (ℝ / pℤ) × Y`, oriented by the circle
direction followed by `Y`. A class `u ∈ H²(X; ℤ)` which is not pulled back from `Y` has a nonzero
cup pairing with a class pulled back from `Y`
(`TauCeti.HomologicalOrientation.`
`mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularCupPairing`). This file states
that in terms of differential forms: there is a closed two-form `ζ` on `Y` and an integer `n ≠ 0`
such that

`∫_X φ ∧ pr₂^* ζ = n`

for every closed two-form `φ` on `X` that represents `u`
(`TauCeti.exists_integralTopForm_wedge_mpullback_snd_eq_of_notMem_range`). The form `ζ` and the
integer `n` only depend on `u`: if the periods of `ζ` are the values of `v ∈ H²(Y; ℤ)`, then
`n = ⟨u ⌣ pr₂^* v, [X]⟩` (`TauCeti.integralTopForm_wedge_mpullback_snd_eq_singularCupPairing`).

Since `ι_{∂ₛ} pr₂^* ζ = 0` for the field `∂ₛ` of the circle factor, such an integral bounds the
component `ι_{∂ₛ} φ` of a representative below, uniformly in the representative.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Springer, 1982, §5 and §15.
-/

public section

noncomputable section

open CategoryTheory Manifold MonoidalCategory Module TauCeti.Manifold
open scoped ContDiff Manifold

-- Cohomology with unit coefficients, in which cup pairings are taken, has the `ℤ`-linear structure
-- `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y]
  [PathConnectedSpace Y] [IsManifold I ∞ Y] [ChartedSpace E Y]
  {p : ℝ} [Fact (0 < p)] [ChartedSpace (ℝ × E) (AddCircle p × Y)]

omit [ChartedSpace E Y] in
/-- **The integral of a closed two-form of `(ℝ / pℤ) × Y` against a two-form of `Y` is a cup
pairing.** Let `Y` be a closed connected three-manifold oriented by `o`, and orient
`X = (ℝ / pℤ) × Y` by the circle direction followed by `o`. If the periods of the closed two-forms
`φ` on `X` and `ζ` on `Y` are the values of `u ∈ H²(X; ℤ)` and `v ∈ H²(Y; ℤ)`, then
`∫_X φ ∧ pr₂^* ζ = ⟨u ⌣ pr₂^* v, [X]⟩`. -/
theorem integralTopForm_wedge_mpullback_snd_eq_singularCupPairing
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    {u : (TopCat.of (AddCircle p × Y)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2}
    {v : (TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
    {φ : closedForms (𝓘(ℝ).prod I) (AddCircle p × Y) 2} {ζ : closedForms I Y 2}
    (hφ : ∀ z, closedFormHomologyPeriod φ z =
      (((TopCat.of (AddCircle p × Y)).singularKronecker ℤ 2 u).hom z : ℤ))
    (hζ : ∀ z, closedFormHomologyPeriod ζ z =
      (((TopCat.of Y).singularKronecker ℤ 2 v).hom z : ℤ)) :
    integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
        φ.val.val (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val) =
      ((TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE) u
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of Y)) 2 v) : ℤ) := by
  have hθ (z : ((singularChains ℤ).obj (TopCat.of (AddCircle p × Y))).homology 2) :
      closedFormHomologyPeriod
          (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ) z =
        (((TopCat.of (AddCircle p × Y)).singularKronecker ℤ 2
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
            (TopCat.of Y)) 2 v)).hom z : ℤ) := by
    rw [closedFormHomologyPeriod_mpullback, hζ,
      ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
    exact congrArg (fun g ↦ ((g.hom z : ℤ) : ℝ))
      (TopCat.singularKronecker_naturality (k := ℤ) (CartesianMonoidalCategory.snd
        (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 v).symm
  rw [← SmoothForm.coe_wedge]
  exact (closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm hE
    ((AddCircle.orientation p).prod o) ⟨_, SmoothForm.wedge_mem_closedForms φ.property
      (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).property⟩).symm.trans
    (closedFormHomologyPeriod_wedge_eq_singularCupPairing _ _ _ _ hφ hθ _)

/-- **A class of `(ℝ / pℤ) × Y` which is not pulled back from `Y` is detected by a closed two-form
of `Y`.** Let `Y` be a closed connected three-manifold oriented by `o`, orient `X = (ℝ / pℤ) × Y` by
the circle direction followed by `o`, and let `u ∈ H²(X; ℤ)` be a class that is not pulled back from
`Y`. Then there are a closed two-form `ζ` on `Y` and an integer `n ≠ 0` such that
`∫_X φ ∧ pr₂^* ζ = n` for every closed two-form `φ` on `X` whose periods are the values of `u`. -/
theorem exists_integralTopForm_wedge_mpullback_snd_eq_of_notMem_range
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    {u : (TopCat.of (AddCircle p × Y)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hu : u ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom) :
    ∃ (ζ : closedForms I Y 2) (n : ℤ), n ≠ 0 ∧
      ∀ φ : closedForms (𝓘(ℝ).prod I) (AddCircle p × Y) 2,
        (∀ z, closedFormHomologyPeriod φ z =
          (((TopCat.of (AddCircle p × Y)).singularKronecker ℤ 2 u).hom z : ℤ)) →
        integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
          φ.val.val (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val) =
            n := by
  have hY : finrank ℝ E = 2 + 1 := by
    rw [finrank_prod, finrank_self] at hE
    omega
  -- By Poincaré duality on `Y`, a class `v` of `Y` pairs nontrivially with `u`.
  obtain ⟨v, hv⟩ := not_forall.1 (mt ((o.toHomologicalOrientation hY
    ).mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularCupPairing hY u).2 hu)
  -- A closed form `ζ` on `Y` represents `v`, and `pr₂^* ζ` represents `pr₂^* v`.
  obtain ⟨ζ, hζ⟩ := exists_closedFormHomologyPeriod_eq (I := I) (M := Y) (p := 2)
    ((Int.castAddHom ℝ).comp ((TopCat.of Y).singularKronecker ℤ 2 v).hom.toAddMonoidHom)
  replace hζ (z : ((singularChains ℤ).obj (TopCat.of Y)).homology 2) :
      closedFormHomologyPeriod ζ z = (((TopCat.of Y).singularKronecker ℤ 2 v).hom z : ℤ) :=
    DFunLike.congr_fun hζ z
  refine ⟨ζ, _, hv, fun φ hφ ↦ ?_⟩
  have hX := AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod (p := p) hY o
    hE
  rw [even_two.neg_one_pow, one_zsmul] at hX
  exact (integralTopForm_wedge_mpullback_snd_eq_singularCupPairing hE o hφ hζ).trans
    (congrArg (fun z ↦ (((TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2)
      (n := 4) rfl z u (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd
        (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 v) : ℤ) : ℝ)) hX)

end TauCeti
