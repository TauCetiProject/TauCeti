/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic
public import TauCeti.Examples.Geometry.Manifold.DeRham.MappingTorus.PeriodCharacter
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Topology.MappingSpace.FreeLoop
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy

/-!
# Examples: loops of constant sections of the torus

The seamed paths of the identity of the torus `T² = ℝ² / ℤ²` are its loops, and its mapping torus
is `T² × S¹`; a constant seamed path `t ↦ x` is a constant section `t ↦ [x, t]` of the mapping
torus. This file evaluates the period data of a loop of constant sections and locates the
constant sections among the free homotopy classes of loops.

The loop of constant sections `s ↦ (t ↦ ([0], [s]))`
(`TauCeti.Examples.SeamedConstant.verticalConstantLoop`) runs once around the vertical circle
`s ↦ ([0], [s])` of the torus. The torus it sweeps out in `T² × S¹` lies over that circle, so it
encloses no area: its area transgression for `dx ∧ dy` vanishes
(`TauCeti.Examples.SeamedConstant.areaTransgression_verticalConstantLoop`), although that of the
horizontal loop `s ↦ (t ↦ ([t], [s]))` is the area `1` of the torus
(`TauCeti.Examples.SeamedArea.areaTransgression_horizontalLoop`).

The constant vector field `X = c ∂_x` is symplectic for `dx ∧ dy`, with flux one-form
`θ_X = ι_X (dx ∧ dy) = c dy` (`TauCeti.Examples.SeamedConstant.bundleInterior_areaForm`). On the
class of the loop of constant sections, the period character `P_X` of the action one-form
(`TauCeti.SmoothMappingTorus.periodCharacter`) is the flux `∮ c dy = c` around the vertical circle
(`TauCeti.Examples.SeamedConstant.periodCharacter_smul_dy_verticalConstantLoop`), while without a
vector field it is `P_0 = 0`
(`TauCeti.Examples.SeamedConstant.periodCharacter_zero_verticalConstantLoop`). So for `c ≠ 0` the
change `X = 0 ↦ X = c ∂_x` changes the period character, and with it the Novikov character
`N_X = -P_X`, on this class
(`TauCeti.Examples.SeamedConstant.periodCharacter_smul_dy_verticalConstantLoop_ne`). A change by a
Hamiltonian vector field would not: it adds an exact form to the flux one-form
(`TauCeti.SmoothMappingTorus.periodCharacter_add_mextDeriv`).

The translations `x ↦ x + ([t], 0)`, `t ∈ [0, 1]`, form a loop of symplectomorphisms of the torus
starting and ending at the identity. Transport along it carries the constant section at `x` to the
seamed path `t ↦ x + ([t], 0)` (`TauCeti.Examples.SeamedConstant.translationOrbit`). The two lie in
different path components of the seamed path space, which are the free homotopy classes of loops
(`TauCeti.Examples.SeamedConstant.not_joined_const_translationOrbit`): the first coordinate of the
first is a constant circle map, of degree `0`, and that of the second is a rotation of the circle,
of degree `1`. So this transport does not preserve the component of the constant sections.

## Main results

* `TauCeti.Examples.SeamedConstant.areaTransgression_verticalConstantLoop`: the loop of constant
  sections along the vertical circle has area transgression `0`.
* `TauCeti.Examples.SeamedConstant.bundleInterior_areaForm`: `ι_{c ∂_x} (dx ∧ dy) = c dy`.
* `TauCeti.Examples.SeamedConstant.periodCharacter_zero_verticalConstantLoop`,
  `TauCeti.Examples.SeamedConstant.periodCharacter_smul_dy_verticalConstantLoop`: on its class,
  `P_0 = 0` and `P_{c ∂_x} = c`.
* `TauCeti.Examples.SeamedConstant.not_joined_const_translationOrbit`: a constant loop of the torus
  and its orbit under the loop of horizontal translations are not freely homotopic.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §§2.1–2.3.
-/

public section

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff

namespace TauCeti.Examples.SeamedConstant

/-! ### The period character of the loop of constant sections -/

/-- The loop of constant seamed paths `s ↦ (t ↦ ([0], [s]))` of the identity of the torus: each
path is the constant section of `T² × S¹` at a point of the vertical circle `s ↦ ([0], [s])`. -/
def verticalConstantLoop :
    C(UnitAddCircle,
      SeamedPath (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) SeamedArea.T2 ∞).toHomeomorph.symm) where
  toFun s := ⟨ContinuousMap.const _ (((0 : ℝ) : UnitAddCircle), s), by simp⟩
  continuous_toFun :=
    (ContinuousMap.continuous_of_continuous_uncurry _
      (by fun_prop : Continuous fun p : UnitAddCircle × unitInterval ↦
        (((0 : ℝ) : UnitAddCircle), p.1))).subtype_mk fun _ ↦ by simp

/-- The paths of the loop `TauCeti.Examples.SeamedConstant.verticalConstantLoop` are constant. -/
theorem verticalConstantLoop_apply (s : UnitAddCircle) (t : unitInterval) :
    (verticalConstantLoop s).val t = (((0 : ℝ) : UnitAddCircle), s) :=
  (rfl)

/-- The vertical circle `s ↦ ([0], [s])` of the torus is smooth. -/
private theorem contMDiff_verticalCircle :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      fun s : ℝ ↦ (((0 : ℝ) : UnitAddCircle), (s : UnitAddCircle)) :=
  contMDiff_const.prodMk (AddCircle.contMDiff_coe 1 ∞)

/-- **The loop of constant sections along the vertical circle encloses no area.** For the identity
of `T²` and its area form `dx ∧ dy`, the loop of constant seamed paths `γ_s ≡ ([0], [s])` sweeps
out a torus lying over the vertical circle, and its area transgression is `0`. -/
theorem areaTransgression_verticalConstantLoop :
    SmoothMappingTorus.areaTransgression SeamedArea.mpullback_refl_areaForm
        SeamedArea.isClosed_areaForm
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ verticalConstantLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) = 0 := by
  rw [SmoothMappingTorus.areaTransgression_singularHomologyMap_sectionFamily _ _
    (contMDiff_verticalCircle.comp contDiff_fst.contMDiff) (fun _ _ ↦ rfl) verticalConstantLoop
    (fun _ _ ↦ rfl), rectangleIntegral_comp_fst, neg_zero]

/-- **The flux one-form of `c ∂_x` is `c dy`.** For the constant vector field `X = c ∂_x` of the
torus, inserting `X` into the area form gives `ι_X (dx ∧ dy) = c dy`. -/
theorem bundleInterior_areaForm (c : ℝ) :
    bundleInterior
        (fun y ↦ ((c, 0) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) y))
        SeamedArea.areaForm.val =
      (c • SeamedFlux.dy).val := by
  refine funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : Matrix.vecCons ((c, 0) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) v = ![(c, 0), v 0] := by
    funext i
    fin_cases i <;> rfl
  -- `rw` does not apply to this goal: the field is a function into `ℝ × ℝ`, which is the tangent
  -- space only up to unfolding `TangentSpace`, so the steps are chained with `trans`.
  refine (bundleInterior_apply _ _ x v).trans ((congrArg _ hv).trans
    ((SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans
      ((SeamedArea.eval₂_areaForm x _ _).trans ?_)))
  simp [SeamedFlux.dy_apply]

/-- **Without a vector field, the loop of constant sections has period character `0`.** For the
identity of `T²` with its area form `dx ∧ dy`, the period character `P_0 = -⟨[dx ∧ dy], A⟩` of the
class `A` swept out by the loop of constant seamed paths along the vertical circle is `0`. -/
theorem periodCharacter_zero_verticalConstantLoop :
    SmoothMappingTorus.periodCharacter SeamedArea.mpullback_refl_areaForm
        SeamedArea.isClosed_areaForm 0
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ verticalConstantLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) = 0 := by
  -- The class is stated in the homology of the singular chains, the domain of `periodCharacter`
  -- only up to unfolding `singularHomologyFunctor`, so `periodCharacter_zero` is applied to the
  -- homomorphism before evaluating.
  refine (DFunLike.congr_fun (SmoothMappingTorus.periodCharacter_zero _ _) _).trans ?_
  exact (congrArg Neg.neg areaTransgression_verticalConstantLoop).trans neg_zero

/-- **For `X = c ∂_x`, the loop of constant sections has period character `c`.** For the identity
of `T²` with its area form `dx ∧ dy` and the flux one-form `c dy = ι_{c ∂_x} (dx ∧ dy)`, the
period character of the class swept out by the loop of constant seamed paths along the vertical
circle is the flux `∮ c dy = c` around that circle. -/
theorem periodCharacter_smul_dy_verticalConstantLoop (c : ℝ) :
    SmoothMappingTorus.periodCharacter SeamedArea.mpullback_refl_areaForm
        SeamedArea.isClosed_areaForm (c • SeamedFlux.dy).val
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ verticalConstantLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) = c := by
  refine (SmoothMappingTorus.periodCharacter_singularHomologyMap_sectionFamily _ _
    (contMDiff_verticalCircle.comp contDiff_fst.contMDiff) (fun _ _ ↦ rfl) verticalConstantLoop
    (fun _ _ ↦ rfl) ((c • SeamedFlux.dy).isSmoothForm.of_le (by simp))
    ((SmoothForm.isClosed_def _).1 (SeamedFlux.isClosed_dy.smul c)) 0).trans ?_
  rw [rectangleIntegral_comp_fst, zero_add, SmoothForm.smul_toRoughForm, pathIntegral_smul]
  exact (congrArg (c • ·) SeamedFlux.pathIntegral_dy_verticalCircle).trans (mul_one c)

/-- **A non-Hamiltonian change of the vector field changes the period character.** On the class
swept out by the loop of constant sections along the vertical circle, the period characters of
`X = c ∂_x` and of `X = 0` are `c` and `0`, which differ for `c ≠ 0`. -/
theorem periodCharacter_smul_dy_verticalConstantLoop_ne {c : ℝ} (hc : c ≠ 0) :
    SmoothMappingTorus.periodCharacter SeamedArea.mpullback_refl_areaForm
        SeamedArea.isClosed_areaForm (c • SeamedFlux.dy).val
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ verticalConstantLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) ≠
    SmoothMappingTorus.periodCharacter SeamedArea.mpullback_refl_areaForm
        SeamedArea.isClosed_areaForm 0
      (ContinuousMap.singularHomologyMap ℤ 2
        ((SeamedPath.sectionFamily _ verticalConstantLoop).comp ContinuousMap.prodSwap)
        (addCircleProdFundamentalClass 1 1)) := by
  rw [periodCharacter_smul_dy_verticalConstantLoop, periodCharacter_zero_verticalConstantLoop]
  exact hc

/-! ### Constant sections and the loop of translations -/

/-- The orbit `t ↦ x + ([t], 0)` of a point `x` of the torus under the loop of horizontal
translations, a seamed path of the identity: the image of the constant section at `x` under the
transport along that loop. -/
def translationOrbit (x : SeamedArea.T2) :
    SeamedPath (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) SeamedArea.T2 ∞).toHomeomorph.symm :=
  ⟨⟨fun t ↦ x + (((t : ℝ) : UnitAddCircle), 0), by fun_prop⟩, by simp⟩

/-- The seamed path `TauCeti.Examples.SeamedConstant.translationOrbit x` is the orbit of `x` under
the horizontal translations. -/
theorem translationOrbit_apply (x : SeamedArea.T2) (t : unitInterval) :
    (translationOrbit x).val t = x + (((t : ℝ) : UnitAddCircle), 0) :=
  (rfl)

/-- The first coordinate of a loop of the torus, read in the unit circle of `ℂ` through
`ℝ / ℤ ≅ S¹`, as a circle map. -/
private def firstCoordinateCircleMap
    (γ : SeamedPath (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) SeamedArea.T2 ∞).toHomeomorph.symm) :
    C(Circle, Circle) :=
  (AddCircle.homeomorphCircle one_ne_zero : C(UnitAddCircle, Circle)).comp
    (circleMapHomeomorphClosedUnitPath.symm
      (SeamedPath.idHomeomorph UnitAddCircle
        (SeamedPath.map (ContinuousMap.fst) (fun _ ↦ rfl) γ)))

private theorem continuous_firstCoordinateCircleMap : Continuous firstCoordinateCircleMap :=
  (ContinuousMap.continuous_postcomp _).comp (circleMapHomeomorphClosedUnitPath.symm.continuous.comp
    ((SeamedPath.idHomeomorph UnitAddCircle).continuous.comp (SeamedPath.map _ _).continuous))

private theorem firstCoordinateCircleMap_unitToCircle
    (γ : SeamedPath (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) SeamedArea.T2 ∞).toHomeomorph.symm)
    (t : unitInterval) :
    firstCoordinateCircleMap γ (unitToCircle t) =
      AddCircle.homeomorphCircle one_ne_zero (γ.val t).1 := by
  simp only [firstCoordinateCircleMap, ContinuousMap.comp_apply, ContinuousMap.coe_ofClass,
    circleMapHomeomorphClosedUnitPath_symm_unitToCircle, SeamedPath.coe_idHomeomorph]
  exact congrArg (AddCircle.homeomorphCircle one_ne_zero) (SeamedPath.map_apply _ _ γ t)

/-- **The loop of translations moves the constant sections to another free homotopy class.** For
every point `x` of the torus, the constant seamed path at `x` and its orbit `t ↦ x + ([t], 0)`
under the loop of horizontal translations lie in different path components of the space of seamed
paths of the identity, that is, they are not freely homotopic loops. -/
theorem not_joined_const_translationOrbit (x : SeamedArea.T2) :
    ¬ Joined (SeamedPath.const
      (φ := (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) SeamedArea.T2 ∞).toHomeomorph.symm) x rfl)
      (translationOrbit x) := by
  intro h
  set e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  -- The first coordinate of the constant loop is the constant circle map at `e x.1`.
  have h₀ : firstCoordinateCircleMap (SeamedPath.const
      (φ := (Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) SeamedArea.T2 ∞).toHomeomorph.symm) x rfl) =
      ContinuousMap.const _ (e x.1) :=
    ContinuousMap.ext fun z ↦ by
      obtain ⟨t, rfl⟩ := unitToCircle_surjective z
      exact (firstCoordinateCircleMap_unitToCircle _ t).trans
        (congrArg (fun y : SeamedArea.T2 ↦ e y.1) (SeamedPath.const_apply _ _ t))
  -- The first coordinate of the orbit is the rotation of the circle by `e x.1`.
  have h₁ : firstCoordinateCircleMap (translationOrbit x) =
      ContinuousMap.const _ (e x.1) * ContinuousMap.id Circle :=
    ContinuousMap.ext fun z ↦ by
      obtain ⟨t, rfl⟩ := unitToCircle_surjective z
      rw [firstCoordinateCircleMap_unitToCircle, translationOrbit_apply, ContinuousMap.mul_apply,
        ContinuousMap.const_apply, ContinuousMap.id_apply, Prod.fst_add,
        AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
        ← AddCircle.homeomorphCircle_apply one_ne_zero (((t : ℝ) : UnitAddCircle)),
        ← homeomorphCircle_symm_unitToCircle, Homeomorph.apply_symm_apply]
  have hdeg := (h.map continuous_firstCoordinateCircleMap).circleDegree_eq
  rw [h₀, h₁, ContinuousMap.circleDegree_mul, ContinuousMap.circleDegree_const,
    ContinuousMap.circleDegree_id] at hdeg
  exact zero_ne_one (hdeg.trans (zero_add 1))

end TauCeti.Examples.SeamedConstant
