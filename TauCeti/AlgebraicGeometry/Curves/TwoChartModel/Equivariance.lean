/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AlgHom
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.AlgebraicGeometry.Scheme.Place.Hom

/-!
# Equivariance of the point–place dictionary

An isomorphism of function fields induces an isomorphism of their regular proper models in the
opposite direction. On closed points this is exactly transport of places along the inverse field
isomorphism. In particular, the geometric automorphism induced by the inverse of a field
automorphism realizes its usual left action on places.

This transfers finite orbits of closed points to finite orbits of places. It allows a finite
exceptional orbit on a regular model to be used in the study of function-field automorphisms.

## References

* R. Hartshorne, *Algebraic Geometry*, Section I.6.
* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, §3, p. 5.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

universe u

variable {k F F' : Type u} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  {hF : IsFunctionField k F} {hF' : IsFunctionField k F'} {x : F} {hx : x ≠ 0}
  {x' : F'} {hx' : x' ≠ 0} (hxt : Transcendental k x) (hx't : Transcendental k x')

/-- The point–place dictionary carries the image of a closed point under the model isomorphism
induced by `e : F ≃ₐ[k] F'` to its place transported along `e.symm`. -/
theorem equivPlace_mapOfIsOpenImmersion_isoOfAlgEquiv (e : F ≃ₐ[k] F')
    (p : CodimensionOnePoint (twoChartModel hF' hx')) :
    equivPlace (hF := hF) (hx := hx) hxt
        (CodimensionOnePoint.mapOfIsOpenImmersion
          (isoOfAlgEquiv hF hF' hx hx' e (hxt := hxt) (hx't := hx't)).hom p) =
      (equivPlace hx't p).map e.symm := by
  let f := (isoOfAlgEquiv hF hF' hx hx' e (hxt := hxt) (hx't := hx't)).hom
  have : f.IsOver (Spec (.of k)) := by
    dsimp only [f]
    rw [isoOfAlgEquiv_hom]
    infer_instance
  let q : CodimensionOnePoint (twoChartModel hF hx) :=
    ⟨f p, (coheight_eq_of_isOpenImmersion f).trans p.property⟩
  have : IsDiscreteValuationRing ((twoChartModel hF hx).presheaf.stalk (f p)) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk q
  have hq : CodimensionOnePoint.mapOfIsOpenImmersion f p = q :=
    Subtype.ext (CodimensionOnePoint.coe_mapOfIsOpenImmersion f p)
  rw [hq, equivPlace_apply, equivPlace_apply,
    f.toPlace_eq_map_functionFieldEquiv (k := k) p, Place.map_map, Place.map_map]
  congr 1
  apply AlgEquiv.symm_bijective.injective
  ext z
  apply (functionFieldEquiv hx't).injective
  simp only [AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, AlgEquiv.ofCommutes_apply,
    Scheme.Hom.functionFieldEquiv_apply, f, isoOfAlgEquiv_hom,
    functionFieldEquiv_functionFieldMap_homOfAlgHom, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply]

/-- The model isomorphism induced by `e` sends the point of `P` to the point of
`P.map e.symm`. -/
@[simp]
theorem homOfAlgHom_algEquiv_equivPlace_symm (e : F ≃ₐ[k] F') (P : Place k F') :
    homOfAlgHom hF hF' hx hx' hxt hx't e
        ((equivPlace hx't).symm P : twoChartModel hF' hx') =
      ((equivPlace hxt).symm (P.map e.symm) : twoChartModel hF hx) := by
  have h := equivPlace_mapOfIsOpenImmersion_isoOfAlgEquiv
    (hF := hF) (hF' := hF') (hx := hx) (hx' := hx') hxt hx't e ((equivPlace hx't).symm P)
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    CodimensionOnePoint.coe_mapOfIsOpenImmersion,
    isoOfAlgEquiv_hom] using
    congrArg (fun Q ↦ ((equivPlace hxt).symm Q : twoChartModel hF hx)) h

/-- A finite orbit of a closed point under geometric automorphisms gives a finite orbit of its
place under field automorphisms. No rationality of the point or perfectness of `k` is required. -/
theorem finite_orbit_of_finite_setOf_exists_iso
    (p : CodimensionOnePoint (twoChartModel hF hx))
    (hfin : {y : twoChartModel hF hx | ∃ e : twoChartModel hF hx ≅ twoChartModel hF hx,
      e.hom ≫ (twoChartModel hF hx ↘ Spec (.of k)) =
        (twoChartModel hF hx ↘ Spec (.of k)) ∧ e.hom p = y}.Finite) :
    (MulAction.orbit (F ≃ₐ[k] F) (equivPlace hxt p)).Finite := by
  let j : Place k F → twoChartModel hF hx := fun P ↦ ((equivPlace hxt).symm P).val
  have hj : Function.Injective j := Subtype.val_injective.comp (equivPlace hxt).symm.injective
  apply Set.Finite.of_finite_image (f := j) _ hj.injOn
  refine hfin.subset ?_
  rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
  refine ⟨isoOfAlgEquiv hF hF hx hx σ.symm (hxt := hxt) (hx't := hxt), ?_, ?_⟩
  · simp only [isoOfAlgEquiv_hom, comp_over]
  · simpa only [j, Equiv.symm_apply_apply, isoOfAlgEquiv_hom, Place.smul_eq_map_self,
      AlgEquiv.symm_symm] using
      homOfAlgHom_algEquiv_equivPlace_symm hxt hxt σ.symm (equivPlace hxt p)

end TauCeti.AlgebraicGeometry.twoChartModel
