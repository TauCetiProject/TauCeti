/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.Monoidal

/-!
# Tensor products of associated quasi-coherent modules

Let `H` be a commutative Hopf algebra over `R` and `P` a torsor under the base change of `Spec H`
to an `R`-scheme `S`, for a topology bounded by the fpqc topology.

* `TauCeti.GroupScheme.monoidalAssociatedCoefficient` makes the functor sending an `H`-comodule
  to its associated quasi-coherent module strong monoidal.
* `TauCeti.GroupScheme.isMonoidal_associatedCoefficientPullbackIso_hom` identifies the unit and
  tensor comparisons after pullback to `P` with those for pullback of the underlying modules.

We specialize the descent results `TauCeti.GroupScheme.monoidalAssociatedModule` and
`TauCeti.GroupScheme.isMonoidal_associatedModulePullbackIso_hom` to the representation on
the pullback of the quasi-coherent module of a comodule.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace TauCeti.GroupScheme

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {S : Scheme.{u}} {s : S ⟶ Spec (.of R)}
  {J : GrothendieckTopology Scheme.{u}} {P : Over S}
  [ModObj (hopfSpecOver H s).X P] (h : (J.over S).IsTorsor (hopfSpecOver H s) P)
  (hJ : J ≤ Scheme.fpqcTopology)

/-- The quasi-coherent module associated with a comodule is strong monoidal in the comodule. -/
@[no_expose]
instance monoidalAssociatedCoefficient : (associatedCoefficient h hJ).Monoidal :=
  inferInstanceAs (ComoduleCat.qcohRepresentationOver H s ⋙ associatedModule h hJ).Monoidal

-- The functor and its monoidal structure are composites by definition, so the
-- four comparison laws for composite functors apply directly.
/-- The unit comparison for associated coefficients is the composite of the
comparisons for the representation over `S` and the associated module. -/
@[simp]
theorem associatedCoefficient_ε :
    ε (associatedCoefficient h hJ) =
      ε (associatedModule h hJ) ≫
      (associatedModule h hJ).map (ε (ComoduleCat.qcohRepresentationOver H s)) :=
  comp_ε (ComoduleCat.qcohRepresentationOver H s) (associatedModule h hJ)

/-- The tensor comparison for associated coefficients is the composite of the
comparisons for the representation over `S` and the associated module. -/
@[simp]
theorem associatedCoefficient_μ (V W : ComoduleCat.{u, u, u} R H) :
    μ (associatedCoefficient h hJ) V W =
      μ (associatedModule h hJ)
        ((ComoduleCat.qcohRepresentationOver H s).obj V)
        ((ComoduleCat.qcohRepresentationOver H s).obj W) ≫
      (associatedModule h hJ).map (μ (ComoduleCat.qcohRepresentationOver H s) V W) :=
  comp_μ (ComoduleCat.qcohRepresentationOver H s) (associatedModule h hJ) V W

/-- The inverse unit comparison for associated coefficients is the composite of the
comparisons for the representation over `S` and the associated module. -/
@[simp]
theorem associatedCoefficient_η :
    η (associatedCoefficient h hJ) =
      (associatedModule h hJ).map (η (ComoduleCat.qcohRepresentationOver H s)) ≫
      η (associatedModule h hJ) :=
  comp_η (ComoduleCat.qcohRepresentationOver H s) (associatedModule h hJ)

/-- The inverse tensor comparison for associated coefficients is the composite of the
comparisons for the representation over `S` and the associated module. -/
@[simp]
theorem associatedCoefficient_δ (V W : ComoduleCat.{u, u, u} R H) :
    δ (associatedCoefficient h hJ) V W =
      (associatedModule h hJ).map (δ (ComoduleCat.qcohRepresentationOver H s) V W) ≫
      δ (associatedModule h hJ)
        ((ComoduleCat.qcohRepresentationOver H s).obj V)
        ((ComoduleCat.qcohRepresentationOver H s).obj W) :=
  comp_δ (ComoduleCat.qcohRepresentationOver H s) (associatedModule h hJ) V W

/-- The tautological frame of the associated quasi-coherent module is monoidal. -/
instance isMonoidal_associatedCoefficientPullbackIso_hom :
    NatTrans.IsMonoidal (associatedCoefficientPullbackIso h hJ).hom := by
  let A := ComoduleCat.qcohRepresentationOver H s
  let B := associatedModule h hJ
  let U := Pseudofunctor.Representation.forget qcohPseudofunctor.{u}
    (yonedaGrp.obj (hopfSpecOver H s))
  let L := (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor
  -- These are the four factors of the frame, with the two changes of parentheses
  -- on either side of the monoidal descent comparison.
  let i := (Functor.associator A B L).hom
  let j := Functor.whiskerLeft A (associatedModulePullbackIso h hJ).hom
  let k := (Functor.associator A U L).inv
  let l := Functor.whiskerRight (ComoduleCat.qcohRepresentationOverCompForgetIso H s).hom L
  -- For the first associator, present the source of pullback as the target of B.
  -- The second associator uses the pseudofunctor fibre, the target of U.
  let L' : QuasicoherentSheaf S ⥤ QuasicoherentSheaf P.left := L
  let _ : L'.Monoidal := monoidalQcohPseudofunctorMap P.hom.op.toLoc
  have hi : NatTrans.IsMonoidal i :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.associator A B L').hom)
  have hj : NatTrans.IsMonoidal j := by unfold j; infer_instance
  have hk : NatTrans.IsMonoidal k := by unfold k; infer_instance
  have hl : NatTrans.IsMonoidal l := by unfold l; infer_instance
  -- Identify the composite through its components, using the identity maps of
  -- the comparison that forgets the action.
  have he : (associatedCoefficientPullbackIso h hJ).hom = i ≫ j ≫ k ≫ l := by
    apply NatTrans.ext
    funext V
    simp only [i, j, k, l, associatedCoefficientPullbackIso_hom_app, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      ComoduleCat.qcohRepresentationOverCompForgetIso_hom_app]
    erw [Functor.associator_hom_app, Functor.associator_inv_app, CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
  rw [he]
  exact NatTrans.IsMonoidal.comp i (j ≫ k ≫ l)

end TauCeti.GroupScheme
