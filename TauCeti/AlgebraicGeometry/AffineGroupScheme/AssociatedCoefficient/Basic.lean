/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Tilde.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.AssociatedModule.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# The quasi-coherent module associated with a torsor and a comodule

Let `H` be a commutative Hopf algebra over a commutative ring `R`, `s : S ⟶ Spec R` a scheme over
`Spec R` and `G` the base change of `Spec H` to `S`. Let `P` be a torsor under `G` for a topology
coarser than the fpqc topology. An `H`-comodule `V` gives a representation of `G` on the pullback
`s^* V~`, and `TauCeti.GroupScheme.associatedCoefficient` is the quasi-coherent module on `S`
associated with it (`TauCeti.GroupScheme.associatedModule`), functorially in `V`.

There is no finiteness or flatness hypothesis on `H` or `V`. If `V` is finitely generated and
projective, the associated module is finite locally free, with the rank of `V`.

For a torsor `Spec A ⟶ Spec B`, the algebraic construction is
`TauCeti.ComoduleAlgebra.contractedProduct`, the `B`-module of coinvariants of `A ⊗[R] V`. The two
are not compared here.

## Conventions

The torsor `P` has a left action. The descent convention is
`(p, v) ∼ (g • p, g • v)`, as in
`TauCeti.AlgebraicGeometry.GroupScheme.Torsor.AssociatedModule.Basic`.
Writing the right action as `p ⋅ g = g⁻¹ • p`, this reads
`(p, v) ∼ (p ⋅ g, g⁻¹ • v)`.

## Main definitions

* `TauCeti.GroupScheme.associatedCoefficient`: the functor sending a comodule to the associated
  quasi-coherent module.
* `TauCeti.GroupScheme.associatedCoefficientPullbackIso`: its pullback to `P` is the pullback of
  `s^* V~`, naturally in `V`.

## Main results

* `TauCeti.GroupScheme.pullHom_associatedCoefficientPullbackIso_hom_app_comp_action_hom`: this
  identification is equivariant.
* `TauCeti.GroupScheme.isFiniteLocallyFree_associatedCoefficient` and
  `TauCeti.GroupScheme.rank_associatedCoefficient`: finite local freeness and rank.

## References

* J. S. Milne, *Canonical models of (mixed) Shimura varieties and automorphic vector bundles*,
  Chapter III, Lemma 3.1(a), for vector bundles over a field.
* J. C. Jantzen, *Representations of Algebraic Groups I*, MPIM preprint 1985/9, §5.10, for the
  sheaf on the quotient `X/K` of a group scheme associated with a representation of a subgroup `K`.
-/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped MonObj

namespace TauCeti.GroupScheme

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {S : Scheme.{u}} {s : S ⟶ Spec (.of R)}
  {J : GrothendieckTopology Scheme.{u}} {P : Over S}
  [ModObj (hopfSpecOver H s).X P] (h : (J.over S).IsTorsor (hopfSpecOver H s) P)
  (hJ : J ≤ Scheme.fpqcTopology)

/-- **The quasi-coherent module associated with a comodule.** The functor sending a comodule `V`
over `H` to the quasi-coherent module on `S` associated with the representation `s^* V~` of the
base change of `Spec H` and the torsor `P`. For the quotient morphism `X ⟶ X/K` by a subgroup `K`
of a group scheme `X` it is called the associated sheaf (Jantzen, *Representations of Algebraic
Groups I*, MPIM preprint 1985/9, 5.10). -/
-- The component formulas for the pullback isomorphism identify the source with the
-- associated module of the representation.
@[expose]
def associatedCoefficient : ComoduleCat.{u, u, u} R H ⥤ AlgebraicGeometry.QuasicoherentSheaf S :=
  ComoduleCat.qcohRepresentationOver H s ⋙ associatedModule h hJ

/-- The pullback to `P` of the associated module is the pullback of `s^* V~`, naturally in the
comodule `V`. Its equivariance is
`pullHom_associatedCoefficientPullbackIso_hom_app_comp_action_hom`. -/
def associatedCoefficientPullbackIso :
    associatedCoefficient h hJ ⋙ (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor ≅
      (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ (tildeEquiv (R := .of R)).functor ⋙
        (qcohPseudofunctor.map s.op.toLoc).toFunctor) ⋙
          (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ComoduleCat.qcohRepresentationOver H s)
      (associatedModulePullbackIso h hJ) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ComoduleCat.qcohRepresentationOverCompForgetIso H s) _

-- The next two lemmas are not `simp` lemmas. After such a rewrite `simp` can no longer cancel the
-- identification with its inverse by `Iso.hom_inv_id_app` and `Iso.inv_hom_id_app`.
/-- At `V` the identification over `P` is the one for the representation `s^* V~`. -/
theorem associatedCoefficientPullbackIso_hom_app (V : ComoduleCat.{u, u, u} R H) :
    (associatedCoefficientPullbackIso h hJ).hom.app V =
      (associatedModulePullbackIso h hJ).hom.app
        ((ComoduleCat.qcohRepresentationOver H s).obj V) := by
  have h₁ := (congrArg (qcohPseudofunctor.map P.hom.op.toLoc).toFunctor.map
    (ComoduleCat.qcohRepresentationOverCompForgetIso_hom_app H s V)).trans
      (CategoryTheory.Functor.map_id _ _)
  -- The associators have identities as components. `simp` doesn't remove them, since the fibre of
  -- `qcohPseudofunctor` over `S` is `QuasicoherentSheaf S` only by unfolding.
  exact (Category.id_comp _).trans <| (congrArg (_ ≫ ·) ((Category.id_comp _).trans h₁)).trans
    (Category.comp_id _)

/-- At `V` the inverse of the identification over `P` is the one for the representation `s^* V~`. -/
theorem associatedCoefficientPullbackIso_inv_app (V : ComoduleCat.{u, u, u} R H) :
    (associatedCoefficientPullbackIso h hJ).inv.app V =
      (associatedModulePullbackIso h hJ).inv.app
        ((ComoduleCat.qcohRepresentationOver H s).obj V) :=
  (Iso.inv_eq_inv ((associatedCoefficientPullbackIso h hJ).app V)
    ((associatedModulePullbackIso h hJ).app ((ComoduleCat.qcohRepresentationOver H s).obj V))).mpr
      (associatedCoefficientPullbackIso_hom_app h hJ V)

/-- **Equivariance of the identification over `P`.** If a point `g` of the base change of `Spec H`
takes the point `p₁` of `P` to `p₂`, then the identification at `p₂` is the one at `p₁` followed by
the action of `g` on the pullback of `s^* V~`. For a formula for this action see
`ComoduleCat.qcohRepresentationOver_obj_action_hom_hom`. -/
theorem pullHom_associatedCoefficientPullbackIso_hom_app_comp_action_hom
    (V : ComoduleCat.{u, u, u} R H) {T : Scheme.{u}} (q : T ⟶ S) {p₁ p₂ : Over.mk q ⟶ P}
    {g : Over.mk q ⟶ (hopfSpecOver H s).X} (hg : g • p₁ = p₂) :
    pullHom (M₂ := ((ComoduleCat.qcohRepresentationOver H s).obj V).obj)
        ((associatedCoefficientPullbackIso h hJ).hom.app V) p₁.left q q (Over.w p₁) (Over.w p₁) ≫
      (((ComoduleCat.qcohRepresentationOver H s).obj V).action q g).hom =
    pullHom (M₂ := ((ComoduleCat.qcohRepresentationOver H s).obj V).obj)
        ((associatedCoefficientPullbackIso h hJ).hom.app V) p₂.left q q (Over.w p₂)
          (Over.w p₂) := by
  rw [associatedCoefficientPullbackIso_hom_app]
  exact pullHom_associatedModulePullbackIso_hom_app_comp_action_hom h hJ _ q hg

/-- The module associated with a finitely generated projective comodule is finite locally free. -/
theorem isFiniteLocallyFree_associatedCoefficient (V : ComoduleCat.{u, u, u} R H)
    [hfin : Module.Finite R V] [hproj : Module.Projective R V] :
    Scheme.Modules.isFiniteLocallyFree S ((associatedCoefficient h hJ).obj V).obj :=
  -- The underlying module is `s^* V~` by `ComoduleCat.qcohRepresentationOver_obj_obj`
  -- and `qcohPseudofunctor_map_toFunctor_obj_obj`.
  (isFiniteLocallyFree_associatedModule_iff h hJ _).2 <|
    Scheme.Modules.isFiniteLocallyFree_pullback s <|
      (isFiniteLocallyFree_tilde_iff (R := .of R)
        ((forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R)).obj V)).2 ⟨hfin, hproj⟩

/-- The rank at `x` of the module associated with a finitely generated projective comodule `V` is
the rank of `V` at the image of `x` in `Spec R`. -/
@[simp]
theorem rank_associatedCoefficient (V : ComoduleCat.{u, u, u} R H)
    [hfin : Module.Finite R V] [hproj : Module.Projective R V] (x : S) :
    FiniteLocallyFreeSheaf.rank ⟨_, isFiniteLocallyFree_associatedCoefficient h hJ V⟩ x =
      Module.rankAtStalk (R := R) V (s x) := by
  let M : (finiteProjectiveModules (CommRingCat.of R)).FullSubcategory :=
    ⟨(forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R)).obj V,
      finiteProjectiveModules_iff.mpr ⟨hfin, hproj⟩⟩
  have hM := Scheme.Modules.isFiniteLocallyFree_pullback s
    ((FiniteLocallyFreeSheaf.finiteProjectiveEquiv (.of R)).functor.obj M).property
  refine (DFunLike.congr_fun (rank_associatedModule h hJ
    ((ComoduleCat.qcohRepresentationOver H s).obj V) _) x).trans ?_
  -- The underlying module is `s^* V~` by `ComoduleCat.qcohRepresentationOver_obj_obj`
  -- and `qcohPseudofunctor_map_toFunctor_obj_obj`.
  refine (FiniteLocallyFreeSheaf.rank_mk_pullback_obj_apply s
    ((FiniteLocallyFreeSheaf.finiteProjectiveEquiv (.of R)).functor.obj M) hM x).trans ?_
  exact FiniteLocallyFreeSheaf.rank_finiteProjectiveEquiv_functor_obj_apply M _

end TauCeti.GroupScheme
