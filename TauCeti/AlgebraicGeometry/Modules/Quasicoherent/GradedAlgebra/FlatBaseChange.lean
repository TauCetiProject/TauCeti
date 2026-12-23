/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-!
# Flat base change for pushforwards of graded quasicoherent algebras

Consider a commutative square of schemes `g' ≫ f = f' ≫ g`, with `g' : X' ⟶ X`, `f : X ⟶ S`,
`f' : X' ⟶ S'` and `g : S' ⟶ S`, where `f` and `f'` are quasi-compact and quasi-separated. For a
graded quasicoherent algebra `A = ⨁ₙ Aₙ` on `X`, the pushforwards `f_* A` and `f'_* g'^* A` are
graded quasicoherent algebras (`GradedQuasicoherentAlgebra.pushforward`), and the base change
morphism

`g^* f_* A ⟶ f'_* g'^* A`

(`GradedQuasicoherentAlgebra.pushforwardBaseChange`) is a morphism of graded algebras: it is the
mate, under the graded pullback--pushforward adjunctions of `f` and `f'`, of the comparison
`f'^* g^* ≅ g'^* f^*` of composite pullbacks (`GradedQuasicoherentAlgebra.pullbackCompIsoOfCommSq`).
In each degree it is the base change morphism `g^* f_* Aₙ ⟶ f'_* g'^* Aₙ` of modules
(`GradedQuasicoherentAlgebra.pushforwardBaseChange_app_hom_hom_hom`), because the latter is the
mate of the comparison of module pullbacks (`Scheme.Modules.pushforwardBaseChange_eq_mate`) and
the graded adjunctions and comparisons are the module ones degree by degree.

When the square is cartesian and `g` is flat, the module base change morphism is an isomorphism on
the quasicoherent components `Aₙ` (`Scheme.Modules.isIso_pushforwardBaseChange_app`), so the graded
one is an isomorphism (`GradedQuasicoherentAlgebra.pushforwardBaseChangeIso`). Thus flat base
change holds for direct images of graded quasicoherent algebras, compatibly with their units and
multiplications, and not only for their homogeneous components as modules. Applied to the section
algebra `⨁ₙ f_* Symⁿ L` of an invertible sheaf, this is the comparison through which the section
algebra of a polarised scheme descends (SGA 1, Exposé VIII, §7).

## Main declarations

* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pushforwardBaseChange`: the base change
  morphism `g^* f_* ⟶ f'_* g'^*` of graded quasicoherent algebras of a commutative square;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pushforwardBaseChange_app_hom_hom_hom`:
  in degree `n` it is `Scheme.Modules.pushforwardBaseChange`;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isIso_pushforwardBaseChange` and
  `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pushforwardBaseChangeIso`: **flat base
  change**, for a cartesian square with `g` flat.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH) (flat base
  change).
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
-/

public section

open CategoryTheory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace GradedQuasicoherentAlgebra

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']

/-- The **base change morphism** `g^* f_* A ⟶ f'_* g'^* A` of graded quasicoherent algebras of a
commutative square `g' ≫ f = f' ≫ g`: the mate, under the graded pullback--pushforward adjunctions
of `f` and `f'`, of the comparison `f'^* g^* ⟶ g'^* f^*` of composite pullbacks. In degree `n` it is
the base change morphism of modules (`pushforwardBaseChange_app_hom_hom_hom`), and it is an
isomorphism when the square is cartesian and `g` is flat (`isIso_pushforwardBaseChange`). -/
def pushforwardBaseChange (w : CommSq g' f' f g) :
    pushforward f ⋙ pullback g ⟶ pullback g' ⋙ pushforward f' :=
  mateEquiv (pullbackPushforwardAdjunction f) (pullbackPushforwardAdjunction f')
    (pullbackCompIsoOfCommSq w).inv

/-- In degree `n`, the base change morphism of graded algebras is the base change morphism
`g^* f_* Aₙ ⟶ f'_* g'^* Aₙ` of modules, up to the identifications `pullback_obj_obj_X` and
`pushforward_obj_obj_X`. -/
@[simp]
theorem pushforwardBaseChange_app_hom_hom_hom (w : CommSq g' f' f g)
    (A : GradedQuasicoherentAlgebra X) (n : ℕ) :
    ((pushforwardBaseChange w).app A).hom.hom.hom n =
      eqToHom ((pullback_obj_obj_X g _ n).trans (congrArg _ (pushforward_obj_obj_X f A n))) ≫
        (Scheme.Modules.pushforwardBaseChange w).app (A.obj.X n) ≫
          eqToHom ((pushforward_obj_obj_X f' _ n).trans
            (congrArg _ (pullback_obj_obj_X g' A n))).symm := by
  -- Both sides are mates of comparisons of composite pullbacks; compare them degree by degree.
  rw [Scheme.Modules.pushforwardBaseChange_eq_mate]
  simp only [pushforwardBaseChange, mateEquiv_apply, NatTrans.comp_app, comp_hom_hom_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app, Functor.associator_hom_app,
    Functor.associator_inv_app, ObjectProperty.FullSubcategory.id_hom, CommMon.id_hom,
    GradedObject.categoryOfGradedObjects_id, Category.id_comp,
    pullbackPushforwardAdjunction_unit_app_hom_hom_hom,
    pullbackPushforwardAdjunction_counit_app_hom_hom_hom, pushforward_map_hom_hom_hom,
    pullback_map_hom_hom_hom, pullbackCompIsoOfCommSq_inv_app_hom_hom_hom, Functor.comp_obj]
  -- Move the units and the comparison onto the module objects `g^* f_* Aₙ` and `f_* Aₙ`.
  rw [NatTrans.congr (Scheme.Modules.pullbackPushforwardAdjunction f').unit
      ((pullback_obj_obj_X g _ n).trans (congrArg _ (pushforward_obj_obj_X f A n))),
    NatTrans.congr (Scheme.Modules.pullbackCompIsoOfCommSq w).inv (pushforward_obj_obj_X f A n)]
  -- As in `pullbackPushforwardAdjunction`, unfold `CommMon.toMon` to cancel the transports.
  dsimp only [CommMon.toMon]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp]
  -- The remaining identity is stated in the unfolded sheaf category.
  erw [Category.comp_id]

/-- **Flat base change for graded quasicoherent algebras**, objectwise: for a cartesian square with
`g` flat, the base change morphism `g^* f_* A ⟶ f'_* g'^* A` is an isomorphism, since it is the
module base change morphism of the quasicoherent components `Aₙ` in each degree. -/
theorem isIso_pushforwardBaseChange_app (H : IsPullback g' f' f g) [Flat g]
    (A : GradedQuasicoherentAlgebra X) : IsIso ((pushforwardBaseChange H.toCommSq).app A) :=
  isIso_of_isIso_hom_hom_hom _ fun n ↦ by
    rw [pushforwardBaseChange_app_hom_hom_hom]
    have := Scheme.Modules.isIso_pushforwardBaseChange_app H (A.obj.X n)
    -- Explicit composition reconciles the scheme and unfolded sheaf category instances.
    exact IsIso.comp_isIso' (eqToIso (by simp)).isIso_hom
      (IsIso.comp_isIso' this (eqToIso (by simp)).isIso_hom)

/-- **Flat base change for graded quasicoherent algebras**: for a cartesian square with `g` flat,
the base change morphism `g^* f_* ⟶ f'_* g'^*` is a natural isomorphism. -/
theorem isIso_pushforwardBaseChange (H : IsPullback g' f' f g) [Flat g] :
    IsIso (pushforwardBaseChange H.toCommSq) :=
  have := isIso_pushforwardBaseChange_app H
  NatIso.isIso_of_isIso_app _

/-- **Flat base change for graded quasicoherent algebras**: for a cartesian square with `g` flat,
the isomorphism `g^* f_* A ≅ f'_* g'^* A` of graded quasicoherent algebras, natural in `A`, given
by the base change morphism (`pushforwardBaseChangeIso_hom`). -/
def pushforwardBaseChangeIso (H : IsPullback g' f' f g) [Flat g] :
    pushforward f ⋙ pullback g ≅ pullback g' ⋙ pushforward f' :=
  have := isIso_pushforwardBaseChange H
  asIso (pushforwardBaseChange H.toCommSq)

/-- The flat base change isomorphism is the base change morphism. -/
@[simp]
theorem pushforwardBaseChangeIso_hom (H : IsPullback g' f' f g) [Flat g] :
    (pushforwardBaseChangeIso H).hom = pushforwardBaseChange H.toCommSq :=
  (rfl)

end GradedQuasicoherentAlgebra

end

end AlgebraicGeometry

end TauCeti
