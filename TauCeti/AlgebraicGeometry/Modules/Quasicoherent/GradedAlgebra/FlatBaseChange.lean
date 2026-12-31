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
algebra `⨁ₙ f_* Symⁿ L` of an invertible sheaf, this compares the section algebras of a polarised
scheme and of its base change (SGA 1, Exposé VIII, §7).

Base change along two successive squares agrees with base change along the pasted square
(`pushforwardBaseChange_horiz_comp`). This holds for arbitrary commutative squares, without
flatness or cartesianness; the comparison is an equality of graded algebra maps. It follows
degree by degree from `Scheme.Modules.pushforwardBaseChange_horiz_comp`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pushforwardBaseChange`: the base change
  morphism `g^* f_* ⟶ f'_* g'^*` of graded quasicoherent algebras of a commutative square;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pushforwardBaseChange_app_hom_hom_hom`:
  in degree `n` it is `Scheme.Modules.pushforwardBaseChange`;
* `GradedQuasicoherentAlgebra.pullback_map_pushforwardBaseChange_app_comp_counit`:
  its compatibility with the counits of the pullback--pushforward adjunctions;
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.isIso_pushforwardBaseChange` and
  `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pushforwardBaseChangeIso`: **flat base
  change**, for a cartesian square with `g` flat.
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.pushforwardBaseChange_horiz_comp`:
  compatibility with successive base changes.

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

/-- Evaluation `f'^* f'_* g'^* A ⟶ g'^* A` after the pullback of the base change morphism is the
pullback of evaluation `f^* f_* A ⟶ A`, through the comparison `f'^* g^* ≅ g'^* f^*` of composite
pullbacks: the counit form of the mate correspondence defining `pushforwardBaseChange`. -/
@[reassoc]
theorem pullback_map_pushforwardBaseChange_app_comp_counit (w : CommSq g' f' f g)
    (A : GradedQuasicoherentAlgebra X) :
    (pullback f').map ((pushforwardBaseChange w).app A) ≫
        (pullbackPushforwardAdjunction f').counit.app ((pullback g').obj A) =
      (pullbackCompIsoOfCommSq w).inv.app ((pushforward f).obj A) ≫
        (pullback g').map ((pullbackPushforwardAdjunction f).counit.app A) :=
  mateEquiv_counit _ _ _ _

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

section Paste

variable {X'' S'' : Scheme.{u}} {f'' : X'' ⟶ S''} {k : S'' ⟶ S'} {g'' : X'' ⟶ X'}
  [QuasiCompact f''] [QuasiSeparated f'']

/-- Base change of graded quasicoherent algebras along two successive commutative squares is
base change along the composite square, through the canonical identifications of iterated
pullbacks. This equality is in the category of graded algebras, so it respects multiplication
as well as the individual homogeneous components. -/
theorem pushforwardBaseChange_horiz_comp (w₁ : CommSq g' f' f g) (w₂ : CommSq g'' f'' f' k)
    (A : GradedQuasicoherentAlgebra X) :
    (pushforwardBaseChange (w₂.horiz_comp w₁)).app A =
      (pullbackComp k g).inv.app _ ≫ (pullback k).map ((pushforwardBaseChange w₁).app A) ≫
        (pushforwardBaseChange w₂).app ((pullback g').obj A) ≫
          (pushforward f'').map ((pullbackComp g'' g').hom.app A) := by
  apply hom_ext
  intro n
  simp only [comp_hom_hom_hom, pushforwardBaseChange_app_hom_hom_hom,
    pullbackComp_inv_app_hom_hom_hom, pullbackComp_hom_app_hom_hom_hom,
    pullback_map_hom_hom_hom, pushforward_map_hom_hom_hom]
  -- The components mix scheme modules with the unfolded sheaf category; normalize the
  -- transports before applying the module-level pasting law.
  dsimp only [CommMon.toMon]
  rw [NatTrans.congr (Scheme.Modules.pullbackComp k g).inv (pushforward_obj_obj_X f A n),
    NatTrans.congr (Scheme.Modules.pushforwardBaseChange w₂) (pullback_obj_obj_X g' A n)]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [Scheme.Modules.pushforwardBaseChange_horiz_comp w₁ w₂]
  simp only [Category.assoc]

end Paste

end GradedQuasicoherentAlgebra

end

end AlgebraicGeometry

end TauCeti
