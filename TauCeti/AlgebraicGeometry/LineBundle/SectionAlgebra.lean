/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback

/-!
# The section algebra of an invertible sheaf

Let `f : X ⟶ S` be quasi-compact and quasi-separated and let `L` be an invertible sheaf on `X`.
The *section algebra* of `L` relative to `S` is the graded quasicoherent algebra

`⨁ₙ f_* Symⁿ L`

on `S` (`InvertibleSheaf.sectionAlgebra`): the pushforward
(`GradedQuasicoherentAlgebra.pushforward`) of the graded symmetric algebra `Sym L`
(`gradedSymmetricAlgebra`). Since `L` is invertible, `Symⁿ L` is its `n`-th tensor power, so over
an affine `S` this is the graded ring `⨁ₙ Γ(X, L^{⊗n})` of sections of the powers of `L`. When
`L` is relatively ample, `X` is an open subscheme of the relative `Proj` of this graded algebra
(all of it under further hypotheses, for instance when `f` is proper), and it is the graded
algebra used in effective descent of polarised schemes (SGA 1, Exposé VIII, §7). Its formation is
functorial in `L`, so isomorphic invertible sheaves have isomorphic section algebras.

Its formation commutes with flat base change (`InvertibleSheaf.sectionAlgebraBaseChangeIso`): for a
cartesian square `g' ≫ f = f' ≫ g` with `g` flat, the pullback along `g` of the section algebra of
`L` is the section algebra of `g'^* L`, as graded quasicoherent algebras. This is flat base change
of graded pushforwards (`GradedQuasicoherentAlgebra.pushforwardBaseChangeIso`) followed by the
compatibility `g'^* Sym L ≅ Sym (g'^* L)` of symmetric algebras with pullback
(`pullbackGradedSymmetricAlgebraIso`).

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebra`: the section algebra
  `⨁ₙ f_* Symⁿ L`, as a functor of `L`, with homogeneous components `sectionAlgebra_obj_obj_X`
  and morphisms `sectionAlgebra_map_hom_hom_hom`;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraBaseChangeIso`: its flat base change,
  described by `sectionAlgebraBaseChangeIso_hom`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §3.1 and §4.6.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
* The Stacks Project, Chapter *Morphisms of Schemes*, Section *Relatively ample sheaves*, where a
  relatively ample invertible sheaf embeds its scheme into the relative `Proj` of its section
  algebra.
-/

public section

open CategoryTheory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace InvertibleSheaf

variable {X X' S S' : Scheme.{u}}

/-- The **section algebra** `⨁ₙ f_* Symⁿ L` of an invertible sheaf `L` on `X`, relative to a
quasi-compact quasi-separated `f : X ⟶ S`: the pushforward along `f` of the graded symmetric algebra
of `L`, as a graded quasicoherent algebra on `S`, functorially in `L`. Since `L` is invertible,
`Symⁿ L` is its `n`-th tensor power. -/
@[expose]
def sectionAlgebra (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    InvertibleSheaf X ⥤ GradedQuasicoherentAlgebra S :=
  toQuasicoherent X ⋙ gradedSymmetricAlgebra X ⋙ GradedQuasicoherentAlgebra.pushforward f

/-- The section algebra of `L` is the pushforward along `f` of the graded symmetric algebra of
`L`. -/
theorem sectionAlgebra_obj (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (L : InvertibleSheaf X) :
    (sectionAlgebra f).obj L = (GradedQuasicoherentAlgebra.pushforward f).obj
      ((gradedSymmetricAlgebra X).obj ((toQuasicoherent X).obj L)) :=
  rfl

/-- The section algebra acts on a morphism `φ` of invertible sheaves by the pushforward along `f`
of the morphism `Sym φ` of graded symmetric algebras. -/
theorem sectionAlgebra_map (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {L L' : InvertibleSheaf X} (φ : L ⟶ L') :
    (sectionAlgebra f).map φ = (GradedQuasicoherentAlgebra.pushforward f).map
      ((gradedSymmetricAlgebra X).map ((toQuasicoherent X).map φ)) :=
  rfl

/-- The degree-`n` component of the section algebra of `L` is the direct image `f_* Symⁿ L`. -/
@[simp]
theorem sectionAlgebra_obj_obj_X (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (L : InvertibleSheaf X) (n : ℕ) :
    ((sectionAlgebra f).obj L).obj.X n =
      (Scheme.Modules.pushforward f).obj ((SheafOfModules.symmetricPower X.sheaf n).obj L.obj) :=
  (GradedQuasicoherentAlgebra.pushforward_obj_obj_X f _ n).trans
    (congrArg _ (gradedSymmetricAlgebra_obj_obj_X _ n))

/-- In degree `n`, the section algebra acts on a morphism `φ` of invertible sheaves by
`f_* Symⁿ φ`, up to the identifications `sectionAlgebra_obj_obj_X`. -/
@[simp]
theorem sectionAlgebra_map_hom_hom_hom (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {L L' : InvertibleSheaf X} (φ : L ⟶ L') (n : ℕ) :
    ((sectionAlgebra f).map φ).hom.hom.hom n =
      eqToHom (sectionAlgebra_obj_obj_X f L n) ≫
        (Scheme.Modules.pushforward f).map ((SheafOfModules.symmetricPower X.sheaf n).map φ.hom) ≫
          eqToHom (sectionAlgebra_obj_obj_X f L' n).symm := by
  rw [sectionAlgebra_map, GradedQuasicoherentAlgebra.pushforward_map_hom_hom_hom,
    gradedSymmetricAlgebra_map_hom_hom_hom]
  -- The composites mix the category structures of `X.Modules` and of `SheafOfModules`, so
  -- `Functor.map_comp`, `eqToHom_map` and `eqToHom_trans` only apply up to instances.
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc]
  erw [eqToHom_trans]
  -- `(toQuasicoherent X).map φ` only forgets invertibility, so its underlying morphism is `φ.hom`.
  rfl

variable {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']

/-- **Flat base change of the section algebra.** For a cartesian square `g' ≫ f = f' ≫ g` with `g`
flat and `f`, `f'` quasi-compact and quasi-separated, the pullback along `g` of the section algebra
`⨁ₙ f_* Symⁿ L` is the section algebra `⨁ₙ f'_* Symⁿ (g'^* L)` of the pulled-back invertible sheaf,
as graded quasicoherent algebras. -/
def sectionAlgebraBaseChangeIso (H : IsPullback g' f' f g) [Flat g] (L : InvertibleSheaf X) :
    (GradedQuasicoherentAlgebra.pullback g).obj ((sectionAlgebra f).obj L) ≅
      (sectionAlgebra f').obj ((pullback g').obj L) :=
  (GradedQuasicoherentAlgebra.pushforwardBaseChangeIso H).app _ ≪≫
    (GradedQuasicoherentAlgebra.pushforward f').mapIso
      (pullbackGradedSymmetricAlgebraIso g' _ ≪≫ (gradedSymmetricAlgebra X').mapIso
        (ObjectProperty.isoMk _ (eqToIso ((QuasicoherentSheaf.pullback_obj_obj g' _).trans
          (pullback_obj_obj g' L).symm))))

/-- The flat base change isomorphism of section algebras is the base change morphism of graded
pushforwards (`GradedQuasicoherentAlgebra.pushforwardBaseChange`), followed by the pushforward of
the comparison `g'^* Sym L ⟶ Sym (g'^* L)` of symmetric algebras with pullback. -/
@[simp]
theorem sectionAlgebraBaseChangeIso_hom (H : IsPullback g' f' f g) [Flat g]
    (L : InvertibleSheaf X) :
    (sectionAlgebraBaseChangeIso H L).hom =
      (GradedQuasicoherentAlgebra.pushforwardBaseChange H.toCommSq).app _ ≫
        (GradedQuasicoherentAlgebra.pushforward f').map
          ((pullbackGradedSymmetricAlgebraIso g' ((toQuasicoherent X).obj L)).hom ≫
            (gradedSymmetricAlgebra X').map (ObjectProperty.homMk
              (Y := (toQuasicoherent X').obj ((pullback g').obj L)) (eqToHom
              ((QuasicoherentSheaf.pullback_obj_obj g' ((toQuasicoherent X).obj L)).trans
              (pullback_obj_obj g' L).symm)))) := by
  rw [← GradedQuasicoherentAlgebra.pushforwardBaseChangeIso_hom]
  -- The remaining steps unfold `Iso.trans`, `Functor.mapIso` and `ObjectProperty.isoMk`.
  rfl

end InvertibleSheaf

end

end AlgebraicGeometry

end TauCeti
