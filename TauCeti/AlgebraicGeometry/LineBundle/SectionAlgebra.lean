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
an affine `S` this is the graded ring `⨁ₙ Γ(X, L^{⊗n})` of sections of the powers of `L`. It is
the graded algebra whose relative `Proj` recovers a scheme carrying a relatively ample invertible
sheaf, and the one that is descended in effective descent of polarised schemes (SGA 1, Exposé VIII,
§7). Its formation is functorial in `L`, so isomorphic invertible sheaves have isomorphic section
algebras.

Its formation commutes with flat base change (`InvertibleSheaf.sectionAlgebraBaseChangeIso`): for a
cartesian square `g' ≫ f = f' ≫ g` with `g` flat, the pullback along `g` of the section algebra of
`L` is the section algebra of `g'^* L`, as graded quasicoherent algebras. This is flat base change
of graded pushforwards (`GradedQuasicoherentAlgebra.pushforwardBaseChangeIso`) followed by the
compatibility `g'^* Sym L ≅ Sym (g'^* L)` of symmetric algebras with pullback
(`pullbackGradedSymmetricAlgebraIso`).

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebra`: the section algebra
  `⨁ₙ f_* Symⁿ L`, as a functor of `L`, with homogeneous components `sectionAlgebra_obj_obj_X`;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionAlgebraBaseChangeIso`: its flat base change.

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
def sectionAlgebra (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    InvertibleSheaf X ⥤ GradedQuasicoherentAlgebra S :=
  toQuasicoherent X ⋙ gradedSymmetricAlgebra X ⋙ GradedQuasicoherentAlgebra.pushforward f

/-- The degree-`n` component of the section algebra of `L` is the direct image `f_* Symⁿ L`. -/
@[simp]
theorem sectionAlgebra_obj_obj_X (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (L : InvertibleSheaf X) (n : ℕ) :
    ((sectionAlgebra f).obj L).obj.X n =
      (Scheme.Modules.pushforward f).obj ((SheafOfModules.symmetricPower X.sheaf n).obj L.obj) :=
  (GradedQuasicoherentAlgebra.pushforward_obj_obj_X f _ n).trans
    (congrArg _ (gradedSymmetricAlgebra_obj_obj_X _ n))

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

end InvertibleSheaf

end

end AlgebraicGeometry

end TauCeti
