/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.Kernel

/-!
# An abelian-scheme isogeny as a torsor

An isogeny `f : A ⟶ B` of abelian schemes is an fppf torsor over `B` under its
scheme-theoretic kernel pulled back to `B`. The kernel is given by any homomorphism `i : H ⟶ A`
which is the fibre of `f` over the zero section, such as the inclusion of the categorical kernel of
`toGrpFunctor.map f` (`TauCeti.GroupScheme.isPullback_kernel_hom`). More generally, for any flat
surjective homomorphism `f`, the group-scheme theorem `TauCeti.GroupScheme.isTorsor_kernel` applies
directly to `toOverHom f`, whose underlying morphism is locally of finite presentation by an
instance in `TauCeti.AlgebraicGeometry.AbelianScheme.Basic`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonObj
open _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} {A B : AbelianScheme S}

/-- **An isogeny is a torsor under its kernel.** If `i : H ⟶ A` is the scheme-theoretic kernel of an
isogeny `f : A ⟶ B` of abelian schemes, then `A` is an fppf torsor over `B` under the base change of
`H` to `B`, which acts by left translation. -/
theorem IsIsogeny.isTorsor_kernel {f : A ⟶ B} (hf : IsIsogeny f) {H : Over S} [GrpObj H]
    {i : H ⟶ A.toOver} [IsMonHom i] (h : IsPullback i (toUnit H) (toOverHom f) η[B.toOver]) :
    let := GroupScheme.translationAction (toOverHom f) (h.w.trans Hom.one_def.symm)
    (Scheme.fppfTopology.over B.toScheme).IsTorsor
      ((Over.pullback B.toOver.hom).mapGrp.obj (.mk H)) (Over.mk (toOverHom f).left) := by
  have := hf.flat
  have := hf.surjective
  exact GroupScheme.isTorsor_kernel (toOverHom f) h

end TauCeti.AlgebraicGeometry.AbelianScheme
