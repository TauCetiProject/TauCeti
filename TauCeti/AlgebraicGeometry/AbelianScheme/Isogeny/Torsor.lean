/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor.Kernel

/-!
# An abelian-scheme isogeny as a torsor

A flat surjective homomorphism `f : A ⟶ B` of abelian schemes, in particular an isogeny, is an
fppf torsor over `B` under its scheme-theoretic kernel pulled back to `B`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
-/

public section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} {A B : AbelianScheme S}

/-- A flat surjective homomorphism of abelian schemes is an fppf torsor over its target under
its base-changed scheme-theoretic kernel acting by left translation. -/
theorem isTorsor_kernel (f : A ⟶ B) [Flat (toOverHom f).left] [Surjective (toOverHom f).left] :
    let g := toGrpFunctor.map f
    let := Grp.kernelAction g
    (Scheme.fppfTopology.over (toGrpFunctor.obj B).X.left).IsTorsor
      ((Over.pullback (toGrpFunctor.obj B).X.hom).mapGrp.obj (kernel g))
      (Over.mk g.hom.hom.left) :=
  Grp.isTorsor_kernel (toGrpFunctor.map f)

/-- An isogeny of abelian schemes is an fppf torsor over its target under its
base-changed scheme-theoretic kernel acting by left translation. -/
theorem IsIsogeny.isTorsor_kernel {f : A ⟶ B} (hf : IsIsogeny f) :
    let g := toGrpFunctor.map f
    let := Grp.kernelAction g
    (Scheme.fppfTopology.over (toGrpFunctor.obj B).X.left).IsTorsor
      ((Over.pullback (toGrpFunctor.obj B).X.hom).mapGrp.obj (kernel g))
      (Over.mk g.hom.hom.left) := by
  have := hf.flat
  have := hf.surjective
  exact AbelianScheme.isTorsor_kernel f

end TauCeti.AlgebraicGeometry.AbelianScheme
