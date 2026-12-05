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

An isogeny `f : A ⟶ B` is an fppf torsor over `B` under its scheme-theoretic kernel
pulled back to `B`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §2.4.
-/

public section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny

variable {S : Scheme.{u}} {A B : AbelianScheme S} {f : A ⟶ B}

/-- An isogeny of abelian schemes is an fppf torsor over its target under its
base-changed scheme-theoretic kernel acting by left translation. -/
theorem isTorsor_kernel (hf : IsIsogeny f) :
    let g := toGrpFunctor.map f
    let := Grp.kernelAction g
    (Scheme.fppfTopology.over (toGrpFunctor.obj B).X.left).IsTorsor
      ((Over.pullback (toGrpFunctor.obj B).X.hom).mapGrp.obj (kernel g))
      (Over.mk g.hom.hom.left) := by
  have : Flat (toGrpFunctor.map f).hom.hom.left := by
    rw [toGrpFunctor_map_hom_hom]
    exact hf.flat
  have : Surjective (toGrpFunctor.map f).hom.hom.left := by
    rw [toGrpFunctor_map_hom_hom]
    exact hf.surjective
  have : LocallyOfFinitePresentation (toGrpFunctor.map f).hom.hom.left := by
    rw [toGrpFunctor_map_hom_hom]
    exact locallyOfFinitePresentation_toOverHom_left f
  exact Grp.isTorsor_kernel (toGrpFunctor.map f)

end TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny
