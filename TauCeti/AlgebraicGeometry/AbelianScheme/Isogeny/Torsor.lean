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
scheme-theoretic kernel pulled back to `B`. More generally, for any flat surjective
homomorphism `f`, the group-scheme theorem `CategoryTheory.Grp.isTorsor_kernel` applies
directly to `toGrpFunctor.map f`: the instances in `TauCeti.AlgebraicGeometry.AbelianScheme.Basic`
transfer flatness, surjectivity and local finite presentation to its underlying morphism.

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
  exact Grp.isTorsor_kernel (toGrpFunctor.map f)

end TauCeti.AlgebraicGeometry.AbelianScheme
