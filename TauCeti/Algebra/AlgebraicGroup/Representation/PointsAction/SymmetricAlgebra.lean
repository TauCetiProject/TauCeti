/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra

/-!
# Points acting on the symmetric algebra of a representation

Let `M` be a comodule over a commutative bialgebra `H`. On the symmetric algebra of `M`, with its
multiplicative coaction `TauCeti.ComoduleAlgebra.symmetricAlgebra`, a base-valued point `g` of
`Spec H` acts by the algebra endomorphism `Sym(g)` extending its action on `M`. When `H` is a Hopf
algebra, this describes the representation of `Spec H` on `SymmetricAlgebra R M`. The
differentiated form of this statement is `TauCeti.ComoduleAlgebra.differential_symmetricAlgebra`.

## Main results

* `WithConv.rationalPointAct_symmetricAlgebra`: over a commutative bialgebra, a base-valued point
  acts on `SymmetricAlgebra R M` by `SymmetricAlgebra.map` of its convolution action on `M`.
* `TauCeti.ComoduleAlgebra.basePointsRepresentation_symmetricAlgebra`: the same statement for the
  representation of the base-valued points of a commutative Hopf algebra.
-/

public section

open WithConv

namespace TauCeti.ComoduleAlgebra

variable {R H M : Type*} [CommSemiring R] [CommSemiring H] [AddCommMonoid M] [Module R M]

attribute [local instance] symmetricAlgebra

/-- **Points act on a symmetric algebra through their action on the generators**: a base-valued
point `g` of a commutative bialgebra acts on the symmetric algebra of a comodule `M` by the algebra
endomorphism extending its convolution action on `M`. -/
theorem _root_.WithConv.rationalPointAct_symmetricAlgebra [Bialgebra R H] [Comodule R H M]
    (g : WithConv (H →ₐ[R] R)) :
    rationalPointAct R H (SymmetricAlgebra R M) g =
      SymmetricAlgebra.map R
        (Comodule.convolutionAction (R := R) (C := H) (M := M) (toConv g.ofConv.toLinearMap)) := by
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ ?_)
  have h := by
    let _ := Comodule.symmetricAlgebra R H M
    exact (Comodule.Hom.symmetricAlgebraι R H M).map_convolutionAction
      (toConv g.ofConv.toLinearMap) m
  rw [Comodule.Hom.symmetricAlgebraι_apply, Comodule.Hom.symmetricAlgebraι_apply,
    ← symmetricAlgebra_toComodule, ← toLinearMap_rationalPointAct] at h
  simpa using h.symm

/-- **Points act on a symmetric algebra by algebra endomorphisms**: a base-valued point `g` acts on
the symmetric algebra of a comodule `M` by the algebra endomorphism extending its action on `M`. -/
theorem basePointsRepresentation_symmetricAlgebra [HopfAlgebra R H] [Comodule R H M]
    (g : WithConv (H →ₐ[R] R)) :
    Comodule.basePointsRepresentation (H := H) (SymmetricAlgebra R M) g =
      (SymmetricAlgebra.map R (Comodule.basePointsRepresentation (H := H) M g)).toLinearMap := by
  rw [Comodule.basePointsRepresentation_eq_convolutionAction, ← toLinearMap_rationalPointAct,
    rationalPointAct_symmetricAlgebra, Comodule.basePointsRepresentation_eq_convolutionAction]

end TauCeti.ComoduleAlgebra
