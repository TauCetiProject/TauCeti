/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso

/-!
# Biduality of finite comodules

Let `H` be a commutative Hopf algebra over a commutative semiring `R`. For a finitely generated
comodule `M` whose underlying module is projective, evaluation is an isomorphism `M ≅ M**`.

## Main declaration

* `TauCeti.FGComoduleCat.dualDualIso`: the biduality isomorphism.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w

attribute [local instance] Comodule.dual

variable {R : Type u} {H : Type v} [CommSemiring R]

variable [CommSemiring H] [HopfAlgebra R H]

/-- **Biduality.** Over a commutative Hopf algebra, a finitely generated projective comodule is
isomorphic to its double dual, by evaluation. -/
noncomputable def dualDualIso (M : FGComoduleCat.{u, v, max u w} R H) [Module.Projective R M] :
    M ≅ dual R H (dual R H M) :=
  isoOfBijective (Comodule.dualEval R H M) (by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.dualEval_toLinearMap]
    exact Module.bijective_dual_eval R M)

/-- The biduality isomorphism is evaluation. -/
@[simp]
theorem dualDualIso_hom (M : FGComoduleCat.{u, v, max u w} R H) [Module.Projective R M] :
    (dualDualIso.{u, v, w} M).hom = ofHom (Comodule.dualEval R H M) :=
  isoOfBijective_hom _ _

end TauCeti.FGComoduleCat
