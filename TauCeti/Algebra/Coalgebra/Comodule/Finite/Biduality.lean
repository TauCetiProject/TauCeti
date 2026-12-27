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

Let `H` be a Hopf algebra over a commutative semiring `R` whose antipode `S` is an involution, for
example a commutative one (`HopfAlgebra.antipode_antipode`). For a finitely generated comodule `M`
whose underlying module is projective, evaluation is an isomorphism `M ≅ M**`.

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

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  (hS : Function.Involutive (HopfAlgebra.antipode R : H →ₗ[R] H))

/-- **Biduality.** Over a Hopf algebra whose antipode is an involution, a finitely generated
projective comodule is isomorphic to its double dual, by evaluation. For a commutative Hopf algebra
take `hS := HopfAlgebra.antipode_antipode`. -/
noncomputable def dualDualIso (M : FGComoduleCat.{u, v, max u w} R H) [Module.Projective R M] :
    M ≅ dual R H (dual R H M) :=
  isoOfBijective (Comodule.dualEvalOfInvolutive M hS) (by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.dualEvalOfInvolutive_toLinearMap]
    exact Module.bijective_dual_eval R M)

/-- The biduality isomorphism is evaluation. -/
@[simp]
theorem dualDualIso_hom (M : FGComoduleCat.{u, v, max u w} R H) [Module.Projective R M] :
    (dualDualIso.{u, v, w} hS M).hom = ofHom (Comodule.dualEvalOfInvolutive M hS) :=
  isoOfBijective_hom _ _

end TauCeti.FGComoduleCat
