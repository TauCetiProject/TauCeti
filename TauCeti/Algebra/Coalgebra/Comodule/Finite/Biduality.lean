/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Iso

/-!
# Biduality of finite comodules

Let `H` be a Hopf algebra over a commutative semiring `R` with antipode `S`, and let `M` be a
finitely generated comodule whose underlying module is projective. The coaction of the double dual
`M**` is that of `M`, twisted by `S²`. So if `S` is bijective, evaluation is an isomorphism from `M`
to the corestriction of `M**` along `S⁻²`. If `S` is an involution, for example if `H` is
commutative (`HopfAlgebra.antipode_antipode`), it is an isomorphism `M ≅ M**`.

## Main declarations

* `TauCeti.FGComoduleCat.corestrictDualDualIso`: the isomorphism of `M` with the corestriction of
  `M**` along `S⁻²`, for a bijective antipode.
* `TauCeti.FGComoduleCat.dualDualIso`: the biduality isomorphism, for an involutive antipode.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory

namespace TauCeti.FGComoduleCat

universe u v w

attribute [local instance] Comodule.dual

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

section Bijective

variable (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))
  (M : FGComoduleCat.{u, v, max u w} R H) [Module.Projective R M]

/-- **Biduality up to the square of the antipode.** Over a Hopf algebra whose antipode `S` is
bijective, a finitely generated projective comodule is isomorphic to the corestriction of its double
dual along `S⁻²`, by evaluation. -/
noncomputable def corestrictDualDualIso :
    M ≅ (corestrict (HopfAlgebra.inverseAntipodeSq hS)).obj (dual R H (dual R H M)) :=
  isoOfLinearEquiv
    (N := (corestrict (HopfAlgebra.inverseAntipodeSq hS)).obj (dual R H (dual R H M)))
    (Module.evalEquiv R M) <| by
    have h := Comodule.map_eval_coact_contravariantDual M (CoalgHom.id R H)
      (HopfAlgebra.inverseAntipodeSq hS) fun a ↦ by simp
    -- The outer contravariant dual is by definition the corestriction of the dual.
    rw [Comodule.contravariantDual_id, Comodule.contravariantDual_def,
      ← Module.evalEquiv_toLinearMap] at h
    exact h

/-- The linear map underlying `corestrictDualDualIso` is evaluation. -/
@[simp]
theorem corestrictDualDualIso_hom_toLinearMap :
    (corestrictDualDualIso.{u, v, w} hS M).hom.hom.toLinearMap = Module.Dual.eval R M :=
  (isoOfLinearEquiv_hom_toLinearMap _ _).trans (Module.evalEquiv_toLinearMap R M)

end Bijective

section Involutive

variable (hS : Function.Involutive (HopfAlgebra.antipode R : H →ₗ[R] H))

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

end Involutive

end TauCeti.FGComoduleCat
