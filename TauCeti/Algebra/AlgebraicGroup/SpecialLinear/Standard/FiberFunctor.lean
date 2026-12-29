/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Standard.Pairing
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.MatrixPairing
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# The underlying module of the standard representation of `SL₂`

The forgetful functor from the finitely generated representations of `SL₂` over a commutative ring
`R` to `R`-modules sends the standard representation to `R²`, and its self-duality
`TauCeti.SpecialLinear.standardPairing` to the self-duality of `R²` with matrix `!![0, 1; -1, 0]`,
which is `Module.Basis.finTwoPairingNeg` at the unit `1`.

## Main definitions

* `TauCeti.SpecialLinear.standardModuleIso`: the underlying module of the standard representation is
  `R²`.

## Main results

* `TauCeti.SpecialLinear.moduleFiberFunctor_sendsSelfDuality`: the forgetful functor sends one
  self-duality to the other.

## References

* V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, Chapter XII.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.SpecialLinear

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] standardComodule standardPairing

/-- The standard representation of `SL₂`. -/
local notation "V₂" => FGComoduleCat.of (R := R) (C := coordinateHopfAlgebra R 2) (Fin 2 → R)

/-- The self-duality of the module `R²` with matrix `!![0, 1; -1, 0]`. -/
local notation "M₂" => Module.Basis.finTwoPairingNeg (Pi.basisFun R (Fin 2)) 1

/-- The underlying module of the standard representation of `SL₂` is `R²`. -/
noncomputable def standardModuleIso :
    (FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2)).obj V₂ ≅
      ModuleCat.of R (Fin 2 → R) :=
  LinearEquiv.toModuleIso (g₁ := Module.addCommMonoidToAddCommGroup R) (LinearEquiv.refl R _)

-- The two element lemmas below are not `@[simp]`: `Functor.comp_obj` rewrites the type of the
-- left-hand side.
/-- The identification `standardModuleIso` is the identity on elements. -/
theorem standardModuleIso_hom_apply (v : Fin 2 → R) : (standardModuleIso R).hom v = v := (rfl)

/-- The inverse of the identification `standardModuleIso` is the identity on elements. -/
theorem standardModuleIso_inv_apply (v : Fin 2 → R) : (standardModuleIso R).inv v = v := (rfl)

/-- The tensor comparison of the forgetful functor and `standardModuleIso` are the identity on
elements, so their composite is. -/
private theorem standardModuleIso_inv_tensorHom_inv_comp_μ_apply
    (t : (Fin 2 → R) ⊗[R] (Fin 2 → R)) :
    (((standardModuleIso R).inv ⊗ₘ (standardModuleIso R).inv) ≫ Functor.LaxMonoidal.μ
      (FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2)) V₂ V₂).hom t = t := by
  induction t with
  | tmul v w => rfl
  | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)

/-- The forgetful functor to `R`-modules sends the self-duality of the standard representation of
`SL₂` to the self-duality of `R²` with matrix `!![0, 1; -1, 0]`. -/
theorem moduleFiberFunctor_sendsSelfDuality :
    letI := M₂
    SendsSelfDuality (FGComoduleCat.moduleFiberFunctor R (coordinateHopfAlgebra R 2))
      (ModuleCat.of R (Fin 2 → R)) (standardModuleIso R) :=
  letI := M₂
  { coevaluation := ModuleCat.hom_ext <| LinearMap.ext_ring <| by
      -- The unit comparison of the forgetful functor is the identity on elements, so the left-hand
      -- side is the coevaluation of `standardPairing`.
      refine (standardPairing_coevaluation_apply R 1).trans ?_
      refine Eq.trans ?_ (standardModuleIso_inv_tensorHom_inv_comp_μ_apply R
        ((@ExactPairing.coevaluation _ _ _ _ _ M₂).hom 1)).symm
      refine Eq.trans ?_
        (Module.Basis.finTwoPairingNeg_coevaluation_apply (Pi.basisFun R (Fin 2)) 1 1).symm
      rw [Pi.basisFun_apply, Pi.basisFun_apply]
      -- `h` is stated for an arbitrary module: on the tensor product `simp` does not rewrite
      -- `-1 • x` to `-x`, since `neg_smul` does not match the module structure there.
      have h {M : Type u} [AddCommGroup M] [Module R M] (x y : M) : (1 : R) • (x - y) =
          (1 : R) • (-((1 : Rˣ) : R) • y + (((1 : Rˣ)⁻¹ : Rˣ) : R) • x) := by
        simp [neg_add_eq_sub]
      exact h (M := (Fin 2 → R) ⊗[R] (Fin 2 → R)) _ _
    evaluation := ModuleCat.hom_ext <| TensorProduct.ext' fun v w ↦ by
      rw [← Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply]
      refine (congrArg _ (standardModuleIso_inv_tensorHom_inv_comp_μ_apply R (v ⊗ₜ w))).trans ?_
      -- The remaining map is the evaluation of `standardPairing` followed by the unit comparison,
      -- which is the identity on elements.
      refine (standardPairing_evaluation_tmul R v w).trans ?_
      refine Eq.trans ?_ (Module.Basis.finTwoPairingNeg_evaluation_apply_tmul
        (Pi.basisFun R (Fin 2)) 1 v w).symm
      simp }

end TauCeti.SpecialLinear
