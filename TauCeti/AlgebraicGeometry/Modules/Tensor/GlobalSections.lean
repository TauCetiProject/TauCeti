/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Global scalar multiplication on tensor products of modules

The tensor product of multiplication by two global functions is multiplication by their
product.
-/

public section

open CategoryTheory MonoidalCategory Opposite

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

/-- Scalar multiplication on each factor of a tensor product multiplies the two scalars. -/
@[simp]
lemma tensorHom_globalSectionsSmul (M N : X.Modules) (r s : Γ(X, ⊤)) :
    M.globalSectionsSmul r ⊗ₘ N.globalSectionsSmul s =
      (M ⊗ N).globalSectionsSmul (r * s) := by
  apply TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf)
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  -- The sectionwise components of the forgetful functor are the modules of sections.
  change Γ(M, U.unop) at m
  change Γ(N, U.unop) at n
  have h : (M.globalSectionsSmul r ⊗ₘ N.globalSectionsSmul s).app U.unop
      (tmulRight M n m) =
        ((M ⊗ N).globalSectionsSmul (r * s)).app U.unop (tmulRight M n m) := by
    rw [tensorHom_def, Hom.comp_app, ConcreteCategory.comp_apply,
      whiskerRight_app_tmulRight, whiskerLeft_app_tmulRight]
    rw [globalSectionsSmul_app, globalSectionsSmul_app, globalSectionsSmul_app]
    -- Evaluate the three scalar endomorphisms on sections.
    change tmulRight M (X.presheaf.map U.unop.leTop.op s • n)
      (X.presheaf.map U.unop.leTop.op r • m) =
        X.presheaf.map U.unop.leTop.op (r * s) • tmulRight M n m
    rw [tmulRight_smul, LinearMap.map_smul, map_mul, mul_smul, smul_comm]
  -- The tensor map of the forgetful functor computes the sectionwise tensor map used by
  -- `tmulRight`.
  rw [tmulRight_apply] at h
  exact h

end AlgebraicGeometry.Scheme.Modules
