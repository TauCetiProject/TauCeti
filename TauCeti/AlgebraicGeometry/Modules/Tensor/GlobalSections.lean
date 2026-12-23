/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Global scalar multiplication on tensor products of modules

The tensor product of multiplication by two global functions is multiplication by their
product. In particular, multiplying one factor of a tensor product by a global function multiplies
the tensor product by it, and the `n`-th tensor power of multiplication by `r` is multiplication by
`r ^ n`. Multiplication by `r` on `M` is the tensor product of `M` with multiplication by `r` on
the structure sheaf (`AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_eq_rightUnitor_conj`).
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
    rw [globalSectionsSmul_app, globalSectionsSmul_app, globalSectionsSmul_app, smul_apply,
      smul_apply, smul_apply, tmulRight_smul, LinearMap.map_smul, map_mul, mul_smul, smul_comm]
  -- The tensor map of the forgetful functor computes the sectionwise tensor map used by
  -- `tmulRight`.
  rw [tmulRight_apply] at h
  exact h

/-- Scalar multiplication on the left factor of a tensor product is scalar multiplication on the
tensor product. -/
@[simp]
lemma globalSectionsSmul_whiskerRight (M N : X.Modules) (r : Γ(X, ⊤)) :
    M.globalSectionsSmul r ▷ N = (M ⊗ N).globalSectionsSmul r := by
  rw [← tensorHom_id, ← globalSectionsSmul_one, tensorHom_globalSectionsSmul, mul_one]

/-- Scalar multiplication on the right factor of a tensor product is scalar multiplication on the
tensor product. -/
@[simp]
lemma whiskerLeft_globalSectionsSmul (M N : X.Modules) (r : Γ(X, ⊤)) :
    M ◁ N.globalSectionsSmul r = (M ⊗ N).globalSectionsSmul r := by
  rw [← id_tensorHom, ← globalSectionsSmul_one, tensorHom_globalSectionsSmul, one_mul]

/-- Multiplication by a global function `r` on `M` is, through the right unitor
`M ⊗ 𝒪_X ≅ M`, the tensor product of `M` with multiplication by `r` on `𝒪_X`. -/
lemma globalSectionsSmul_eq_rightUnitor_conj (M : X.Modules) (r : Γ(X, ⊤)) :
    M.globalSectionsSmul r =
      (ρ_ M).inv ≫ M ◁ (𝟙_ X.Modules).globalSectionsSmul r ≫ (ρ_ M).hom := by
  rw [whiskerLeft_globalSectionsSmul, globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]

/-- The `n`-th tensor power of multiplication by a global function `r` is multiplication by
`r ^ n`. -/
@[simp]
lemma tensorPowMap_globalSectionsSmul (M : X.Modules) (r : Γ(X, ⊤)) (n : ℕ) :
    TauCeti.tensorPowMap (M.globalSectionsSmul r) n =
      (TauCeti.tensorPow M n).globalSectionsSmul (r ^ n) := by
  induction n with
  | zero => rw [TauCeti.tensorPowMap_zero, pow_zero, globalSectionsSmul_one]
  | succ n ih =>
    rw [TauCeti.tensorPowMap_succ, ih, tensorHom_globalSectionsSmul, pow_succ']

end AlgebraicGeometry.Scheme.Modules
