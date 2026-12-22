/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Multiplication by a global function and tensor products

Multiplication by a global function `r` on a sheaf of modules `M` is tensoring `M` with
multiplication by `r` on the structure sheaf
(`AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_eq_rightUnitor_conj`). Consequently
tensoring with a sheaf of modules, on either side, carries multiplication by `r` to multiplication
by `r` (`AlgebraicGeometry.Scheme.Modules.whiskerLeft_globalSectionsSmul`,
`AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_whiskerRight`).
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M N : X.Modules) (r : Γ(X, ⊤))

/-- Multiplication by a global function `r` on `M` is, through the right unitor
`M ⊗ 𝒪_X ≅ M`, the tensor product of `M` with multiplication by `r` on `𝒪_X`. -/
theorem globalSectionsSmul_eq_rightUnitor_conj :
    M.globalSectionsSmul r =
      (ρ_ M).inv ≫ M ◁ (𝟙_ X.Modules).globalSectionsSmul r ≫ (ρ_ M).hom := by
  have h (N : X.Modules) (U : X.Opens) (y : Γ(N, U)) :
      (N.globalSectionsSmul r).app U y = X.presheaf.map U.leTop.op r • y := by
    rw [globalSectionsSmul_app]
    exact N.smul_apply _ y
  ext U x
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, rightUnitor_inv_app_eq_tmulRight]
  refine Eq.symm ((congrArg ((ρ_ M).hom.app U)
    (whiskerLeft_app_tmulRight M ((𝟙_ X.Modules).globalSectionsSmul r) (1 : Γ(X, U)) x)).trans
      ((rightUnitor_hom_app_tmulRight M _ x).trans ?_))
  -- The unit module has the structure sheaf as sections, acting on itself by multiplication.
  exact (congrArg (fun a : Γ(X, U) ↦ a • x) ((h (𝟙_ X.Modules) U (1 : Γ(X, U))).trans
    (mul_one (X.presheaf.map U.leTop.op r)))).trans (h M U x).symm

/-- Tensoring on the left with `M` carries multiplication by a global function `r` on `N` to
multiplication by `r` on `M ⊗ N`. -/
@[simp]
theorem whiskerLeft_globalSectionsSmul :
    M ◁ N.globalSectionsSmul r = (M ⊗ N).globalSectionsSmul r := by
  rw [globalSectionsSmul_eq_rightUnitor_conj N, globalSectionsSmul_eq_rightUnitor_conj (M ⊗ N)]
  monoidal

/-- Tensoring on the right with `N` carries multiplication by a global function `r` on `M` to
multiplication by `r` on `M ⊗ N`. -/
@[simp]
theorem globalSectionsSmul_whiskerRight :
    M.globalSectionsSmul r ▷ N = (M ⊗ N).globalSectionsSmul r := by
  rw [← cancel_mono (β_ M N).hom, BraidedCategory.braiding_naturality_left,
    whiskerLeft_globalSectionsSmul, globalSectionsSmul_naturality]

end AlgebraicGeometry.Scheme.Modules
