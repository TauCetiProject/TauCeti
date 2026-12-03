/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# Sections of the direct image of the structure sheaf

On an open of the target, the sections of the direct image of the structure sheaf are
the regular functions on the inverse image. Scalars act through the section ring map.
-/

public section

open CategoryTheory MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}}

/-- Sections of the direct image of the structure sheaf over an open are regular functions
on the inverse image. -/
def pushforwardUnitSectionsLinearEquiv (f : X ⟶ Y) (U : Y.Opens) :
    letI := (f.app U).hom.toAlgebra
    Γ((pushforward f).obj (𝟙_ X.Modules), U) ≃ₗ[Γ(Y, U)] Γ(X, f ⁻¹ᵁ U) := by
  letI := (f.app U).hom.toAlgebra
  have h (r : Γ(Y, U)) (x : Γ(X, f ⁻¹ᵁ U)) : r • x = f.app U r * x :=
    Algebra.smul_def r x
  exact { AddEquiv.refl _ with
    map_smul' := fun r x ↦
      (TauCeti.AlgebraicGeometry.pushforward_obj_smul f (𝟙_ X.Modules) r x).trans
        ((unit_smul_eq_mul X (f ⁻¹ᵁ U) (f.app U r) x).trans (h r x).symm) }

/-- The section comparison is the identity on the underlying additive group. -/
theorem pushforwardUnitSectionsLinearEquiv_toAddEquiv (f : X ⟶ Y) (U : Y.Opens) :
    letI := (f.app U).hom.toAlgebra
    (pushforwardUnitSectionsLinearEquiv f U).toAddEquiv = AddEquiv.refl Γ(X, f ⁻¹ᵁ U) :=
  (rfl)

/-- The forward comparison sends a direct-image section to the same regular function. -/
-- Apply before simp rewrites the section type with `pushforward_obj_obj`.
@[simp↓]
theorem pushforwardUnitSectionsLinearEquiv_apply (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ((pushforward f).obj (𝟙_ X.Modules), U)) :
    (pushforwardUnitSectionsLinearEquiv f U) s = s :=
  (rfl)

/-- The inverse comparison regards the same regular function as a direct-image section. -/
-- Apply before simp rewrites the section type with `pushforward_obj_obj`.
@[simp↓]
theorem pushforwardUnitSectionsLinearEquiv_symm_apply (f : X ⟶ Y) (U : Y.Opens)
    (x : Γ(X, f ⁻¹ᵁ U)) :
    (pushforwardUnitSectionsLinearEquiv f U).symm x = x :=
  (rfl)

end AlgebraicGeometry.Scheme.Modules
