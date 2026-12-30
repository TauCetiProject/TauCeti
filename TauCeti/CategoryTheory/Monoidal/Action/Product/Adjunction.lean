/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Product.Restrictions
public import TauCeti.CategoryTheory.Monoidal.Action.RigidAdjunction
public import TauCeti.CategoryTheory.Monoidal.Opposite.Rigid
public import TauCeti.CategoryTheory.Monoidal.Rigid.Prod

/-!
# Adjoints of bimodule functors

A bimodule category is represented by a left action of `C × Dᴹᵒᵖ`. Componentwise rigidity makes
the existing adjunction machinery apply to this product action. The unit and counit are equivariant,
and restriction to either factor reads the adjoint lineator as the corresponding mate.
-/

public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory MonoidalLeftAction
open CategoryTheory.Functor.LaxLeftLinear CategoryTheory.Functor.OplaxLeftLinear

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
variable {N : Type u₄} [Category.{v₄} N] [MonoidalLeftAction (C × Dᴹᵒᵖ) N]
variable {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G)

/-- A left adjoint to a lax bimodule functor is a bimodule functor when the two factors have the
one-sided duals making `C × Dᴹᵒᵖ` left rigid. -/
@[instance_reducible]
noncomputable def leftAdjointBimoduleLinear [LeftRigidCategory C] [RightRigidCategory D]
    [G.LaxLeftLinear (C × Dᴹᵒᵖ)] : F.LeftLinear (C × Dᴹᵒᵖ) :=
  adj.leftAdjointLeftLinear (C × Dᴹᵒᵖ)

/-- The adjunction unit is a bimodule natural transformation. -/
theorem isBimodule_unit_leftAdjoint [LeftRigidCategory C] [RightRigidCategory D]
    [G.LaxLeftLinear (C × Dᴹᵒᵖ)] :
    letI := adj.leftAdjointBimoduleLinear (C := C) (D := D)
    NatTrans.IsLeftLinear adj.unit (C × Dᴹᵒᵖ) :=
  adj.isLeftLinear_unit_leftAdjoint (C × Dᴹᵒᵖ)

/-- The adjunction counit is a bimodule natural transformation. -/
theorem isBimodule_counit_leftAdjoint [LeftRigidCategory C] [RightRigidCategory D]
    [G.LaxLeftLinear (C × Dᴹᵒᵖ)] :
    letI := adj.leftAdjointBimoduleLinear (C := C) (D := D)
    NatTrans.IsLeftLinear adj.counit (C × Dᴹᵒᵖ) :=
  adj.isLeftLinear_counit_leftAdjoint (C × Dᴹᵒᵖ)

/-- On the left `C` restriction, the oplax lineator of the left adjoint is the mate of the
original bimodule lineator. -/
theorem leftAdjointBimoduleLinear_C_lineator [LeftRigidCategory C] [RightRigidCategory D]
    [G.LaxLeftLinear (C × Dᴹᵒᵖ)] (c : C) (m : M) :
    letI := adj.leftAdjointBimoduleLinear (C := C) (D := D)
    δₗ F (c, 𝟙_ Dᴹᵒᵖ) m = adj.linearityMate (c, 𝟙_ Dᴹᵒᵖ) m :=
  adj.leftAdjointLeftLinear_δₗ (c, 𝟙_ Dᴹᵒᵖ) m

/-- On the right `D` restriction, the oplax lineator of the left adjoint is the mate at the
opposite second-factor actor. -/
theorem leftAdjointBimoduleLinear_D_lineator [LeftRigidCategory C] [RightRigidCategory D]
    [G.LaxLeftLinear (C × Dᴹᵒᵖ)] (d : D) (m : M) :
    letI := adj.leftAdjointBimoduleLinear (C := C) (D := D)
    δₗ F (𝟙_ C, MonoidalOpposite.mop d) m =
      adj.linearityMate (𝟙_ C, MonoidalOpposite.mop d) m :=
  adj.leftAdjointLeftLinear_δₗ (𝟙_ C, MonoidalOpposite.mop d) m

/-- The two restricted lineators retain the mixed compatibility: simultaneous morphisms in the
`C` and `D` actors satisfy the product-lineator naturality square. -/
theorem leftAdjointBimoduleLinear_mixed_naturality [LeftRigidCategory C]
    [RightRigidCategory D] [G.LaxLeftLinear (C × Dᴹᵒᵖ)] {c c' : C} (f : c ⟶ c')
    {d d' : D} (g : d ⟶ d') (m : M) :
    letI := adj.leftAdjointBimoduleLinear (C := C) (D := D)
    F.map (Prod.mkHom f g.mop ⊵ₗ m) ≫ δₗ F (c', MonoidalOpposite.mop d') m =
      δₗ F (c, MonoidalOpposite.mop d) m ≫ Prod.mkHom f g.mop ⊵ₗ F.obj m :=
  by
    let := adj.leftAdjointBimoduleLinear (C := C) (D := D)
    exact δₗ_naturality_left F (Prod.mkHom f g.mop) m

/-- The first triangle identity after equipping the left adjoint and its unit and counit with
their bimodule structures. -/
theorem leftAdjointBimodule_left_triangle [LeftRigidCategory C] [RightRigidCategory D]
    [G.LaxLeftLinear (C × Dᴹᵒᵖ)] (m : M) :
    letI := adj.leftAdjointBimoduleLinear (C := C) (D := D)
    F.map (adj.unit.app m) ≫ adj.counit.app (F.obj m) = 𝟙 (F.obj m) :=
  adj.left_triangle_components m

/-- The second triangle identity after equipping the left adjoint and its unit and counit with
their bimodule structures. -/
theorem leftAdjointBimodule_right_triangle [LeftRigidCategory C] [RightRigidCategory D]
    [G.LaxLeftLinear (C × Dᴹᵒᵖ)] (n : N) :
    letI := adj.leftAdjointBimoduleLinear (C := C) (D := D)
    adj.unit.app (G.obj n) ≫ G.map (adj.counit.app n) = 𝟙 (G.obj n) :=
  adj.right_triangle_components n

/-- A right adjoint to an oplax bimodule functor is a bimodule functor when the two factors have
the one-sided duals making `C × Dᴹᵒᵖ` right rigid. -/
@[instance_reducible]
noncomputable def rightAdjointBimoduleLinear [RightRigidCategory C] [LeftRigidCategory D]
    [F.OplaxLeftLinear (C × Dᴹᵒᵖ)] : G.LeftLinear (C × Dᴹᵒᵖ) :=
  adj.rightAdjointLeftLinear (C × Dᴹᵒᵖ)

/-- The lax lineator on the left `C` restriction is the adjoint transpose of the original
oplax lineator followed by the counit. -/
theorem rightAdjointBimoduleLinear_C_lineator [RightRigidCategory C] [LeftRigidCategory D]
    [F.OplaxLeftLinear (C × Dᴹᵒᵖ)] (c : C) (n : N) :
    letI := adj.rightAdjointBimoduleLinear (C := C) (D := D)
    μₗ G (c, 𝟙_ Dᴹᵒᵖ) n = adj.homEquiv _ _
      (δₗ F (c, 𝟙_ Dᴹᵒᵖ) (G.obj n) ≫ (c, 𝟙_ Dᴹᵒᵖ) ⊴ₗ adj.counit.app n) :=
  adj.rightAdjointLeftLinear_μₗ (c, 𝟙_ Dᴹᵒᵖ) n

/-- The lax lineator on the right `D` restriction is the analogous adjoint transpose at the
opposite second-factor actor. -/
theorem rightAdjointBimoduleLinear_D_lineator [RightRigidCategory C] [LeftRigidCategory D]
    [F.OplaxLeftLinear (C × Dᴹᵒᵖ)] (d : D) (n : N) :
    letI := adj.rightAdjointBimoduleLinear (C := C) (D := D)
    μₗ G (𝟙_ C, MonoidalOpposite.mop d) n = adj.homEquiv _ _
      (δₗ F (𝟙_ C, MonoidalOpposite.mop d) (G.obj n) ≫
        (𝟙_ C, MonoidalOpposite.mop d) ⊴ₗ adj.counit.app n) :=
  adj.rightAdjointLeftLinear_μₗ (𝟙_ C, MonoidalOpposite.mop d) n

/-- When the original functor is already bimodule-linear, the unit is equivariant for the
right-adjoint bimodule structure. -/
theorem isBimodule_unit_rightAdjoint [RightRigidCategory C] [LeftRigidCategory D]
    [F.LeftLinear (C × Dᴹᵒᵖ)] :
    letI := adj.rightAdjointBimoduleLinear (C := C) (D := D)
    NatTrans.IsLeftLinear adj.unit (C × Dᴹᵒᵖ) :=
  by
    let := adj.rightAdjointBimoduleLinear (C := C) (D := D)
    rw [adj.rightAdjointLeftLinear_toLaxLeftLinear (C := C × Dᴹᵒᵖ)]
    exact adj.isLeftLinear_unit (C × Dᴹᵒᵖ)

/-- When the original functor is already bimodule-linear, the counit is equivariant for the
right-adjoint bimodule structure. -/
theorem isBimodule_counit_rightAdjoint [RightRigidCategory C] [LeftRigidCategory D]
    [F.LeftLinear (C × Dᴹᵒᵖ)] :
    letI := adj.rightAdjointBimoduleLinear (C := C) (D := D)
    NatTrans.IsLeftLinear adj.counit (C × Dᴹᵒᵖ) :=
  by
    let := adj.rightAdjointBimoduleLinear (C := C) (D := D)
    rw [adj.rightAdjointLeftLinear_toLaxLeftLinear (C := C × Dᴹᵒᵖ)]
    exact adj.isLeftLinear_counit (C × Dᴹᵒᵖ)

end CategoryTheory.Adjunction
