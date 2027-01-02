/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.CategoryTheory.Exact.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The abelian exact structure of a rigid monoidal category

Tensoring on either side is exact, since a tensor functor in a rigid monoidal category
has both adjoints.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

/-- The abelian exact structure of a rigid preadditive monoidal category has biexact tensor. -/
instance ExactStructure.abelian_isMonoidal_of_rigid
    {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] : (ExactStructure.abelian C).IsMonoidal where
  isConflationExact_tensorLeft X := ExactStructure.isConflationExact_abelian (tensorLeft X)
  isConflationExact_tensorRight X := ExactStructure.isConflationExact_abelian (tensorRight X)

end TauCeti
