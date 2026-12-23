/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Whiskering in the monoidal opposite of endofunctors

Tensoring an endofunctor isomorphism with an identity in the monoidal opposite
corresponds to ordinary left or right whiskering. These formulas allow coherence
diagrams in the opposite tensor order to be interpreted as functor composites.
-/

public section

namespace CategoryTheory

open MonoidalCategory MonoidalOpposite

universe v u
variable {M : Type u} [Category.{v} M]
attribute [local instance] endofunctorMonoidalCategory

namespace Iso

/-- An identity on the right in the monoidal opposite is left whiskering. -/
theorem endofunctor_mop_tensor_id_left {F G : M ⥤ M} (I : F ≅ G) (K : M ⥤ M) :
    MonoidalCategory.tensorIso I.mop (Iso.refl (MonoidalOpposite.mop K)) =
      (Functor.isoWhiskerLeft K I).mop := by
  apply Iso.ext
  -- The opposite tensor reverses the two factors; use the horizontal identity law.
  change (𝟙 K ◫ I.hom).mop = (Functor.whiskerLeft K I.hom).mop
  exact congrArg Quiver.Hom.mop (Functor.id_hcomp K I.hom)

/-- An identity on the left in the monoidal opposite is right whiskering. -/
theorem endofunctor_mop_tensor_id_right {F G : M ⥤ M} (I : F ≅ G) (K : M ⥤ M) :
    MonoidalCategory.tensorIso (Iso.refl (MonoidalOpposite.mop K)) I.mop =
      (Functor.isoWhiskerRight I K).mop := by
  apply Iso.ext
  -- The opposite tensor reverses the two factors; use the horizontal identity law.
  change (I.hom ◫ 𝟙 K).mop = (Functor.whiskerRight I.hom K).mop
  exact congrArg Quiver.Hom.mop (Functor.hcomp_id I.hom K)

end Iso

namespace Functor

/-- The endofunctor monoidal associator is the ordinary functor associator. -/
theorem endofunctor_associator (F G K : M ⥤ M) :
    α_ F G K = Functor.associator F G K := rfl

end Functor

end CategoryTheory
