/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Monoidal.Bimod
public import TauCeti.Analysis.CStarAlgebra.Category.Subcategory
public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod
import TauCeti.Analysis.CStarAlgebra.Category.ClosedRange

/-!
# The C*-category of dagger Frobenius bimodules

Let `P` and `R` be monoid objects of a C*-tensor category. The dagger Frobenius `P`-`R`-bimodules
form a C*-category, with the norms of the underlying morphisms: compatibility with the actions is a
closed linear condition on a morphism of the ambient category (`Bimod.isClosed_range_hom`).

## Main declarations

* `TauCeti.DaggerFrobeniusBimod.instCStarCategory`: the C*-category of dagger Frobenius bimodules.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Section 3, for bimodules between Q-systems.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P R : Mon C}

namespace TauCeti.DaggerFrobeniusBimod

variable [DaggerCategory C] [DaggerMonoidalCategory C]

variable [Preadditive C] [Linear ℂ C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Dagger Frobenius bimodules between monoid objects of a C*-tensor category form a C*-category,
with the norms of the underlying morphisms. -/
instance instCStarCategory :
    CStarCategory (ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := R))) :=
  (ObjectProperty.ι _ ⋙ Bimod.forget P).cStarCategory_of_faithful_of_isClosed_range
    (fun f => (ObjectProperty.norm_def f).trans (Bimod.norm_def f.hom)) fun M N => by
    have h : Set.range (ObjectProperty.ι _ ⋙ Bimod.forget P).map =
        Set.range (Bimod.Hom.hom : (M.obj ⟶ N.obj) → _) :=
      (ObjectProperty.ι _).map_surjective.range_comp (Bimod.forget P).map
    rw [h]
    exact Bimod.isClosed_range_hom M.obj N.obj

end TauCeti.DaggerFrobeniusBimod
