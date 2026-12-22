/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Binary products of retracts

If a class is closed under binary products, so is its retract closure.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type*} [Category* C] [HasBinaryProducts C] (P : ObjectProperty C)

instance [P.IsClosedUnderBinaryProducts] : P.retractClosure.IsClosedUnderBinaryProducts := by
  apply isClosedUnderBinaryProducts_of_exists_isLimit
  rintro X Y ⟨X', hX, ⟨e⟩⟩ ⟨Y', hY, ⟨f⟩⟩
  refine ⟨_, ⟨limit.isLimit (Limits.pair X Y)⟩, prop_retractClosure (P.prop_prod X' Y' hX hY) ?_⟩
  exact { i := prod.map e.i f.i, r := prod.map e.r f.r, retract := by simp [prod.map_map] }

end CategoryTheory.ObjectProperty
