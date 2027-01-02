/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.ShortComplex.Exact

/-!
# Chain maps from complexes of projectives with zero differential

A chain map from a complex of projective objects with zero differential to an exact complex is
null-homotopic, in every preadditive category. This holds for every complex shape and needs no bound
on the complexes.

## Main results

* `HomologicalComplex.nonempty_homotopy_zero_of_d_eq_zero`: chain maps from a complex of
  projectives with zero differential to an exact complex are null-homotopic.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- A chain map from a complex of projective objects with zero differential to an exact complex is
null-homotopic, for every complex shape. -/
theorem nonempty_homotopy_zero_of_d_eq_zero [∀ i, Projective (K.X i)]
    (hd : ∀ i j, K.d i j = 0) (f : K ⟶ L) (hL : ∀ i, L.ExactAt i) : Nonempty (Homotopy f 0) := by
  refine (nonempty_homotopy_zero_iff_of_d_eq_zero hd f).2 fun i ↦ ?_
  -- `L.sc' (c.prev i) i (c.next i)` is this short complex by definition.
  have hS : (ShortComplex.mk (L.d (c.prev i) i) (L.d i (c.next i)) (L.d_comp_d _ _ _)).Exact :=
    (L.exactAt_iff' _ i _ rfl rfl).1 (hL i)
  exact hS.exists_comp_eq_of_projective (f.f i) (by rw [f.comm, hd, zero_comp])

end HomologicalComplex
