/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
public import Mathlib.Algebra.BigOperators.Ring.List

/-!
# The sign change on the PBW elements

The isomorphism from parameter `q` to parameter `-q` sends `T_w` to
`(-1) ^ length w • T_w`. This formula records the signs needed to transport integral
tableau constructions between the two parameters.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- Changing the sign of the parameter multiplies a PBW element by its length sign. -/
@[simp]
theorem negEquiv_Tw {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    negEquiv R q n (Tw q cs w) = (-1 : R) ^ cs.length w • Tw (-q) cs w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [Tw_wordProd cs hω, Tw_wordProd cs hω, hω.eq, map_list_prod, List.map_map]
  simp only [Function.comp_def, negEquiv_T]
  simpa [List.map_map, Function.comp_def, Algebra.smul_def] using
    (List.prod_map_neg (ω.map (T (R := R) (-q))))

end TauCeti.TypeAHeckeAlgebra
