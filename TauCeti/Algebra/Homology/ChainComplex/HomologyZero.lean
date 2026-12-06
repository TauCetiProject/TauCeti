/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Classes in degree-zero homology of a chain complex

For a chain complex `K` indexed by `ℕ`, every degree-zero chain is a cycle, and Mathlib identifies
the degree-zero homology with the opcycles (`ChainComplex.isoHomologyι₀`). Under this
identification, the class of a degree-zero cycle is the image of its underlying chain in the
opcycles (`ChainComplex.homologyπ_zero_eq_iCycles_comp_pOpcycles_comp_isoHomologyι₀_inv`).
Its naturality in `K` is `ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap`.
-/

public section

namespace ChainComplex

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C]
  (K : ChainComplex C ℕ) [K.HasHomology 0]

/-- The class of a degree-zero cycle is the class of its underlying chain in the opcycles,
transported to the homology by `ChainComplex.isoHomologyι₀`. -/
@[reassoc]
lemma homologyπ_zero_eq_iCycles_comp_pOpcycles_comp_isoHomologyι₀_inv :
    K.homologyπ 0 = K.iCycles 0 ≫ K.pOpcycles 0 ≫ K.isoHomologyι₀.inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact K.homology_π_ι 0

end ChainComplex
