/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic

/-!
# Base change for frame minors

Adapted from `New.Filling.leadingMinor_frameGram_map` in
`New/Spanning/MainTerm/EnergyEstimate.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, from lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open TauCeti

namespace Matrix

variable {R R' κ : Type*} [CommRing R] [CommRing R'] [Fintype κ] {ϱ : ℕ}

/-- A frame Gram matrix commutes with a change of scalars. -/
theorem frameGram_map (f : R →+* R') (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)
    (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) :
    frameGram (T.map f) (g.map f) = (frameGram T g).map f := by
  have h : splitGram ϱ (T.map f) = (splitGram ϱ T).map f := by
    ext (a | i | a) (b | j | b) <;> simp [Matrix.one_apply, apply_ite f]
  ext a b
  simp only [frameGram_apply, h, ← Matrix.map_mul, Matrix.map_apply]

/-- The leading principal minors of the frame Gram matrix commute with a change of scalars. -/
theorem frameMinor_map (f : R →+* R') (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)
    (g : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (l : Fin (ϱ + 2)) :
    frameMinor (T.map f) (g.map f) l = f (frameMinor T g l) := by
  simp only [frameMinor_def, frameGram_map, Matrix.submatrix_map, RingHom.map_det,
    RingHom.mapMatrix_apply]

end Matrix
