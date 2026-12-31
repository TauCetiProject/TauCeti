/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel

/-!
# An example of conjugation in the Borel subgroup of `GL₂(𝔽₅)`

The example fixes the direction of the diagonal ratio in
`TauCeti.GL2Borel.unipotentHom_eq_conj`: over `𝔽₅`, conjugating by
`diag(2, 1)` multiplies the upper right entry of a unipotent matrix by `2`, and not by its inverse
`3`.
-/

public section

open Matrix TauCeti

namespace TauCeti.Examples

/-- For `s = diag(2, 1)` and `u = !![1, 1; 0, 1]` over `𝔽₅`, the conjugate `s u s⁻¹` is
`!![1, 2; 0, 1]`. -/
example : GL2Borel.torusHom (⟨2, 3, by decide, by decide⟩, 1) *
    GL2Borel.unipotentHom (1 : ZMod 5) *
      (GL2Borel.torusHom (⟨2, 3, by decide, by decide⟩, 1))⁻¹ = GL2Borel.unipotentHom 2 := by
  rw [← GL2Borel.unipotentHom_eq_conj]
  simp

end TauCeti.Examples
