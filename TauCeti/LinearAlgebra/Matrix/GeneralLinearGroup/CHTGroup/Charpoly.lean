/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CHTGroup
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Characteristic polynomials of squares in `𝒢_n`

For `γ` in the Clozel–Harris–Taylor group `𝒢_n(R)` let `h_γ` be the component of `γ²` in `GL_n(R)`
(`TauCeti.CHTGroup.squareGL`). The characteristic polynomials of `h_γ`, and of the Kronecker product
`h_γ ⊗ h_δ` for `δ` in a second group `𝒢_m(R)`, are natural in the coefficient ring `R`.

## Main results

* `TauCeti.CHTGroup.charpoly_squareGL_map`: naturality for `h_γ`.
* `TauCeti.CHTGroup.charpoly_squareGL_kronecker_map`: naturality for `h_γ ⊗ h_δ`.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti

namespace CHTGroup

variable {m n R S : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R]
  [CommRing S]

/-- The characteristic polynomial of `h_γ` is natural in the coefficient ring. -/
theorem charpoly_squareGL_map (f : R →+* S) (x : CHTGroup n R) :
    (squareGL (map f x) : Matrix n n S).charpoly =
      (squareGL x : Matrix n n R).charpoly.map f := by
  rw [squareGL_map, GeneralLinearGroup.val_map_apply, charpoly_map]

/-- The characteristic polynomial of `h_γ ⊗ h_δ` is natural in the coefficient ring. -/
theorem charpoly_squareGL_kronecker_map (f : R →+* S) (x : CHTGroup m R) (y : CHTGroup n R) :
    ((squareGL (map f x) : Matrix m m S) ⊗ₖ (squareGL (map f y) : Matrix n n S)).charpoly =
      ((squareGL x : Matrix m m R) ⊗ₖ (squareGL y : Matrix n n R)).charpoly.map f := by
  rw [squareGL_map, squareGL_map, GeneralLinearGroup.val_map_apply,
    GeneralLinearGroup.val_map_apply, ← map_kronecker, charpoly_map]

end CHTGroup

end TauCeti
