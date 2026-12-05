/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed

/-!
# Entry masks on matrices

* `Matrix.entryMask r`: the continuous linear map keeping the entries `(i, j)` of a
  matrix that satisfy a decidable relation `r` and putting `0` elsewhere.

## Provenance

Adapted from `New.entryMask` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), generalised in two ways: from square matrices to rectangular ones
(the construction is entrywise and needs nothing about the two index types
agreeing), and from `ℂ` to an arbitrary nontrivially normed field (the construction
uses only the entrywise conditional and finite-dimensionality).
-/

public section

namespace Matrix

variable {m n : Type*} [Finite m] [Finite n] {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜]

/-- The continuous linear map that keeps the entries `(i, j)` of a matrix satisfying
`r i j` and puts `0` elsewhere. -/
noncomputable def entryMask (r : m → n → Prop) [DecidableRel r] :
    Matrix m n 𝕜 →L[𝕜] Matrix m n 𝕜 :=
  letI : Fintype m := Fintype.ofFinite m
  letI : Fintype n := Fintype.ofFinite n
  LinearMap.toContinuousLinearMap
    ({ toFun := fun Z ↦ Matrix.of fun i j ↦ if r i j then Z i j else 0
       map_add' := fun Z W ↦ by
         ext i j
         by_cases h : r i j <;> simp [h]
       map_smul' := fun c Z ↦ by
         ext i j
         by_cases h : r i j <;> simp [h] } : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜)

@[simp]
theorem entryMask_apply (r : m → n → Prop) [DecidableRel r] (Z : Matrix m n 𝕜)
    (i : m) (j : n) : entryMask r Z i j = if r i j then Z i j else 0 := by
  simp [entryMask]

end Matrix
