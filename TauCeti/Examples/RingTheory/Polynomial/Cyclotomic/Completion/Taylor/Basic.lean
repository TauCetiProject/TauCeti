/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Evaluation at a root and the universal residue: reference values

Evaluation at a chosen root and the universal residue differ in a split algebra. Over `ℂ`, where
`Φ_4 = (q - i)(q + i)`, the class of `q - i` in `ℂ[q]/(Φ_4)` is not zero, but its value at the root
`i` is.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Over `ℂ` the universal residue keeps the class of `q - i` modulo `Φ_4`, which is not zero,
while evaluation at the root `i` kills it. -/
example (S : Set ℕ) (h4 : 4 ∈ S) :
    evalRoot h4 (AdjoinRoot.root (cyclotomic 4 ℂ)) (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
        (fromPoly ℂ S (X - C Complex.I)) ≠ 0 ∧
      evalRoot h4 Complex.I
          (by simpa only [aeval_def] using
            Complex.isPrimitiveRoot_I.eval₂_cyclotomic (algebraMap ℂ ℂ))
          (fromPoly ℂ S (X - C Complex.I)) = 0 := by
  refine ⟨?_, by simp⟩
  rw [evalRoot_fromPoly, AdjoinRoot.aeval_eq]
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (cyclotomic.monic 4 ℂ) (X_sub_C_ne_zero Complex.I)
    (by rw [natDegree_cyclotomic, natDegree_X_sub_C]; decide)

end TauCeti.Examples
