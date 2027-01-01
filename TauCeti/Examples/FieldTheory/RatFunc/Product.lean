/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Range

/-!
# Scalar extension of products to a rational function field

For a disjoint union of points over a field, global functions form a product of copies
of the field. Extending scalars to the rational function field misses the tuple of
successive powers of the variable on a countable union. This is the obstruction to
flat base change for global functions without quasi-compactness.
-/

public section

open TensorProduct

namespace TauCeti

/-- The successive powers of the variable do not lift to a tensor with the product. -/
theorem ratFunc_X_pow_notMem_range_piScalarRightHom (K : Type*) [Field K] :
    (fun n : ℕ ↦ (RatFunc.X : RatFunc K) ^ n) ∉
      LinearMap.range (piScalarRightHom K (RatFunc K) (RatFunc K) ℕ) :=
  fun h ↦ RatFunc.transcendental_X (pow_mem_range_piScalarRightHom_iff.mp h).isAlgebraic

/-- Scalar extension to the rational function field reaches every tuple precisely for
finite index types, including the empty one. -/
@[simp] theorem ratFunc_piScalarRightHom_surjective_iff_finite (K ι : Type*) [Field K] :
    Function.Surjective (piScalarRightHom K (RatFunc K) (RatFunc K) ι) ↔ Finite ι :=
  piScalarRightHom_surjective_iff_finite_of_notMem_range
    (ratFunc_X_pow_notMem_range_piScalarRightHom K) ι

end TauCeti
