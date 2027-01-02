/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.Conjugation.Star
public import TauCeti.Geometry.Hodge.DolbeaultComplex.TypeZero

/-!
# The real Dolbeault algebra of a point

The differential forms on a point are the complex numbers, in type `(0, 0)`, with complex
conjugation. A real Dolbeault algebra which is a `ℂ`-algebra with an identity, and whose product
respects the bigrading, receives a multiplicative morphism from this one, the inclusion of the
constants.

## Main definitions

* `TauCeti.Hodge.pointDolbeaultAlgebra`: the real Dolbeault algebra of a point.
* `TauCeti.Hodge.DolbeaultAlgebra.algebraMapHom`: the morphism `ℂ → A` of Dolbeault complexes to a
  real Dolbeault algebra `A` which is a `ℂ`-algebra with an identity.
-/

public section

namespace TauCeti.Hodge

open InternalGrading

/-- The real Dolbeault algebra of a point: the complex numbers in type `(0, 0)`, with complex
conjugation. -/
noncomputable def pointDolbeaultAlgebra :
    DolbeaultAlgebra (concentrated ℂ ℂ (0 : ℤ × ℤ)).piece :=
  .ofConjugation (.ofStar ℂ) fun x y ↦ by simp

/-- The real Dolbeault complex underlying the Dolbeault algebra of a point. In particular the
operators `∂` and `∂bar` vanish. -/
@[simp]
theorem pointDolbeaultAlgebra_toDolbeaultComplex :
    pointDolbeaultAlgebra.toDolbeaultComplex = .ofConjugation (.ofStar ℂ) := by
  simp [pointDolbeaultAlgebra]

/-- The conjugation of the Dolbeault algebra of a point is complex conjugation. -/
theorem pointDolbeaultAlgebra_conj : pointDolbeaultAlgebra.conj = .ofStar ℂ := by
  simp

namespace DolbeaultAlgebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] (X : DolbeaultAlgebra 𝒜)

/-- The inclusion `z ↦ z • 1` of the constants in a real Dolbeault algebra which is a `ℂ`-algebra
with an identity and whose product respects the bigrading, as a morphism of Dolbeault complexes from
the Dolbeault algebra of a point. -/
noncomputable def algebraMapHom :
    DolbeaultComplex.Hom pointDolbeaultAlgebra.toDolbeaultComplex X.toDolbeaultComplex where
  toLinearMap := Algebra.linearMap ℂ A
  map_mem' {i z} hz := by
    obtain rfl | rfl := (mem_concentrated_piece ℂ ℂ).1 hz
    · rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (X.mem_zero_zero_of_mul_eq one_mul)
    · simp
  map_conj' z := by
    simp [Algebra.algebraMap_eq_smul_one, LinearEquiv.map_smulₛₗ,
      X.conj_eq_of_mul_eq (X.mem_zero_zero_of_mul_eq one_mul) one_mul]
  map_del' z := by
    simp [Algebra.algebraMap_eq_smul_one,
      X.del_eq_zero_of_mul_eq (X.mem_zero_zero_of_mul_eq one_mul) one_mul]
  map_delBar' z := by
    simp [Algebra.algebraMap_eq_smul_one,
      X.delBar_eq_zero_of_mul_eq (X.mem_zero_zero_of_mul_eq one_mul) one_mul]

/-- The inclusion of the constants sends `z` to `z` as an element of the algebra. -/
@[simp]
theorem algebraMapHom_apply (z : ℂ) : X.algebraMapHom z = algebraMap ℂ A z :=
  (rfl)

/-- The inclusion of the constants is multiplicative. It therefore induces ring homomorphisms on
Deligne cohomology, by `TauCeti.Hodge.DolbeaultComplex.Hom.deligneCohomologyNonUnitalRingHom`. -/
theorem algebraMapHom_mul (z w : ℂ) :
    X.algebraMapHom (z * w) = X.algebraMapHom z * X.algebraMapHom w := by
  simp

/-- The inclusion of the constants preserves the identity. -/
theorem algebraMapHom_one : X.algebraMapHom 1 = 1 := by
  simp

end DolbeaultAlgebra

end TauCeti.Hodge
