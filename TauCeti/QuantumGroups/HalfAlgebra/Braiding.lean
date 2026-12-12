/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
public import TauCeti.LinearAlgebra.Matrix.Cartan.RootForm
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable

/-!
# The Cartan bicharacter on multidegrees

The symmetrized Cartan form exponentiates to the bicharacter for the braided tensor square
of Lusztig's half. Its values on simple degrees recover the scalars used for the skew derivatives.
See G. Lusztig, *Introduction to Quantum Groups*, §§1.1–1.2.
-/

public section

namespace TauCeti

variable {I X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
variable (D : CartanDatum I X Y) (q : K)

local notation "castDegree" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
local notation "B" => D.toSymmetrizableDatum.symmetrizedMatrix.finsuppBilinForm

/-- The bicharacter on positive multidegrees given by the symmetrized Cartan form. -/
noncomputable def cartanBicharacter (hq : q ≠ 0) : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) K) where
  toFun μ :=
    { toFun := fun ν => q ^ B (castDegree μ) (castDegree ν)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun ν ν' => by simp only [map_add, zpow_add₀ hq] }
  map_zero_eq_one' := by ext ν; simp
  map_add_eq_mul' μ μ' := by
    ext ν
    simp only [mul_apply, map_add, LinearMap.add_apply, zpow_add₀ hq]
    rfl

/-- The exponent of the Cartan bicharacter is the symmetrized root pairing. -/
theorem cartanBicharacter_apply (hq : q ≠ 0) (μ ν : I →₀ ℕ) :
    cartanBicharacter D q hq μ ν = q ^ B (castDegree μ) (castDegree ν) := (rfl)

/-- Values of the Cartan bicharacter on the two simple degrees. -/
@[simp]
theorem cartanBicharacter_single_single (hq : q ≠ 0) (i j : I) :
    cartanBicharacter D q hq (Finsupp.single i 1) (Finsupp.single j 1) =
      cartanBraiding D q i j := by
  classical
  rw [cartanBicharacter_apply]
  simp [Finsupp.mapRange.addMonoidHom_apply, SymmetrizableDatum.symmetrizedMatrix_apply,
    ← zpow_natCast, ← zpow_mul]

/-- The Cartan bicharacter is symmetric. -/
theorem cartanBicharacter_comm (hq : q ≠ 0) (μ ν : I →₀ ℕ) :
    cartanBicharacter D q hq μ ν = cartanBicharacter D q hq ν μ := by
  rw [cartanBicharacter_apply, cartanBicharacter_apply,
    D.toSymmetrizableDatum.isSymm_symmetrizedMatrix.finsuppBilinForm.eq]

end TauCeti
