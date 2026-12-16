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

variable {I R : Type*} [CommMonoid R]
variable (A : SymmetrizableDatum I) (q : Rˣ)

local notation "castDegree" => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
local notation "B" => A.symmetrizedMatrix.finsuppBilinForm

/-- The bicharacter on positive multidegrees given by the symmetrized Cartan form. -/
noncomputable def cartanBicharacter : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) R) where
  toFun μ :=
    { toFun := fun ν => ↑(q ^ B (castDegree μ) (castDegree ν))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun ν ν' => by simp only [map_add, zpow_add, Units.val_mul] }
  map_zero_eq_one' := by ext ν; simp
  map_add_eq_mul' μ μ' := by
    ext ν
    simp only [mul_apply, map_add, LinearMap.add_apply, zpow_add, Units.val_mul]
    rfl

/-- The exponent of the Cartan bicharacter is the symmetrized root pairing. -/
theorem cartanBicharacter_apply (μ ν : I →₀ ℕ) :
    cartanBicharacter A q μ ν = ↑(q ^ B (castDegree μ) (castDegree ν)) := (rfl)

/-- Values of the Cartan bicharacter on the two simple degrees. -/
@[simp]
theorem cartanBicharacter_single_single (i j : I) :
    cartanBicharacter A q (Finsupp.single i 1) (Finsupp.single j 1) =
      ↑((q ^ A.symmetrizer i) ^ A.cartan i j) := by
  classical
  rw [cartanBicharacter_apply]
  simp [Finsupp.mapRange.addMonoidHom_apply, SymmetrizableDatum.symmetrizedMatrix_apply,
    ← zpow_natCast, ← zpow_mul]

/-- The Cartan bicharacter is symmetric. -/
theorem cartanBicharacter_comm (μ ν : I →₀ ℕ) :
    cartanBicharacter A q μ ν = cartanBicharacter A q ν μ := by
  rw [cartanBicharacter_apply, cartanBicharacter_apply,
    A.isSymm_symmetrizedMatrix.finsuppBilinForm.eq]

/-- Over a field, the simple-degree values are the Cartan braiding scalars. -/
theorem cartanBicharacter_mk0_single_single {X Y K : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Field K] (D : CartanDatum I X Y) (q : K) (hq : q ≠ 0) (i j : I) :
    cartanBicharacter D.toSymmetrizableDatum (Units.mk0 q hq)
      (Finsupp.single i 1) (Finsupp.single j 1) = cartanBraiding D q i j := by
  simp

end TauCeti
