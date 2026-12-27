/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Order

/-!
# The positive part of an integer vector as an exponent

For a finite type `ι`, `TauCeti.posExponent v : ι →₀ ℕ` is the positive part `v⁺` of `v : ι → ℤ`,
with entries `(v j).toNat`. With `v⁻ = posExponent (-v)`, one has `v = v⁺ - v⁻` and `v⁺ ⊓ v⁻ = 0`
(`TauCeti.posExponent_sub_posExponent_neg`, `TauCeti.posExponent_inf_posExponent_neg`). These are
the exponents of the binomial `X^(v⁺) - X^(v⁻)` of `v` (`TauCeti.moveBinomial`).
-/

public section

namespace TauCeti

variable {ι : Type*} [Finite ι]

/-- The exponent `v⁺` of `v : ι → ℤ`, with entries `(v j).toNat`; `v⁻` is `posExponent (-v)`. -/
noncomputable def posExponent (v : ι → ℤ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (v j).toNat

/-- The entry of `v⁺` at `j` is `(v j).toNat`. -/
@[simp] theorem posExponent_apply (v : ι → ℤ) (j : ι) : posExponent v j = (v j).toNat := by
  rw [posExponent, Finsupp.coe_equivFunOnFinite_symm]

/-- Every integer vector is the difference `v⁺ - v⁻` of its positive and negative parts. -/
@[simp↓] theorem posExponent_sub_posExponent_neg (v : ι → ℤ) (j : ι) :
    (posExponent v j : ℤ) - posExponent (-v) j = v j := by simpa using Int.toNat_sub_toNat_neg (v j)

/-- The positive part `v⁺` and the negative part `v⁻` have disjoint supports. -/
@[simp] theorem posExponent_inf_posExponent_neg (v : ι → ℤ) :
    posExponent v ⊓ posExponent (-v) = 0 := Finsupp.ext fun j => by simp [le_total]

/-- The positive part of the zero vector is the exponent `0`. -/
@[to_fun (attr := simp)] theorem posExponent_zero : posExponent (0 : ι → ℤ) = 0 := by ext; simp

/-- The negative part `v⁻` equals the positive part `v⁺` exactly when `v = 0`. -/
@[simp] theorem posExponent_neg_eq_posExponent_iff {v : ι → ℤ} :
    posExponent (-v) = posExponent v ↔ v = 0 := by
  simp only [Finsupp.ext_iff, funext_iff, posExponent_apply, Pi.neg_apply, Pi.zero_apply]
  exact forall_congr' fun j => by omega

/-- The positive part of the integer difference of two exponents is their truncated difference. -/
theorem _root_.Finsupp.posExponent_natCast_sub_natCast (u w : ι →₀ ℕ) :
    posExponent (fun j => (u j : ℤ) - w j) = u - w := Finsupp.ext fun j => by simp

end TauCeti
