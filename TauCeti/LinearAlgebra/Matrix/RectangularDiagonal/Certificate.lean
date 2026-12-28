/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Basic

/-!
# Checked integer certificates for rectangular diagonal factorizations

An external computation, such as a Smith normal form routine, can supply for an
integer matrix `M : Matrix (Fin m) (Fin n) ℤ` square integer matrices `U`, `Ui`, `V`, `Vi` and a
rectangular integer matrix `D`. This file states, as a decidable proposition, that such data
certify a rectangular diagonal factorization `D = U * M * V` with `Ui = U⁻¹` and `Vi = V⁻¹`.
A concrete certificate is then checked by `decide`, and it decides the solvability of integer
linear equations `M *ᵥ a = t` by finitely many divisibility checks.

## Main definitions

* `TauCeti.RawIntegerCertificate m n`: the integer data `U`, `Ui`, `V`, `Vi` and `D`, without
  proof fields.
* `TauCeti.RawIntegerCertificate.Valid r M`: the data `r` certify a rectangular diagonal
  factorization of `M`; this is decidable through `TauCeti.RawIntegerCertificate.valid_iff`.
* `TauCeti.RawIntegerCertificate.toGLFactorization`: the factorization `D = U * M * V` given by a
  valid certificate.
* `TauCeti.RawIntegerCertificate.Compatible r t`: every entry `(U *ᵥ t) i` is divisible by the
  diagonal entry of row `i` of `D`; this is decidable.
* `TauCeti.RawIntegerCertificate.integerSolutionVector r t`: the candidate solution `V *ᵥ y`,
  where `y` has the exact quotients `(U *ᵥ t) i / D i i` as entries.

## Main results

* `TauCeti.RawIntegerCertificate.compatible_iff_exists_mulVec_eq`: for a valid certificate,
  `t` is compatible iff `M *ᵥ a = t` has an integer solution.
* `TauCeti.RawIntegerCertificate.mulVec_integerSolutionVector`: for a valid certificate and a
  compatible `t`, `integerSolutionVector t` solves `M *ᵥ a = t`.
-/

public section

open Matrix

namespace TauCeti

/-- Integer data for a rectangular diagonal factorization `D = U * M * V` of an integer matrix:
row and column transformations with proposed inverses, and the proposed rectangular diagonal
matrix. There are no proof fields; `RawIntegerCertificate.Valid` states the required
identities. -/
structure RawIntegerCertificate (m n : ℕ) where
  /-- The row transformation. -/
  U : Matrix (Fin m) (Fin m) ℤ
  /-- The proposed inverse of the row transformation. -/
  Ui : Matrix (Fin m) (Fin m) ℤ
  /-- The column transformation. -/
  V : Matrix (Fin n) (Fin n) ℤ
  /-- The proposed inverse of the column transformation. -/
  Vi : Matrix (Fin n) (Fin n) ℤ
  /-- The proposed rectangular diagonal matrix `U * M * V`. -/
  D : Matrix (Fin m) (Fin n) ℤ

namespace RawIntegerCertificate

variable {m n : ℕ} (r : RawIntegerCertificate m n)

/-- The certificate `r` is valid for `M`: `Ui` and `Vi` are two-sided inverses of `U` and `V`,
`D = U * M * V`, and `D` is rectangular diagonal. -/
structure Valid (M : Matrix (Fin m) (Fin n) ℤ) : Prop where
  /-- `Ui` is a left inverse of `U`. -/
  Ui_mul_U : r.Ui * r.U = 1
  /-- `Ui` is a right inverse of `U`. -/
  U_mul_Ui : r.U * r.Ui = 1
  /-- `Vi` is a left inverse of `V`. -/
  Vi_mul_V : r.Vi * r.V = 1
  /-- `Vi` is a right inverse of `V`. -/
  V_mul_Vi : r.V * r.Vi = 1
  /-- `D` is the transformed matrix `U * M * V`. -/
  D_eq : r.D = r.U * M * r.V
  /-- `D` is rectangular diagonal. -/
  isRectDiag : r.D.IsRectDiag

/-- `Valid` is the conjunction of its six checks. -/
theorem valid_iff (M : Matrix (Fin m) (Fin n) ℤ) :
    r.Valid M ↔ r.Ui * r.U = 1 ∧ r.U * r.Ui = 1 ∧ r.Vi * r.V = 1 ∧ r.V * r.Vi = 1 ∧
      r.D = r.U * M * r.V ∧ r.D.IsRectDiag :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

instance (M : Matrix (Fin m) (Fin n) ℤ) : Decidable (r.Valid M) :=
  decidable_of_iff _ (r.valid_iff M).symm

variable {r} {M : Matrix (Fin m) (Fin n) ℤ}

/-- The proposed inverse `Ui` of a valid certificate is the matrix inverse of `U`. -/
theorem Valid.inv_U (hv : r.Valid M) : r.U⁻¹ = r.Ui :=
  inv_eq_left_inv hv.Ui_mul_U

/-- The proposed inverse `Vi` of a valid certificate is the matrix inverse of `V`. -/
theorem Valid.inv_V (hv : r.Valid M) : r.V⁻¹ = r.Vi :=
  inv_eq_left_inv hv.Vi_mul_V

variable (r) (M)

/-- The factorization `D = U * M * V` through invertible integer matrices given by a valid
certificate. -/
abbrev toGLFactorization (hv : r.Valid M) : GLFactorization M where
  U := ⟨r.U, r.Ui, hv.U_mul_Ui, hv.Ui_mul_U⟩
  V := ⟨r.V, r.Vi, hv.V_mul_Vi, hv.Vi_mul_V⟩
  D := r.D
  factorization := hv.D_eq

/-- The transformed matrix of `r.toGLFactorization M hv` is `r.D`. -/
@[simp]
theorem toGLFactorization_D (hv : r.Valid M) : (r.toGLFactorization M hv).D = r.D := by
  rfl

/-- The row transformation of `r.toGLFactorization M hv` is `r.U`. -/
@[simp]
theorem coe_toGLFactorization_U (hv : r.Valid M) :
    ((r.toGLFactorization M hv).U : Matrix (Fin m) (Fin m) ℤ) = r.U := by
  rfl

/-- The column transformation of `r.toGLFactorization M hv` is `r.V`. -/
@[simp]
theorem coe_toGLFactorization_V (hv : r.Valid M) :
    ((r.toGLFactorization M hv).V : Matrix (Fin n) (Fin n) ℤ) = r.V := by
  rfl

/-- The inverse column transformation of `r.toGLFactorization M hv` is `r.Vi`. -/
@[simp]
theorem coe_inv_toGLFactorization_V (hv : r.Valid M) :
    ((↑(r.toGLFactorization M hv).V⁻¹ : Matrix (Fin n) (Fin n) ℤ)) = r.Vi := by
  rw [Matrix.coe_units_inv, coe_toGLFactorization_V, hv.inv_V]

/-- The target `t` passes the row checks of `r`: every entry `(U *ᵥ t) i` is divisible by the
diagonal entry of row `i` of `D`. On a row without a diagonal column this says `(U *ᵥ t) i = 0`. -/
@[expose] def Compatible (t : Fin m → ℤ) : Prop :=
  ∀ i, r.D.rectDiag i ∣ (r.U *ᵥ t) i

instance (t : Fin m → ℤ) : Decidable (r.Compatible t) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- For a certificate valid for `M`, the target `t` passes the row checks iff `M *ᵥ a = t` has an
integer solution. -/
theorem compatible_iff_exists_mulVec_eq (hv : r.Valid M) (t : Fin m → ℤ) :
    r.Compatible t ↔ ∃ a, M *ᵥ a = t := by
  rw [(r.toGLFactorization M hv).exists_mulVec_eq_iff (by simpa using hv.isRectDiag),
    toGLFactorization_D, coe_toGLFactorization_U, Compatible]

/-- The candidate integer solution `V *ᵥ y` of `M *ᵥ a = t`, where `y` resizes the vector of
quotients `(U *ᵥ t) i / D i i` (which are `0` where `D i i = 0`). -/
@[expose] def integerSolutionVector (t : Fin m → ℤ) : Fin n → ℤ :=
  r.V *ᵥ vecResize fun i ↦ (r.U *ᵥ t) i / r.D.rectDiag i

variable {r} {M}

/-- For a certificate valid for `M` and a target `t` passing its row checks,
`r.integerSolutionVector t` solves `M *ᵥ a = t`. -/
theorem mulVec_integerSolutionVector (hv : r.Valid M) {t : Fin m → ℤ} (ht : r.Compatible t) :
    M *ᵥ r.integerSolutionVector t = t := by
  have hy : r.D *ᵥ vecResize (fun i ↦ (r.U *ᵥ t) i / r.D.rectDiag i) = r.U *ᵥ t := by
    rw [hv.isRectDiag.mulVec_vecResize]
    exact funext fun i ↦ Int.mul_ediv_cancel' (ht i)
  have hx := (r.toGLFactorization M hv).mulVec_V_mulVec_of_D_mulVec (by simpa using hy)
  simpa only [integerSolutionVector, coe_toGLFactorization_V] using hx

end RawIntegerCertificate

end TauCeti
