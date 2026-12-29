/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Scaling and `diag(d, 1)` conjugation for `SL(2, ℤ)` and `Γ₀(N)`

This module defines the real scaling matrix `TauCeti.scaleGL d = !![d, 0; 0, 1]` (for `d ≠ 0`) and
the integral entry rearrangements on `SL(2, ℤ)` and `Γ₀(N)` that realize conjugation by
`diag(d, 1)` when `d ≠ 0`:

* `TauCeti.scaleGL d`: the diagonal element `!![d, 0; 0, 1]` of `GL(2, ℝ)` (for `[NeZero d]`).
* `TauCeti.conjScale d γ c hc`: the entry rearrangement `(a, b; d c, e) ↦ (a, d b; c, e)` in
  `SL(2, ℤ)`, which is conjugation by `diag(d, 1)` when `d ≠ 0` (`TauCeti.mapGL_conjScale`,
  along with the entry relation `TauCeti.apply_one_zero_eq_of_scaleGL_mul_eq`).
* `TauCeti.conjInvScale d γ b hb`: the entry rearrangement `(a, d b; c, e) ↦ (a, b; d c, e)`.
  When `d ≠ 0` this is conjugation by `diag(d, 1)⁻¹` and is mutually inverse to `conjScale`; at
  `d = 0` (`TauCeti.conjScale_conjInvScale`), `conjScale 0` recovers `(a, 0; c, e)` only once
  the discarded lower-left entry `c` is resupplied.
* `TauCeti.conjScaleGamma0 hδ`: for `δ ∣ N`, the homomorphism `Γ₀(N) →* SL(2, ℤ)` sending
  `(a, b; c, e)` to `(a, δ b; c / δ, e)` (conjugation by `diag(δ, 1)` when `δ ≠ 0`, and the
  diagonal part when `δ = 0`), together with its explicit entry formula
  `TauCeti.conjScaleGamma0_entries_of_c_eq_mul` when `c = N * t`. For `δ ≠ 0` it is characterised
  as a conjugation by `TauCeti.conjScaleGamma0_eq_iff_mul_diagonal_eq` over `ℤ` and by
  `TauCeti.conjScaleGamma0_eq_iff_map_eq_conj` over `ℚ`.
* `TauCeti.degeneracyConjHom`: for `p` prime to `N` and `Γ₁(N) ≤ Γ ≤ Γ₀(N)`, the homomorphism
  `Γ ∩ Γ₀(p) →* Γ`, `(a, b; c, d) ↦ (a, p b; c / p, d)`. For `p ≠ 0` this is conjugation by
  `diag(p, 1)`, it is injective (`TauCeti.degeneracyConjHom_injective`), and its image consists of
  the matrices with upper right entry divisible by `p` (`TauCeti.mem_range_degeneracyConjHom_iff`).
* `TauCeti.coprime_of_forall_map_eq_conj`: conjugation by `diag(p, 1)` on rational matrices does not
  map `Γ ∩ Γ₀(p)` to `Γ`, for `Γ(N) ≤ Γ ≤ Γ₀(N)` and `N ≠ 0`, unless `p` is prime to `N`.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups

namespace TauCeti

variable {d : ℕ}

/-! ### The scaling matrix `diag(d, 1)` -/

/-- The diagonal element `!![d, 0; 0, 1]` of `GL(2, ℝ)`, for `d` a nonzero natural number. Slashing
by it is, up to the normalizing scalar `d ^ (1 - k)`, the level-raising operator `V_d`. -/
def scaleGL (d : ℕ) [NeZero d] : GL (Fin 2) ℝ :=
  GeneralLinearGroup.diagonal ![Units.mk0 (d : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne d)), 1]

@[simp]
lemma coe_scaleGL [NeZero d] :
    ((scaleGL d : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(d : ℝ), 0; 0, 1] := by
  rw [scaleGL, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_fin_two]
  simp

/-- The determinant-fibre matrix with diagonal entries `d`, `1` maps to the scaling matrix. -/
@[simp]
theorem _root_.FixedDetMatrices.toGLReal_diagonal_one (d : ℕ) [NeZero d] :
    FixedDetMatrices.toGLReal (NeZero.ne (d : ℤ))
      (FixedDetMatrix.diagonal (d : ℤ) 1 (mul_one _)) = scaleGL d := by
  apply Units.ext
  rw [FixedDetMatrices.coe_toGLReal, FixedDetMatrix.val_diagonal, coe_scaleGL]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma coe_inv_scaleGL [NeZero d] :
    (((scaleGL d)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(d : ℝ)⁻¹, 0; 0, 1] := by
  rw [scaleGL, ← map_inv, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_fin_two]
  simp

lemma val_det_scaleGL [NeZero d] : ((scaleGL d).det : ℝ) = d := by
  rw [scaleGL, det_diagGL]
  simp [Fin.prod_univ_two]

lemma val_det_scaleGL_pos [NeZero d] : 0 < ((scaleGL d).det : ℝ) := by
  rw [val_det_scaleGL]
  exact mod_cast Nat.pos_of_ne_zero (NeZero.ne d)

@[simp]
lemma denom_scaleGL [NeZero d] (τ : ℍ) : denom (scaleGL d) τ = 1 := by
  simp [UpperHalfPlane.denom]

@[simp]
lemma coe_scaleGL_smul [NeZero d] (τ : ℍ) : ((scaleGL d • τ : ℍ) : ℂ) = d * τ := by
  rw [coe_smul_of_det_pos val_det_scaleGL_pos]
  simp [UpperHalfPlane.num]

/-- Scaling before and after modular inversion gives modular inversion again. -/
lemma scaleGL_smul_S_smul_scaleGL_smul [NeZero d] (τ : ℍ) :
    scaleGL d • (ModularGroup.S • (scaleGL d • τ)) = ModularGroup.S • τ := by
  ext1
  simp only [coe_scaleGL_smul, UpperHalfPlane.modular_S_smul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp [hd]

/-- Scaling down divides the argument. -/
@[simp]
lemma coe_inv_scaleGL_smul [NeZero d] (τ : ℍ) : (((scaleGL d)⁻¹ • τ : ℍ) : ℂ) = τ / d := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hs := coe_scaleGL_smul (d := d) ((scaleGL d)⁻¹ • τ)
  rw [smul_inv_smul] at hs
  rw [hs, mul_comm, mul_div_assoc, div_self hd, mul_one]

/-- Scaling down commutes with translation, at the cost of dividing the shift by `d`. -/
@[simp]
lemma inv_scaleGL_smul_vadd [NeZero d] (a : ℝ) (τ : ℍ) :
    ((scaleGL d)⁻¹ • (a +ᵥ τ) : ℍ) = (a / (d : ℝ)) +ᵥ ((scaleGL d)⁻¹ • τ) := by
  apply UpperHalfPlane.ext
  rw [coe_inv_scaleGL_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd,
    coe_inv_scaleGL_smul]
  push_cast
  ring

/-- Scaling up commutes with translation, at the cost of multiplying the shift by `d`. -/
@[simp]
lemma scaleGL_smul_vadd [NeZero d] (a : ℝ) (τ : ℍ) :
    (scaleGL d • (a +ᵥ τ) : ℍ) = ((d : ℝ) * a) +ᵥ (scaleGL d • τ) := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_vadd, coe_scaleGL_smul]
  push_cast
  ring

@[simp]
lemma scaleGL_one : scaleGL 1 = 1 := by
  rw [scaleGL, ← map_one GeneralLinearGroup.diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

lemma scaleGL_mul (d e : ℕ) [NeZero d] [NeZero e] :
    scaleGL (d * e) = scaleGL d * scaleGL e := by
  rw [scaleGL, scaleGL, scaleGL, ← map_mul GeneralLinearGroup.diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

/-! ### Entry rearrangements and conjugation on `SL(2, ℤ)` and `Γ₀(N)` -/

/-- Rearrange the entries of an integral matrix whose lower-left entry is `d * c` via
`(a, b; d c, e) ↦ (a, d b; c, e)`, which is again integral of determinant one. When `d ≠ 0` this
is conjugation by `diag(d, 1)` (`TauCeti.mapGL_conjScale`); when `d = 0` it sends an
upper-triangular matrix `(a, b; 0, e)` to `(a, 0; c, e)`. -/
def conjScale (d : ℕ) (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = d * c) : SL(2, ℤ) :=
  .mk !![γ 0 0, (d : ℤ) * γ 0 1; c, γ 1 1] (by
    have hdet : (γ 0 0) * (γ 1 1) - (γ 0 1) * (γ 1 0) = 1 :=
      Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
    rw [hc] at hdet
    rw [Matrix.det_fin_two_of]
    linarith [hdet])

@[simp]
lemma coe_conjScale (d : ℕ) (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = d * c) :
    ((conjScale d γ c hc : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0, (d : ℤ) * γ 0 1; c, γ 1 1] := by
  rw [conjScale, Matrix.SpecialLinearGroup.coe_mk]

/-- `conjScale` leaves the lower-right entry alone. -/
lemma conjScale_apply_one_one (d : ℕ) (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = d * c) :
    conjScale d γ c hc 1 1 = γ 1 1 := by
  simp

/-- Rearrange the entries of an integral matrix whose upper-right entry is `d * b` via
`(a, d b; c, e) ↦ (a, b; d c, e)`, which is again integral of determinant one. When `d ≠ 0`
this is conjugation by `diag(d, 1)⁻¹` and is mutually inverse to `conjScale`; at `d = 0`,
`TauCeti.conjScale_conjInvScale` recovers `γ = (a, 0; c, e)` by resupplying the discarded
lower-left entry `c = γ 1 0` to `conjScale 0`. -/
def conjInvScale (d : ℕ) (γ : SL(2, ℤ)) (b : ℤ) (hb : γ 0 1 = d * b) : SL(2, ℤ) :=
  .mk !![γ 0 0, b; d * γ 1 0, γ 1 1] (by
    rw [Matrix.det_fin_two_of]
    linear_combination Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ + γ 1 0 * hb)

@[simp]
lemma coe_conjInvScale (d : ℕ) (γ : SL(2, ℤ)) (b : ℤ) (hb : γ 0 1 = d * b) :
    ((conjInvScale d γ b hb : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0, b; d * γ 1 0, γ 1 1] := by
  rw [conjInvScale, Matrix.SpecialLinearGroup.coe_mk]

/-- `conjInvScale` multiplies the lower-left entry by `d`. -/
lemma conjInvScale_apply_one_zero (d : ℕ) (γ : SL(2, ℤ)) (b : ℤ) (hb : γ 0 1 = d * b) :
    conjInvScale d γ b hb 1 0 = d * γ 1 0 := by
  simp

/-- `conjScale` undoes `conjInvScale`. -/
lemma conjScale_conjInvScale (d : ℕ) (γ : SL(2, ℤ)) (b : ℤ) (hb : γ 0 1 = d * b) :
    conjScale d (conjInvScale d γ b hb) (γ 1 0) (conjInvScale_apply_one_zero d γ b hb) = γ :=
  Matrix.SpecialLinearGroup.ext _ _ fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hb]

/-- Conjugation by `diag(d, 1)` realizes `conjScale`. -/
lemma mapGL_conjScale [NeZero d] (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = d * c) :
    scaleGL d * mapGL ℝ γ * (scaleGL d)⁻¹ = mapGL ℝ (conjScale d γ c hc) := by
  have hc' : ((γ 1 0 : ℤ) : ℝ) = d * (c : ℝ) := by exact_mod_cast congrArg Int.cast hc
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc', mul_comm]

/-- Reading off the lower-left entry: if `diag(d, 1) X = Y diag(d, 1)`, then the lower-left entry
of `X` is `d` times that of `Y`. -/
lemma apply_one_zero_eq_of_scaleGL_mul_eq [NeZero d] {X Y : SL(2, ℤ)}
    (h : scaleGL d * mapGL ℝ X = mapGL ℝ Y * scaleGL d) : X 1 0 = d * Y 1 0 := by
  have := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h
  exact_mod_cast (by simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using this :
    ((X 1 0 : ℤ) : ℝ) = d * Y 1 0)

/-- `conjScale` is multiplicative, since it is conjugation by `diag(d, 1)`. -/
lemma conjScale_mul [NeZero d] (γ γ' : SL(2, ℤ)) {c c' c'' : ℤ} (hc : γ 1 0 = d * c)
    (hc' : γ' 1 0 = d * c') (hc'' : (γ * γ') 1 0 = d * c'') :
    conjScale d (γ * γ') c'' hc'' = conjScale d γ c hc * conjScale d γ' c' hc' := by
  refine mapGL_injective (S := ℝ) ?_
  rw [map_mul, ← mapGL_conjScale, ← mapGL_conjScale, ← mapGL_conjScale, map_mul]
  group

/-- `conjScale d γ` sends `d τ` to `d · γ τ`. -/
lemma conjScale_smul_scaleGL_smul [NeZero d] (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = d * c)
    (τ : ℍ) : conjScale d γ c hc • (scaleGL d • τ) = scaleGL d • (γ • τ) := by
  rw [MulAction.compHom_smul_def, MulAction.compHom_smul_def, ← mapGL_conjScale, ← mul_smul,
    ← mul_smul, inv_mul_cancel_right]

/-- The automorphy factor of `conjScale d γ` at `d τ` is that of `γ` at `τ`. -/
lemma denom_conjScale_scaleGL_smul [NeZero d] (γ : SL(2, ℤ)) (c : ℤ) (hc : γ 1 0 = d * c)
    (τ : ℍ) :
    denom (mapGL ℝ (conjScale d γ c hc)) (scaleGL d • τ : ℍ) = denom (mapGL ℝ γ) τ := by
  calc denom (mapGL ℝ (conjScale d γ c hc)) (scaleGL d • τ : ℍ)
      = denom (mapGL ℝ (conjScale d γ c hc) * scaleGL d) τ := by
        rw [denom_cocycle_σ, denom_scaleGL, mul_one, σ_eq_refl_of_det_pos val_det_scaleGL_pos,
          ContinuousAlgEquiv.refl_apply]
    _ = denom (scaleGL d * mapGL ℝ γ) τ := by rw [← mapGL_conjScale, inv_mul_cancel_right]
    _ = denom (mapGL ℝ γ) τ := by rw [denom_cocycle_σ, denom_scaleGL, map_one, one_mul]

/-- For a divisor `δ ∣ N`, the homomorphism `γ ↦ γ_δ = (a, δ b; c / δ, d)` from `Γ₀(N)` to
`SL(2, ℤ)`, where `γ = (a b; c d)`. For `δ ≠ 0` it is the conjugation
`conjScale δ γ (c / δ)` by `diag(δ, 1)`, integral since `δ ∣ N ∣ c`. For `δ = 0`, so `N = 0`,
the matrix `diag(0, 1)` is singular and `γ_0 = (a, 0; 0, d)` is the diagonal part of the upper
triangular matrix `γ`. -/
def conjScaleGamma0 {N δ : ℕ} (hδ : δ ∣ N) : Gamma0 N →* SL(2, ℤ) where
  toFun γ := conjScale δ γ ((γ : SL(2, ℤ)) 1 0 / δ)
    (Int.mul_ediv_cancel'
      ((Int.natCast_dvd_natCast.2 hδ).trans (mem_Gamma0_iff_dvd.1 γ.property))).symm
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' γ γ' := by
    rcases eq_or_ne δ 0 with rfl | hδ0
    · -- `Γ₀(0)` is upper triangular, and the diagonal parts multiply.
      obtain rfl := Nat.eq_zero_of_zero_dvd hδ
      have hγ := mem_Gamma0_iff_dvd.1 γ.property
      have hγ' := mem_Gamma0_iff_dvd.1 γ'.property
      ext i j
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two]
    · have : NeZero δ := ⟨hδ0⟩
      exact conjScale_mul _ _ _ _ _

/-- `conjScaleGamma0` is `conjScale` at the quotient `c / δ` of the lower-left entry. -/
lemma conjScaleGamma0_apply {N δ : ℕ} (hδ : δ ∣ N) (γ : Gamma0 N) :
    conjScaleGamma0 hδ γ = conjScale δ γ ((γ : SL(2, ℤ)) 1 0 / δ)
      (Int.mul_ediv_cancel'
        ((Int.natCast_dvd_natCast.2 hδ).trans (mem_Gamma0_iff_dvd.1 γ.property))).symm :=
  (rfl)

@[simp]
lemma coe_conjScaleGamma0 {N δ : ℕ} (hδ : δ ∣ N) (γ : Gamma0 N) :
    ((conjScaleGamma0 hδ γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(γ : SL(2, ℤ)) 0 0, (δ : ℤ) * (γ : SL(2, ℤ)) 0 1; (γ : SL(2, ℤ)) 1 0 / δ,
        (γ : SL(2, ℤ)) 1 1] := by
  rw [conjScaleGamma0_apply, coe_conjScale]

/-- `conjScaleGamma0 hδ` sends `-1 ∈ Γ₀(N)` to `-1`. -/
@[simp]
lemma conjScaleGamma0_negOne {N δ : ℕ} (hδ : δ ∣ N) :
    conjScaleGamma0 hδ (Gamma0.negOne N) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gamma0.coe_negOne]

/-- `conjScaleGamma0 hδ` sends a translation `Tⁿ ∈ Γ₀(N)` to `T^{δ n}`. -/
@[simp]
lemma conjScaleGamma0_T_zpow {N δ : ℕ} (hδ : δ ∣ N) (n : ℤ)
    (h : ModularGroup.T ^ n ∈ Gamma0 N) :
    conjScaleGamma0 hδ ⟨ModularGroup.T ^ n, h⟩ = ModularGroup.T ^ ((δ : ℤ) * n) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow]

/-- The entries of `conjScaleGamma0 hδ γ = (a, δ b; (N / δ) t, d)` when `c = N t` and `δ ∣ N`. -/
lemma conjScaleGamma0_entries_of_c_eq_mul {N δ : ℕ} (hδ : δ ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) {t : ℤ} (ht : γ 1 0 = N * t) :
    conjScaleGamma0 hδ ⟨γ, hγ⟩ 0 0 = γ 0 0 ∧
      conjScaleGamma0 hδ ⟨γ, hγ⟩ 0 1 = γ 0 1 * δ ∧
      conjScaleGamma0 hδ ⟨γ, hγ⟩ 1 0 = (N / δ : ℕ) * t ∧
      conjScaleGamma0 hδ ⟨γ, hγ⟩ 1 1 = γ 1 1 := by
  rcases eq_or_ne δ 0 with rfl | hδ0
  · obtain rfl := Nat.eq_zero_of_zero_dvd hδ
    simp [ht]
  · have hmul : (δ : ℤ) * (N / δ : ℕ) = N := by exact_mod_cast Nat.mul_div_cancel' hδ
    have hc : γ 1 0 = δ * ((N / δ : ℕ) * t) := by rw [ht, ← mul_assoc, hmul]
    refine ⟨by simp, by simp [mul_comm],
      by simp [hc, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hδ0)], by simp⟩

/-- For `δ ≠ 0`, `conjScaleGamma0` undoes `conjInvScale`. -/
@[simp]
lemma conjScaleGamma0_conjInvScale {N δ : ℕ} [NeZero δ] (hδ : δ ∣ N) (γ : SL(2, ℤ)) (b : ℤ)
    (hb : γ 0 1 = δ * b) (h : conjInvScale δ γ b hb ∈ Gamma0 N) :
    conjScaleGamma0 hδ ⟨conjInvScale δ γ b hb, h⟩ = γ := by
  have hc : conjInvScale δ γ b hb 1 0 / δ = γ 1 0 := by
    rw [conjInvScale_apply_one_zero,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 (NeZero.ne δ))]
  simp only [conjScaleGamma0_apply, hc, conjScale_conjInvScale]

/-- For `δ ≠ 0` and `A = diag(δ, 1)`, the image of `g ∈ Γ₀(N)` under `conjScaleGamma0` is the
matrix `γ` with `γ A = A g`. -/
theorem conjScaleGamma0_eq_iff_mul_diagonal_eq {N δ : ℕ} [NeZero δ] (hδ : δ ∣ N) {g : Gamma0 N}
    {γ : SL(2, ℤ)} :
    conjScaleGamma0 hδ g = γ ↔
      (γ : Matrix _ _ ℤ) * diagonal ![(δ : ℤ), 1] =
        diagonal ![(δ : ℤ), 1] * ((g : SL(2, ℤ)) : Matrix _ _ ℤ) := by
  have hδ₀ : (δ : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne δ)
  have key : (conjScaleGamma0 hδ g : Matrix _ _ ℤ) * diagonal ![(δ : ℤ), 1] =
      diagonal ![(δ : ℤ), 1] * ((g : SL(2, ℤ)) : Matrix _ _ ℤ) := by
    have hc := Int.mul_ediv_cancel'
      ((Int.natCast_dvd_natCast.2 hδ).trans (mem_Gamma0_iff_dvd.1 g.property))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm _ (δ : ℤ), hc]
  refine ⟨fun h ↦ h ▸ key, fun h ↦ Subtype.ext ?_⟩
  refine (isRegular_of_isLeftRegular_det ?_).right (key.trans h.symm)
  simpa using (IsRegular.of_ne_zero hδ₀).left

/-- For `δ ≠ 0`, `conjScaleGamma0` is conjugation by `A = diag(δ, 1)` on rational matrices: the
image of `g ∈ Γ₀(N)` is the matrix `γ` with `γ = A g A⁻¹` over `ℚ`. -/
theorem conjScaleGamma0_eq_iff_map_eq_conj {N δ : ℕ} [NeZero δ] (hδ : δ ∣ N) {g : Gamma0 N}
    {γ : SL(2, ℤ)} :
    conjScaleGamma0 hδ g = γ ↔
      (γ : Matrix _ _ ℤ).map (Int.castRingHom ℚ) =
        diagonal ![(δ : ℚ), 1] * ((g : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.castRingHom ℚ) *
          diagonal ![(δ : ℚ)⁻¹, 1] := by
  have hδ₀ : (δ : ℚ) ≠ 0 := NeZero.ne _
  rw [conjScaleGamma0_eq_iff_mul_diagonal_eq,
    ← (Matrix.map_injective (Int.castRingHom ℚ).injective_int).eq_iff]
  simp only [← Matrix.ext_iff, Fin.forall_fin_two]
  simp [field]

/-- For `δ ≠ 0`, the homomorphism `conjScaleGamma0` is injective. -/
theorem conjScaleGamma0_injective {N δ : ℕ} [NeZero δ] (hδ : δ ∣ N) :
    Function.Injective (conjScaleGamma0 hδ) := fun g g' h ↦ by
  replace h := congrArg (mapGL ℝ) h
  rw [conjScaleGamma0_apply, conjScaleGamma0_apply, ← mapGL_conjScale, ← mapGL_conjScale,
    mul_left_inj, mul_right_inj] at h
  exact Subtype.ext (mapGL_injective h)

/-! ### The second degeneracy map between `Γ₁(N)` and `Γ₀(N)` -/

section Degeneracy

variable {N p : ℕ} {Γ : Subgroup SL(2, ℤ)}

/-- For `p` prime to `N` and `g = (a, b; c, d) ∈ Γ₀(N) ∩ Γ₀(p)`, the matrices `g` and
`(a, p b; c / p, d)` lie in the same coset of `Γ₁(N)`. For `p ≠ 0` the second matrix is `A g A⁻¹`,
where `A = diag(p, 1)`. -/
theorem conjScaleGamma0_mul_inv_mem_Gamma1 (hpN : p.Coprime N) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N)
    (hgp : g ∈ Gamma0 p) : conjScaleGamma0 dvd_rfl ⟨g, hgp⟩ * g⁻¹ ∈ Gamma1 N := by
  have hc : (N : ℤ) ∣ g 1 0 / p := by
    refine (Nat.isCoprime_iff_coprime.2 hpN.symm).dvd_of_dvd_mul_left ?_
    rw [Int.mul_ediv_cancel' (mem_Gamma0_iff_dvd.1 hgp)]
    exact mem_Gamma0_iff_dvd.1 hg
  rw [mul_inv_mem_Gamma1_iff_dvd_sub]
  simpa using dvd_sub hc (mem_Gamma0_iff_dvd.1 hg)

/-- For `p` prime to `N` and `Γ₁(N) ≤ Γ ≤ Γ₀(N)`, the homomorphism `Γ ∩ Γ₀(p) → Γ`,
`(a, b; c, d) ↦ (a, p b; c / p, d)`. For `p ≠ 0` it is the conjugation `g ↦ A g A⁻¹` by
`A = diag(p, 1)` (`TauCeti.degeneracyConjHom_eq_iff_map_eq_conj`), and it gives, together with the
inclusion, the two degeneracy maps from level `Γ ∩ Γ₀(p)` to level `Γ`. For `p = 0`, so `N = 1`, it
is the projection of an upper triangular matrix to its diagonal part. -/
def degeneracyConjHom (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ) (h₀ : Γ ≤ Gamma0 N) :
    ↥(Γ ⊓ Gamma0 p) →* Γ :=
  ((conjScaleGamma0 dvd_rfl).comp (Subgroup.inclusion inf_le_right)).codRestrict Γ fun g ↦
    (Subgroup.mul_mem_cancel_right Γ (inv_mem g.property.1)).1
      (h₁ (conjScaleGamma0_mul_inv_mem_Gamma1 hpN (h₀ g.property.1) g.property.2))

@[simp]
theorem coe_degeneracyConjHom (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ) (h₀ : Γ ≤ Gamma0 N)
    (g : ↥(Γ ⊓ Gamma0 p)) :
    (degeneracyConjHom hpN h₁ h₀ g : SL(2, ℤ)) = conjScaleGamma0 dvd_rfl ⟨g, g.property.2⟩ :=
  (rfl)

/-- The homomorphism `TauCeti.degeneracyConjHom` keeps the diagonal entries, so it preserves the
trace. -/
theorem trace_degeneracyConjHom (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ) (h₀ : Γ ≤ Gamma0 N)
    (g : ↥(Γ ⊓ Gamma0 p)) :
    (degeneracyConjHom hpN h₁ h₀ g : SL(2, ℤ)).val.trace = (g : SL(2, ℤ)).val.trace := by
  simp [trace_fin_two]

/-- The homomorphism `TauCeti.degeneracyConjHom` is conjugation by `A = diag(p, 1)` on rational
matrices, for `p ≠ 0`: the image of `g` is the matrix `γ` with `γ = A g A⁻¹` over `ℚ`. -/
theorem degeneracyConjHom_eq_iff_map_eq_conj [NeZero p] (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ)
    (h₀ : Γ ≤ Gamma0 N) {g : ↥(Γ ⊓ Gamma0 p)} {γ : Γ} :
    degeneracyConjHom hpN h₁ h₀ g = γ ↔
      ((γ : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.castRingHom ℚ) =
        diagonal ![(p : ℚ), 1] * ((g : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.castRingHom ℚ) *
          diagonal ![(p : ℚ)⁻¹, 1] := by
  rw [Subtype.ext_iff, coe_degeneracyConjHom, conjScaleGamma0_eq_iff_map_eq_conj]

/-- For `p ≠ 0`, the homomorphism `TauCeti.degeneracyConjHom` is injective. -/
theorem degeneracyConjHom_injective [NeZero p] (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ)
    (h₀ : Γ ≤ Gamma0 N) : Function.Injective (degeneracyConjHom hpN h₁ h₀) := fun g g' h ↦ by
  rw [Subtype.ext_iff, coe_degeneracyConjHom, coe_degeneracyConjHom,
    (conjScaleGamma0_injective dvd_rfl).eq_iff, Subtype.mk.injEq] at h
  exact Subtype.ext h

/-- The image of `g` under `TauCeti.degeneracyConjHom` lies in `Γ₁(N)` exactly when `g` does. -/
theorem degeneracyConjHom_mem_Gamma1_iff (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ)
    (h₀ : Γ ≤ Gamma0 N) {g : ↥(Γ ⊓ Gamma0 p)} :
    (degeneracyConjHom hpN h₁ h₀ g : SL(2, ℤ)) ∈ Gamma1 N ↔ (g : SL(2, ℤ)) ∈ Gamma1 N := by
  have h := conjScaleGamma0_mul_inv_mem_Gamma1 hpN (h₀ g.property.1) g.property.2
  rw [coe_degeneracyConjHom]
  exact ⟨fun hg ↦ inv_mem_iff.1 ((Subgroup.mul_mem_cancel_left _ hg).1 h),
    fun hg ↦ (Subgroup.mul_mem_cancel_right _ (inv_mem hg)).1 h⟩

/-- For `p ≠ 0`, the image of `TauCeti.degeneracyConjHom` consists of the matrices of `Γ` whose
upper right entry is divisible by `p`. The preimage of `(a, p b; c, d)` is `(a, b; p c, d)`. -/
theorem mem_range_degeneracyConjHom_iff [NeZero p] (hpN : p.Coprime N) (h₁ : Gamma1 N ≤ Γ)
    (h₀ : Γ ≤ Gamma0 N) {γ : Γ} :
    γ ∈ (degeneracyConjHom hpN h₁ h₀).range ↔ (p : ℤ) ∣ (γ : SL(2, ℤ)) 0 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    simp
  rintro ⟨b, hb⟩
  have hp : conjInvScale p γ b hb ∈ Gamma0 p := mem_Gamma0_iff_dvd.2 (by simp)
  have hN : conjInvScale p γ b hb ∈ Gamma0 N :=
    mem_Gamma0_iff_dvd.2 (by simpa using (mem_Gamma0_iff_dvd.1 (h₀ γ.property)).mul_left _)
  -- the preimage lies in the same coset of `Γ₁(N)` as `γ`, hence in `Γ`
  have h := h₁ (conjScaleGamma0_mul_inv_mem_Gamma1 hpN hN hp)
  rw [conjScaleGamma0_conjInvScale, Subgroup.mul_mem_cancel_left Γ γ.property, inv_mem_iff] at h
  exact ⟨⟨_, h, hp⟩, Subtype.ext (by simp)⟩

/-- Let `Γ(N) ≤ Γ ≤ Γ₀(N)`, where `N ≠ 0`. If conjugation of rational matrices by `diag(p, 1)`
maps `Γ ∩ Γ₀(p)` to `Γ`, then `p` is prime to `N`. -/
theorem coprime_of_forall_map_eq_conj (hN : N ≠ 0) {Γ : Subgroup SL(2, ℤ)}
    (hΓ : Gamma N ≤ Γ) (hΓ₀ : Γ ≤ Gamma0 N) (c : ↥(Γ ⊓ Gamma0 p) → Γ)
    (hc : ∀ g, ((c g : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.castRingHom ℚ) =
      diagonal ![(p : ℚ), 1] * ((g : SL(2, ℤ)) : Matrix _ _ ℤ).map (Int.castRingHom ℚ) *
        diagonal ![(p : ℚ)⁻¹, 1]) :
    p.Coprime N := by
  -- `p ≠ 0`, because the matrix `diag(0, 1) * diag(0, 1)` is not invertible
  have : NeZero p := ⟨by
    rintro rfl
    have h₀₀ : (c 1 : SL(2, ℤ)) 0 0 = 0 := by simpa using congr_fun₂ (hc 1) 0 0
    have h₁₀ : (c 1 : SL(2, ℤ)) 1 0 = 0 := by simpa using congr_fun₂ (hc 1) 1 0
    simpa [h₀₀, h₁₀] using (c 1 : SL(2, ℤ)).fin_two_mul_sub_mul_eq_one⟩
  -- for `m = lcm(N, p)`, the image `(1, 0; m / p, 1)` of `(1, 0; m, 1)` lies in `Γ₀(N)`, so that
  -- `N p ∣ m`
  let u : SL(2, ℤ) := ⟨!![1, 0; N.lcm p, 1], by simp⟩
  have hu : u ∈ Γ ⊓ Gamma0 p :=
    ⟨hΓ (Gamma_mem.2 (by simp [u, (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_lcm_left N p)])),
      mem_Gamma0_iff_dvd.2 (by simpa [u] using mod_cast Nat.dvd_lcm_right N p)⟩
  have h : ((c ⟨u, hu⟩ : SL(2, ℤ)) 1 0 : ℚ) = N.lcm p * (p : ℚ)⁻¹ := by
    simpa [u] using congr_fun₂ (hc ⟨u, hu⟩) 1 0
  replace h : (c ⟨u, hu⟩ : SL(2, ℤ)) 1 0 * p = N.lcm p := by
    exact_mod_cast (eq_mul_inv_iff_mul_eq₀ (NeZero.ne _)).1 h
  have hdvd : N.gcd p * N.lcm p ∣ 1 * N.lcm p := by
    rw [Nat.gcd_mul_lcm, one_mul, ← Int.natCast_dvd_natCast, Nat.cast_mul, ← h]
    exact mul_dvd_mul_right (mem_Gamma0_iff_dvd.1 (hΓ₀ (c ⟨u, hu⟩).property)) _
  exact Nat.coprime_comm.1 (Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_right
    (Nat.lcm_pos (Nat.pos_of_ne_zero hN) (NeZero.pos p)) hdvd))

end Degeneracy

end TauCeti
