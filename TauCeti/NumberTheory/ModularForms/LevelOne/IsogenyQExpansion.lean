/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.QExpansion.Affine

/-!
# Width-`n` Laurent `q`-expansions of `j` along upper-triangular representatives

For a positive integer `n` and an upper-triangular integral matrix `A = !![a, b; 0, d] ∈ reps n`
(`a d = n`, `0 < a`, `0 ≤ b < d`), the function `τ ↦ j (A • τ) = j ((a τ + b) / d)` on the upper
half-plane has a meromorphic cusp function at period `n`, and its Laurent `q`-expansion in
`q_n = exp (2 π i τ / n)` is obtained from the width-one Laurent `q`-expansion of `j` by rescaling
by the root of unity `exp (2 π i b / d)` and substituting `X ↦ X ^ (a ^ 2)`.

These specializations of `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_comp_toGLReal_smul` and
`TauCeti.UpperHalfPlane.laurentQExpansion_comp_toGLReal_smul` to the modular invariant `j` provide
the shared `q`-expansion input for both the integrality of singular moduli and the construction of
the classical modular polynomial `Φ_n(X, Y)`.

At fixed positive determinant `n`, the pole order of the transform determines `a`, and its
leading coefficient determines `b / d` modulo one. Together these invariants distinguish the
upper triangular representatives in the minimal-polynomial root count.

## Main results

* `TauCeti.ModularForm.meromorphicAt_cuspFunction_j_toGLReal_smul`: `τ ↦ j (A • τ)` has a
  meromorphic cusp function at period `n` for `A ∈ reps n`.
* `TauCeti.ModularForm.laurentQExpansion_j_toGLReal_smul`: the width-`n` Laurent `q`-expansion of
  `τ ↦ j (A • τ)` for `A ∈ reps n`.
* `TauCeti.ModularForm.injOn_j_toGLReal_smul_reps`: distinct representatives of a fixed positive
  determinant yield distinct transforms of `j`.

## Provenance

The Laurent-series argument adapts Xiangmiao Yin's
[`Cox.transformedJSeries_injective`](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/LaurentExpansion.lean#L224-L245)
to all upper triangular determinant-`n` representatives.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, §11.C.
* S. Lang, *Elliptic Functions*, 2nd ed., Graduate Texts in Mathematics 112, Springer, 1987,
  Chapter 5, §2.
-/

public section

open Function UpperHalfPlane
open scoped MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti.ModularForm

open FixedDetMatrices

variable {n : ℕ} [NeZero n] {A : FixedDetMatrix (Fin 2) ℤ n}

open scoped Real in
/-- For a representative `A = !![a, b; 0, d] ∈ reps n`, the twist `exp (2 π i b / d)`
is the `(a * b)`-th power of `exp (2 π i / n)`. -/
theorem qParam_one_div_eq_exp_pow_of_mem_reps (hA : A ∈ reps (n : ℤ)) :
    𝕢 1 ((A.val 0 1 / A.val 1 1 : ℝ) : ℂ) =
      Complex.exp (2 * π * Complex.I / n) ^ ((A.val 0 0).natAbs * (A.val 0 1).natAbs) := by
  have hd : 0 < (A.val 1 1).natAbs := Int.natAbs_pos.2 (apply_one_one_ne_zero_of_mem_reps hA)
  have had : (A.val 0 0).natAbs * (A.val 1 1).natAbs = n :=
    (natAbs_apply_zero_zero_mul_natAbs_apply_one_one hA.1).trans (Int.natAbs_natCast n)
  have hbZ : A.val 0 1 = ((A.val 0 1).natAbs : ℤ) := (Int.natAbs_of_nonneg hA.2.2.1).symm
  have hdZ : A.val 1 1 = ((A.val 1 1).natAbs : ℤ) :=
    (Int.natAbs_of_nonneg
      (pos_val_one_one_of_mem_reps (Int.natCast_pos.2 (NeZero.pos n)) hA).le).symm
  have hd0 : ((A.val 1 1).natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hadC : ((A.val 0 0).natAbs : ℂ) * (A.val 1 1).natAbs = n := by exact_mod_cast had
  rw [hbZ, hdZ]
  simp only [Function.Periodic.qParam, Int.cast_natCast, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_natCast, div_one, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  field_simp
  rw [← hadC, Int.natAbs_abs]
  ring

/-- Along an upper-triangular representative `A = !![a, b; 0, d] ∈ reps n`, the function
`τ ↦ j (A • τ)` has a meromorphic cusp function at period `n`. -/
theorem meromorphicAt_cuspFunction_j_toGLReal_smul (hA : A ∈ reps (n : ℤ)) :
    MeromorphicAt (cuspFunction n fun τ : ℍ ↦ j (toGLReal (NeZero.ne (n : ℤ)) A • τ)) 0 :=
  TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_comp_toGLReal_smul
    (Int.natCast_pos.2 (NeZero.pos n)) hA periodic_j_comp_ofComplex meromorphicAt_cuspFunction_j

/-- **Width-`n` Laurent `q`-expansion of `j(A • τ)`.** For an upper-triangular representative
`A = !![a, b; 0, d] ∈ reps n`, the width-`n` Laurent `q`-expansion of `j(A • τ)` is the width-one
expansion of `j` rescaled by `exp (2 π i b / d)` and expanded by `X ↦ X ^ (a ^ 2)`. -/
theorem laurentQExpansion_j_toGLReal_smul (hA : A ∈ reps (n : ℤ)) :
    UpperHalfPlane.laurentQExpansion n
        (fun τ : ℍ ↦ j (toGLReal (NeZero.ne (n : ℤ)) A • τ)) =
      LaurentSeries.expand ℂ ((A.val 0 0).natAbs ^ 2).toPNat'
        (TauCeti.LaurentSeries.rescale
          (Units.mk0 (𝕢 1 ((A.val 0 1 / A.val 1 1 : ℝ) : ℂ)) (Periodic.qParam_ne_zero _))
          (UpperHalfPlane.laurentQExpansion 1 j)) :=
  TauCeti.UpperHalfPlane.laurentQExpansion_comp_toGLReal_smul
    (Int.natCast_pos.2 (NeZero.pos n)) hA periodic_j_comp_ofComplex meromorphicAt_cuspFunction_j

/-- The width-`n` Laurent order of an upper triangular transform of `j` is minus the
square of its top-left entry. -/
theorem order_laurentQExpansion_j_toGLReal_smul (hA : A ∈ reps (n : ℤ)) :
    (UpperHalfPlane.laurentQExpansion n
      (fun τ : ℍ ↦ j (toGLReal (NeZero.ne (n : ℤ)) A • τ))).order = -(A.val 0 0 ^ 2) := by
  rw [laurentQExpansion_j_toGLReal_smul hA]
  simp [LaurentSeries.order_expand, LaurentSeries.order_rescale, order_laurentQExpansion_j,
    PNat.toPNat'_coe (pow_pos (Int.natAbs_pos.mpr hA.2.1.ne') 2)]

/-- The width-`n` leading coefficient of a transform with top right entry `b` and bottom
right entry `d` is the inverse of the phase `exp(2πi b/d)`. -/
theorem leadingCoeff_laurentQExpansion_j_toGLReal_smul (hA : A ∈ reps (n : ℤ)) :
    (UpperHalfPlane.laurentQExpansion n
      (fun τ : ℍ ↦ j (toGLReal (NeZero.ne (n : ℤ)) A • τ))).leadingCoeff =
      (AddCircle.toCircle ((A.val 0 1 / A.val 1 1 : ℝ) : AddCircle (1 : ℝ)) : ℂ)⁻¹ := by
  rw [laurentQExpansion_j_toGLReal_smul hA]
  simp [LaurentSeries.leadingCoeff_expand, LaurentSeries.leadingCoeff_rescale,
    order_laurentQExpansion_j, leadingCoeff_laurentQExpansion_j, AddCircle.toCircle_apply_mk,
    Circle.coe_exp, Periodic.qParam, mul_comm, mul_assoc]

/-- The transforms of `j` indexed by distinct upper triangular representatives are distinct
as functions on the upper half-plane. -/
theorem injOn_j_toGLReal_smul_reps (n : ℕ) [NeZero n] :
    Set.InjOn (fun A : FixedDetMatrix (Fin 2) ℤ n ↦ fun τ : ℍ ↦
      j (toGLReal (NeZero.ne (n : ℤ)) A • τ)) (reps (n : ℤ)) := by
  intro A hA B hB heq
  have H := congrArg (UpperHalfPlane.laurentQExpansion n) heq
  have ho := congrArg HahnSeries.order H
  rw [order_laurentQExpansion_j_toGLReal_smul hA,
    order_laurentQExpansion_j_toGLReal_smul hB] at ho
  have haa := (sq_eq_sq₀ hA.2.1.le hB.2.1.le).mp (neg_inj.mp ho)
  have hdd : A.val 1 1 = B.val 1 1 := by
    apply mul_left_cancel₀ hA.2.1.ne'
    simpa only [← haa] using
      (apply_zero_zero_mul_apply_one_one hA.1).trans (apply_zero_zero_mul_apply_one_one hB.1).symm
  have phase_eq :
      AddCircle.toCircle ((A.val 0 1 / A.val 1 1 : ℝ) : AddCircle (1 : ℝ)) =
        AddCircle.toCircle ((B.val 0 1 / B.val 1 1 : ℝ) : AddCircle (1 : ℝ)) := by
    apply Subtype.ext
    simpa only [leadingCoeff_laurentQExpansion_j_toGLReal_smul hA,
      leadingCoeff_laurentQExpansion_j_toGLReal_smul hB, inv_inj] using
      congrArg HahnSeries.leadingCoeff H
  have hN := Int.natCast_pos.2 (NeZero.pos n)
  have step {M : FixedDetMatrix (Fin 2) ℤ n} (hM : M ∈ reps (n : ℤ)) :
      (M.val 0 1 / M.val 1 1 : ℝ) ∈ Set.Ico 0 1 := by
    have hd := pos_val_one_one_of_mem_reps hN hM
    exact ⟨div_nonneg (by exact_mod_cast hM.2.2.1) (by exact_mod_cast hd.le),
      (div_lt_one (by exact_mod_cast hd)).2 (by
        have hbnd : M.val 0 1 < M.val 1 1 := by
          simpa only [abs_of_nonneg hM.2.2.1, abs_of_pos hd] using hM.2.2.2
        exact_mod_cast hbnd)⟩
  have hf : (A.val 0 1 / A.val 1 1 : ℝ) = B.val 0 1 / B.val 1 1 := by
    apply AddCircle.injOn_coe_Ico 1 0 (by simpa using step hA) (by simpa using step hB)
    exact AddCircle.injective_toCircle one_ne_zero phase_eq
  rw [hdd] at hf
  have hb : A.val 0 1 = B.val 0 1 := by
    exact_mod_cast
      (div_left_inj₀ (by exact_mod_cast (apply_one_one_ne_zero_of_mem_reps hB))).mp hf
  apply Subtype.ext
  ext i k
  fin_cases i <;> fin_cases k <;>
    first | exact haa | exact hb | exact hdd | exact hA.1.trans hB.1.symm

end TauCeti.ModularForm
