/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Density
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.SchurComplement

/-!
# The Hermite invariant of a positive definite form, Minkowski's bound and Hermite's inequality

The *Hermite invariant* of a positive definite real form `A` of rank `n` is
`γ(A) = min A / (det A)^{1/n}`, the minimum normalized by the determinant.
In positive rank, scaling `A` by `c > 0` multiplies both `min A` and `(det A)^{1/n}` by `c`, and
the action of `GL_n(ℤ)` changes neither, so `γ` is a similarity invariant. In rank zero `γ = 0`.

The center density is a power of the Hermite invariant, `δ(A) = (γ(A) / 4)^{n/2}`, and hence the
density is `Δ(A) = ω_n (γ(A) / 4)^{n/2}`. In fixed positive rank, maximizing any of `γ`, `δ` or
`Δ` gives the lattice sphere packing problem. The supremum of `γ` in these ranks is the Hermite
constant `γₙ`. In rank zero the constant is defined to be `1`
(see `TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Hermite.Constant`).

The packing bound `Δ(A) ≤ 1` (`TauCeti.PosDefForm.density_le_one`) is, after writing
`ω_n = √πⁿ / Γ(n/2 + 1)`, *Minkowski's bound* for real forms,
`min A ≤ (4/π) Γ(n/2 + 1)^{2/n} (det A)^{1/n}`, equivalently
`γ(A) ≤ (4/π) Γ(n/2 + 1)^{2/n}`. It gives the first upper bound on the Hermite constant.

*Hermite's inequality* bounds the minimum of `A` by its determinant differently,

```text
min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n),
```

proved here with the powers cleared, as
`3 ^ (n choose 2) · (min A) ^ n ≤ 4 ^ (n choose 2) · det A`, for forms of every rank. It bounds the
Hermite invariant of every form, so the Hermite constant is finite.

## Main definitions

* `TauCeti.PosDefForm.hermite`: the Hermite invariant `γ(A) = min A / (det A)^{1/n}`.

## Main results

* `TauCeti.PosDefForm.hermite_actGL`, `TauCeti.PosDefForm.hermite_smulPos` and
  `TauCeti.PosDefForm.Similar.hermite_eq`: the Hermite invariant is a similarity invariant.
* `TauCeti.PosDefForm.hermite_pow_mul_det`: `γ(A)ⁿ det A = (min A)ⁿ`.
* `TauCeti.PosDefForm.hermite_le_hermite`, `TauCeti.PosDefForm.hermite_lt_hermite`: monotonicity in
  the minimum and antitonicity in the determinant.
* `TauCeti.PosDefForm.centerDensity_eq_rpow` and `TauCeti.PosDefForm.density_eq_rpow`:
  `δ(A) = (γ(A) / 4)^{n/2}` and `Δ(A) = ω_n (γ(A) / 4)^{n/2}`.
* `TauCeti.PosDefForm.minimum_pow_mul_pi_pow_le`: `(min A)ⁿ πⁿ ≤ 4ⁿ Γ(n/2 + 1)² det A`.
* `TauCeti.PosDefForm.minimum_le_mul_det_rpow`: Minkowski's bound
  `min A ≤ (4/π) Γ(n/2 + 1)^{2/n} (det A)^{1/n}`, and
  `TauCeti.PosDefForm.hermite_le_minkowski`: `γ(A) ≤ (4/π) Γ(n/2 + 1)^{2/n}`.
* `TauCeti.PosDefForm.three_pow_mul_minimum_pow_le_four_pow_mul_det`: **Hermite's inequality**
  `3 ^ (n choose 2) · (min A) ^ n ≤ 4 ^ (n choose 2) · det A`.
* `TauCeti.PosDefForm.minimum_le_rpow_mul_det_rpow`: its root form
  `min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n)`.
* `TauCeti.PosDefForm.hermite_le_pow`: the bound `γ(A) ≤ (4/3)^{(n-1)/2}`.
* `TauCeti.PosDefForm.hermite_one`, `TauCeti.PosDefForm.hermite_fin_one`: the form `xᵀx` of
  positive rank and every form of rank one have Hermite invariant `1`.

## Implementation notes

Minkowski's bound is derived from the packing bound `Δ(A) ≤ 1`, whose proof is Blichfeldt's
argument for the disjoint packing balls in a fundamental domain of `ℤⁿ`; this is the same argument
as Minkowski's convex body theorem applied to the ball of radius `√(min A)`. The final rearrangement
is `TauCeti.le_mul_rpow_of_pow_mul_pi_pow_le`, shared with the integral case
`TauCeti.IntegralLattice.IsPosDef.minimum_le_mul_determinant_rpow`.

Hermite's inequality is proved by Hermite's induction on the rank. A minimal vector is primitive,
so after a change of basis by `GL_n(ℤ)` it is the first basis vector and `a = A₀₀ = min A`. The
Schur complement `S` of `A` along it (`TauCeti.PosDefForm.schurComplement`) has
`det A = a · det S` and minimum at least `(3/4) min A`, and the inductive hypothesis applied to `S`
gives the bound for `A`. This is the real-form version of Hermite's inequality for integral forms,
`LinearMap.BilinForm.exists_ne_zero_three_pow_mul_pow_le_four_pow_mul_det`, which it follows with
the integrality dropped; the minimum of a real form exists because integer vectors of bounded
value are finite (`TauCeti.PosDefForm.finite_setOf_eval_le`).

## References

* C. Hermite, *Extraits de lettres de M. Ch. Hermite à M. Jacobi sur différents objets de la
  théorie des nombres*, J. Reine Angew. Math. 40 (1850), 261–315.

* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, §1.1 and
  §2.2.
* J. H. Conway, N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer, 1999,
  Ch. 1 §1.5.
-/

public section

namespace TauCeti

namespace PosDefForm

variable {n : ℕ} (A : PosDefForm n)

/-! ### The Hermite invariant -/

/-- The Hermite invariant `γ(A) = min A / (det A)^{1/n}` of a form of rank `n`, a similarity
invariant (`TauCeti.PosDefForm.Similar.hermite_eq`). It is `0` in rank zero. -/
noncomputable def hermite : ℝ :=
  A.minimum / A.val.det ^ ((1 : ℝ) / n)

theorem hermite_def : A.hermite = A.minimum / A.val.det ^ ((1 : ℝ) / n) :=
  (rfl)

theorem hermite_nonneg : 0 ≤ A.hermite := by
  rw [hermite_def]
  have := A.prop.det_pos
  have := A.minimum_nonneg
  positivity

theorem hermite_pos [NeZero n] : 0 < A.hermite := by
  rw [hermite_def]
  have := A.prop.det_pos
  have := A.minimum_pos
  positivity

theorem hermite_eq_zero_iff : A.hermite = 0 ↔ n = 0 := by
  rw [hermite_def, div_eq_zero_iff, minimum_eq_zero_iff,
    or_iff_left (Real.rpow_pos_of_pos A.prop.det_pos _).ne']

@[simp]
theorem hermite_fin_zero (A : PosDefForm 0) : A.hermite = 0 :=
  A.hermite_eq_zero_iff.2 rfl

/-- The Hermite invariant in rank `n` satisfies `γ(A)ⁿ det A = (min A)ⁿ`.
In rank zero both sides are one. -/
theorem hermite_pow_mul_det : A.hermite ^ n * A.val.det = A.minimum ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [hermite_def, div_pow, one_div, Real.rpow_inv_natCast_pow A.prop.det_pos.le hn,
    div_mul_cancel₀ _ A.prop.det_pos.ne']

variable {A} in
/-- Raising the minimum and lowering the determinant raises the Hermite invariant. -/
theorem hermite_le_hermite {B : PosDefForm n} (hmin : A.minimum ≤ B.minimum)
    (hdet : B.val.det ≤ A.val.det) : A.hermite ≤ B.hermite := by
  rw [hermite_def, hermite_def]
  exact div_le_div₀ B.minimum_nonneg hmin (Real.rpow_pos_of_pos B.prop.det_pos _)
    (Real.rpow_le_rpow B.prop.det_pos.le hdet (by positivity))

variable {A} in
/-- In positive rank, strictly lowering the determinant without lowering the minimum strictly
raises the Hermite invariant. -/
theorem hermite_lt_hermite [NeZero n] {B : PosDefForm n} (hmin : A.minimum ≤ B.minimum)
    (hdet : B.val.det < A.val.det) : A.hermite < B.hermite := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  rw [hermite_def, hermite_def]
  exact div_lt_div₀' hmin (Real.rpow_lt_rpow B.prop.det_pos.le hdet (by positivity))
    B.minimum_pos (Real.rpow_pos_of_pos B.prop.det_pos _)

/-- The Hermite invariant is invariant under the action of `GL_n(ℤ)`. -/
@[simp]
theorem hermite_actGL (U : GL (Fin n) ℤ) : (actGL U A).hermite = A.hermite := by
  simp [hermite_def]

/-- The Hermite invariant is invariant under positive scaling. -/
@[simp]
theorem hermite_smulPos (c : ℝ) (hc : 0 < c) : (smulPos c hc A).hermite = A.hermite := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- `(cⁿ det A)^{1/n} = c (det A)^{1/n}` cancels the factor `c` of the minimum.
  have hcn : (c ^ n) ^ ((1 : ℝ) / n) = c := by
    rw [one_div, Real.pow_rpow_inv_natCast hc.le hn]
  rw [hermite_def, hermite_def, minimum_smulPos, det_smulPos,
    Real.mul_rpow (pow_nonneg hc.le n) A.prop.det_pos.le, hcn, mul_div_mul_left _ _ hc.ne']

variable {A} in
/-- The Hermite invariant is a similarity invariant. -/
theorem Similar.hermite_eq {B : PosDefForm n} (h : Similar A B) : A.hermite = B.hermite := by
  obtain ⟨c, hc, U, rfl⟩ := similar_def.1 h
  simp

/-! ### The densities as powers of the Hermite invariant -/

/-- The center density is a power of the Hermite invariant: `δ(A) = (γ(A) / 4)^{n/2}`. -/
theorem centerDensity_eq_rpow : A.centerDensity = (A.hermite / 4) ^ ((n : ℝ) / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hd := A.prop.det_pos
  have hm := A.minimum_nonneg
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  -- Both sides are `(min A)^{n/2} / 2ⁿ / (det A)^{1/2}`.
  have hdet : (A.val.det ^ ((1 : ℝ) / n)) ^ ((n : ℝ) / 2) = √A.val.det := by
    rw [← Real.rpow_mul hd.le, Real.sqrt_eq_rpow]
    congr 1
    field_simp
  have hfour : (4 : ℝ) ^ ((n : ℝ) / 2) = 2 ^ n := by
    rw [← Real.pow_sqrt_eq_rpow (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  simp only [centerDensity_def, packingRadius_def, hermite_def, div_pow,
    Real.div_rpow (div_nonneg hm (Real.rpow_nonneg hd.le _)) zero_le_four,
    Real.div_rpow hm (Real.rpow_nonneg hd.le _), hdet, hfour, Real.pow_sqrt_eq_rpow hm]
  ring

/-- The density is a power of the Hermite invariant: `Δ(A) = ω_n (γ(A) / 4)^{n/2}`. -/
theorem density_eq_rpow :
    A.density = (unitBallVolume n).toReal * (A.hermite / 4) ^ ((n : ℝ) / 2) := by
  rw [density_def, centerDensity_eq_rpow]

/-! ### Minkowski's bound -/

/-- **Minkowski's bound**, in the form `(min A)ⁿ πⁿ ≤ 4ⁿ Γ(n/2 + 1)² det A`: the packing bound
`Δ(A) ≤ 1` with `ω_n = √πⁿ / Γ(n/2 + 1)`, squared. -/
theorem minimum_pow_mul_pi_pow_le :
    A.minimum ^ n * Real.pi ^ n ≤ 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 * A.val.det := by
  have hd := A.prop.det_pos
  have hm := A.minimum_nonneg
  -- The packing bound reads `(√π √(min A))ⁿ ≤ 2ⁿ Γ(n/2 + 1) √(det A)`.
  have key : (√Real.pi * √A.minimum) ^ n ≤ 2 ^ n * Real.Gamma (n / 2 + 1) * √A.val.det := by
    have h := A.density_le_one
    have e : √Real.pi ^ n / Real.Gamma (n / 2 + 1) * ((√A.minimum / 2) ^ n / √A.val.det) =
        (√Real.pi * √A.minimum) ^ n / (2 ^ n * Real.Gamma (n / 2 + 1) * √A.val.det) := by
      rw [div_pow, mul_pow]
      field_simp
    rwa [density_def, centerDensity_def, packingRadius_def, unitBallVolume_toReal, e,
      div_le_one (by positivity)] at h
  calc A.minimum ^ n * Real.pi ^ n = ((√Real.pi * √A.minimum) ^ 2) ^ n := by
        simp only [mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hm]
        ring
    _ = ((√Real.pi * √A.minimum) ^ n) ^ 2 := pow_right_comm _ _ _
    _ ≤ (2 ^ n * Real.Gamma (n / 2 + 1) * √A.val.det) ^ 2 :=
        pow_le_pow_left₀ (by positivity) key 2
    _ = 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 * A.val.det := by
        simp only [mul_pow, Real.sq_sqrt hd.le, pow_right_comm (2 : ℝ) n 2]
        norm_num

/-- **Minkowski's bound for real forms**: `min A ≤ (4/π) Γ(n/2 + 1)^{2/n} (det A)^{1/n}`. -/
theorem minimum_le_mul_det_rpow :
    A.minimum ≤ 4 / Real.pi * Real.Gamma (n / 2 + 1) ^ ((2 : ℝ) / n) *
      A.val.det ^ ((1 : ℝ) / n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [minimum_fin_zero, Nat.cast_zero, div_zero, Real.rpow_zero, mul_one]
    positivity
  exact le_mul_rpow_of_pow_mul_pi_pow_le hn A.prop.det_pos.le A.minimum_pow_mul_pi_pow_le

/-- **Minkowski's bound for the Hermite invariant**: `γ(A) ≤ (4/π) Γ(n/2 + 1)^{2/n}`. -/
theorem hermite_le_minkowski :
    A.hermite ≤ 4 / Real.pi * Real.Gamma (n / 2 + 1) ^ ((2 : ℝ) / n) := by
  rw [hermite_def, div_le_iff₀ (Real.rpow_pos_of_pos A.prop.det_pos _)]
  exact A.minimum_le_mul_det_rpow

/-! ### Hermite's inequality -/

/-- **Hermite's inequality** for positive definite real forms, with the powers cleared:
`3 ^ (n choose 2) · (min A) ^ n ≤ 4 ^ (n choose 2) · det A`. Equivalently
`min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n)`
(`TauCeti.PosDefForm.minimum_le_rpow_mul_det_rpow`). -/
theorem three_pow_mul_minimum_pow_le_four_pow_mul_det :
    3 ^ n.choose 2 * A.minimum ^ n ≤ 4 ^ n.choose 2 * A.val.det := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Move a minimal vector to the first basis vector; minimum and determinant do not change.
    obtain ⟨U, hU⟩ := A.exists_actGL_val_zero_zero_eq_minimum
    rw [← minimum_actGL A U] at hU
    rw [← minimum_actGL A U, ← det_actGL U A, (actGL U A).det_eq_mul_det_schurComplement, hU]
    set B := actGL U A
    set S := B.schurComplement
    have hμ : 0 < B.minimum := B.minimum_pos
    -- The Schur complement has minimum at least `(3 / 4) min A`.
    have hS : 3 ^ n * B.minimum ^ n ≤ 4 ^ n * S.minimum ^ n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      have : NeZero n := ⟨hn.ne'⟩
      have h := B.minimum_sub_div_four_le_minimum_schurComplement
      rw [hU] at h
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    have hc : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [hc]
    calc 3 ^ (n + n.choose 2) * B.minimum ^ (n + 1)
        = 3 ^ n.choose 2 * (3 ^ n * B.minimum ^ n) * B.minimum := by ring
      _ ≤ 3 ^ n.choose 2 * (4 ^ n * S.minimum ^ n) * B.minimum := by gcongr
      _ = 4 ^ n * (3 ^ n.choose 2 * S.minimum ^ n) * B.minimum := by ring
      _ ≤ 4 ^ n * (4 ^ n.choose 2 * S.val.det) * B.minimum := by have := ih S; gcongr
      _ = 4 ^ (n + n.choose 2) * (B.minimum * S.val.det) := by ring

/-- **Hermite's inequality** for positive definite real forms:
`min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n)`. In rank zero the minimum is `0`, so the
bound holds trivially. The roots are taken by
`Real.le_div_rpow_mul_rpow_of_pow_choose_two_mul_pow_le`, as in the integral version
`TauCeti.IntegralLattice.IsPosDef.minimum_le_rpow_mul_determinant_rpow`. -/
theorem minimum_le_rpow_mul_det_rpow :
    A.minimum ≤ (4 / 3 : ℝ) ^ (((n : ℝ) - 1) / 2) * A.val.det ^ (1 / (n : ℝ)) := by
  have hdet : 0 ≤ A.val.det := A.prop.det_pos.le
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [minimum_fin_zero]
    positivity
  exact Real.le_div_rpow_mul_rpow_of_pow_choose_two_mul_pow_le three_pos (by norm_num) hdet
    hn.ne' A.three_pow_mul_minimum_pow_le_four_pow_mul_det

/-- **Hermite's inequality** for the invariant of a positive definite real form of rank `n`:
`γ(A) ≤ (4/3)^{(n-1)/2}`. -/
theorem hermite_le_pow : A.hermite ≤ (4 / 3 : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  rw [hermite_def, div_le_iff₀ (Real.rpow_pos_of_pos A.prop.det_pos _)]
  exact A.minimum_le_rpow_mul_det_rpow

/-! ### Examples -/

/-- The form `xᵀx` of positive rank has Hermite invariant `1`. -/
theorem hermite_one [NeZero n] : hermite (⟨1, .one⟩ : PosDefForm n) = 1 := by
  simp [hermite_def, minimum_one]

/-- Every form of rank one has Hermite invariant `1`, since it is similar to the form `x²`. -/
@[simp]
theorem hermite_fin_one (A : PosDefForm 1) : A.hermite = 1 := by
  rw [(similar_smulPos (A.val 0 0)⁻¹ (inv_pos.2 A.prop.diag_pos) A).hermite_eq,
    ← hermite_one (n := 1)]
  congr 1
  ext i j
  fin_cases i
  fin_cases j
  simp [A.prop.diag_pos.ne']

end PosDefForm

end TauCeti
