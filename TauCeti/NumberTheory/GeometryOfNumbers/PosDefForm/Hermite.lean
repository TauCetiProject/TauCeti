/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Density

/-!
# The Hermite invariant of a positive definite form and Minkowski's bound

The *Hermite invariant* of a positive definite real form `A` of rank `n` is
`γ(A) = min A / (det A)^{1/n}`, the minimum normalized by the determinant. Scaling `A` by `c > 0`
multiplies both `min A` and `(det A)^{1/n}` by `c`, and the action of `GL_n(ℤ)` changes neither,
so `γ` is a similarity invariant. In rank zero `γ = 0`.

The center density is a power of the Hermite invariant, `δ(A) = (γ(A) / 4)^{n/2}`, and hence the
density is `Δ(A) = ω_n (γ(A) / 4)^{n/2}`. Maximizing `γ`, `δ` or `Δ` over the forms of a fixed rank
is therefore the same problem, the lattice sphere packing problem; the supremum of `γ` over forms
of rank `n` is the Hermite constant `γₙ`.

The packing bound `Δ(A) ≤ 1` (`TauCeti.PosDefForm.density_le_one`) is, after writing
`ω_n = √πⁿ / Γ(n/2 + 1)`, *Minkowski's bound* for real forms,
`min A ≤ (4/π) Γ(n/2 + 1)^{2/n} (det A)^{1/n}`, equivalently
`γ(A) ≤ (4/π) Γ(n/2 + 1)^{2/n}`. It gives the first upper bound on the Hermite constant.

## Main definitions

* `TauCeti.PosDefForm.hermite`: the Hermite invariant `γ(A) = min A / (det A)^{1/n}`.

## Main results

* `TauCeti.PosDefForm.hermite_actGL`, `TauCeti.PosDefForm.hermite_smulPos` and
  `TauCeti.PosDefForm.Similar.hermite_eq`: the Hermite invariant is a similarity invariant.
* `TauCeti.PosDefForm.centerDensity_eq_rpow` and `TauCeti.PosDefForm.density_eq_rpow`:
  `δ(A) = (γ(A) / 4)^{n/2}` and `Δ(A) = ω_n (γ(A) / 4)^{n/2}`.
* `TauCeti.PosDefForm.minimum_pow_mul_pi_pow_le`: `(min A)ⁿ πⁿ ≤ 4ⁿ Γ(n/2 + 1)² det A`.
* `TauCeti.PosDefForm.minimum_le_mul_det_rpow`: Minkowski's bound
  `min A ≤ (4/π) Γ(n/2 + 1)^{2/n} (det A)^{1/n}`, and
  `TauCeti.PosDefForm.hermite_le_minkowski`: `γ(A) ≤ (4/π) Γ(n/2 + 1)^{2/n}`.
* `TauCeti.PosDefForm.hermite_one`, `TauCeti.PosDefForm.hermite_fin_one`: the form `xᵀx` of
  positive rank and every form of rank one have Hermite invariant `1`.

## Implementation notes

Minkowski's bound is derived from the packing bound `Δ(A) ≤ 1`, whose proof is Blichfeldt's
argument for the disjoint packing balls in a fundamental domain of `ℤⁿ`; this is the same argument
as Minkowski's convex body theorem applied to the ball of radius `√(min A)`. The final rearrangement
follows `TauCeti.IntegralLattice.IsPosDef.minimum_le_mul_determinant_rpow`, the integral case.

## References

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
  have hsqrt (x : ℝ) (hx : 0 ≤ x) : √x ^ n = x ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_eq_div]
  have hdet : (A.val.det ^ ((1 : ℝ) / n)) ^ ((n : ℝ) / 2) = √A.val.det := by
    rw [← Real.rpow_mul hd.le, Real.sqrt_eq_rpow]
    congr 1
    field_simp
  have hfour : (4 : ℝ) ^ ((n : ℝ) / 2) = 2 ^ n := by
    rw [← hsqrt 4 (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  rw [centerDensity_def, packingRadius_def, hermite_def,
    Real.div_rpow (div_nonneg hm (Real.rpow_nonneg hd.le _)) (by norm_num),
    Real.div_rpow hm (Real.rpow_nonneg hd.le _), hdet, hfour, div_pow, hsqrt _ hm]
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
  calc A.minimum ^ n * Real.pi ^ n = ((√Real.pi * √A.minimum) ^ n) ^ 2 := by
        rw [← pow_mul, mul_comm n 2, pow_mul, mul_pow, Real.sq_sqrt Real.pi_pos.le,
          Real.sq_sqrt hm, mul_pow, mul_comm]
    _ ≤ (2 ^ n * Real.Gamma (n / 2 + 1) * √A.val.det) ^ 2 :=
        pow_le_pow_left₀ (by positivity) key 2
    _ = 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 * A.val.det := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num

/-- **Minkowski's bound for real forms**: `min A ≤ (4/π) Γ(n/2 + 1)^{2/n} (det A)^{1/n}`. -/
theorem minimum_le_mul_det_rpow :
    A.minimum ≤ 4 / Real.pi * Real.Gamma (n / 2 + 1) ^ ((2 : ℝ) / n) *
      A.val.det ^ ((1 : ℝ) / n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [minimum_fin_zero, Nat.cast_zero, div_zero, Real.rpow_zero, mul_one]
    positivity
  have hΓ : 0 ≤ Real.Gamma (n / 2 + 1) := (Real.Gamma_pos_of_pos (by positivity)).le
  have hd := A.prop.det_pos
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hΓn : (Real.Gamma (n / 2 + 1) ^ ((2 : ℝ) / n)) ^ n = Real.Gamma (n / 2 + 1) ^ 2 := by
    rw [← Real.rpow_mul_natCast hΓ, div_mul_cancel₀ _ hn', Real.rpow_two]
  have hdetn : (A.val.det ^ ((1 : ℝ) / n)) ^ n = A.val.det := by
    rw [← Real.rpow_mul_natCast hd.le, div_mul_cancel₀ _ hn', Real.rpow_one]
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  rw [mul_pow, mul_pow, div_pow, hΓn, hdetn, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact A.minimum_pow_mul_pi_pow_le

/-- **Minkowski's bound for the Hermite invariant**: `γ(A) ≤ (4/π) Γ(n/2 + 1)^{2/n}`. -/
theorem hermite_le_minkowski :
    A.hermite ≤ 4 / Real.pi * Real.Gamma (n / 2 + 1) ^ ((2 : ℝ) / n) := by
  rw [hermite_def, div_le_iff₀ (Real.rpow_pos_of_pos A.prop.det_pos _)]
  exact A.minimum_le_mul_det_rpow

/-! ### Examples -/

/-- The form `xᵀx` of positive rank has Hermite invariant `1`. -/
theorem hermite_one [NeZero n] : hermite (⟨1, .one⟩ : PosDefForm n) = 1 := by
  simp [hermite_def, minimum_one]

/-- Every form of rank one has Hermite invariant `1`, since it is similar to the form `x²`. -/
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
