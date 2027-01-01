/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Unitary
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne

/-!
# Orthogonal `2 × 2` matrices

The first column `(a, b)` of an orthogonal `2 × 2` matrix is a unit vector orthogonal to the
second column. A rotation, of determinant `1`, is `!![a, -b; b, a]`, and a reflection, of
determinant `-1`, is `!![a, b; b, -a]`.

For `g ∈ O(2)` over `ℝ`, the **phase** `z(g) = a - i b` is a complex number of absolute value one
and the **sign** `ε(g) = det g = ±1` is an integer. The rotation `r_θ = exp(θJ)`,
`J = !![0, 1; -1, 0]`, has phase `e^{iθ}`, and the phase of a product is
`z(gh) = z(g) z(h) ^ ε(g)`. The complex matrix of a rotation of phase `a - i b` is
`!![a, -b; b, a]`.

## Main definitions

* `TauCeti.orthogonalPhase g`: the phase `z(g) = g₀₀ - i g₁₀` of `g ∈ O(2)`.
* `TauCeti.orthogonalSign g`: `det g = ±1`, as an integer, and `TauCeti.orthogonalSignHom`, the
  same sign as a homomorphism `O(2) →* ℤˣ`.
* `TauCeti.orthogonalSignChar δ`: the character `g ↦ (det g) ^ δ` of `O(2)` with values in `ℂˣ`,
  for `δ ∈ ZMod 2`.
* `TauCeti.orthogonalRotation θ`: the rotation `r_θ = exp(θJ)`, of phase `e^{iθ}`.

## Main results

* `Matrix.transpose_mul_self_eq_smul_one_iff_fin_two`: the entry relations of a `2 × 2` matrix
  `A` with `Aᵀ A` scalar.
* `Matrix.apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one` and its siblings: the
  entry relations of rotations and reflections.
* `Matrix.eq_of_mem_orthogonalGroup_fin_two_of_det_eq_one`,
  `Matrix.eq_of_mem_orthogonalGroup_fin_two_of_det_eq_neg_one`: the normal forms of rotations and
  reflections.
* `Matrix.det_eq_one_of_mem_orthogonalGroup_of_commute_JFin_one` and
  `Matrix.eq_one_or_eq_neg_one_of_commute_JFin_one_of_commute_orthogonalDiagonalReflection`:
  a matrix of `O(2)` commuting with the quarter turn `TauCeti.JFin 1 R = !![0, -1; 1, 0]` is a
  rotation, and one commuting moreover with the reflection `diag(1, -1)`
  (`TauCeti.orthogonalDiagonalReflection R 1`) is `±1`. As
  rotations commute (`Matrix.SpecialOrthogonalGroup.mul_comm_of_le_two`), the rotations form their
  own centralizer in `O(2)`, and the centre of `O(2)` is `{1, -1}`.
* `Matrix.GeneralLinearGroup.mem_center_unitarySubgroup_fin_two_iff`,
  `Matrix.GeneralLinearGroup.nat_card_center_unitarySubgroup_fin_two`: the centre of the real
  orthogonal group `O(2)`, read as the unitary subgroup of `GL₂(ℝ)`, is `{1, -1}`, a group with two
  elements.
* `TauCeti.orthogonalRotation_zero`, `TauCeti.orthogonalRotation_add`,
  `TauCeti.orthogonalRotation_inv`: the rotations form a one-parameter subgroup of `O(2)`.
* `TauCeti.mul_orthogonalRotation_of_det_eq_neg_one`: a reflection conjugates each rotation to its
  inverse.
* `TauCeti.norm_orthogonalPhase`: the phase has absolute value one.
* `TauCeti.orthogonalPhase_mul`: `z(gh) = z(g) z(h) ^ (det g)`.
* `TauCeti.orthogonalComplexMatrix_eq_of_det_eq_one`: the complex matrix of a rotation.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] {A : Matrix (Fin 2) (Fin 2) R}

/-- The first column of an orthogonal `2 × 2` matrix is a unit vector. -/
theorem sq_add_sq_of_mem_orthogonalGroup_fin_two (hA : A ∈ orthogonalGroup (Fin 2) R) :
    A 0 0 ^ 2 + A 1 0 ^ 2 = 1 := by
  simpa [dotProduct, Fin.sum_univ_two, sq] using col_dotProduct_col_of_mem_orthogonalGroup hA 0 0

/-- The first column of a real orthogonal `2 × 2` matrix is a unit vector, as complex numbers. -/
theorem ofReal_sq_add_ofReal_sq_of_mem_orthogonalGroup_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ orthogonalGroup (Fin 2) ℝ) : (A 0 0 : ℂ) ^ 2 + (A 1 0 : ℂ) ^ 2 = 1 := by
  exact_mod_cast sq_add_sq_of_mem_orthogonalGroup_fin_two hA

/-- The two columns of an orthogonal `2 × 2` matrix are orthogonal. -/
theorem mul_add_mul_of_mem_orthogonalGroup_fin_two (hA : A ∈ orthogonalGroup (Fin 2) R) :
    A 0 0 * A 0 1 + A 1 0 * A 1 1 = 0 := by
  simpa [dotProduct, Fin.sum_univ_two] using col_dotProduct_col_of_mem_orthogonalGroup hA 0 1

/-- **Orthogonal similitudes of size two.** For `A = !![a, b; c, d]`, `Aᵀ A` is the scalar matrix
`u • 1` exactly when both columns have squared length `a² + c² = b² + d² = u` and are orthogonal,
`ab + cd = 0`. -/
theorem transpose_mul_self_eq_smul_one_iff_fin_two (u : R) :
    Aᵀ * A = u • 1 ↔ A 0 0 * A 0 0 + A 1 0 * A 1 0 = u ∧ A 0 0 * A 0 1 + A 1 0 * A 1 1 = 0 ∧
      A 0 1 * A 0 1 + A 1 1 * A 1 1 = u := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    Matrix.one_apply_ne one_ne_zero, smul_eq_mul, mul_one, mul_zero, mul_comm (A 0 1),
    mul_comm (A 1 1)]
  tauto

/-- The `(1, 1)` entry of an orthogonal `2 × 2` matrix of determinant `1` is its `(0, 0)` entry. -/
theorem apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one
    (hA : A ∈ orthogonalGroup (Fin 2) R) (hdet : A.det = 1) : A 1 1 = A 0 0 :=
  (mem_specialOrthogonalGroup_fin_two_iff.1 ((mem_specialOrthogonalGroup_iff).2 ⟨hA, hdet⟩)).1.symm

/-- The `(0, 1)` entry of an orthogonal `2 × 2` matrix of determinant `1` is minus its `(1, 0)`
entry. -/
theorem apply_zero_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one
    (hA : A ∈ orthogonalGroup (Fin 2) R) (hdet : A.det = 1) : A 0 1 = -A 1 0 :=
  (mem_specialOrthogonalGroup_fin_two_iff.1 ((mem_specialOrthogonalGroup_iff).2 ⟨hA, hdet⟩)).2.1

/-- The `(1, 1)` entry of an orthogonal `2 × 2` matrix of determinant `-1` is minus its `(0, 0)`
entry. -/
theorem apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_neg_one
    (hA : A ∈ orthogonalGroup (Fin 2) R) (hdet : A.det = -1) : A 1 1 = -A 0 0 := by
  have h₀ := sq_add_sq_of_mem_orthogonalGroup_fin_two hA
  have h₁ := mul_add_mul_of_mem_orthogonalGroup_fin_two hA
  rw [det_fin_two] at hdet
  linear_combination A 1 0 * h₁ + A 0 0 * hdet - A 1 1 * h₀

/-- The `(0, 1)` entry of an orthogonal `2 × 2` matrix of determinant `-1` is its `(1, 0)`
entry. -/
theorem apply_zero_one_of_mem_orthogonalGroup_fin_two_of_det_eq_neg_one
    (hA : A ∈ orthogonalGroup (Fin 2) R) (hdet : A.det = -1) : A 0 1 = A 1 0 := by
  have h₀ := sq_add_sq_of_mem_orthogonalGroup_fin_two hA
  have h₁ := mul_add_mul_of_mem_orthogonalGroup_fin_two hA
  rw [det_fin_two] at hdet
  linear_combination A 0 0 * h₁ - A 1 0 * hdet - A 0 1 * h₀

/-- An orthogonal `2 × 2` matrix of determinant `1` is a rotation `!![a, -b; b, a]`. -/
theorem eq_of_mem_orthogonalGroup_fin_two_of_det_eq_one (hA : A ∈ orthogonalGroup (Fin 2) R)
    (hdet : A.det = 1) : A = !![A 0 0, -A 1 0; A 1 0, A 0 0] :=
  (eta_fin_two A).trans (by
    rw [apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one hA hdet,
      apply_zero_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one hA hdet])

/-- An orthogonal `2 × 2` matrix of determinant `-1` is a reflection `!![a, b; b, -a]`. -/
theorem eq_of_mem_orthogonalGroup_fin_two_of_det_eq_neg_one (hA : A ∈ orthogonalGroup (Fin 2) R)
    (hdet : A.det = -1) : A = !![A 0 0, A 1 0; A 1 0, -A 0 0] :=
  (eta_fin_two A).trans (by
    rw [apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_neg_one hA hdet,
      apply_zero_one_of_mem_orthogonalGroup_fin_two_of_det_eq_neg_one hA hdet])

/-- **An orthogonal `2 × 2` matrix commuting with the quarter turn is a rotation**: if `A` commutes
with `TauCeti.JFin 1 R = !![0, -1; 1, 0]`, then `A = !![a, -b; b, a]`
(`TauCeti.commute_JFin_one_iff`), whose determinant `a ^ 2 + b ^ 2` is the squared length of its
first column, `1`. -/
theorem det_eq_one_of_mem_orthogonalGroup_of_commute_JFin_one
    (hA : A ∈ orthogonalGroup (Fin 2) R) (h : Commute A (TauCeti.JFin 1 R)) : A.det = 1 := by
  obtain ⟨h₀₁, h₀₀⟩ := TauCeti.commute_JFin_one_iff.1 h
  rw [det_fin_two, h₀₁, ← h₀₀]
  linear_combination sq_add_sq_of_mem_orthogonalGroup_fin_two hA

/-- **Only `±1` commute with the quarter turn and a reflection.** Over a commutative ring without
zero divisors in which `2 ≠ 0`, an orthogonal `2 × 2` matrix commuting with the quarter turn
`TauCeti.JFin 1 R = !![0, -1; 1, 0]` and with the reflection `diag(1, -1)` is `1` or `-1`: the
first makes it a rotation `!![a, -b; b, a]`, the second forces `b = 0`
(`TauCeti.commute_diagonal_cons_one_neg_one_iff`), and then `a ^ 2 = 1`. -/
theorem eq_one_or_eq_neg_one_of_commute_JFin_one_of_commute_orthogonalDiagonalReflection
    [NoZeroDivisors R] [NeZero (2 : R)] (hA : A ∈ orthogonalGroup (Fin 2) R)
    (hJ : Commute A (TauCeti.JFin 1 R))
    (hD : Commute A
      (TauCeti.orthogonalDiagonalReflection R (1 : Fin 2) : Matrix (Fin 2) (Fin 2) R)) :
    A = 1 ∨ A = -1 := by
  obtain ⟨h₀₁, h₀₀⟩ := TauCeti.commute_JFin_one_iff.1 hJ
  -- The reflection `diag(1, -1)` is the diagonal matrix `diag(1, -1, …, -1)` of size two.
  have hdiag : (TauCeti.orthogonalDiagonalReflection R (1 : Fin 2) : Matrix (Fin 2) (Fin 2) R) =
      diagonal (Fin.cons 1 fun _ ↦ -1) := by
    rw [TauCeti.coe_orthogonalDiagonalReflection]
    congr 1
    ext i
    fin_cases i <;> simp
  have hb : A 1 0 = 0 :=
    ((TauCeti.commute_diagonal_cons_one_neg_one_iff (IsRegular.of_ne_zero two_ne_zero)).1
      (hdiag ▸ hD)).1 0
  have hc : A 0 1 = 0 := by rw [h₀₁, hb, neg_zero]
  have hsq : A 0 0 ^ 2 = 1 := by simpa [hb] using sq_add_sq_of_mem_orthogonalGroup_fin_two hA
  refine (sq_eq_one_iff.1 hsq).imp (fun ha ↦ ?_) fun ha ↦ ?_ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, ← h₀₀]

end Matrix

namespace Matrix.GeneralLinearGroup

/-- **The centre of `O(2)` is `{1, -1}`**: a central element of the unitary subgroup of `GL₂(ℝ)`
commutes with the quarter turn `TauCeti.JFin 1 ℝ` and with the reflection `diag(1, -1)`
(`Matrix.eq_one_or_eq_neg_one_of_commute_JFin_one_of_commute_orthogonalDiagonalReflection`). -/
theorem mem_center_unitarySubgroup_fin_two_iff {g : unitarySubgroup (GL (Fin 2) ℝ)} :
    g ∈ Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ)) ↔
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun h ↦ ?_, fun hg k ↦
    (Submonoid.commute_coe_coe.1 (Commute.units_val_iff.1 ?_)).eq⟩
  · -- `g` commutes with the element of `O(2)` of each orthogonal matrix `A`.
    have hA (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A ∈ orthogonalGroup (Fin 2) ℝ) :
        Commute ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) A := by
      simpa using Commute.units_val_iff.2
        (Submonoid.commute_coe_coe.2 (h (unitarySubgroupUnitsEquiv.symm ⟨A, hA⟩)).symm)
    exact eq_one_or_eq_neg_one_of_commute_JFin_one_of_commute_orthogonalDiagonalReflection
      (mem_unitarySubgroup_iff_mem_orthogonalGroup.1 g.property)
      (hA _ (TauCeti.JFin_mem_orthogonalGroup 1 ℝ))
      (hA _ (TauCeti.orthogonalDiagonalReflection ℝ (1 : Fin 2)).property)
  · rcases hg with hg | hg <;> rw [hg]
    · exact Commute.one_right _
    · exact (Commute.one_right _).neg_right

/-- **The centre of `O(2)` has two elements**, `1` and `-1`. -/
theorem nat_card_center_unitarySubgroup_fin_two :
    Nat.card (Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ))) = 2 := by
  have hneg : (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp
  let m : Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ)) :=
    ⟨unitarySubgroupUnitsEquiv.symm ⟨-1, hneg⟩,
      mem_center_unitarySubgroup_fin_two_iff.2 (Or.inr (by simp))⟩
  refine Nat.card_eq_two_iff.2 ⟨1, m, fun h ↦ ?_, Set.eq_univ_of_forall fun c ↦ ?_⟩
  · have h' := congrArg (fun c : Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ)) ↦
      (((c : unitarySubgroup (GL (Fin 2) ℝ)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    norm_num [m] at h'
  · rcases mem_center_unitarySubgroup_fin_two_iff.1 c.property with hc | hc
    · exact Or.inl (Subtype.ext (Subtype.ext (Units.ext hc)))
    · exact Or.inr (Set.mem_singleton_iff.2 (Subtype.ext (Subtype.ext (Units.ext hc))))

/-- The centre of `O(2)` is finite. In any Hausdorff group topology it is therefore discrete, as
the Lie group `O(2)` requires of its centre. -/
instance finite_center_unitarySubgroup_fin_two :
    Finite (Subgroup.center (unitarySubgroup (GL (Fin 2) ℝ))) :=
  Nat.finite_of_card_ne_zero (by rw [nat_card_center_unitarySubgroup_fin_two]; norm_num)

end Matrix.GeneralLinearGroup

noncomputable section

open Complex Matrix

namespace TauCeti

/-- The **phase** `z(g) = g₀₀ - i g₁₀` of `g ∈ O(2)`: a rotation `!![a, -b; b, a]` has phase
`a - i b`, so the rotation `r_θ = exp(θJ)` has phase `e^{iθ}`; a reflection `r_θ A` has the phase
of `r_θ`. -/
def orthogonalPhase (g : orthogonalGroup (Fin 2) ℝ) : ℂ :=
  ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) - I * ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ)

/-- The phase in matrix entries. -/
theorem orthogonalPhase_def (g : orthogonalGroup (Fin 2) ℝ) :
    orthogonalPhase g =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) - I * ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) :=
  (rfl)

/-- The complex matrix of a rotation `g ∈ O(2)`, `det g = 1`, is `!![a, -b; b, a]`. -/
theorem orthogonalComplexMatrix_eq_of_det_eq_one {g : orthogonalGroup (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) :
    (orthogonalComplexMatrix g : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ), -((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ);
        ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ), ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [apply_zero_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one g.property hg,
      apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one g.property hg]

/-- The phase of the identity is `1`. -/
@[simp]
theorem orthogonalPhase_one : orthogonalPhase 1 = 1 := by
  simp [orthogonalPhase_def]

/-- The phase of `-1` is `-1`. -/
@[simp]
theorem orthogonalPhase_neg_one : orthogonalPhase (-1) = -1 := by
  simp [orthogonalPhase_def, Unitary.coe_neg]

/-- The complex conjugate of the phase is `g₀₀ + i g₁₀`. -/
theorem conj_orthogonalPhase (g : orthogonalGroup (Fin 2) ℝ) :
    starRingEnd ℂ (orthogonalPhase g) =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) + I * ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) := by
  simp [orthogonalPhase_def]

/-- The phase has absolute value one: its product with its complex conjugate is `1`. -/
theorem orthogonalPhase_mul_conj (g : orthogonalGroup (Fin 2) ℝ) :
    orthogonalPhase g * starRingEnd ℂ (orthogonalPhase g) = 1 := by
  have h := ofReal_sq_add_ofReal_sq_of_mem_orthogonalGroup_fin_two g.property
  rw [conj_orthogonalPhase, orthogonalPhase_def]
  linear_combination h - ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) ^ 2 * I_sq

/-- The phase has absolute value one. -/
@[simp]
theorem norm_orthogonalPhase (g : orthogonalGroup (Fin 2) ℝ) : ‖orthogonalPhase g‖ = 1 := by
  have h := congrArg (fun w : ℂ ↦ ‖w‖) (orthogonalPhase_mul_conj g)
  simp only [norm_mul, Complex.norm_conj, norm_one] at h
  nlinarith [norm_nonneg (orthogonalPhase g)]

/-- The phase is nonzero. -/
theorem orthogonalPhase_ne_zero (g : orthogonalGroup (Fin 2) ℝ) : orthogonalPhase g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (orthogonalPhase_mul_conj g)

/-- The inverse of the phase is `g₀₀ + i g₁₀`. -/
theorem inv_orthogonalPhase (g : orthogonalGroup (Fin 2) ℝ) :
    (orthogonalPhase g)⁻¹ =
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) + I * ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) := by
  rw [← conj_orthogonalPhase]
  exact inv_eq_of_mul_eq_one_right (orthogonalPhase_mul_conj g)

/-- The **sign** `det g = ±1` of `g ∈ O(2)`, as an integer: `1` for a rotation, `-1` for a
reflection. -/
def orthogonalSign (g : orthogonalGroup (Fin 2) ℝ) : ℤ :=
  if (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 then 1 else -1

/-- The sign of a rotation is `1`. -/
theorem orthogonalSign_of_det_eq_one {g : orthogonalGroup (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) : orthogonalSign g = 1 := by
  simp [orthogonalSign, hg]

/-- The sign of a reflection is `-1`. -/
theorem orthogonalSign_of_det_eq_neg_one {g : orthogonalGroup (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = -1) : orthogonalSign g = -1 := by
  norm_num [orthogonalSign, hg]

/-- The sign is `1` or `-1`. -/
theorem orthogonalSign_eq_one_or_neg_one (g : orthogonalGroup (Fin 2) ℝ) :
    orthogonalSign g = 1 ∨ orthogonalSign g = -1 := by
  unfold orthogonalSign
  split_ifs <;> simp

/-- The sign is the determinant. -/
theorem orthogonalSign_eq_det (g : orthogonalGroup (Fin 2) ℝ) :
    (orthogonalSign g : ℝ) = (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with hg | hg
  · rw [orthogonalSign_of_det_eq_one hg, hg, Int.cast_one]
  · rw [orthogonalSign_of_det_eq_neg_one hg, hg, Int.cast_neg, Int.cast_one]

/-- The sign squares to `1`. -/
theorem orthogonalSign_mul_self (g : orthogonalGroup (Fin 2) ℝ) :
    orthogonalSign g * orthogonalSign g = 1 := by
  unfold orthogonalSign
  split_ifs <;> norm_num

/-- Multiplying twice by the sign is the identity. -/
@[simp]
theorem orthogonalSign_mul_orthogonalSign_mul (g : orthogonalGroup (Fin 2) ℝ) (x : ℤ) :
    orthogonalSign g * (orthogonalSign g * x) = x := by
  rw [← mul_assoc, orthogonalSign_mul_self, one_mul]

/-- The sign is multiplicative. -/
theorem orthogonalSign_mul (g h : orthogonalGroup (Fin 2) ℝ) :
    orthogonalSign (g * h) = orthogonalSign g * orthogonalSign h := by
  have : ((orthogonalSign (g * h) : ℤ) : ℝ) = ((orthogonalSign g * orthogonalSign h : ℤ) : ℝ) := by
    rw [Int.cast_mul, orthogonalSign_eq_det, orthogonalSign_eq_det, orthogonalSign_eq_det,
      Submonoid.coe_mul, det_mul]
  exact_mod_cast this

/-- The sign of the identity is `1`. -/
@[simp]
theorem orthogonalSign_one : orthogonalSign 1 = 1 :=
  orthogonalSign_of_det_eq_one (by simp)

/-- The sign of `-1`, the rotation by `π`, is `1`. -/
@[simp]
theorem orthogonalSign_neg_one : orthogonalSign (-1) = 1 :=
  orthogonalSign_of_det_eq_one (by simp [Unitary.coe_neg, det_neg])

/-- The sign `g ↦ det g = ±1` of `O(2)`, as a homomorphism to `ℤˣ`. -/
def orthogonalSignHom : orthogonalGroup (Fin 2) ℝ →* ℤˣ where
  toFun g := ⟨orthogonalSign g, orthogonalSign g, orthogonalSign_mul_self g,
    orthogonalSign_mul_self g⟩
  map_one' := Units.ext orthogonalSign_one
  map_mul' g h := Units.ext (orthogonalSign_mul g h)

/-- The value of `TauCeti.orthogonalSignHom` is the sign. -/
@[simp]
theorem coe_orthogonalSignHom (g : orthogonalGroup (Fin 2) ℝ) :
    (orthogonalSignHom g : ℤ) = orthogonalSign g :=
  (rfl)

/-- The character `g ↦ (det g) ^ δ` of `O(2)`, with values `±1` in `ℂˣ`: trivial for `δ = 0`, the
determinant for `δ = 1`. -/
def orthogonalSignChar (δ : ZMod 2) : orthogonalGroup (Fin 2) ℝ →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)).comp orthogonalSignHom ^ δ.val

/-- The value of `TauCeti.orthogonalSignChar δ` at `g` is `(det g) ^ δ`. -/
@[simp]
theorem coe_orthogonalSignChar_apply (δ : ZMod 2) (g : orthogonalGroup (Fin 2) ℝ) :
    (orthogonalSignChar δ g : ℂ) = (orthogonalSign g : ℂ) ^ δ.val := by
  simp [orthogonalSignChar]

/-- The reflection `A = diag(1, -1)` has phase `1`. -/
@[simp]
theorem orthogonalPhase_orthogonalDiagonalReflection :
    orthogonalPhase (orthogonalDiagonalReflection ℝ 1) = 1 := by
  simp [orthogonalPhase_def]

/-- The reflection `A = diag(1, -1)` has sign `-1`. -/
@[simp]
theorem orthogonalSign_orthogonalDiagonalReflection :
    orthogonalSign (orthogonalDiagonalReflection ℝ 1) = -1 :=
  orthogonalSign_of_det_eq_neg_one (det_orthogonalDiagonalReflection ℝ 1)

/-- The **rotation** `r_θ = exp(θJ) = !![cos θ, sin θ; -sin θ, cos θ]` in `O(2)`, with
`J = !![0, 1; -1, 0]`: the matrix of `Matrix.SpecialLinearGroup.rotation θ`. -/
def orthogonalRotation (θ : ℝ) : orthogonalGroup (Fin 2) ℝ :=
  ⟨(SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ), by
    rw [mem_orthogonalGroup_iff]
    have h := Real.cos_sq_add_sin_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith⟩

/-- The matrix of the rotation `r_θ`. -/
@[simp]
theorem coe_orthogonalRotation (θ : ℝ) :
    (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] :=
  SpecialLinearGroup.coe_rotation θ

/-- The rotation `r_θ` has determinant `1`. -/
theorem det_orthogonalRotation (θ : ℝ) :
    (orthogonalRotation θ : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
  (SpecialLinearGroup.rotation θ).det_coe

/-- The rotation `r_θ` has sign `1`. -/
@[simp]
theorem orthogonalSign_orthogonalRotation (θ : ℝ) : orthogonalSign (orthogonalRotation θ) = 1 :=
  orthogonalSign_of_det_eq_one (det_orthogonalRotation θ)

/-- The rotation `r_θ` has phase `e^{iθ}`. -/
@[simp]
theorem orthogonalPhase_orthogonalRotation (θ : ℝ) :
    orthogonalPhase (orthogonalRotation θ) = exp (θ * I) := by
  simp [orthogonalPhase_def, exp_mul_I, mul_comm I]

/-- The rotation by the angle `0` is the identity. -/
@[simp]
theorem orthogonalRotation_zero : orthogonalRotation 0 = 1 :=
  Subtype.ext congr(($(SpecialLinearGroup.rotation_zero) : Matrix (Fin 2) (Fin 2) ℝ))

-- Not `@[simp]`: the family form `orthogonalRotation θ` is the simp normal form, as for
-- `Matrix.SpecialLinearGroup.rotation_add`.
/-- The rotations form a one-parameter subgroup: `r_{θ + φ} = r_θ r_φ`. -/
theorem orthogonalRotation_add (θ φ : ℝ) :
    orthogonalRotation (θ + φ) = orthogonalRotation θ * orthogonalRotation φ :=
  Subtype.ext congr(($(SpecialLinearGroup.rotation_add θ φ) : Matrix (Fin 2) (Fin 2) ℝ))

/-- The inverse of `r_θ` is `r_{-θ}`. -/
@[simp]
theorem orthogonalRotation_inv (θ : ℝ) : (orthogonalRotation θ)⁻¹ = orthogonalRotation (-θ) :=
  inv_eq_of_mul_eq_one_right (by rw [← orthogonalRotation_add, add_neg_cancel,
    orthogonalRotation_zero])

/-- **An orthogonal matrix of determinant `-1` conjugates each rotation to its inverse**:
`g r_θ = r_{-θ} g` for a reflection `g ∈ O(2)`. -/
theorem mul_orthogonalRotation_of_det_eq_neg_one {g : orthogonalGroup (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = -1) (θ : ℝ) :
    g * orthogonalRotation θ = orthogonalRotation (-θ) * g := by
  refine Subtype.ext ?_
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_orthogonalRotation, coe_orthogonalRotation,
    eq_of_mem_orthogonalGroup_fin_two_of_det_eq_neg_one g.property hg, Real.cos_neg, Real.sin_neg,
    mul_fin_two, mul_fin_two]
  congr 1
  ring_nf

/-- **The phase of a product**: `z(gh) = z(g) z(h) ^ (det g)`. Composing with a reflection
conjugates the phase of the second factor. -/
theorem orthogonalPhase_mul (g h : orthogonalGroup (Fin 2) ℝ) :
    orthogonalPhase (g * h) = orthogonalPhase g * orthogonalPhase h ^ orthogonalSign g := by
  have hgh : ∀ i, ((g * h : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i 0 =
      (g : Matrix (Fin 2) (Fin 2) ℝ) i 0 * (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        (g : Matrix (Fin 2) (Fin 2) ℝ) i 1 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := fun i ↦ by
    simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with hg | hg
  · rw [orthogonalSign_of_det_eq_one hg, zpow_one, orthogonalPhase_def, orthogonalPhase_def,
      orthogonalPhase_def, hgh, hgh,
      apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one g.property hg,
      apply_zero_one_of_mem_orthogonalGroup_fin_two_of_det_eq_one g.property hg]
    push_cast
    linear_combination -((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 :
      ℂ) * I_sq
  · rw [orthogonalSign_of_det_eq_neg_one hg, _root_.zpow_neg_one, inv_orthogonalPhase,
      orthogonalPhase_def, orthogonalPhase_def, hgh, hgh,
      apply_one_one_of_mem_orthogonalGroup_fin_two_of_det_eq_neg_one g.property hg,
      apply_zero_one_of_mem_orthogonalGroup_fin_two_of_det_eq_neg_one g.property hg]
    push_cast
    linear_combination ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 :
      ℂ) * I_sq

end TauCeti
