/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Analysis.Matrix.UnitaryGroup.FinTwo
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.DeformationRetraction
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Quaternion.ComplexMatrix
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# The Gram–Schmidt deformation of `SL(2, ℂ)` onto `SU(2)`

For `A = !![a, b; c, d] ∈ SL(2, ℂ)` put `N = |b| ^ 2 + |d| ^ 2` and `r = √N`. The unit vectors
`u₂ = (b, d) / r` and `u₁ = (conj d, -conj b) / r` are the columns of a matrix of `SU(2)`, and `A`
has first column `u₁ / r + κ u₂`, with `κ = (a conj b + c conj d) / r`, and second column `r u₂`:
this is the Gram–Schmidt orthonormalization of the columns of `A`, started from the second. The
deformation shrinks the second column to `λ r u₂` with `λ = r ^ (-t)`, keeps the determinant one,
and scales the component of the first column along `u₂` to `(1 - t) λ³ κ`
(`Matrix.SpecialLinearGroup.jetNormalizationHomotopy`). So at time `t` the second column has
squared norm `N ^ (1 - t)` and the inner product of the two columns is multiplied by
`(1 - t) N ^ (-2 t)`. The deformation ends at the unitary matrix `(u₁, u₂)`
(`Matrix.SpecialLinearGroup.jetNormalizationRetraction`) and fixes `SU(2)` pointwise.

The deformation commutes with `A ↦ -A`, so it descends to a strong deformation retraction of
`PSL(2, ℂ)` onto `PSU(2)` (`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy`), by
`Matrix.ProjectiveSpecialLinearGroup.descendHomotopyRel`.

Acting on the Riemann sphere, the class of `A` sends `0` to `b / d`, the line spanned by the second
column, and the deformation keeps that line. It is the jet normalization of Möbius transformations:
it normalizes the derivative at `0` and contracts the covariant second derivative linearly, as
shown in `TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Normalization`. This differs from
the polar deformation `Matrix.ProjectiveSpecialLinearGroup.polarHomotopy`, which ends at the
unitary factor of the polar decomposition and does not keep the line of the second column.

## Main definitions

* `Matrix.SpecialLinearGroup.jetNormalizationRetraction`: the retraction `SL(2, ℂ) → SU(2)` onto
  the Gram–Schmidt unitary factor of the columns, taken from the second.
* `Matrix.SpecialLinearGroup.jetNormalizationHomotopy`: the strong deformation retraction of
  `SL(2, ℂ)` onto `SU(2)` normalizing the second column and contracting the first.
* `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationRetraction`,
  `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy`: the same for `PSL(2, ℂ)` and
  `PSU(2)`.

## Main results

* `Matrix.SpecialLinearGroup.coe_jetNormalizationHomotopy_apply`: the deformation at time `t` in
  matrix entries.
* `Matrix.SpecialLinearGroup.sqrt_sq_norm_add_sq_norm_rpow_pos_fin_two`: the factor `λ` by which
  the deformation multiplies the second column is positive.
* `Matrix.SpecialLinearGroup.sq_norm_add_sq_norm_jetNormalizationHomotopy` and
  `Matrix.SpecialLinearGroup.mul_conj_add_mul_conj_jetNormalizationHomotopy`: the squared norm of
  the second column and the inner product of the columns at time `t`.
* `Matrix.SpecialLinearGroup.jetNormalizationRetraction_toSL`,
  `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationRetraction_coe`: the retractions fix
  `SU(2)` and `PSU(2)`.
* `Matrix.SpecialLinearGroup.jetNormalizationHomotopy_mul_toSL`: the deformation commutes with
  right multiplication by the diagonal matrices of `SU(2)`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, §VI.4, for the Iwasawa decomposition `G = K A N`, of which the
  construction is the case `SL(2, ℂ)` with the lower triangular Borel subgroup.
-/

public section

open ComplexConjugate Matrix Matrix.specialUnitaryGroup Set unitInterval

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-! ### The deformation of `SL(2, ℂ)` -/

variable (t : I) (A : SL(2, ℂ))

/-- The power `√N ^ x` of the norm `√N = √(|b| ^ 2 + |d| ^ 2)` of the second column of
`!![a, b; c, d] ∈ SL(2, ℂ)` is positive; for `x = -t` it is the factor `λ` by which the jet
normalization multiplies the second column at time `t`. -/
theorem sqrt_sq_norm_add_sq_norm_rpow_pos_fin_two (x : ℝ) :
    0 < √(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ x :=
  Real.rpow_pos_of_pos (Real.sqrt_pos.2 (sq_norm_add_sq_norm_pos_fin_two A)) _

/-- The squared norm `N = |b| ^ 2 + |d| ^ 2` of the second column of `!![a, b; c, d]`. -/
private noncomputable def colNormSq : ℝ :=
  ‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2

/-- The scale `λ = N ^ (-t / 2)` of the second column at time `t`. -/
private noncomputable def colScale : ℝ :=
  √(colNormSq A) ^ (-(t : ℝ))

/-- The inner product `a conj b + c conj d` of the first column of `!![a, b; c, d]` with the
second. -/
private def colInner : ℂ :=
  A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1)

/-- The coefficient `(1 - t) λ³ (a conj b + c conj d) / N` of `(b, d)` in the first column at
time `t`. -/
private noncomputable def colShear : ℂ :=
  (1 - t : ℝ) * (colScale t A : ℂ) ^ 3 * colInner A / (colNormSq A : ℂ)

/-- The matrix of the deformation at time `t`: its second column is `λ (b, d)` and its first column
is `(λ N)⁻¹ (conj d, -conj b) + μ (b, d)`, where `μ` is `Matrix.SpecialLinearGroup.colShear`. -/
private noncomputable def normalizationMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((colScale t A * colNormSq A)⁻¹ : ℝ) * conj (A 1 1) + colShear t A * A 0 1,
      (colScale t A : ℂ) * A 0 1;
    -(((colScale t A * colNormSq A)⁻¹ : ℝ) * conj (A 0 1)) + colShear t A * A 1 1,
      (colScale t A : ℂ) * A 1 1]

private theorem colNormSq_pos : 0 < colNormSq A :=
  sq_norm_add_sq_norm_pos_fin_two A

private theorem colScale_pos : 0 < colScale t A :=
  sqrt_sq_norm_add_sq_norm_rpow_pos_fin_two A _

private theorem ofReal_colNormSq :
    (colNormSq A : ℂ) = A 0 1 * conj (A 0 1) + A 1 1 * conj (A 1 1) :=
  Complex.ofReal_sq_norm_add_sq_norm _ _

private theorem det_normalizationMatrix : (normalizationMatrix t A).det = 1 := by
  have hl : (colScale t A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (colScale_pos t A).ne'
  have hN : (colNormSq A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (colNormSq_pos A).ne'
  rw [normalizationMatrix, det_fin_two_of, Complex.ofReal_inv, Complex.ofReal_mul]
  field_simp
  rw [ofReal_colNormSq]
  ring

/-- The deformation at time `t`, as a matrix of `SL(2, ℂ)`. -/
private noncomputable def normalization : SL(2, ℂ) :=
  ⟨normalizationMatrix t A, det_normalizationMatrix t A⟩

private theorem continuous_colNormSq : Continuous (colNormSq (A := ·)) := by
  unfold colNormSq
  fun_prop

private theorem continuous_colScale :
    Continuous fun p : I × SL(2, ℂ) ↦ colScale p.1 p.2 := by
  refine ((continuous_colNormSq.comp continuous_snd).sqrt).rpow
    (continuous_subtypeVal.comp continuous_fst).neg fun p ↦ Or.inl ?_
  exact (Real.sqrt_pos.2 (colNormSq_pos p.2)).ne'

private theorem continuous_normalization :
    Continuous fun p : I × SL(2, ℂ) ↦ normalization p.1 p.2 := by
  have hN := continuous_colNormSq.comp (continuous_snd (X := I) (Y := SL(2, ℂ)))
  have hl := continuous_colScale
  have hlN : Continuous fun p : I × SL(2, ℂ) ↦ ((colScale p.1 p.2 * colNormSq p.2)⁻¹ : ℝ) :=
    (hl.mul hN).inv₀ fun p ↦ (mul_pos (colScale_pos _ _) (colNormSq_pos _)).ne'
  have hmu : Continuous fun p : I × SL(2, ℂ) ↦ colShear p.1 p.2 := by
    unfold colShear colInner
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp hN)
      fun p ↦ Complex.ofReal_ne_zero.2 (colNormSq_pos _).ne'
    fun_prop
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  fin_cases i <;> fin_cases j <;> simp only [normalizationMatrix, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta,
    Fin.mk_one, Fin.isValue] <;> fun_prop

/-- At time `0` the deformation is the identity. -/
private theorem normalization_zero : normalization 0 A = A := by
  have hN : (colNormSq A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (colNormSq_pos A).ne'
  have hl : colScale 0 A = 1 := by simp [colScale]
  have hdet := fin_two_mul_sub_mul_eq_one A
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [normalization, normalizationMatrix, colShear, colInner, hl, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Icc.coe_zero, sub_zero, one_mul, Complex.ofReal_one, one_pow, mul_one,
      Complex.ofReal_inv]
  · field_simp
    rw [ofReal_colNormSq]
    linear_combination -conj (A 1 1) * hdet
  · field_simp
    rw [ofReal_colNormSq]
    linear_combination conj (A 0 1) * hdet

/-- The matrix `r⁻¹ !![conj d, b; -conj b, d]`, `r = √N`, at the end of the deformation. -/
private noncomputable def retractionMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  (√(colNormSq A) : ℂ)⁻¹ • !![conj (A 1 1), A 0 1; -conj (A 0 1), A 1 1]

/-- The matrix `r⁻¹ !![conj d, b; -conj b, d]` is the matrix of the quaternion with first column
`r⁻¹ (conj d, -conj b)`, a unit vector, so it is special unitary. -/
private theorem retractionMatrix_mem_specialUnitaryGroup :
    retractionMatrix A ∈ specialUnitaryGroup (Fin 2) ℂ := by
  set z : Fin 2 → ℂ := (√(colNormSq A) : ℂ)⁻¹ • ![conj (A 1 1), -conj (A 0 1)]
  have hr := Real.sqrt_pos.2 (colNormSq_pos A)
  have hz : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 := by
    simp only [z, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hr.le, norm_neg, Complex.norm_conj, mul_pow,
      inv_pow, Real.sq_sqrt (colNormSq_pos A).le]
    rw [← mul_add, add_comm]
    exact inv_mul_cancel₀ (colNormSq_pos A).ne'
  have h : retractionMatrix A = Quaternion.toComplexMatrix (Quaternion.ofFirstColumn z) := by
    rw [Quaternion.toComplexMatrix_ofFirstColumn, retractionMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [z, Complex.conj_ofReal]
  exact h ▸ Quaternion.mem_specialUnitaryGroup_toComplexMatrix
    ((Quaternion.ofFirstColumn_mem_unitary_iff z).2 hz)

/-- At time `1` the deformation is the matrix `r⁻¹ !![conj d, b; -conj b, d]`. -/
private theorem normalization_one :
    (normalization 1 A : Matrix (Fin 2) (Fin 2) ℂ) = retractionMatrix A := by
  have hr := Real.sqrt_pos.2 (colNormSq_pos A)
  have hl : colScale 1 A = (√(colNormSq A))⁻¹ := by simp [colScale, Real.rpow_neg_one]
  have hrr : √(colNormSq A) ^ 2 = colNormSq A := Real.sq_sqrt (colNormSq_pos A).le
  have hlN : ((√(colNormSq A))⁻¹ * colNormSq A)⁻¹ = (√(colNormSq A))⁻¹ := by
    calc ((√(colNormSq A))⁻¹ * colNormSq A)⁻¹ = ((√(colNormSq A))⁻¹ * √(colNormSq A) ^ 2)⁻¹ := by
          rw [hrr]
      _ = (√(colNormSq A))⁻¹ := by field_simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [normalization, normalizationMatrix, retractionMatrix, colShear, hlN, hl, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul, Icc.coe_one, sub_self,
      Complex.ofReal_zero, zero_mul, zero_div, add_zero, Complex.ofReal_inv, mul_neg]

/-- **The jet normalization retraction** `SL(2, ℂ) → SU(2)`: the matrix `!![a, b; c, d]` goes to
`r⁻¹ !![conj d, b; -conj b, d]`, `r = √(|b| ^ 2 + |d| ^ 2)`, the unitary matrix whose second
column is the unit vector along `(b, d)`. -/
noncomputable def jetNormalizationRetraction : C(SL(2, ℂ), specialUnitaryGroup (Fin 2) ℂ) where
  toFun A := ⟨retractionMatrix A, retractionMatrix_mem_specialUnitaryGroup A⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h := (Units.continuous_val.comp (continuous_toGL.comp
      ((continuous_normalization).comp (Continuous.prodMk_right (1 : I)))))
    convert h using 1
    funext A
    simp only [Function.comp_apply, coe_GL_coe_matrix, normalization_one]

/-- The jet normalization retraction sends `!![a, b; c, d]` to `r⁻¹ !![conj d, b; -conj b, d]`,
`r = √(|b| ^ 2 + |d| ^ 2)`. -/
theorem coe_jetNormalizationRetraction_apply :
    (jetNormalizationRetraction A : Matrix (Fin 2) (Fin 2) ℂ) =
      (√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) : ℂ)⁻¹ • !![conj (A 1 1), A 0 1; -conj (A 0 1), A 1 1] :=
  (rfl)

/-- On `SU(2)` the deformation is constant. -/
private theorem normalization_toSL (k : specialUnitaryGroup (Fin 2) ℂ) :
    normalization t (toSL k) = toSL k := by
  have hU : ((toSL k : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := by
    rw [coe_toSL]
    exact specialUnitaryGroup_le_unitaryGroup k.property
  obtain ⟨hN, hκ⟩ := (coe_mem_unitaryGroup_iff_fin_two (A := toSL k)).1 hU
  obtain ⟨ha, hc⟩ := eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two hN hκ
  have hN' : colNormSq (toSL k) = 1 := hN
  have hl : colScale t (toSL k) = 1 := by simp [colScale, hN']
  have hκ' : colInner (toSL k) = 0 := hκ
  have hmu : colShear t (toSL k) = 0 := by simp [colShear, hκ']
  refine Subtype.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalization, normalizationMatrix, hl, hmu, hN', ha, hc]

/-- The deformation commutes with `A ↦ -A`. -/
private theorem normalization_neg : normalization t (-A) = -normalization t A := by
  have hN : colNormSq (-A) = colNormSq A := by simp [colNormSq]
  have hl : colScale t (-A) = colScale t A := by simp [colScale, hN]
  have hmu : colShear t (-A) = colShear t A := by simp [colShear, colInner, hl, hN]
  refine Subtype.ext ?_
  rw [coe_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [normalization, normalizationMatrix, hl, hmu, hN, coe_neg, Matrix.neg_apply, of_apply,
      cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, map_neg, mul_neg, neg_add]

/-- **`SL(2, ℂ)` deformation retracts onto `SU(2)` by jet normalization.** The homotopy
`A ↦ (λ⁻¹ N⁻¹ (conj d, -conj b) + μ (b, d), λ (b, d))`, with `N = |b| ^ 2 + |d| ^ 2`,
`λ = N ^ (-t / 2)` and `μ = (1 - t) λ³ (a conj b + c conj d) / N`, runs from the identity to the
jet normalization retraction followed by the inclusion `SU(2) → SL(2, ℂ)`, and fixes `SU(2)`
throughout. It keeps the line of the second column and determinant one. -/
noncomputable def jetNormalizationHomotopy :
    (ContinuousMap.id SL(2, ℂ)).HomotopyRel
      ((⟨toSL, continuous_toSL⟩ : C(specialUnitaryGroup (Fin 2) ℂ, SL(2, ℂ))).comp
        jetNormalizationRetraction)
      (Set.range toSL) where
  toFun p := normalization p.1 p.2
  continuous_toFun := continuous_normalization
  map_zero_left A := normalization_zero A
  map_one_left A :=
    Subtype.ext ((normalization_one A).trans (coe_toSL (jetNormalizationRetraction A)).symm)
  prop' t := by
    rintro _ ⟨k, rfl⟩
    exact normalization_toSL t k

/-- **The jet normalization in matrix entries.** At time `t` the matrix `!![a, b; c, d]` becomes
`!![(λ N)⁻¹ conj d + μ b, λ b; -(λ N)⁻¹ conj b + μ d, λ d]`, where `N = |b| ^ 2 + |d| ^ 2`,
`λ = √N ^ (-t)` and `μ = (1 - t) λ³ (a conj b + c conj d) / N`. -/
theorem coe_jetNormalizationHomotopy_apply :
    (jetNormalizationHomotopy (t, A) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) * (‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2))⁻¹ : ℝ) *
            conj (A 1 1) +
          (1 - t : ℝ) * ((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) ^ 3 *
            (A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1)) /
            ((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 : ℝ) : ℂ) * A 0 1,
        ((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) * A 0 1;
        -(((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) * (‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2))⁻¹ : ℝ) *
            conj (A 0 1)) +
          (1 - t : ℝ) * ((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) ^ 3 *
            (A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1)) /
            ((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 : ℝ) : ℂ) * A 1 1,
        ((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) * A 1 1] :=
  (rfl)

/-- At time `t` the jet normalization multiplies the second column `(b, d)` by
`λ = √(|b| ^ 2 + |d| ^ 2) ^ (-t)`; this is its upper entry. -/
@[simp]
theorem jetNormalizationHomotopy_apply_zero_one :
    jetNormalizationHomotopy (t, A) 0 1 =
      ((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) * A 0 1 :=
  (rfl)

/-- At time `t` the jet normalization multiplies the second column `(b, d)` by
`λ = √(|b| ^ 2 + |d| ^ 2) ^ (-t)`; this is its lower entry. -/
@[simp]
theorem jetNormalizationHomotopy_apply_one_one :
    jetNormalizationHomotopy (t, A) 1 1 =
      ((√(‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) * A 1 1 :=
  (rfl)

/-- At time `t` the square of the lower entry `d` of the second column becomes
`(|b| ^ 2 + |d| ^ 2) ^ (-t) d ^ 2`. -/
theorem jetNormalizationHomotopy_apply_one_one_sq :
    jetNormalizationHomotopy (t, A) 1 1 ^ 2 =
      (((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) : ℝ) : ℂ) * A 1 1 ^ 2 := by
  rw [jetNormalizationHomotopy_apply_one_one, mul_pow, ← Complex.ofReal_pow,
    Real.sqrt_rpow_sq (sq_norm_add_sq_norm_pos_fin_two A).le]

/-- The jet normalization commutes with `A ↦ -A`. -/
@[simp]
theorem jetNormalizationHomotopy_neg :
    jetNormalizationHomotopy (t, -A) = -jetNormalizationHomotopy (t, A) :=
  normalization_neg t A

/-- **The jet normalization rescales the second column.** At time `t` the squared norm
`N = |b| ^ 2 + |d| ^ 2` of the second column becomes `N ^ (1 - t)`. -/
theorem sq_norm_add_sq_norm_jetNormalizationHomotopy :
    ‖jetNormalizationHomotopy (t, A) 0 1‖ ^ 2 + ‖jetNormalizationHomotopy (t, A) 1 1‖ ^ 2 =
      (‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (1 - (t : ℝ)) := by
  have hN := sq_norm_add_sq_norm_pos_fin_two A
  rw [jetNormalizationHomotopy_apply_zero_one, jetNormalizationHomotopy_apply_one_one, norm_mul,
    norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_sq_norm_add_sq_norm_rpow_pos_fin_two A _).le, mul_pow, mul_pow,
    ← mul_add, Real.sqrt_rpow_sq hN.le, sub_eq_neg_add, Real.rpow_add_one hN.ne']

/-- The deformation at time `t` is the matrix `Matrix.SpecialLinearGroup.normalizationMatrix`. -/
private theorem coe_jetNormalizationHomotopy_eq_normalizationMatrix :
    (jetNormalizationHomotopy (t, A) : Matrix (Fin 2) (Fin 2) ℂ) = normalizationMatrix t A :=
  (rfl)

/-- **The jet normalization contracts the inner product of the columns.** At time `t` the inner
product `a conj b + c conj d` of the two columns is multiplied by `(1 - t) (N ^ (-t)) ^ 2`, where
`N = |b| ^ 2 + |d| ^ 2`. -/
theorem mul_conj_add_mul_conj_jetNormalizationHomotopy :
    jetNormalizationHomotopy (t, A) 0 0 * conj (jetNormalizationHomotopy (t, A) 0 1) +
        jetNormalizationHomotopy (t, A) 1 0 * conj (jetNormalizationHomotopy (t, A) 1 1) =
      ((1 - t) * ((‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ))) ^ 2 : ℝ) *
        (A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1)) := by
  have hN : (colNormSq A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (colNormSq_pos A).ne'
  have hl : (colScale t A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (colScale_pos t A).ne'
  have hl2 : (‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2) ^ (-(t : ℝ)) = colScale t A ^ 2 := by
    rw [colScale, Real.sqrt_rpow_sq (colNormSq_pos A).le, colNormSq]
  rw [coe_jetNormalizationHomotopy_eq_normalizationMatrix, hl2]
  simp only [normalizationMatrix, colShear, colInner, of_apply, cons_val', cons_val_one,
    cons_val_zero, empty_val', cons_val_fin_one, Fin.isValue, map_mul, Complex.conj_ofReal]
  push_cast
  field_simp
  rw [ofReal_colNormSq]
  ring

/-- **The jet normalization retraction fixes `SU(2)`.** -/
@[simp]
theorem jetNormalizationRetraction_toSL (k : specialUnitaryGroup (Fin 2) ℂ) :
    jetNormalizationRetraction (toSL k) = k :=
  retraction_toSL_of_homotopyRel jetNormalizationHomotopy k

/-- The jet normalization commutes with the center `{±1}` of `SL(2, ℂ)`. -/
theorem jetNormalizationHomotopy_toSL_mul (t : I) (k : specialUnitaryGroup (Fin 2) ℂ)
    (A : SL(2, ℂ)) (hk : toSL k ∈ Subgroup.center SL(2, ℂ)) :
    jetNormalizationHomotopy (t, toSL k * A) = toSL k * jetNormalizationHomotopy (t, A) := by
  rcases mem_center_iff_eq_one_or_eq_neg_one.1 hk with h | h <;> rw [h]
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, jetNormalizationHomotopy_neg]

/-- **The jet normalization commutes with right multiplication by the diagonal matrices of
`SU(2)`.** A matrix `k ∈ SU(2)` with `k 0 1 = 0` is `!![conj d, 0; 0, d]` with `|d| = 1`; right
multiplication by it multiplies the first column by `conj d` and the second by `d`, which the
Gram–Schmidt deformation follows. These are the matrices of the rotations fixing `0`. -/
theorem jetNormalizationHomotopy_mul_toSL (k : specialUnitaryGroup (Fin 2) ℂ)
    (hk : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0) :
    jetNormalizationHomotopy (t, A * toSL k) = jetNormalizationHomotopy (t, A) * toSL k := by
  have hU : ((toSL k : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := by
    rw [coe_toSL]
    exact specialUnitaryGroup_le_unitaryGroup k.property
  obtain ⟨hN, hκ⟩ := (coe_mem_unitaryGroup_iff_fin_two (A := toSL k)).1 hU
  obtain ⟨ha, hc⟩ := eq_conj_of_sq_norm_add_sq_norm_eq_one_fin_two hN hκ
  have hb : (toSL k : SL(2, ℂ)) 0 1 = 0 := by rw [coe_toSL]; exact hk
  set B := toSL k
  -- `B = !![conj d, 0; 0, d]` with `|d| = 1`.
  have hd₁ : ‖B 1 1‖ = 1 := by simpa [hb, pow_eq_one_iff_of_nonneg] using hN
  have hc₀ : B 1 0 = 0 := by simpa [hb] using hc
  have hd : B 1 1 * conj (B 1 1) = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hd₁]
  have e00 : (A * B) 0 0 = A 0 0 * conj (B 1 1) := by
    simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hc₀]
  have e01 : (A * B) 0 1 = A 0 1 * B 1 1 := by
    simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hb]
  have e10 : (A * B) 1 0 = A 1 0 * conj (B 1 1) := by
    simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hc₀]
  have e11 : (A * B) 1 1 = A 1 1 * B 1 1 := by
    simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hb]
  -- Right multiplication by `B` keeps the norm of the second column, hence the scale `λ`, and
  -- multiplies the shear coefficient `μ` by `conj d ^ 2`.
  have hNAB : colNormSq (A * B) = colNormSq A := by
    rw [colNormSq, colNormSq, e01, e11, norm_mul, norm_mul, hd₁, mul_one, mul_one]
  have hS : colScale t (A * B) = colScale t A := by rw [colScale, colScale, hNAB]
  have hM : colShear t (A * B) = colShear t A * conj (B 1 1) ^ 2 := by
    rw [colShear, colShear, hS, hNAB, colInner, colInner, e00, e01, e10, e11]
    simp only [map_mul]
    ring
  refine Subtype.ext ?_
  rw [coe_mul, coe_jetNormalizationHomotopy_eq_normalizationMatrix,
    coe_jetNormalizationHomotopy_eq_normalizationMatrix, normalizationMatrix, normalizationMatrix,
    hNAB, hS, hM, e01, e11]
  ext i j
  -- One case per entry `(i, j)`. In the first column the shear term `μ (A * B) * (A * B) i 1`
  -- is `μ A * A i 1 * conj d ^ 2 * d`, which is `μ A * A i 1 * conj d` as `d * conj d = 1`.
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hc₀]
    linear_combination colShear t A * A 0 1 * conj (B 1 1) * hd
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hc₀]
    linear_combination colShear t A * A 1 1 * conj (B 1 1) * hd
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hb]
    ring

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-! ### The deformation of `PSL(2, ℂ)` -/

/-- **The jet normalization retraction** `PSL(2, ℂ) → PSU(2)`, induced by the jet normalization
retraction `SL(2, ℂ) → SU(2)`. It keeps the image of `0`, and when that image is finite it sends a
Möbius transformation to the rotation with the same image of `0` whose derivative there is a
positive multiple of the original one. -/
noncomputable def jetNormalizationRetraction :
    C(PSL(2, ℂ), (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range) :=
  descendRetraction SpecialLinearGroup.jetNormalizationRetraction
    (SpecialLinearGroup.retraction_toSL_mul_of_homotopyRel _
      SpecialLinearGroup.jetNormalizationHomotopy_toSL_mul)

/-- The jet normalization retraction sends the class of `A` to the class of its jet normalization
retraction. -/
@[simp]
theorem jetNormalizationRetraction_mk (A : SL(2, ℂ)) :
    jetNormalizationRetraction (A : PSL(2, ℂ)) =
      toPSL.rangeRestrict (SpecialLinearGroup.jetNormalizationRetraction A) :=
  descendRetraction_mk _ _ A

/-- **The jet normalization retraction fixes `PSU(2)`.** -/
@[simp]
theorem jetNormalizationRetraction_coe
    (k : (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range) :
    jetNormalizationRetraction (k : PSL(2, ℂ)) = k := by
  obtain ⟨_, k, rfl⟩ := k
  exact descendRetraction_toPSL _ _ SpecialLinearGroup.jetNormalizationRetraction_toSL k

/-- **`PSL(2, ℂ)` deformation retracts onto `PSU(2)` by jet normalization.** The homotopy induced
by the jet normalization of `SL(2, ℂ)` runs from the identity to the jet normalization retraction
followed by the inclusion `PSU(2) → PSL(2, ℂ)`, and fixes `PSU(2)` throughout. At time `t` it keeps
the image `p` of `0`, multiplies the derivative at `0` by `ρ ^ (-t)`, where `ρ` is the spherical
derivative, and multiplies the covariant second derivative at `0` by `1 - t`. -/
noncomputable def jetNormalizationHomotopy :
    (ContinuousMap.id PSL(2, ℂ)).HomotopyRel
      ((⟨Subtype.val, continuous_subtypeVal⟩ :
        C((toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range, PSL(2, ℂ))).comp
          jetNormalizationRetraction)
      ((toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range) :=
  descendHomotopyRel SpecialLinearGroup.jetNormalizationHomotopy
    SpecialLinearGroup.jetNormalizationHomotopy_toSL_mul

/-- The jet normalization of `PSL(2, ℂ)` is induced by that of `SL(2, ℂ)`. -/
@[simp]
theorem jetNormalizationHomotopy_mk (t : I) (A : SL(2, ℂ)) :
    jetNormalizationHomotopy (t, (A : PSL(2, ℂ))) =
      (SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) :=
  descendHomotopyRel_mk _ _ t A

end Matrix.ProjectiveSpecialLinearGroup
