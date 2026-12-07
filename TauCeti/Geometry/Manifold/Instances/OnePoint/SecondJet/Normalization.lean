/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.SecondJet.Covariant
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# The jet normalization of Möbius transformations

A Möbius transformation `g` sending `0` to a finite point `p` has, at `0`, a spherical derivative
`ρ = |v| / (1 + |p| ^ 2)` and a covariant second derivative `W` (`OnePoint.sphericalDeriv`,
`OnePoint.covariantSecondDeriv`), and it is a rotation exactly when `ρ = 1` and `W = 0`
(`OnePoint.mem_range_toPSL_iff_sphericalDeriv_eq_one_and_covariantSecondDeriv_eq_zero`). This file
constructs the deformation of `PSL(2, ℂ)` onto `PSU(2)` which keeps `p`, normalizes the derivative
and contracts the covariant second derivative linearly:

`(p, v, W) ↦ (p, ρ ^ (-t) v, (1 - t) W)`, `t ∈ [0, 1]`.

At time `t` the spherical derivative is `ρ ^ (1 - t)`, so at `t = 1` the transformation has
spherical derivative `1` and covariant second derivative `0`: it is a rotation. A rotation has
`ρ = 1` and `W = 0` and stays fixed throughout.

**The construction in matrices.** For `A = !![a, b; c, d] ∈ SL(2, ℂ)` put
`N = |b| ^ 2 + |d| ^ 2` and `r = √N`. The unit vectors `u₂ = (b, d) / r` and
`u₁ = (conj d, -conj b) / r` are the columns of a matrix of `SU(2)`, and `A` has first
column `u₁ / r + κ u₂`, with `κ = (a conj b + c conj d) / r`, and second column `r u₂`: this is
the Gram–Schmidt orthonormalization of the columns of `A`, started from the second, which spans
the line `g • 0`. The deformation shrinks the second column to `λ r u₂` with `λ = r ^ (-t)`,
keeps the determinant one, and scales the component of the first column along `u₂` to
`(1 - t) λ³ κ`
(`Matrix.SpecialLinearGroup.jetNormalizationHomotopy`). It ends at the unitary matrix
`(u₁, u₂)` (`Matrix.SpecialLinearGroup.jetNormalizationRetraction`). The class of `A` sends `0`
to `b / d` with derivative `1 / d ^ 2`, spherical derivative `1 / N` and covariant second
derivative `-2 (a conj b + c conj d) / (d ^ 2 N)`, by
`OnePoint.sphericalDeriv_pslSecondJetHomeomorph_mk` and
`OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_mk`. Shrinking the second column by `λ`
keeps `b / d`, multiplies the derivative by `λ ^ (-2) = N ^ t = ρ ^ (-t)`, and the factor `λ³`
makes the covariant second derivative exactly `(1 - t) W`.

The deformation commutes with `A ↦ -A`, so it descends to a strong deformation retraction of
`PSL(2, ℂ)` onto `PSU(2)` (`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy`), with
the jet description above:

* the image of `0` is unchanged
  (`Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy_smul_zero`);
* the derivative at `0` is multiplied by `ρ ^ (-t)`
  (`OnePoint.coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy`), so the spherical
  derivative becomes `ρ ^ (1 - t)`
  (`OnePoint.sphericalDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy`);
* the covariant second derivative is multiplied by `1 - t`
  (`OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy`).

These statements are made in the affine chart at the target, where `g • 0` is finite. The
spherical derivative and the covariant second derivative transform as functions and as tangent
vectors under the change to the inverted chart (`OnePoint.sphericalDeriv_inv_neg_div`,
`OnePoint.covariantSecondDeriv_inv_neg_div`), and the scalings `ρ ^ (-t)` and `1 - t` commute with
that change, so the formulas take the same form in either chart.

This differs from the polar deformation `Matrix.ProjectiveSpecialLinearGroup.polarHomotopy`, which
ends at the unitary factor of the polar decomposition and does not keep the point `g • 0`.

## Main definitions

* `Matrix.SpecialLinearGroup.jetNormalizationRetraction`: the retraction `SL(2, ℂ) → SU(2)` onto
  the Gram–Schmidt unitary factor of the columns, taken from the second.
* `Matrix.SpecialLinearGroup.jetNormalizationHomotopy`: the strong deformation retraction of
  `SL(2, ℂ)` onto `SU(2)` normalizing the second column and contracting the first.
* `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationRetraction`,
  `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy`: the same for `PSL(2, ℂ)` and
  `PSU(2)`.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.jetNormalizationHomotopy_smul_zero`: the deformation keeps
  the image of `0`.
* `OnePoint.coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy`,
  `OnePoint.sphericalDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy` and
  `OnePoint.covariantSecondDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy`: its action on
  the derivative, the spherical derivative and the covariant second derivative at `0`.

## References

* Dusa McDuff and Dietmar Salamon, *J-holomorphic Curves and Symplectic Topology*, second
  edition, American Mathematical Society Colloquium Publications 52, 2012, §9.4, for the
  deformation of the reparametrizations of a ruling sphere onto the rotations.
* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, §VI.4, for the Iwasawa decomposition `G = K A N`, of which the matrix
  construction is the case `SL(2, ℂ)` with the lower triangular Borel subgroup.
-/

public section

open ComplexConjugate Matrix Matrix.specialUnitaryGroup Set unitInterval

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-! ### The deformation of `SL(2, ℂ)` -/

variable (t : I) (A : SL(2, ℂ))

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
  Real.rpow_pos_of_pos (Real.sqrt_pos.2 (colNormSq_pos A)) _

private theorem ofReal_colNormSq :
    (colNormSq A : ℂ) = A 0 1 * conj (A 0 1) + A 1 1 * conj (A 1 1) :=
  ofReal_sq_norm_add_sq_norm_fin_two A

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

private theorem continuous_entry (i j : Fin 2) : Continuous fun A : SL(2, ℂ) ↦ A i j :=
  (continuous_apply_apply i j).comp continuous_subtypeVal

private theorem continuous_colNormSq : Continuous (colNormSq (A := ·)) := by
  unfold colNormSq
  fun_prop (disch := exact continuous_entry _ _)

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
  have he : ∀ i j : Fin 2, Continuous fun p : I × SL(2, ℂ) ↦ p.2 i j :=
    fun i j ↦ (continuous_entry i j).comp continuous_snd
  have hmu : Continuous fun p : I × SL(2, ℂ) ↦ colShear p.1 p.2 := by
    unfold colShear colInner
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp hN)
      fun p ↦ Complex.ofReal_ne_zero.2 (colNormSq_pos _).ne'
    fun_prop (disch := exact continuous_entry _ _)
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  fin_cases i <;> fin_cases j <;> simp only [normalizationMatrix, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta,
    Fin.mk_one, Fin.isValue]
  · exact ((Complex.continuous_ofReal.comp hlN).mul
      (Complex.continuous_conj.comp (he 1 1))).add (hmu.mul (he 0 1))
  · exact (Complex.continuous_ofReal.comp hl).mul (he 0 1)
  · exact ((Complex.continuous_ofReal.comp hlN).mul
      (Complex.continuous_conj.comp (he 0 1))).neg.add (hmu.mul (he 1 1))
  · exact (Complex.continuous_ofReal.comp hl).mul (he 1 1)

/-- The determinant of `!![a, b; c, d] ∈ SL(2, ℂ)`: `a d - b c = 1`. -/
private theorem det_eq_one : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.property
  rwa [det_fin_two] at h

/-- At time `0` the deformation is the identity. -/
private theorem normalization_zero : normalization 0 A = A := by
  have hN : (colNormSq A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (colNormSq_pos A).ne'
  have hl : colScale 0 A = 1 := by simp [colScale]
  have hdet := det_eq_one A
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

private theorem retractionMatrix_mem_specialUnitaryGroup :
    retractionMatrix A ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hr : (√(colNormSq A) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (colNormSq_pos A)).ne'
  have hr2 : (√(colNormSq A) : ℂ) ^ 2 = A 0 1 * conj (A 0 1) + A 1 1 * conj (A 1 1) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (colNormSq_pos A).le, ofReal_colNormSq]
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [retractionMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      field_simp <;>
      first
        | (linear_combination hr2) | (linear_combination -hr2) | (linear_combination 2 * hr2)
        | (linear_combination (-2) * hr2) | ring1
  · rw [retractionMatrix, det_smul, det_fin_two_of]
    simp only [Fintype.card_fin, inv_pow]
    field_simp
    linear_combination -hr2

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
    simp [normalization, normalizationMatrix, hl, hmu, hN] <;> ring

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

private theorem jetNormalizationHomotopy_apply :
    jetNormalizationHomotopy (t, A) = normalization t A :=
  (rfl)

/-- The deformation commutes with `A ↦ -A`. -/
theorem jetNormalizationHomotopy_neg :
    jetNormalizationHomotopy (t, -A) = -jetNormalizationHomotopy (t, A) :=
  normalization_neg t A

private theorem normalization_apply_zero_one : normalization t A 0 1 = colScale t A * A 0 1 :=
  (rfl)

private theorem normalization_apply_one_one : normalization t A 1 1 = colScale t A * A 1 1 :=
  (rfl)

private theorem colInner_def : colInner A = A 0 0 * conj (A 0 1) + A 1 0 * conj (A 1 1) :=
  (rfl)

private theorem colNormSq_def : colNormSq A = ‖A 0 1‖ ^ 2 + ‖A 1 1‖ ^ 2 :=
  (rfl)

/-- The square of the scale at time `t` is `N ^ (-t)`. -/
private theorem colScale_sq : colScale t A ^ 2 = colNormSq A ^ (-(t : ℝ)) := by
  rw [colScale, ← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _), mul_comm,
    Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_natCast, Real.sq_sqrt (colNormSq_pos A).le]

/-- The squared norm of the second column of the deformation at time `t` is `λ ^ 2 N`. -/
private theorem colNormSq_normalization :
    colNormSq (normalization t A) = colScale t A ^ 2 * colNormSq A := by
  simp only [colNormSq, normalization_apply_zero_one, normalization_apply_one_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (colScale_pos t A)]
  ring

/-- The inner product of the two columns of the deformation at time `t` is `λ μ N`. -/
private theorem colInner_normalization :
    colInner (normalization t A) = colScale t A * colShear t A * colNormSq A := by
  simp only [colInner, normalization, normalizationMatrix, of_apply, cons_val', cons_val_one,
    cons_val_zero, empty_val', cons_val_fin_one, Fin.isValue, map_mul, Complex.conj_ofReal,
    ofReal_colNormSq]
  ring

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-! ### The deformation of `PSL(2, ℂ)` -/

/-- The deformation of `PSL(2, ℂ)` induced by the jet normalization of `SL(2, ℂ)`, which is well
defined because the center `{±1}` of `SL(2, ℂ)` commutes with it. -/
private noncomputable def normalizationAux : C(I × PSL(2, ℂ), PSL(2, ℂ)) where
  toFun p := Quotient.lift
    (fun A ↦ ((SpecialLinearGroup.jetNormalizationHomotopy (p.1, A) : SL(2, ℂ)) : PSL(2, ℂ)))
    (fun A A' h ↦ by
      obtain ⟨r, hr, hA⟩ :=
        SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.leftRel_apply.1 h)
      have hA' : (A' : Matrix (Fin 2) (Fin 2) ℂ) = r • (A : Matrix (Fin 2) (Fin 2) ℂ) := by
        have h' : (A' : Matrix (Fin 2) (Fin 2) ℂ) =
            A * ((A⁻¹ * A' : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
        rw [h', ← hA, scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, mul_one]
      rw [Fintype.card_fin, sq] at hr
      rcases mul_self_eq_one_iff.1 hr with rfl | rfl
      · rw [one_smul] at hA'
        rw [Subtype.ext hA']
      · have hneg : A' = -A := Subtype.ext (by rw [hA', SpecialLinearGroup.coe_neg, neg_one_smul])
        rw [hneg, SpecialLinearGroup.jetNormalizationHomotopy_neg, QuotientGroup.eq, mul_neg,
          inv_mul_cancel]
        exact Subgroup.mem_center_iff.2 fun B ↦ by rw [mul_neg, neg_mul, mul_one, one_mul])
    p.2
  -- `I × SL(2, ℂ) → I × PSL(2, ℂ)` is an open quotient map, and composed with it this map is the
  -- class of the deformation of `SL(2, ℂ)`.
  continuous_toFun :=
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff.mp
      (QuotientGroup.continuous_mk.comp SpecialLinearGroup.jetNormalizationHomotopy.continuous)

private theorem normalizationAux_mk (t : I) (A : SL(2, ℂ)) :
    normalizationAux (t, (A : PSL(2, ℂ))) =
      (SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) :=
  (rfl)

private theorem normalizationAux_one_mem (g : PSL(2, ℂ)) :
    normalizationAux (1, g) ∈ (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range := by
  induction g using QuotientGroup.induction_on with
  | H A =>
    rw [normalizationAux_mk, SpecialLinearGroup.jetNormalizationHomotopy.apply_one]
    exact ⟨SpecialLinearGroup.jetNormalizationRetraction A, toPSL_apply _⟩

/-- **The jet normalization retraction** `PSL(2, ℂ) → PSU(2)`, induced by the jet normalization
retraction `SL(2, ℂ) → SU(2)`. It is the end of the jet normalization: it keeps the image of `0`,
and when that image is finite it sends a Möbius transformation to the rotation with the same image
of `0` whose derivative there is a positive multiple of the original one. -/
noncomputable def jetNormalizationRetraction :
    C(PSL(2, ℂ), (toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range) where
  toFun g := ⟨normalizationAux (1, g), normalizationAux_one_mem g⟩
  continuous_toFun := (normalizationAux.continuous.comp (Continuous.prodMk_right 1)).subtype_mk _

/-- The jet normalization retraction sends the class of `A` to the class of its jet normalization
retraction. -/
@[simp]
theorem jetNormalizationRetraction_mk (A : SL(2, ℂ)) :
    jetNormalizationRetraction (A : PSL(2, ℂ)) =
      toPSL.rangeRestrict (SpecialLinearGroup.jetNormalizationRetraction A) :=
  Subtype.ext <| by
    simp only [jetNormalizationRetraction, ContinuousMap.coe_mk, normalizationAux_mk,
      SpecialLinearGroup.jetNormalizationHomotopy.apply_one, MonoidHom.coe_rangeRestrict]
    exact (toPSL_apply _).symm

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
      ((toPSL : specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range) where
  toFun := normalizationAux
  continuous_toFun := normalizationAux.continuous
  map_zero_left g := by
    induction g using QuotientGroup.induction_on with
    | H A => rw [normalizationAux_mk, SpecialLinearGroup.jetNormalizationHomotopy.apply_zero]; rfl
  map_one_left g := rfl
  prop' t := by
    rintro _ ⟨k, rfl⟩
    rw [ContinuousMap.coe_mk, toPSL_apply, normalizationAux_mk,
      SpecialLinearGroup.jetNormalizationHomotopy.eq_fst t (Set.mem_range_self k)]
    rfl

/-- The jet normalization of `PSL(2, ℂ)` is induced by that of `SL(2, ℂ)`. -/
@[simp]
theorem jetNormalizationHomotopy_mk (t : I) (A : SL(2, ℂ)) :
    jetNormalizationHomotopy (t, (A : PSL(2, ℂ))) =
      (SpecialLinearGroup.jetNormalizationHomotopy (t, A) : SL(2, ℂ)) :=
  (rfl)

/-- The class of `!![a, b; c, d] ∈ SL(2, ℂ)` with `d ≠ 0` sends `0` to `b / d`. -/
private theorem mk_smul_zero_of_ne_zero {A : SL(2, ℂ)} (hA : A 1 1 ≠ 0) :
    (A : PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) = ((A 0 1 / A 1 1 : ℂ) : OnePoint ℂ) := by
  have hA' : (A : PSL(2, ℂ)) • ((0 : ℂ) : OnePoint ℂ) ≠ OnePoint.infty :=
    mt (ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff A).1 hA
  rw [← OnePoint.coe_fst_pslSecondJetHomeomorph ⟨_, hA'⟩, OnePoint.pslSecondJetHomeomorph_mk]

/-- **The jet normalization keeps the image of `0`.** -/
@[simp]
theorem jetNormalizationHomotopy_smul_zero (t : I) (g : PSL(2, ℂ)) :
    jetNormalizationHomotopy (t, g) • ((0 : ℂ) : OnePoint ℂ) = g • ((0 : ℂ) : OnePoint ℂ) := by
  induction g using QuotientGroup.induction_on with
  | H A =>
    have hl : (SpecialLinearGroup.colScale t A : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (SpecialLinearGroup.colScale_pos t A).ne'
    rw [jetNormalizationHomotopy_mk, SpecialLinearGroup.jetNormalizationHomotopy_apply]
    by_cases hd : A 1 1 = 0
    · rw [(ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff A).2 hd,
        ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff,
        SpecialLinearGroup.normalization_apply_one_one, hd, mul_zero]
    · have hd' : SpecialLinearGroup.normalization t A 1 1 ≠ 0 := by
        rw [SpecialLinearGroup.normalization_apply_one_one]
        exact mul_ne_zero hl hd
      rw [mk_smul_zero_of_ne_zero hd, mk_smul_zero_of_ne_zero hd',
        SpecialLinearGroup.normalization_apply_zero_one,
        SpecialLinearGroup.normalization_apply_one_one, mul_div_mul_left _ _ hl]

end Matrix.ProjectiveSpecialLinearGroup

namespace OnePoint

/-! ### The jets of the deformation -/

open Matrix.ProjectiveSpecialLinearGroup

variable (t : I) (g : ↥{g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞})

/-- The jet normalization of a Möbius transformation sending `0` to a finite point still sends `0`
to a finite point. -/
theorem jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty :
    jetNormalizationHomotopy (t, (g : PSL(2, ℂ))) ∈
      {g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞} := by
  rw [Set.mem_ofPred_eq, jetNormalizationHomotopy_smul_zero]
  exact g.property

/-- The second-jet coordinates of the jet normalization at time `t` of the class of `A`, in
matrix entries. -/
private theorem pslSecondJetHomeomorph_jetNormalizationHomotopy_mk (A : SL(2, ℂ))
    (h : jetNormalizationHomotopy (t, (A : PSL(2, ℂ))) ∈
      {g : PSL(2, ℂ) | g • ((0 : ℂ) : OnePoint ℂ) ≠ ∞})
    (h' : ((Matrix.SpecialLinearGroup.normalization t A : SL(2, ℂ)) : PSL(2, ℂ)) •
      ((0 : ℂ) : OnePoint ℂ) ≠ ∞) :
    pslSecondJetHomeomorph ⟨_, h⟩ =
      pslSecondJetHomeomorph ⟨((Matrix.SpecialLinearGroup.normalization t A : SL(2, ℂ)) :
        PSL(2, ℂ)), h'⟩ :=
  (rfl)

/-- **The jet normalization keeps the point of the second jet.** -/
theorem fst_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    (pslSecondJetHomeomorph ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).1 =
      (pslSecondJetHomeomorph g).1 := by
  apply coe_injective
  rw [coe_fst_pslSecondJetHomeomorph, coe_fst_pslSecondJetHomeomorph,
    jetNormalizationHomotopy_smul_zero]

/-- **The jet normalization multiplies the derivative at `0` by `ρ ^ (-t)`**, where `ρ` is the
spherical derivative at `0`. -/
theorem coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    ((pslSecondJetHomeomorph
        ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.1 : ℂ) =
      ((sphericalDeriv (pslSecondJetHomeomorph g).1 (pslSecondJetHomeomorph g).2.1 ^
        (-(t : ℝ)) : ℝ) : ℂ) * (pslSecondJetHomeomorph g).2.1 := by
  obtain ⟨g, hg⟩ := g
  induction g using QuotientGroup.induction_on with
  | H A =>
    have h' : ((Matrix.SpecialLinearGroup.normalization t A : SL(2, ℂ)) : PSL(2, ℂ)) •
        ((0 : ℂ) : OnePoint ℂ) ≠ ∞ :=
      jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t ⟨_, hg⟩
    rw [pslSecondJetHomeomorph_jetNormalizationHomotopy_mk t A _ h',
      sphericalDeriv_pslSecondJetHomeomorph_mk hg, pslSecondJetHomeomorph_mk _ h',
      pslSecondJetHomeomorph_mk _ hg]
    simp only [Units.val_mk0]
    rw [Matrix.SpecialLinearGroup.normalization_apply_one_one,
      ← Matrix.SpecialLinearGroup.colNormSq_def,
      Real.inv_rpow (Matrix.SpecialLinearGroup.colNormSq_pos A).le,
      ← Matrix.SpecialLinearGroup.colScale_sq, Complex.ofReal_inv, Complex.ofReal_pow, mul_pow,
      mul_inv]

/-- **The jet normalization at time `t` has spherical derivative `ρ ^ (1 - t)`**, where `ρ` is the
spherical derivative at `0` of the original transformation. -/
theorem sphericalDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    sphericalDeriv
        (pslSecondJetHomeomorph ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).1
        (pslSecondJetHomeomorph
          ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.1 =
      sphericalDeriv (pslSecondJetHomeomorph g).1 (pslSecondJetHomeomorph g).2.1 ^
        (1 - (t : ℝ)) := by
  have hρ := sphericalDeriv_pos (p := (pslSecondJetHomeomorph g).1)
    (pslSecondJetHomeomorph g).2.1.ne_zero
  rw [fst_pslSecondJetHomeomorph_jetNormalizationHomotopy,
    coe_fst_snd_pslSecondJetHomeomorph_jetNormalizationHomotopy, sphericalDeriv_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _), sub_eq_neg_add,
    Real.rpow_add_one hρ.ne']

/-- **The jet normalization at time `t` multiplies the covariant second derivative at `0` by
`1 - t`.** -/
theorem covariantSecondDeriv_pslSecondJetHomeomorph_jetNormalizationHomotopy :
    covariantSecondDeriv
        (pslSecondJetHomeomorph ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).1
        (pslSecondJetHomeomorph
          ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.1
        (pslSecondJetHomeomorph
          ⟨_, jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t g⟩).2.2 =
      (1 - t : ℝ) * covariantSecondDeriv (pslSecondJetHomeomorph g).1
        (pslSecondJetHomeomorph g).2.1 (pslSecondJetHomeomorph g).2.2 := by
  obtain ⟨g, hg⟩ := g
  induction g using QuotientGroup.induction_on with
  | H A =>
    have hl : (Matrix.SpecialLinearGroup.colScale t A : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Matrix.SpecialLinearGroup.colScale_pos t A).ne'
    have hN : (Matrix.SpecialLinearGroup.colNormSq A : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Matrix.SpecialLinearGroup.colNormSq_pos A).ne'
    have hd : A 1 1 ≠ 0 := mt (ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff A).2 hg
    have h' : ((Matrix.SpecialLinearGroup.normalization t A : SL(2, ℂ)) : PSL(2, ℂ)) •
        ((0 : ℂ) : OnePoint ℂ) ≠ ∞ :=
      jetNormalizationHomotopy_mem_setOf_smul_zero_ne_infty t ⟨_, hg⟩
    rw [pslSecondJetHomeomorph_jetNormalizationHomotopy_mk t A _ h',
      covariantSecondDeriv_pslSecondJetHomeomorph_mk h',
      covariantSecondDeriv_pslSecondJetHomeomorph_mk hg,
      ← Matrix.SpecialLinearGroup.colInner_def, ← Matrix.SpecialLinearGroup.colInner_def,
      ← Matrix.SpecialLinearGroup.colNormSq_def, ← Matrix.SpecialLinearGroup.colNormSq_def,
      Matrix.SpecialLinearGroup.colInner_normalization,
      Matrix.SpecialLinearGroup.colNormSq_normalization,
      Matrix.SpecialLinearGroup.normalization_apply_one_one, Matrix.SpecialLinearGroup.colShear]
    push_cast
    field_simp

end OnePoint
