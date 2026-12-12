/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Two upper-unipotent charts of `SL₂`

The first-column map has sections `s_a = [[a, 0], [c, a⁻¹]]` when `a` is a unit and
`s_c = [[a, -c⁻¹], [c, 0]]` when `c` is a unit. Right multiplication by
`n(t) = [[1, t], [0, 1]]` gives mutually inverse parameterizations of the corresponding
matrix charts, over every commutative ring. Their fiber coordinates are `a⁻¹b` and `c⁻¹d`.
On the overlap the sections differ by `n(-a⁻¹c⁻¹)` and the fiber coordinates satisfy
`u_c = u_a + a⁻¹c⁻¹`.

The formulas commute with changes of rings and intertwine right upper-unipotent translation
with addition in the fiber coordinate. These are the algebra-valued chart formulas for the
first-column additive torsor. This file does not construct the scheme chart isomorphisms.

Written in root-subgroup coordinates, the upper-left chart is the big cell `U⁻TU⁺` of `SL₂`:
an element `g` with `g₀₀ = a` a unit is `x₁₀(g₁₀a⁻¹) h(a) x₀₁(a⁻¹g₀₁)`, where `x₁₀` and `x₀₁`
are the lower and upper transvections and `h(a) = diag(a, a⁻¹)`, and these three coordinates are
unique.
Over a general ring a unimodular pair need not have either coordinate a unit, so these two
charts are used locally on the base rather than as a cover of its set of ring-valued points.

## References

* I. Hedén, *Affine extensions of principal additive bundles over a punctured surface*,
  arXiv:1407.7638, §§1 and 3.
-/

public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

universe u v

variable {R : Type u} [CommRing R]

/-- The first-column section on the chart where the upper-left coordinate is a unit. -/
def upperLeftSection (a : Rˣ) (c : R) : SL(2, R) :=
  .mk !![(a : R), 0; c, (a⁻¹ : Rˣ)] (by simp [Matrix.det_fin_two_of])

/-- The matrix of the first section. -/
@[simp]
theorem coe_upperLeftSection (a : Rˣ) (c : R) :
    (upperLeftSection a c : Matrix (Fin 2) (Fin 2) R) =
      !![(a : R), 0; c, (a⁻¹ : Rˣ)] :=
  (rfl)

/-- The first-column section on the chart where the lower-left coordinate is a unit. -/
def lowerLeftSection (a : R) (c : Rˣ) : SL(2, R) :=
  .mk !![a, -(c⁻¹ : Rˣ); (c : R), 0] (by simp [Matrix.det_fin_two_of])

/-- The matrix of the second section. -/
@[simp]
theorem coe_lowerLeftSection (a : R) (c : Rˣ) :
    (lowerLeftSection a c : Matrix (Fin 2) (Fin 2) R) =
      !![a, -(c⁻¹ : Rˣ); (c : R), 0] :=
  (rfl)

/-- The first section followed by upper-unipotent translation. -/
theorem coe_upperLeftSection_mul_transvection (a : Rˣ) (c t : R) :
    ((upperLeftSection a c * transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t :
      SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      !![(a : R), t * a; c, (a⁻¹ : Rˣ) + t * c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm]

/-- The second section followed by upper-unipotent translation. -/
theorem coe_lowerLeftSection_mul_transvection (a : R) (c : Rˣ) (t : R) :
    ((lowerLeftSection a c * transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t :
      SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      !![a, -(c⁻¹ : Rˣ) + t * a; (c : R), t * c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm]

/-- The upper-left section at `(a, g₁₀)` translated by the fiber coordinate `a⁻¹g₀₁`
recovers `g` exactly when `g₀₀ = a`. -/
theorem upperLeftSection_mul_transvection_eq_iff (g : SL(2, R)) (a : Rˣ) :
    upperLeftSection a (g 1 0) * transvection (zero_ne_one : (0 : Fin 2) ≠ 1)
      ((a⁻¹ : Rˣ) * g 0 1) = g ↔ g 0 0 = a := by
  refine ⟨fun h => ?_, fun ha => ?_⟩
  · rw [← h, coe_upperLeftSection_mul_transvection]
    simp
  have hdet := g.property
  rw [Matrix.det_fin_two, ha] at hdet
  apply Subtype.ext
  rw [coe_upperLeftSection_mul_transvection]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
  · exact ha.symm
  · simp [mul_assoc, mul_comm (g 0 1)]
  · linear_combination -(↑(a⁻¹) : R) * hdet + g 1 1 * a.inv_mul

/-- The lower-left section at `(g₀₀, c)` translated by the fiber coordinate `c⁻¹g₁₁`
recovers `g` exactly when `g₁₀ = c`. -/
theorem lowerLeftSection_mul_transvection_eq_iff (g : SL(2, R)) (c : Rˣ) :
    lowerLeftSection (g 0 0) c * transvection (zero_ne_one : (0 : Fin 2) ≠ 1)
      ((c⁻¹ : Rˣ) * g 1 1) = g ↔ g 1 0 = c := by
  refine ⟨fun h => ?_, fun hc => ?_⟩
  · rw [← h, coe_lowerLeftSection_mul_transvection]
    simp
  have hdet := g.property
  rw [Matrix.det_fin_two, hc] at hdet
  apply Subtype.ext
  rw [coe_lowerLeftSection_mul_transvection]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
  · linear_combination (↑(c⁻¹) : R) * hdet + g 0 1 * c.inv_mul
  · exact hc.symm
  · simp [mul_assoc, mul_comm (g 1 1)]

/-- Coordinates on the matrix chart where the upper-left entry is a unit.
The last coordinate is the additive fiber parameter. -/
noncomputable def upperLeftChartEquiv :
    {g : SL(2, R) // IsUnit (g 0 0)} ≃ Rˣ × R × R where
  toFun g := (g.property.unit, g.val 1 0, (g.property.unit⁻¹ : Rˣ) * g.val 0 1)
  invFun p := ⟨upperLeftSection p.1 p.2.1 * transvection zero_ne_one p.2.2, by
    simpa only [coe_upperLeftSection_mul_transvection, Matrix.of_apply,
      Matrix.cons_val_zero] using p.1.isUnit⟩
  left_inv g := Subtype.ext <|
    (upperLeftSection_mul_transvection_eq_iff g.val g.property.unit).2 g.property.unit_spec.symm
  right_inv p := by
    rcases p with ⟨a, c, t⟩
    simp only [coe_upperLeftSection_mul_transvection, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    · apply Units.val_injective
      exact IsUnit.unit_spec _
    · simp [mul_comm t, ← mul_assoc]

/-- The upper-left chart records the invertible entry, the other first-column entry,
and `a⁻¹b`. -/
theorem upperLeftChartEquiv_apply (g : {g : SL(2, R) // IsUnit (g 0 0)}) :
    upperLeftChartEquiv g =
      (g.property.unit, g.val 1 0, (g.property.unit⁻¹ : Rˣ) * g.val 0 1) :=
  (rfl)

/-- The inverse upper-left chart is multiplication of its section by `n(t)`. -/
@[simp]
theorem coe_upperLeftChartEquiv_symm_apply (a : Rˣ) (c t : R) :
    ((upperLeftChartEquiv (R := R)).symm (a, c, t)).val =
      upperLeftSection a c * transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t :=
  (rfl)

/-- Coordinates on the matrix chart where the lower-left entry is a unit.
The last coordinate is the additive fiber parameter. -/
noncomputable def lowerLeftChartEquiv :
    {g : SL(2, R) // IsUnit (g 1 0)} ≃ R × Rˣ × R where
  toFun g := (g.val 0 0, g.property.unit, (g.property.unit⁻¹ : Rˣ) * g.val 1 1)
  invFun p := ⟨lowerLeftSection p.1 p.2.1 * transvection zero_ne_one p.2.2, by
    simpa only [coe_lowerLeftSection_mul_transvection, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero] using p.2.1.isUnit⟩
  left_inv g := Subtype.ext <|
    (lowerLeftSection_mul_transvection_eq_iff g.val g.property.unit).2 g.property.unit_spec.symm
  right_inv p := by
    rcases p with ⟨a, c, t⟩
    simp only [coe_lowerLeftSection_mul_transvection, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [mul_comm t, ← mul_assoc]

/-- The lower-left chart records the first-column entries and `c⁻¹d`. -/
theorem lowerLeftChartEquiv_apply (g : {g : SL(2, R) // IsUnit (g 1 0)}) :
    lowerLeftChartEquiv g =
      (g.val 0 0, g.property.unit, (g.property.unit⁻¹ : Rˣ) * g.val 1 1) :=
  (rfl)

/-- The inverse lower-left chart is multiplication of its section by `n(t)`. -/
@[simp]
theorem coe_lowerLeftChartEquiv_symm_apply (a : R) (c : Rˣ) (t : R) :
    ((lowerLeftChartEquiv (R := R)).symm (a, c, t)).val =
      lowerLeftSection a c * transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t :=
  (rfl)

/-- Right upper-unipotent translation adds to the upper-left fiber coordinate. -/
theorem coe_upperLeftChartEquiv_symm_add_eq_mul_transvection (a : Rˣ) (c t s : R) :
    ((upperLeftChartEquiv (R := R)).symm (a, c, t + s)).val =
      ((upperLeftChartEquiv (R := R)).symm (a, c, t)).val *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) s := by
  simp only [coe_upperLeftChartEquiv_symm_apply, transvection_add, mul_assoc]

/-- Right upper-unipotent translation adds to the lower-left fiber coordinate. -/
theorem coe_lowerLeftChartEquiv_symm_add_eq_mul_transvection (a : R) (c : Rˣ) (t s : R) :
    ((lowerLeftChartEquiv (R := R)).symm (a, c, t + s)).val =
      ((lowerLeftChartEquiv (R := R)).symm (a, c, t)).val *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) s := by
  simp only [coe_lowerLeftChartEquiv_symm_apply, transvection_add, mul_assoc]

/-- On the overlap, the lower-left section is the upper-left section translated by
`-a⁻¹c⁻¹`. -/
theorem lowerLeftSection_eq_upperLeftSection_mul_transvection (a c : Rˣ) :
    lowerLeftSection (a : R) c = upperLeftSection a (c : R) *
      transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-((a⁻¹ : Rˣ) : R) * (c⁻¹ : Rˣ)) := by
  apply Subtype.ext
  rw [coe_lowerLeftSection, coe_upperLeftSection_mul_transvection]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, neg_mul]
  · linear_combination (↑(c⁻¹) : R) * a.inv_mul
  · linear_combination (↑(a⁻¹) : R) * c.mul_inv

/-- The additive fiber coordinates differ by `a⁻¹c⁻¹` on the overlap. -/
theorem inv_mul_apply_one_one_eq_inv_mul_apply_zero_one_add (g : SL(2, R)) (a c : Rˣ)
    (ha : g 0 0 = a) (hc : g 1 0 = c) :
    (c⁻¹ : Rˣ) * g 1 1 = (a⁻¹ : Rˣ) * g 0 1 + (a⁻¹ : Rˣ) * (c⁻¹ : Rˣ) := by
  have hdet := g.property
  rw [Matrix.det_fin_two, ha, hc] at hdet
  linear_combination (↑(a⁻¹) : R) * (↑(c⁻¹) : R) * hdet -
    (↑(c⁻¹) : R) * g 1 1 * a.inv_mul + (↑(a⁻¹) : R) * g 0 1 * c.inv_mul

/-- The upper-left section is a lower transvection times the diagonal matrix of its unit:
`[[a, 0], [c, a⁻¹]] = x₁₀(ca⁻¹) h(a)`. -/
theorem upperLeftSection_eq_transvection_mul_diag2nUnit (a : Rˣ) (c : R) :
    upperLeftSection a c = transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (c * (a⁻¹ : Rˣ)) *
      diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

/-- The matrix of a big-cell product `x₁₀(c) h(a) x₀₁(b)`. -/
theorem coe_transvection_mul_diag2nUnit_mul_transvection (c : R) (a : Rˣ) (b : R) :
    ((transvection (one_ne_zero : (1 : Fin 2) ≠ 0) c *
        diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) a *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) b : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      !![(a : R), a * b; c * a, c * a * b + (a⁻¹ : Rˣ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_mul, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

/-- **The big cell of `SL₂`.** An element whose upper-left entry is the unit `a` is
`x₁₀(g₁₀a⁻¹) h(a) x₀₁(a⁻¹g₀₁)`. -/
theorem transvection_mul_diag2nUnit_mul_transvection_eq (g : SL(2, R)) (a : Rˣ)
    (ha : g 0 0 = a) :
    transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (g 1 0 * (a⁻¹ : Rˣ)) *
        diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) a *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) ((a⁻¹ : Rˣ) * g 0 1) = g := by
  rw [← upperLeftSection_eq_transvection_mul_diag2nUnit]
  exact (upperLeftSection_mul_transvection_eq_iff g a).2 ha

/-- The big-cell coordinates `(c, a, b)` of `x₁₀(c) h(a) x₀₁(b)` are determined by the
product. -/
theorem transvection_mul_diag2nUnit_mul_transvection_inj {c c' : R} {a a' : Rˣ} {b b' : R} :
    transvection (one_ne_zero : (1 : Fin 2) ≠ 0) c *
          diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) a *
          transvection (zero_ne_one : (0 : Fin 2) ≠ 1) b =
        transvection (one_ne_zero : (1 : Fin 2) ≠ 0) c' *
          diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) a' *
          transvection (zero_ne_one : (0 : Fin 2) ≠ 1) b' ↔
      c = c' ∧ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hm := congrArg (fun g : SL(2, R) ↦ (g : Matrix (Fin 2) (Fin 2) R)) h
  simp only [coe_transvection_mul_diag2nUnit_mul_transvection] at hm
  have haa : a = a' := Units.ext (by simpa using congrFun (congrFun hm 0) 0)
  subst haa
  exact ⟨(Units.mul_left_inj a).1 (by simpa using congrFun (congrFun hm 1) 0), rfl,
    (Units.mul_right_inj a).1 (by simpa using congrFun (congrFun hm 0) 1)⟩

/-- **Unique big-cell coordinates.** An element of `SL₂(R)` with invertible upper-left entry is
`x₁₀(c) h(a) x₀₁(b)` for exactly one `(c, a, b)`. -/
theorem existsUnique_transvection_mul_diag2nUnit_mul_transvection_eq (g : SL(2, R))
    (hg : IsUnit (g 0 0)) :
    ∃! p : R × Rˣ × R, transvection (one_ne_zero : (1 : Fin 2) ≠ 0) p.1 *
        diag2nUnit (zero_ne_one : (0 : Fin 2) ≠ 1) p.2.1 *
        transvection (zero_ne_one : (0 : Fin 2) ≠ 1) p.2.2 = g := by
  refine ⟨(g 1 0 * (hg.unit⁻¹ : Rˣ), hg.unit, (hg.unit⁻¹ : Rˣ) * g 0 1),
    transvection_mul_diag2nUnit_mul_transvection_eq g hg.unit hg.unit_spec.symm,
    fun p hp ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := transvection_mul_diag2nUnit_mul_transvection_inj.1
    (hp.trans (transvection_mul_diag2nUnit_mul_transvection_eq g hg.unit hg.unit_spec.symm).symm)
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

variable {S : Type v} [CommRing S]

/-- The upper-left section is natural under change of rings. -/
@[simp]
theorem map_upperLeftSection (f : R →+* S) (a : Rˣ) (c : R) :
    map f (upperLeftSection a c) = upperLeftSection (Units.map f a) (f c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [map_apply_coe]

/-- The lower-left section is natural under change of rings. -/
@[simp]
theorem map_lowerLeftSection (f : R →+* S) (a : R) (c : Rˣ) :
    map f (lowerLeftSection a c) = lowerLeftSection (f a) (Units.map f c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [map_apply_coe]

end Matrix.SpecialLinearGroup
