/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.CiarletElement
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace

/-!
# Checks for Ciarlet finite elements

On the line `EuclideanSpace ℝ (Fin 1)`, with coordinate `x = x 0`:

* **The affine element on `[0, 1]`.** The affine functions with the point evaluations at `0`
  and `1` (`TauCeti.CiarletElementExamples.affineElement ![0, 1]`) form a unisolvent element
  (`TauCeti.CiarletElementExamples.isUnisolvent_affineElement_zero_one`), whose shape functions
  are `1 - x` and `x` (`TauCeti.CiarletElementExamples.coe_shapeFunction_zero` and
  `TauCeti.CiarletElementExamples.coe_shapeFunction_one`).
* **Too many degrees of freedom.** The affine functions with the point evaluations at `0`, `1/2`
  and `1` do not form a unisolvent element
  (`TauCeti.CiarletElementExamples.not_isUnisolvent_affineElement_zero_half_one`), although a
  shape function is determined by these values: there are three of them for a space of dimension
  two.
-/

public section

noncomputable section

namespace TauCeti.CiarletElementExamples

/-- The finite element on the line whose shape functions are the affine functions and whose
degrees of freedom are the point evaluations at the points `t i`. -/
def affineElement {n : ℕ} (t : Fin n → ℝ) :
    CiarletElement ℝ (EuclideanSpace ℝ (Fin 1) → ℝ) (Fin n) where
  P := polynomialsDegLE (Fin 1) 1
  D := ⊤
  P_le_D := le_top
  dof i := (LinearMap.proj (EuclideanSpace.single 0 (t i))).comp (⊤ : Submodule ℝ _).subtype

@[simp]
theorem dof_affineElement {n : ℕ} (t : Fin n → ℝ) (i : Fin n)
    (f : (affineElement t).D) :
    (affineElement t).dof i f =
      (f : EuclideanSpace ℝ (Fin 1) → ℝ) (EuclideanSpace.single 0 (t i)) :=
  (rfl)

/-- The affine functions on the line form a finite-dimensional space. -/
instance {n : ℕ} (t : Fin n → ℝ) : FiniteDimensional ℝ (affineElement t).P :=
  inferInstanceAs (FiniteDimensional ℝ (polynomialsDegLE (Fin 1) 1))

/-- The affine functions on the line form a space of dimension two. -/
theorem finrank_affineElement_P {n : ℕ} (t : Fin n → ℝ) :
    Module.finrank ℝ (affineElement t).P = 2 :=
  finrank_polynomialsDegLE (Fin 1) 1

/-- The affine function `a (1 - x) + b x` on the line. -/
private theorem mem_P_affineElement {n : ℕ} (t : Fin n → ℝ) (a b : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ a * (1 - x 0) + b * x 0) ∈ (affineElement t).P := by
  have hc : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) ∈ polynomialsDegLE (Fin 1) 1 :=
    const_mem_polynomialsDegLE _ _ _
  have hx : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∈ polynomialsDegLE (Fin 1) 1 :=
    (coordinate_mem_polynomialsDegLE_iff _ _ _).2 le_rfl
  exact add_mem (Submodule.smul_mem _ a (sub_mem hc hx)) (Submodule.smul_mem _ b hx)

/-- The affine element with the point evaluations at `0` and `1` is unisolvent. -/
theorem isUnisolvent_affineElement_zero_one : (affineElement ![0, 1]).IsUnisolvent := by
  rw [CiarletElement.isUnisolvent_iff_surjective, finrank_affineElement_P]
  refine ⟨by simp, fun c ↦ ⟨⟨_, mem_P_affineElement _ (c 0) (c 1)⟩, ?_⟩⟩
  ext i
  fin_cases i <;> simp

/-- The shape function of the vertex `0` of `[0, 1]` is `1 - x`. -/
theorem coe_shapeFunction_zero :
    ((affineElement ![0, 1]).shapeFunction isUnisolvent_affineElement_zero_one 0 :
      EuclideanSpace ℝ (Fin 1) → ℝ) = fun x ↦ 1 - x 0 := by
  have h := (CiarletElement.shapeFunction_eq_iff isUnisolvent_affineElement_zero_one 0
    ⟨_, mem_P_affineElement _ 1 0⟩).2 (fun j ↦ by fin_cases j <;> simp)
  rw [h]
  ext x
  simp

/-- The shape function of the vertex `1` of `[0, 1]` is `x`. -/
theorem coe_shapeFunction_one :
    ((affineElement ![0, 1]).shapeFunction isUnisolvent_affineElement_zero_one 1 :
      EuclideanSpace ℝ (Fin 1) → ℝ) = fun x ↦ x 0 := by
  have h := (CiarletElement.shapeFunction_eq_iff isUnisolvent_affineElement_zero_one 1
    ⟨_, mem_P_affineElement _ 0 1⟩).2 (fun j ↦ by fin_cases j <;> simp)
  rw [h]
  ext x
  simp

/-- The affine element with the point evaluations at `0`, `1/2` and `1` is not unisolvent:
three degrees of freedom for a space of dimension two. -/
theorem not_isUnisolvent_affineElement_zero_half_one :
    ¬ (affineElement ![0, 1 / 2, 1]).IsUnisolvent := by
  rw [CiarletElement.isUnisolvent_iff, finrank_affineElement_P]
  simp

end TauCeti.CiarletElementExamples
