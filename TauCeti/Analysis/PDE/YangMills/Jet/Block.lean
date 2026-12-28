/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Equation
public import Mathlib.LinearAlgebra.Matrix.Module
public import TauCeti.LinearAlgebra.Matrix.Determinant.Sylvester

/-!
# The mixed-metric block of the Yang–Mills equation

For each component of the connection choose one pure second derivative. The matrix of
their coefficients is obtained from the equation, by collecting second derivatives.
Use the distinguished index of `Unit ⊕ σ` for time and `p : σ` for the first spatial
direction. The time component then uses the derivative in direction `p` twice and every
spatial component uses the time derivative twice.

With the density `ρ` factored out and the equation index raised, the top right block
vanishes. The bottom left column can be nonzero. The spatial block consists of the
bordered minors of the inverse metric, so Sylvester's identity computes its determinant
even if the time covector is null.

## References

G. Barnich, F. Brandt and M. Henneaux, *Local BRST cohomology in gauge theories*,
Phys. Rep. 338 (2000), [§5.1.3, (5.10)–(5.13)](https://arxiv.org/abs/hep-th/0002245).
The spatial and time leaders follow the flat case there. The block calculation here
allows mixed time and space entries of the inverse metric.
-/

public section

namespace TauCeti.YangMillsJet

open Matrix Sum
open scoped Matrix.Module

section Principal

variable {ι R V : Type*}

section Columns

variable [Mul R] [Sub R]
variable (g : Matrix ι ι R) (r : ι → ι)

/-- Column `l` is the coefficient of the derivative in direction `r l` twice, on field `l`. -/
def principalMatrix : Matrix ι ι R :=
  of fun j l ↦ g (r l) (r l) * g j l - g (r l) l * g j (r l)

theorem principalMatrix_apply (j l : ι) :
    principalMatrix g r j l = g (r l) (r l) * g j l - g (r l) l * g j (r l) :=
  (rfl)

end Columns

variable [Ring R] [AddCommGroup V] [Module R V] (g : Matrix ι ι R) (r : ι → ι)

/-- Collect the coefficients by field component, then by derivative indices. -/
theorem principalPart_eq_sum [Fintype ι] (H : ι → ι → ι → V) (j : ι) :
    principalPart g H j = ∑ l, ∑ i, ∑ k, (g i k * g j l - g i l * g j k) • H i k l := by
  rw [principalPart_def, Finset.sum_comm (f := fun l i ↦ ∑ k,
    (g i k * g j l - g i l * g j k) • H i k l)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

end Principal

section Pure

variable {ι V : Type*} [DecidableEq ι] [Zero V] (r : ι → ι)

/-- Vary one pure second derivative per component, preserving symmetry and all other slots. -/
def pureJet (z : ι → V) (i k l : ι) : V :=
  if i = r l then if k = r l then z l else 0 else 0

theorem pureJet_apply (z : ι → V) (i k l : ι) :
    pureJet r z i k l = if i = r l then if k = r l then z l else 0 else 0 :=
  (rfl)

theorem pureJet_swap (z : ι → V) (i k l : ι) : pureJet r z i k l = pureJet r z k i l := by
  simp only [pureJet]
  split_ifs <;> rfl

end Pure

section Principal

variable {ι R V : Type*} [DecidableEq ι] [Ring R] [AddCommGroup V] [Module R V]
  (g : Matrix ι ι R) (r : ι → ι)

/-- The selected matrix acts on the whole fibre, with no choice of a Lie algebra basis. -/
theorem principalPart_pureJet [Fintype ι] (z : ι → V) :
    principalPart g (pureJet r z) = principalMatrix g r • z := by
  funext j
  rw [principalPart_eq_sum, Matrix.Module.smul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single (r l)]
  · simp [pureJet, smul_ite, principalMatrix]
  · intro i _ hi
    simp [pureJet, hi]
  · simp

end Principal

variable {σ R : Type*} (p : σ)

/-- The derivative directions for the time and spatial leaders, respectively. -/
def leaderAxis : Unit ⊕ σ → Unit ⊕ σ :=
  Sum.elim (fun _ ↦ inr p) (fun _ ↦ inl ())

@[simp]
theorem leaderAxis_inl : leaderAxis p (inl ()) = inr p :=
  (rfl)

@[simp]
theorem leaderAxis_inr (i : σ) : leaderAxis p (inr i) = inl () :=
  (rfl)

variable (g : Matrix (Unit ⊕ σ) (Unit ⊕ σ) R)

local notation "τ" => Sum.inl (α := Unit) (β := σ) ()

section TimeLeader

variable [Mul R] [Sub R]

/-- The coefficient of the time leader in a spatial equation. -/
def timeLeaderCoeff (i : σ) : R :=
  g (inr p) (inr p) * g (inr i) τ - g (inr p) τ * g (inr i) (inr p)

theorem timeLeaderCoeff_def (i : σ) :
    timeLeaderCoeff p g i = g (inr p) (inr p) * g (inr i) τ - g (inr p) τ * g (inr i) (inr p) :=
  (rfl)

end TimeLeader

variable [CommRing R]

/-- Coefficients of the spatial leaders in the spatial equations, with `ρ` factored
out. For symmetric `g` these are `g⁰⁰ gⁱʲ - g⁰ⁱ g⁰ʲ`. The formula also works with distinct
row and column entries. -/
theorem principalMatrix_spatial (i j : σ) :
    principalMatrix g (leaderAxis p) (inr i) (inr j) = g.borderedMinors i j := by
  let e : Fin 2 ≃ Unit ⊕ Unit := finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit
  have h₀ : e 0 = inl () := rfl
  have h₁ : e 1 = inr () := rfl
  rw [borderedMinors_apply, ← det_submatrix_equiv_self e, det_fin_two,
    principalMatrix_apply, leaderAxis_inr]
  simp only [submatrix_apply, h₀, h₁, Sum.elim_inl, Sum.elim_inr]

/-- Full block form. In particular the time equation contains no pure second time
derivative of a spatial component. -/
theorem principalMatrix_leaderAxis :
    principalMatrix g (leaderAxis p) =
      fromBlocks (of fun _ _ : Unit ↦ g.borderedMinors p p) 0
        (of fun i (_ : Unit) ↦ timeLeaderCoeff p g i) g.borderedMinors := by
  ext (x | i) (y | j)
  · cases x
    cases y
    rw [fromBlocks_apply₁₁, of_apply, ← principalMatrix_spatial p g]
    simp [principalMatrix_apply, mul_comm]
  · cases x
    simp [principalMatrix_apply, mul_comm]
  · cases y
    rw [fromBlocks_apply₂₁, of_apply, principalMatrix_apply, timeLeaderCoeff_def, leaderAxis_inl]
  · exact principalMatrix_spatial p g i j

variable [Fintype σ] [DecidableEq σ]

/-- The determinant of the full leader matrix, including the pivot from the time equation. -/
theorem det_principalMatrix_leaderAxis :
    (principalMatrix g (leaderAxis p)).det =
      g.borderedMinors p p * (g τ τ ^ (Fintype.card σ - 1) * g.det) := by
  have : Nonempty σ := ⟨p⟩
  rw [principalMatrix_leaderAxis, det_fromBlocks_zero₁₂, det_borderedMinors,
    det_eq_elem_of_subsingleton _ (), det_eq_elem_of_subsingleton _ ()]
  simp only [toBlocks₁₁, of_apply]

/-- Exact invertibility criterion. If there is only one spatial direction, the power
is zero and no condition on the time entry is needed. -/
theorem isUnit_principalMatrix_leaderAxis_iff :
    IsUnit (principalMatrix g (leaderAxis p)) ↔
      IsUnit (g.borderedMinors p p) ∧ IsUnit (g τ τ ^ (Fintype.card σ - 1)) ∧ IsUnit g.det := by
  rw [isUnit_iff_isUnit_det, det_principalMatrix_leaderAxis, IsUnit.mul_iff, IsUnit.mul_iff]

/-- Exact criterion for the weighted matrix used in equation coordinates. Its size is
positive, so the density itself must be a unit. -/
theorem isUnit_det_smul_principalMatrix_leaderAxis_iff (ρ : R) :
    IsUnit (ρ • principalMatrix g (leaderAxis p)).det ↔
      IsUnit ρ ∧ IsUnit (g.borderedMinors p p) ∧
        IsUnit (g τ τ ^ (Fintype.card σ - 1)) ∧ IsUnit g.det := by
  rw [det_smul, IsUnit.mul_iff, isUnit_pow_iff Fintype.card_ne_zero,
    ← isUnit_iff_isUnit_det, isUnit_principalMatrix_leaderAxis_iff]

end TauCeti.YangMillsJet
