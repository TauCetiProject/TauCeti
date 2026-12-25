/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Block

/-!
# Second-order equation coordinates

Fix the lower jet and background. Replace the selected pure derivatives of a second jet
by the components of the equation. All other entries stay fixed. To invert the change,
evaluate the equation on the input array and correct its selected entries by applying
the inverse coefficient matrix to the residual. Thus no choice of an extension of the
parametric entries is needed. The construction preserves symmetry in the derivative slots.
-/

public noncomputable section

namespace TauCeti.YangMillsJet

open Matrix
open scoped Matrix.Module

variable {ι R V : Type*} (r : ι → ι)

/-- Read one selected second derivative per field. -/
def selected (H : ι → ι → ι → V) (l : ι) : V :=
  H (r l) (r l) l

theorem selected_apply (H : ι → ι → ι → V) (l : ι) :
    selected r H l = H (r l) (r l) l :=
  (rfl)

variable [DecidableEq ι] [AddCommGroup V]

theorem selected_add_pureJet (H : ι → ι → ι → V) (z : ι → V) :
    selected r (H + pureJet r z) = selected r H + z := by
  funext l
  simp [selected, pureJet_apply]

theorem pureJet_neg (z : ι → V) : pureJet r (-z) = -pureJet r z := by
  funext i k l
  simp only [pureJet_apply, Pi.neg_apply]
  split_ifs <;> simp

/-- Adding a pure jet preserves and reflects symmetry of each pair of entries. -/
theorem add_pureJet_swap_iff (H : ι → ι → ι → V) (z : ι → V) (i k l : ι) :
    (H + pureJet r z) i k l = (H + pureJet r z) k i l ↔ H i k l = H k i l := by
  simp only [Pi.add_apply, pureJet_swap r z i k l, add_left_inj]

variable [Fintype ι]

section Shift

variable [Ring R] [Module R V]
variable (β : V → V → V) (A : ι → V) (P : ι → ι → V)
  (ρ : R) (g : Matrix ι ι R) (dρ : ι → R) (dg : ι → Matrix ι ι R)

/-- Exact dependence of the equation on a simultaneous change of all the leaders. -/
theorem equation_add_pureJet (H : ι → ι → ι → V) (z : ι → V) :
    equation β A P ρ g dρ dg (H + pureJet r z) =
      equation β A P ρ g dρ dg H + (ρ • principalMatrix g r) • z := by
  rw [equation_add, principal_pureJet]
  congr 1
  funext i
  simp only [Pi.smul_apply, Matrix.Module.smul_apply, Finset.smul_sum, Matrix.smul_apply,
    smul_eq_mul, mul_smul]

end Shift

variable [CommRing R] [Module R V]
variable (β : V → V → V) (A : ι → V) (P : ι → ι → V)
  (ρ : R) (g : Matrix ι ι R) (dρ : ι → R) (dg : ι → Matrix ι ι R)

/-- Insert the equations into the selected slots. This direction also makes sense at
singular metrics. -/
def insertEquation (H : ι → ι → ι → V) : ι → ι → ι → V :=
  H + pureJet r (equation β A P ρ g dρ dg H - selected r H)

theorem insertEquation_def (H : ι → ι → ι → V) :
    insertEquation r β A P ρ g dρ dg H =
      H + pureJet r (equation β A P ρ g dρ dg H - selected r H) :=
  (rfl)

/-- Recover the jet by correcting the residual. This inverts `insertEquation` where
the density-weighted principal matrix is invertible. -/
def restoreJet (K : ι → ι → ι → V) : ι → ι → ι → V :=
  K + pureJet r ((ρ • principalMatrix g r)⁻¹ • (selected r K - equation β A P ρ g dρ dg K))

theorem restoreJet_def (K : ι → ι → ι → V) :
    restoreJet r β A P ρ g dρ dg K =
      K + pureJet r ((ρ • principalMatrix g r)⁻¹ •
        (selected r K - equation β A P ρ g dρ dg K)) :=
  (rfl)

/-- Replace the leaders by the equation values. The same matrix works at all values of
the field, including zero. -/
def equationCoordinates (h : IsUnit (ρ • principalMatrix g r).det) :
    Equiv.Perm (ι → ι → ι → V) where
  toFun := insertEquation r β A P ρ g dρ dg
  invFun := restoreJet r β A P ρ g dρ dg
  left_inv H := by
    unfold insertEquation restoreJet
    rw [selected_add_pureJet, equation_add_pureJet, add_sub_cancel, sub_add_cancel_left,
      smul_neg, ← mul_smul, nonsing_inv_mul _ h, one_smul, pureJet_neg, add_neg_cancel_right]
  right_inv K := by
    unfold insertEquation restoreJet
    rw [selected_add_pureJet, equation_add_pureJet, ← mul_smul, mul_nonsing_inv _ h,
      one_smul, add_sub_cancel, sub_add_cancel_left, pureJet_neg, add_neg_cancel_right]

variable (h : IsUnit (ρ • principalMatrix g r).det)

theorem equationCoordinates_apply (H : ι → ι → ι → V) :
    equationCoordinates r β A P ρ g dρ dg h H = insertEquation r β A P ρ g dρ dg H :=
  (rfl)

theorem equationCoordinates_symm_apply (K : ι → ι → ι → V) :
    (equationCoordinates r β A P ρ g dρ dg h).symm K = restoreJet r β A P ρ g dρ dg K :=
  (rfl)

/-- The new coordinates in the selected slots are the equations themselves. -/
theorem selected_insertEquation (H : ι → ι → ι → V) :
    selected r (insertEquation r β A P ρ g dρ dg H) = equation β A P ρ g dρ dg H := by
  rw [insertEquation_def, selected_add_pureJet, add_sub_cancel]

/-- Every other entry is a parametric coordinate. -/
theorem insertEquation_apply_of_ne (H : ι → ι → ι → V) (i k l : ι)
    (hne : (i, k) ≠ (r l, r l)) :
    insertEquation r β A P ρ g dρ dg H i k l = H i k l := by
  rw [insertEquation_def]
  simp only [Pi.add_apply, pureJet_apply]
  split_ifs <;> simp_all

/-- Insertion preserves and reflects symmetry of second jets. -/
theorem insertEquation_swap_iff (H : ι → ι → ι → V) (i k l : ι) :
    insertEquation r β A P ρ g dρ dg H i k l =
      insertEquation r β A P ρ g dρ dg H k i l ↔ H i k l = H k i l := by
  rw [insertEquation_def, add_pureJet_swap_iff]

end TauCeti.YangMillsJet
