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

## References

G. Barnich, F. Brandt and M. Henneaux, *Local BRST cohomology in gauge theories*,
Phys. Rep. 338 (2000), [§5.1.3, (5.10)–(5.13)](https://arxiv.org/abs/hep-th/0002245).
The flat case replaces the selected derivatives by the independent field equations.
Here arbitrary choices of slots are allowed, including those for a mixed metric.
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

variable [DecidableEq ι]

@[simp]
theorem selected_pureJet [Zero V] (z : ι → V) : selected r (pureJet r z) = z := by
  funext l
  simp [selected, pureJet_apply]

@[simp]
theorem pureJet_zero [Zero V] : pureJet r (0 : ι → V) = 0 := by
  funext i k l
  simp [pureJet_apply]

theorem pureJet_add [AddZeroClass V] (z w : ι → V) :
    pureJet r (z + w) = pureJet r z + pureJet r w := by
  funext i k l
  simp only [pureJet_apply, Pi.add_apply]
  split_ifs <;> simp

@[simp]
theorem selected_add_pureJet [Zero V] [Add V] (H : ι → ι → ι → V) (z : ι → V) :
    selected r (H + pureJet r z) = selected r H + z := by
  funext l
  simp [selected, pureJet_apply]

@[simp]
theorem pureJet_neg [NegZeroClass V] (z : ι → V) : pureJet r (-z) = -pureJet r z := by
  funext i k l
  simp only [pureJet_apply, Pi.neg_apply]
  split_ifs <;> simp

/-- Adding a pure jet leaves the unselected entries fixed. -/
theorem add_pureJet_apply_of_ne [AddZeroClass V] (H : ι → ι → ι → V) (z : ι → V)
    (i k l : ι)
    (hne : (i, k) ≠ (r l, r l)) :
    (H + pureJet r z) i k l = H i k l := by
  simp only [Pi.add_apply, pureJet_apply]
  split_ifs <;> simp_all

/-- Adding a pure jet preserves and reflects symmetry of each pair of entries. -/
theorem add_pureJet_swap_iff [Zero V] [Add V] [IsRightCancelAdd V]
    (H : ι → ι → ι → V) (z : ι → V) (i k l : ι) :
    (H + pureJet r z) i k l = (H + pureJet r z) k i l ↔ H i k l = H k i l := by
  simp only [Pi.add_apply, pureJet_swap r z i k l, add_left_inj]

variable [Fintype ι] [AddCommGroup V]

section Shift

variable [Ring R] [Module R V]
variable (β : V → V → V) (A : ι → V) (P : ι → ι → V)
  (ρ : R) (g : Matrix ι ι R) (dρ : ι → R) (dg : ι → Matrix ι ι R)

/-- Exact dependence of the equation on a simultaneous change of all the leaders. -/
theorem equation_add_pureJet (H : ι → ι → ι → V) (z : ι → V) :
    equation β A P ρ g dρ dg (H + pureJet r z) =
      equation β A P ρ g dρ dg H + (ρ • principalMatrix g r) • z := by
  rw [equation_add, principalPart_pureJet, smul_assoc]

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

/-- The new coordinates in the selected slots are the equations themselves. -/
@[simp]
theorem selected_insertEquation (H : ι → ι → ι → V) :
    selected r (insertEquation r β A P ρ g dρ dg H) = equation β A P ρ g dρ dg H := by
  rw [insertEquation_def, selected_add_pureJet, add_sub_cancel]

/-- Recover the jet by correcting the residual. This inverts `insertEquation` where
the density-weighted principal matrix is invertible. -/
def restoreJet (K : ι → ι → ι → V) : ι → ι → ι → V :=
  K + pureJet r ((ρ • principalMatrix g r)⁻¹ • (selected r K - equation β A P ρ g dρ dg K))

theorem restoreJet_def (K : ι → ι → ι → V) :
    restoreJet r β A P ρ g dρ dg K =
      K + pureJet r ((ρ • principalMatrix g r)⁻¹ •
        (selected r K - equation β A P ρ g dρ dg K)) :=
  (rfl)

/-- The selected slots of the restored jet are corrected by the inverse principal matrix.
This identity also holds when the determinant is not a unit. -/
@[simp]
theorem selected_restoreJet (K : ι → ι → ι → V) :
    selected r (restoreJet r β A P ρ g dρ dg K) =
      selected r K + (ρ • principalMatrix g r)⁻¹ •
        (selected r K - equation β A P ρ g dρ dg K) := by
  rw [restoreJet_def, selected_add_pureJet]

/-- The restored jet has the prescribed equation components. -/
@[simp]
theorem equation_restoreJet (h : IsUnit (ρ • principalMatrix g r)) (K : ι → ι → ι → V) :
    equation β A P ρ g dρ dg (restoreJet r β A P ρ g dρ dg K) = selected r K := by
  rw [restoreJet_def, equation_add_pureJet, ← mul_smul,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),
    one_smul,
    add_sub_cancel]

/-- Restoration leaves each parametric coordinate unchanged even at singular data. -/
theorem restoreJet_apply_of_ne (K : ι → ι → ι → V) (i k l : ι)
    (hne : (i, k) ≠ (r l, r l)) :
    restoreJet r β A P ρ g dρ dg K i k l = K i k l := by
  rw [restoreJet_def, add_pureJet_apply_of_ne _ _ _ _ _ _ hne]

/-- Restoration preserves and reflects symmetry even at singular data. -/
theorem restoreJet_swap_iff (K : ι → ι → ι → V) (i k l : ι) :
    restoreJet r β A P ρ g dρ dg K i k l =
      restoreJet r β A P ρ g dρ dg K k i l ↔ K i k l = K k i l := by
  rw [restoreJet_def, add_pureJet_swap_iff]

@[simp]
theorem restoreJet_insertEquation (h : IsUnit (ρ • principalMatrix g r))
    (H : ι → ι → ι → V) :
    restoreJet r β A P ρ g dρ dg (insertEquation r β A P ρ g dρ dg H) = H := by
  rw [restoreJet_def, selected_insertEquation, insertEquation_def, equation_add_pureJet,
    sub_add_cancel_left, smul_neg, ← mul_smul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h),
    one_smul,
    pureJet_neg, add_neg_cancel_right]

@[simp]
theorem insertEquation_restoreJet (h : IsUnit (ρ • principalMatrix g r))
    (K : ι → ι → ι → V) :
    insertEquation r β A P ρ g dρ dg (restoreJet r β A P ρ g dρ dg K) = K := by
  rw [insertEquation_def, equation_restoreJet r β A P ρ g dρ dg h, restoreJet_def,
    selected_add_pureJet, sub_add_cancel_left, pureJet_neg, add_neg_cancel_right]

/-- Replace the leaders by the equation values. The same matrix works at all values of
the field, including zero. -/
def equationCoordinates (h : IsUnit (ρ • principalMatrix g r).det) :
    Equiv.Perm (ι → ι → ι → V) where
  toFun := insertEquation r β A P ρ g dρ dg
  invFun := restoreJet r β A P ρ g dρ dg
  left_inv := restoreJet_insertEquation r β A P ρ g dρ dg ((isUnit_iff_isUnit_det _).mpr h)
  right_inv := insertEquation_restoreJet r β A P ρ g dρ dg ((isUnit_iff_isUnit_det _).mpr h)

variable (h : IsUnit (ρ • principalMatrix g r).det)

-- Keep the equivalence visible to `simp` so both inverse laws fire before projection.
theorem equationCoordinates_apply (H : ι → ι → ι → V) :
    equationCoordinates r β A P ρ g dρ dg h H = insertEquation r β A P ρ g dρ dg H :=
  (rfl)

theorem equationCoordinates_symm_apply (K : ι → ι → ι → V) :
    (equationCoordinates r β A P ρ g dρ dg h).symm K = restoreJet r β A P ρ g dρ dg K :=
  (rfl)

@[simp]
theorem selected_equationCoordinates (H : ι → ι → ι → V) :
    selected r (equationCoordinates r β A P ρ g dρ dg h H) = equation β A P ρ g dρ dg H := by
  rw [equationCoordinates_apply, selected_insertEquation]

/-- The inverse coordinate map restores the selected derivatives by solving for the residual. -/
@[simp]
theorem selected_equationCoordinates_symm (K : ι → ι → ι → V) :
    selected r ((equationCoordinates r β A P ρ g dρ dg h).symm K) =
      selected r K + (ρ • principalMatrix g r)⁻¹ •
        (selected r K - equation β A P ρ g dρ dg K) := by
  rw [equationCoordinates_symm_apply, selected_restoreJet]

@[simp]
theorem equation_equationCoordinates_symm (K : ι → ι → ι → V) :
    equation β A P ρ g dρ dg ((equationCoordinates r β A P ρ g dρ dg h).symm K) =
      selected r K := by
  rw [equationCoordinates_symm_apply,
    equation_restoreJet r β A P ρ g dρ dg ((isUnit_iff_isUnit_det _).mpr h)]

/-- Every other entry is a parametric coordinate. -/
theorem insertEquation_apply_of_ne (H : ι → ι → ι → V) (i k l : ι)
    (hne : (i, k) ≠ (r l, r l)) :
    insertEquation r β A P ρ g dρ dg H i k l = H i k l := by
  rw [insertEquation_def, add_pureJet_apply_of_ne _ _ _ _ _ _ hne]

/-- Insertion preserves and reflects symmetry of second jets. -/
theorem insertEquation_swap_iff (H : ι → ι → ι → V) (i k l : ι) :
    insertEquation r β A P ρ g dρ dg H i k l =
      insertEquation r β A P ρ g dρ dg H k i l ↔ H i k l = H k i l := by
  rw [insertEquation_def, add_pureJet_swap_iff]

end TauCeti.YangMillsJet
