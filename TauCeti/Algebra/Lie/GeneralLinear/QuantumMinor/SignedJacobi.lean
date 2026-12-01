/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Comatrix
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fin.Parity
import TauCeti.Algebra.Lie.GeneralLinear.QuantumMinor.Jacobi
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.GroupTheory.Perm.Fin

/-!
# The quantum Jacobi identity in cofactor coordinates

The alternating product of two Capelli cofactors at consecutive parameters is the full
quantum determinant times a signed minor with two deletions. The signs in this form let one
contract the identity against vectors and covectors without reordering either contraction.

This is the signed form of L. Alpöge's quantum Jacobi identity (`QJacobi` and `J_signed` in
the published Riemann hypothesis formalization, `Formalism/HermitianCurvature`).
-/

public section

open Equiv Equiv.Perm

namespace Matrix

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {n : ℕ}

-- Signs contributed by moving the two omitted rows and the first omitted column to the end.
private theorem det_sign (s d : Fin (n + 2)) (i : Fin (n + 1)) :
    (↑(sign (snocFin s (snocFin i 1)) * sign (snocFin d 1)) : ℤ) =
      (-1 : ℤ) ^ (n + 1 - s.val + (n - i.val) + (n + 1 - d.val)) := by
  have hs : s.val + (n + 1) = (n + 1 - s.val) + 2 * s.val := by omega
  have hi : i.val + n = (n - i.val) + 2 * i.val := by omega
  have hd : d.val + (n + 1) = (n + 1 - d.val) + 2 * d.val := by omega
  simp only [sign_snocFin, map_one, mul_one, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.coe_neg_one, hs, hi, hd]
  norm_num [pow_add, pow_mul, mul_assoc]

-- Cancel the orientation signs and use the parity of changing the order of two deletions.
private theorem correction_sign (s d : Fin (n + 2)) (i j : Fin (n + 1)) :
    let L := n - (j.predAbove d).val + (n - (i.predAbove s).val) + (n - i.val)
    let T := (d.succAbove j).val + (s.succAbove i).val + (d.val + s.val)
    (-1 : ℤ) ^ (T + L + (n + 1 - s.val + (n - i.val) + (n + 1 - d.val))) =
      (-1) ^ (s.val + d.val + i.val + j.val) := by
  intro L T
  have h : (-1 : ℤ) ^ (T + L + (n + 1 - s.val + (n - i.val) + (n + 1 - d.val))) =
      (-1) ^ ((s.succAbove i).val + (i.predAbove s).val +
        ((d.succAbove j).val + (j.predAbove d).val)) := by
    simp only [← Int.coe_negOnePow_natCast]
    apply congrArg ((↑) : ℤˣ → ℤ)
    rw [Int.negOnePow_eq_iff]
    refine ⟨(3 * n + 1 : ℤ) - i.val - (i.predAbove s).val - (j.predAbove d).val, ?_⟩
    simp only [T, L, Nat.cast_add, Nat.cast_sub (by omega : s.val ≤ n + 1),
      Nat.cast_sub (by omega : d.val ≤ n + 1), Nat.cast_sub (by omega : i.val ≤ n),
      Nat.cast_sub (by omega : (i.predAbove s).val ≤ n),
      Nat.cast_sub (by omega : (j.predAbove d).val ≤ n)]
    omega
  rw [h, pow_add, Fin.neg_one_pow_succAbove_add_predAbove,
    Fin.neg_one_pow_succAbove_add_predAbove, neg_mul_neg, ← pow_add]
  congr 1
  omega

-- Translate the sign of the reordered quantum determinant back to the original coordinates.
private theorem quantumMinor_snocFin_pair
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A)
    (hE : E.HasMatrixUnitLieRelations) (u : K) (s d : Fin (n + 2)) (i : Fin (n + 1)) :
    E.quantumMinor u (snocFin s (snocFin i 1)) (snocFin d 1) =
      (-1 : ℤ) ^ (n + 1 - s.val + (n - i.val) + (n + 1 - d.val)) • E.quantumMinor u id id := by
  let ρ := snocFin s (snocFin i 1)
  let γ := snocFin d 1
  have hr := E.quantumMinor_comp_perm_left u id (id ∘ γ) ρ
  have hc := E.quantumMinor_comp_perm_right hE u id id γ
  have h := hr.trans (congrArg (sign ρ • ·) hc)
  rw [← mul_smul] at h
  simpa only [Function.id_comp, Units.smul_def, ρ, γ, det_sign] using h

-- The two products have the same orientation sign after regrouping the three factors.
private theorem normalize_cofactor_difference (s d : Fin (n + 2)) (i j : Fin (n + 1))
    {x y z : A}
    (h : (-1 : ℤ) ^ (n - (j.predAbove d).val + (n - (i.predAbove s).val) + (n - i.val)) • x -
      (-1 : ℤ) ^ (n - (j.predAbove d).val + (n - i.val) + (n - (i.predAbove s).val)) • y =
      (-1 : ℤ) ^ (n + 1 - s.val + (n - i.val) + (n + 1 - d.val)) • z) :
    let r := s.succAbove i
    let c := d.succAbove j
    (-1 : ℤ) ^ (c.val + r.val + (d.val + s.val)) • x -
      (-1 : ℤ) ^ (c.val + s.val + (d.val + r.val)) • y =
      (-1 : ℤ) ^ (s.val + d.val + i.val + j.val) • z := by
  intro r c
  let L := n - (j.predAbove d).val + (n - (i.predAbove s).val) + (n - i.val)
  let T := c.val + r.val + (d.val + s.val)
  have he₁ : n - (j.predAbove d).val + (n - i.val) + (n - (i.predAbove s).val) = L := by
    dsimp only [L]; omega
  have he₂ : c.val + s.val + (d.val + r.val) = T := by dsimp only [T]; omega
  rw [he₁, ← smul_sub] at h
  rw [he₂, ← smul_sub]
  have hL : (-1 : ℤ) ^ (T + L + L) = (-1) ^ T := by
    rw [add_assoc, ← two_mul, pow_add, pow_mul]; norm_num
  have hh := congrArg ((-1 : ℤ) ^ (T + L) • ·) h
  simp only [smul_smul, ← pow_add] at hh
  rw [hL, correction_sign s d i j] at hh
  exact hh

-- Move the two deleted rows to the final two positions and the deleted column to the last.
private theorem jacobi_ordering (s d : Fin (n + 2)) (i : Fin (n + 1)) :
    let R : Fin (n + 2) → Fin (n + 2) :=
      Fin.snoc (Fin.snoc (i.removeNth (s.removeNth id)) (s.succAbove i)) s
    let C : Fin (n + 2) → Fin (n + 2) := Fin.snoc (d.removeNth id) d
    R = snocFin s (snocFin i 1) ∧ C = snocFin d 1 ∧
      R ∘ ↑((snocFin s (snocFin i 1))⁻¹ * snocFin d 1) = C := by
  intro R C
  have hR : R = snocFin s (snocFin i 1) := by
    funext k
    refine Fin.lastCases (by simp [R]) (fun l ↦ ?_) k
    refine Fin.lastCases (by simp [R]) (fun h ↦ ?_) l
    simp [R, Fin.removeNth]
  have hC : C = snocFin d 1 := by
    funext k
    refine Fin.lastCases (by simp [C]) (fun l ↦ ?_) k
    simp [C, Fin.removeNth]
  refine ⟨hR, hC, ?_⟩
  rw [hR, hC, Perm.coe_mul, ← Function.comp_assoc]
  simp

-- The other order of deleting the same two coordinates gives the same surviving tuple.
private theorem jacobi_snoc_swap (s : Fin (n + 2)) (i : Fin (n + 1)) :
    Fin.snoc (i.removeNth (s.removeNth id)) s = Fin.snoc (α := fun _ ↦ Fin (n + 2))
      ((i.predAbove s).removeNth ((s.succAbove i).removeNth id))
      (((s.succAbove i).removeNth id) (i.predAbove s)) := by
  congr 1
  · exact Fin.removeNth_removeNth_eq_swap id i s
  · exact (Fin.succAbove_succAbove_predAbove s i).symm

/-- The complementary-minor identity for entries of the quantum comatrix. Delete `s` and `d`
first and then the positions `i` and `j` in the resulting row and column tuples. The second
row and column in the original coordinates are `s.succAbove i` and `d.succAbove j`. -/
theorem quantumComatrix_jacobi [HasUniqueDiv A]
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A) (hE : E.HasMatrixUnitLieRelations) (u : K)
    (s d : Fin (n + 2)) (i j : Fin (n + 1)) :
    let r := s.succAbove i
    let c := d.succAbove j
    E.quantumComatrix (u + 1) d s * E.quantumComatrix u c r -
      E.quantumComatrix (u + 1) d r * E.quantumComatrix u c s =
      (-1 : ℤ) ^ (s.val + d.val + i.val + j.val) •
        (E.quantumMinor (u + 1) id id *
          E.quantumMinor u (i.removeNth (s.removeNth id)) (j.removeNth (d.removeNth id))) := by
  intro r c
  let a := i.removeNth (s.removeNth id)
  let C : Fin (n + 2) → Fin (n + 2) := Fin.snoc (d.removeNth id) d
  let R : Fin (n + 2) → Fin (n + 2) := Fin.snoc (Fin.snoc a r) s
  let ρ := snocFin s (snocFin i 1)
  let γ := snocFin d 1
  obtain ⟨hR, hC, hcomp⟩ := jacobi_ordering s d i
  have hR' : Fin.snoc (Fin.snoc a r) s = R := rfl
  have hcomp' : R ∘ ↑(ρ⁻¹ * γ) = C := hcomp
  have hcd : j.castSucc.removeNth C =
      Fin.snoc (α := fun _ ↦ Fin (n + 2))
        ((j.predAbove d).removeNth (c.removeNth id)) ((c.removeNth id) (j.predAbove d)) := by
    have hdelete : j.castSucc.removeNth C = Fin.snoc (j.removeNth (d.removeNth id)) d :=
      Fin.removeNth_castSucc_snoc j _ _
    rw [hdelete, jacobi_snoc_swap d j]
  have h := E.quantumMinor_jacobi hE u a r s (ρ⁻¹ * γ) j
  simp only [hR', hcomp', hcd] at h
  have hinit : Fin.init C = d.removeNth id := Fin.init_snoc _ _
  rw [hinit] at h
  have hra : Fin.snoc a r = Fin.snoc (α := fun _ ↦ Fin (n + 2))
      (i.removeNth (s.removeNth id)) ((s.removeNth id) i) := rfl
  have hdet : E.quantumMinor (u + 1) R C = _ :=
    (congrArg₂ (E.quantumMinor (u + 1)) hR hC).trans
      (quantumMinor_snocFin_pair E hE (u + 1) s d i)
  rw [hra, jacobi_snoc_swap s i, hdet] at h
  simp only [quantumMinor_snoc_removeNth_left, quantumMinor_snoc_removeNth_right _ hE,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add] at h
  simpa only [quantumComatrix_apply, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add] using
    normalize_cofactor_difference s d i j h

/-- If the two comatrix row indices coincide, the alternating product of consecutive
cofactors is zero. This uses the order of the two spectral parameters even though the
comatrix row index is the same. -/
theorem quantumComatrix_jacobi_same_row [HasUniqueDiv A]
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) A) (hE : E.HasMatrixUnitLieRelations) (u : K)
    (d s r : Fin (n + 2)) :
    E.quantumComatrix (u + 1) d s * E.quantumComatrix u d r -
      E.quantumComatrix (u + 1) d r * E.quantumComatrix u d s = 0 := by
  rcases Fin.eq_self_or_eq_succAbove s r with rfl | ⟨i, rfl⟩
  · exact sub_self _
  let r := s.succAbove i
  let a := i.removeNth (s.removeNth id)
  let C : Fin (n + 2) → Fin (n + 2) := Fin.snoc (d.removeNth id) d
  let ρ := snocFin s (snocFin i 1)
  let γ := snocFin d 1
  have hcomp : (Fin.snoc (Fin.snoc a r) s) ∘ ↑(ρ⁻¹ * γ) = C := (jacobi_ordering s d i).2.2
  have h := E.quantumMinor_jacobi_last hE u a r s (ρ⁻¹ * γ)
  simp only [hcomp, Fin.removeNth_last, C, Fin.init_snoc] at h
  have hra : Fin.snoc a r = Fin.snoc (α := fun _ ↦ Fin (n + 2))
      (i.removeNth (s.removeNth id)) ((s.removeNth id) i) := rfl
  rw [hra, jacobi_snoc_swap s i] at h
  simp only [quantumMinor_snoc_removeNth_left, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← pow_add] at h
  rw [add_comm (n - i.val), ← smul_sub] at h
  have hz := (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))
  simp only [quantumComatrix_apply, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
  have hswap : (d.val + r.val) + (d.val + s.val) = (d.val + s.val) + (d.val + r.val) :=
    add_comm _ _
  rw [hswap, ← smul_sub, hz, smul_zero]

end Matrix
