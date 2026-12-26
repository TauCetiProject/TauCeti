/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Hom
public import TauCeti.Combinatorics.PlanarMatching.InsertArc
import TauCeti.Algebra.TemperleyLieb.Category.Augmentation
import TauCeti.Algebra.TemperleyLieb.Category.JonesWenzl.Coefficients

/-!
# The coefficient of a generator in the Jones–Wenzl projection

On `n + 2` strands the coefficient of the generator `e i` in the Jones–Wenzl projection is
`-[i+1] [n+1-i] / [n+2]` (`TauCeti.TLCat.coeff_jonesWenzlHom_matching_e`), with `i` counted from
`0`. With the generators numbered from `1` and `m` strands this is `-[i] [m-i] / [m]`.

By the recursion `TauCeti.TLCat.coeff_jonesWenzlHom_succ`, the coefficient on one more strand is the
sum of the coefficient on the smaller number of strands and a multiple of the coefficient of the
diagram in which the cap of the generator is removed. That diagram has a single cup among its top
points, and its coefficient is computed first
(`TauCeti.TLCat.coeff_jonesWenzlHom_nested_insertArc_top`).

## Main results

* `TauCeti.TLCat.coeff_jonesWenzlHom_nested_insertArc_top`: the coefficient of the nested matching
  with an arc inserted among the top points.
* `TauCeti.TLCat.coeff_jonesWenzlHom_matching_e`: the coefficient of a generator.

## References

* S. Morrison, *A formula for the Jones–Wenzl projections*, arXiv:1503.00384, §4.
-/

public section

open CategoryTheory

namespace TauCeti.TLCat

open TemperleyLieb PlanarMatching

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- The coefficient of the identity diagram in `f_n` is `1`. -/
@[simp]
theorem coeff_jonesWenzlHom_nested (n : ℕ) :
    (jonesWenzlHom δ n).coeff (nested n) = 1 := by
  rw [← asHom_toTLAlg_jonesWenzl, ← TLAlg.aug_apply, TLAlg.aug_toTLAlg, aug_jonesWenzl]

/-- The summand of the recursion for the coefficients at a position where the diagram is built by
inserting an arc into `x`. -/
private theorem ite_coeff_contract {y : PlanarMatching (n + 1 + (n + 1))}
    {x : PlanarMatching (n + n)} {j : Fin (n + 1)} (c : R)
    (hy : x.insertArc ⟨j, by omega⟩ = y.cast (Nat.add_add_add_comm n 1 n 1)) :
    (if (y.val.val ⟨j, by omega⟩ : ℕ) = j + 1 then
      c * (jonesWenzlHom δ n).coeff
        ((y.cast (Nat.add_add_add_comm n 1 n 1)).contract ⟨j, by omega⟩) else 0) =
      c * (jonesWenzlHom δ n).coeff x := by
  obtain ⟨h₁, h₂⟩ := insertArc_eq_iff.1 hy
  have h₁' := congrArg Fin.val h₁
  rw [Fin.castSucc_mk, coe_cast_val_apply_mk] at h₁'
  exact (ite_eq_left h₁').trans (by rw [h₂])

/-- **The coefficient of a diagram with one cup and the rest nested**: on `n + 1` strands, the
nested matching on `n` strands with an arc inserted among the top points, `i` points from the left,
has the coefficient `(-1)^(n-i) [i+1] / [n+1]` in `f_(n+1)`. -/
theorem coeff_jonesWenzlHom_nested_insertArc_top
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k)) (i : Fin (n + 1)) :
    (jonesWenzlHom δ (n + 1)).coeff
        (((nested n).insertArc ⟨2 * n - i, by omega⟩).cast (Nat.add_add_add_comm n n 1 1)) =
      (-1) ^ (n - i : ℕ) * qInt R δ (i + 1) * Ring.inverse (qInt R δ (n + 1)) := by
  have hlast (m : ℕ) (hm : IsUnit (qInt R δ (m + 1))) :
      (jonesWenzlHom δ (m + 1)).coeff
          (((nested m).insertArc ⟨2 * m - (Fin.last m : ℕ), by omega⟩).cast
            (Nat.add_add_add_comm m m 1 1)) =
        (-1) ^ (m - (Fin.last m : ℕ)) * qInt R δ ((Fin.last m : ℕ) + 1) *
          Ring.inverse (qInt R δ (m + 1)) := by
    have hy := coeff_jonesWenzlHom_nested (δ := δ) (m + 1)
    rw [nested_succ] at hy
    simpa [show 2 * m - m = m by omega, Ring.mul_inverse_cancel _ hm] using hy
  induction n with
  | zero =>
    obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
    exact hlast 0 (h _ (by simp))
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => exact hlast (n + 1) (h _ (by simp))
    | cast i =>
      have hi := i.isLt
      have hy : (((nested n).insertArc ⟨2 * n - i, by omega⟩).cast
          (Nat.add_add_add_comm n n 1 1)).insertArc ⟨n, by omega⟩ =
          (((nested (n + 1)).insertArc ⟨2 * (n + 1) - (i.castSucc : ℕ), by omega⟩).cast
            (Nat.add_add_add_comm (n + 1) (n + 1) 1 1)).cast
              (Nat.add_add_add_comm (n + 1) 1 (n + 1) 1) := by
        rw [nested_succ n]
        simp only [insertArc_cast, PlanarMatching.cast_cast, Fin.cast_mk, Fin.val_castSucc,
          show 2 * (n + 1) - (i : ℕ) = 2 * n - i + 2 by omega]
        rw [insertArc_insertArc (nested n) (i := n) (j := 2 * n - i) (by omega) (by omega)]
      rw [coeff_jonesWenzlHom_succ h, Finset.sum_eq_single (Fin.castSucc (Fin.last n)),
        ite_coeff_contract _ hy, ih fun k hk => h k (Finset.Icc_subset_Icc_right (by omega) hk)]
      · have hn := Ring.mul_inverse_cancel _ (h (n + 1) (by simp))
        simp only [Fin.val_castSucc, Fin.val_last, show n + 1 - (i : ℕ) = n - i + 1 by omega,
          pow_succ, Nat.add_sub_cancel_left, pow_zero]
        linear_combination
          (-(-1) ^ (n - i : ℕ) * qInt R δ (i + 1) * Ring.inverse (qInt R δ (n + 1 + 1))) * hn
      · intro j _ hj
        refine ite_eq_right ?_
        rw [coe_cast_val_apply_mk, coe_insertArc_val_apply_mk]
        simp only [nested_val, Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc]
        have hj' : (j : ℕ) ≠ n := fun h => hj (Fin.ext h)
        split_ifs <;> omega
      · simp

/-- The identity of quantum integers behind the coefficient of a generator. -/
private theorem qInt_add_mul_eq (δ : R) (a b : ℕ) :
    qInt R δ a + qInt R δ b * qInt R δ (a + b + 1) =
      qInt R δ (b + 1) * qInt R δ (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h₁ : qInt R δ (a + b + 1 + 1) = _ := qInt_add_two δ (a + b)
    have h₂ : qInt R δ (b + 1 + 1) = _ := qInt_add_two δ b
    rw [← add_assoc, h₁, h₂]
    linear_combination ih

/-- Removing the cap of a generator leaves the nested matching with one arc inserted among the top
points. -/
private theorem insertArc_eq_matching_e (m : ℕ) (i : Fin (m + 1)) :
    (((nested m).insertArc ⟨2 * m - i, by omega⟩).cast
      (Nat.add_add_add_comm m m 1 1)).insertArc ⟨i, by omega⟩ =
    (TLDiagCat.e (m + 2) i).diagram.matching.cast
      (Nat.add_add_add_comm (m + 1) 1 (m + 1) 1) := by
  rw [TLDiagram.matching_e_eq_insertArc, insertArc_cast, PlanarMatching.cast_cast]
  simp only [Fin.cast_mk]

/-- A bottom point of a generator is joined to the next point only at the cap, and at the last
strand when the generator does not touch it. -/
private theorem matching_e_val_ne (m : ℕ) (i : Fin (m + 1)) (y : PlanarMatching (m + 2 + (m + 2)))
    (hy : y = (TLDiagCat.e (m + 2) i).diagram.matching) (j : Fin (m + 2)) (hj : (j : ℕ) ≠ i)
    (hj' : (j : ℕ) ≠ m + 1 ∨ (i : ℕ) = m) :
    ¬(y.val.val ⟨j, j.isLt.trans_le (Nat.le_add_right _ _)⟩ : ℕ) = j + 1 := by
  rw [hy, TLDiagram.matching_e_eq_insertArc, coe_cast_val_apply_mk, coe_insertArc_val_apply_mk]
  simp only [coe_insertArc_val_apply_mk, nested_val, Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> omega

/-- The coefficient of the last generator. -/
private theorem coeff_jonesWenzlHom_matching_e_last (m : ℕ)
    (hm : ∀ k ∈ Finset.Icc 1 (m + 2), IsUnit (qInt R δ k)) :
    (jonesWenzlHom δ (m + 2)).coeff (TLDiagCat.e (m + 2) (Fin.last m)).diagram.matching =
      -(qInt R δ ((Fin.last m : ℕ) + 1) * qInt R δ (m + 1 - (Fin.last m : ℕ)) *
        Ring.inverse (qInt R δ (m + 2))) := by
  rw [coeff_jonesWenzlHom_succ hm, Finset.sum_eq_single (Fin.castSucc (Fin.last m)),
    ite_coeff_contract _ (insertArc_eq_matching_e m (Fin.last m)),
    coeff_jonesWenzlHom_nested_insertArc_top
      fun k hk => hm k (Finset.Icc_subset_Icc_right (by omega) hk)]
  · have h' := Ring.mul_inverse_cancel _ (hm (m + 1) (by simp))
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left, Nat.sub_self, pow_one,
      pow_zero, qInt_one]
    linear_combination (-qInt R δ (m + 1) * Ring.inverse (qInt R δ (m + 2))) * h'
  · exact fun j _ hj => ite_eq_right
      (matching_e_val_ne m (Fin.last m) _ rfl j (fun h => hj (Fin.ext h)) (.inr rfl))
  · simp

/-- **The coefficient of a generator in the Jones–Wenzl projection**: when `[1], …, [n+2]` are
units, the coefficient of `e i` in `f_(n+2)` is `-[i+1] [n+1-i] / [n+2]`. -/
theorem coeff_jonesWenzlHom_matching_e
    (h : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k)) (i : Fin (n + 1)) :
    (jonesWenzlHom δ (n + 2)).coeff (TLDiagCat.e (n + 2) i).diagram.matching =
      -(qInt R δ (i + 1) * qInt R δ (n + 1 - i : ℕ) * Ring.inverse (qInt R δ (n + 2))) := by
  induction n with
  | zero =>
    obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
    exact coeff_jonesWenzlHom_matching_e_last 0 h
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => exact coeff_jonesWenzlHom_matching_e_last (n + 1) h
    | cast i =>
      have hi := i.isLt
      have hstrand : PlanarMatching.insertArc (k := n + 2 + (n + 2))
          (TLDiagCat.e (n + 2) i).diagram.matching ⟨n + 2, by omega⟩ =
          (TLDiagCat.e (n + 3) i.castSucc).diagram.matching.cast
            (Nat.add_add_add_comm (n + 2) 1 (n + 2) 1) := by
        have hs := congrArg TLDiagram.matching (TLDiagCat.diagram_e_tensor_id (n + 2) i)
        have hi' : Fin.castLE (by omega) i = i.castSucc := Fin.ext (Fin.val_castLE _ _)
        rw [TLDiagram.matching_tensor_id_one, hi'] at hs
        simpa only [PlanarMatching.cast_symm] using (Equiv.eq_symm_apply _).2 hs
      have h' : ∀ k ∈ Finset.Icc 1 (n + 2), IsUnit (qInt R δ k) :=
        fun k hk => h k (Finset.Icc_subset_Icc_right (by omega) hk)
      rw [coeff_jonesWenzlHom_succ h, Fin.sum_univ_castSucc]
      refine (congrArg (_ + ·) (ite_coeff_contract (j := Fin.last (n + 2)) _ hstrand)).trans ?_
      refine (congrArg (· + _) ((Finset.sum_eq_single i.castSucc ?_ ?_).trans
        (ite_coeff_contract _ (insertArc_eq_matching_e (n + 1) i.castSucc)))).trans ?_
      · intro j _ hj
        refine ite_eq_right (matching_e_val_ne (n + 1) i.castSucc _ rfl j.castSucc
          (fun h => hj (Fin.ext h)) (.inl ?_))
        rw [Fin.val_castSucc]
        omega
      · exact fun hu => absurd (Finset.mem_univ _) hu
      rw [ih h', coeff_jonesWenzlHom_nested_insertArc_top h']
      have h₂ := Ring.mul_inverse_cancel _ (h' (n + 2) (by simp))
      have hq := qInt_add_mul_eq δ (i + 1) (n + 1 - i)
      have hs : (-1 : R) ^ (n + 1 - i : ℕ) * (-1) ^ (n + 1 - i : ℕ) = 1 := by
        rw [← mul_pow]
        simp
      rw [show (i : ℕ) + 1 + (n + 1 - i) = n + 2 by omega] at hq
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero,
        show n + 2 - (i : ℕ) = n + 1 - i + 1 by omega, pow_succ]
      linear_combination
        (-qInt R δ (i + 1) ^ 2 * Ring.inverse (qInt R δ (n + 3)) *
          Ring.inverse (qInt R δ (n + 2))) * hs -
        (qInt R δ (i + 1) * Ring.inverse (qInt R δ (n + 3)) *
          Ring.inverse (qInt R δ (n + 2))) * hq -
        (qInt R δ (i + 1) * qInt R δ (n + 1 - i + 1) * Ring.inverse (qInt R δ (n + 3))) * h₂

end TauCeti.TLCat
