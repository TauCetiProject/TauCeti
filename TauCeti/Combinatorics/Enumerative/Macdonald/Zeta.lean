/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord.BounceTouch
public import TauCeti.Combinatorics.Enumerative.Macdonald.CompositionalParking
import TauCeti.Logic.Equiv.Pi

/-!
# Diagonal reading and the zeta map for parking functions

Diagonal reading transports arbitrary corner weights in `attackCharacteristic_zeta`.
The word read in that same order has an inversion in a cell precisely for each
dinv pair. Vertical rises become corners, so the zero-corner characteristic gives
the transformed sum in `parkingPolynomial_eq_sum_bounce`. Restricting the sum by
successive bounce differences gives the compositional formula
`compositionalParkingPolynomial_eq_sum_bounce` of Proposition 2.4.

This is the path transformation of E. Carlsson and A. Mellit, *A proof of the shuffle
conjecture*, arXiv:1508.06239v3, §2.4. We use zero-based row and column numbers.
-/

public section

namespace TauCeti.DyckArea

open Finset MacdonaldParkingFunctions

noncomputable section

variable {n : ℕ} (a : DyckArea n)

open Tuple (standardize)

/-- Cells of a Dyck path are closed under taking nested intervals. -/
theorem isAttackSet_areaCells : IsAttackSet id a.areaCells where
  lt _ _ h := (a.mem_areaCells.mp h).2
  mem_of_le _ _ _ _ h hi hij hj :=
    a.mem_areaCells.mpr ⟨(a.coarea_monotone hj).trans ((a.mem_areaCells.mp h).1.trans hi), hij⟩

/-- Inserting a corner preserves interval closure. -/
theorem isAttackSet_insert_areaCells {c : Fin n × Fin n} (hc : c ∈ a.corners) :
    IsAttackSet id (insert c a.areaCells) := by
  obtain ⟨hlt, hleft, hbelow⟩ := a.mem_corners.mp hc
  have := a.apply_add_coarea c.2
  constructor
  · intro i j h
    rcases mem_insert.mp h with rfl | he
    · simp only [id_eq] at *
      omega
    exact a.isAttackSet_areaCells.lt he
  · intro i j u v h hi huv hj
    rcases mem_insert.mp h with rfl | he
    · simp only [id_eq] at *
      rcases hj.eq_or_lt with rfl | hv
      · by_cases hu : u.val < a.coarea v
        · exact mem_insert.mpr (.inl (Prod.ext (hi.antisymm (hleft u hu)).symm rfl))
        exact mem_insert.mpr (.inr (a.mem_areaCells.mpr ⟨le_of_not_gt hu, huv⟩))
      exact mem_insert.mpr (.inr (a.mem_areaCells.mpr ⟨(hbelow v hv).trans hi, huv⟩))
    exact mem_insert_of_mem (a.isAttackSet_areaCells.mem_of_le he hi huv hj)

/-- Attacks become exactly the cells between the zeta path and the diagonal. -/
@[simp↓]
theorem mem_areaCells_zeta_iff (i j : Fin n) :
    (standardize a i, standardize a j) ∈ a.zeta.areaCells ↔ attack a.toFin i j := by
  rw [mem_areaCells, ← not_lt, lt_coarea_zeta_iff, Tuple.standardize_lt_standardize_iff,
    Prod.Lex.toLex_lt_toLex, attack_iff]
  simp only [Fin.ext_iff, val_toFin]
  by_cases h : i = j
  · subst j; simp
  omega

/-- The transformed row at the rank of `j` counts the attacks ending at `j`. -/
theorem zeta_apply_standardize (j : Fin n) :
    a.zeta (standardize a j) = #{i | (i, j) ∈ attackSet a.toFin} := by
  rw [← card_filter_mem_areaCells]
  symm
  exact card_equiv (standardize a) fun i => by
    simp only [mem_filter, mem_univ, mem_attackSet, mem_areaCells_zeta_iff]

/-- Zeta transports the total number of attacks to area. -/
theorem card_attackSet_eq_area_zeta : #(attackSet a.toFin) = a.zeta.area := by
  rw [← card_areaCells]
  refine card_equiv ((standardize a).prodCongr (standardize a)) ?_
  rintro ⟨i, j⟩
  exact (mem_attackSet _).trans (a.mem_areaCells_zeta_iff i j).symm

/-- The diagonal reading of a word counts dinv as inversions in the zeta cells. -/
@[simp]
theorem attackInv_areaCells_zeta {α : Type*} [LT α] [DecidableLT α] (w : Fin n → α) :
    attackInv a.zeta.areaCells (w ∘ (standardize a).symm) = attackInv (attackSet a.toFin) w := by
  rw [attackInv_def, attackInv_def]
  symm
  refine card_equiv ((standardize a).prodCongr (standardize a)) ?_
  rintro ⟨i, j⟩
  simp only [mem_filter, mem_attackSet, Equiv.prodCongr_apply, Prod.map_apply,
    mem_areaCells_zeta_iff, Function.comp_apply, Equiv.symm_apply_apply]

/-- Successive North steps in one column correspond exactly to corners after zeta. -/
theorem mem_corners_zeta_iff (i j : Fin n) :
    (standardize a i, standardize a j) ∈ a.zeta.corners ↔ (i, j) ∈ columnSet a.toFin := by
  rw [mem_columnSet, val_toFin, val_toFin]
  exact a.mem_corners_zeta_standardize_iff i j

/-- Reading labels diagonally sends the parking condition to strict decrease
across every corner, in both directions. -/
theorem wordParking_iff_corners_zeta {m : ℕ} (w : Fin n → Fin m) :
    wordParking a.toFin w ↔
      ∀ c ∈ a.zeta.corners, w ((standardize a).symm c.2) < w ((standardize a).symm c.1) := by
  rw [wordParking_iff_forall_mem_columnSet (by simpa using a.apply_le)]
  simp only [Prod.forall]
  conv_rhs => rw [(standardize a).surjective.forall₂]
  simp only [mem_corners_zeta_iff, Equiv.symm_apply_apply]

/-- Diagonal reading preserves the characteristic with arbitrary corner weights
pulled back along the diagonal reading permutation. -/
@[simp]
theorem attackCharacteristic_zeta {R : Type*} [CommSemiring R] (m : ℕ)
    (wt : Fin n × Fin n → R) (r : R) :
    attackCharacteristic m a.zeta.areaCells a.zeta.corners wt r =
      attackCharacteristic m (attackSet a.toFin) (columnSet a.toFin)
        (wt ∘ (standardize a).prodCongr (standardize a)) r := by
  classical
  rw [attackCharacteristic_def, attackCharacteristic_def]
  symm
  refine Fintype.sum_equiv ((standardize a).arrowCongr (Equiv.refl (Fin m))) _ _ fun w => ?_
  rw [Equiv.arrowCongr_refl_right_apply, attackInv_areaCells_zeta]
  congr 1
  · congr 2
    refine prod_equiv ((standardize a).prodCongr (standardize a)) ?_ (fun _ _ => rfl)
    rintro ⟨i, j⟩
    simp only [mem_filter, Equiv.prodCongr_apply, Prod.map_apply, mem_corners_zeta_iff,
      Function.comp_apply, Equiv.symm_apply_apply]
  · exact (Equiv.prod_comp (standardize a).symm (fun i => MvPolynomial.X (R := R) (w i))).symm

end

end TauCeti.DyckArea

namespace TauCeti.MacdonaldParkingFunctions

open TauCeti.DyckArea

/-- The ordinary parking polynomial in the transformed path model, with the
bounce weight and zero weights at all corners. -/
theorem parkingPolynomial_eq_sum_bounce (n m : ℕ) :
    parkingPolynomial n m = ∑ a : TauCeti.DyckArea n,
      MvPolynomial.C (t ^ a.bounce) * attackCharacteristic m a.areaCells a.corners 0 q := by
  classical
  rw [parkingPolynomial_eq_sum_attackCharacteristic, sum_filter_dyckArea,
    ← Equiv.sum_comp (zetaEquiv n) (fun a =>
      MvPolynomial.C (t ^ a.bounce) * attackCharacteristic m a.areaCells a.corners 0 q)]
  simp only [zetaEquiv_apply, bounce_zeta, attackCharacteristic_zeta, area_toFin]
  rfl

/-- Carlsson–Mellit (2.5) in a finite alphabet. The paths contributing to
`D_α` in the transformed model have successive bounce differences `α`.
Zero weights at every corner impose the transported parking condition. -/
theorem compositionalParkingPolynomial_eq_sum_bounce {n : ℕ} (α : Composition n) (m : ℕ) :
    compositionalParkingPolynomial α m =
      ∑ a : TauCeti.DyckArea n with a.bounceTouchComposition = α,
        MvPolynomial.C (t ^ a.bounce) * attackCharacteristic m a.areaCells a.corners 0 q := by
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic]
  refine Finset.sum_equiv (zetaEquiv n) (fun a => by simp) fun a _ => ?_
  rw [zetaEquiv_apply, bounce_zeta, attackCharacteristic_zeta]
  rfl

end TauCeti.MacdonaldParkingFunctions
