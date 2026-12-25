/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord.AreaSequence
public import TauCeti.Combinatorics.Enumerative.Macdonald.ParkingPolynomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Compositional parking polynomials

A Dyck path of size `n` cuts `n` into its touch composition, whose blocks are the gaps between the
successive points at which the path touches the diagonal. Grouping the parking words by the touch
composition `α` of their path refines the parking polynomial into the *compositional parking
polynomials* `D_α`. They are the combinatorial side of the compositional shuffle theorem, whose
other side applies a product of creation operators indexed by `α` to `1`.

Area sequences occur in two forms: the bundled `ℕ`-valued sequences `TauCeti.DyckArea n`, which
carry the bijection with Dyck words and the touch composition, and the predicate
`MacdonaldParkingFunctions.DyckArea` on `Fin n`-valued sequences, which carries the attacks and the
parking words. This file identifies the two.

## Main definitions

* `dyckAreaEquiv n`: the bundled area sequences are the `Fin n`-valued Dyck area sequences.
* `compositionalParkingPolynomial α m`: the polynomial `D_α` in `m` letters.

## Main results

* `sum_compositionalParkingPolynomial`: the `D_α` sum to the parking polynomial.
* `compositionalParkingPolynomial_isSymmetric`, `compositionalParkingPolynomial_isHomogeneous`,
  `aeval_snoc_zero_compositionalParkingPolynomial`: `D_α` is symmetric, homogeneous of degree `n`
  and stable in the alphabet.
* `compositionalParkingPolynomial_eq_sum_increasing`: `D_α` may be computed with labels increasing
  in the columns instead of decreasing.
* `compositionalParkingPolynomial_of_blocks_eq_one_two` and
  `compositionalParkingPolynomial_of_blocks_eq_two_one`: the values of `D_(1,2)` and `D_(2,1)`,
  which differ and so detect the order in which touch compositions are read.
* `parkingPolynomial_two`: the parking polynomial of size two.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3, §2.
* J. Haglund, J. Morse and M. Zabrocki, *A compositional shuffle conjecture specifying touch points
  of the Dyck path*, arXiv:1008.0828v2.
-/

public section

namespace TauCeti.MacdonaldParkingFunctions

noncomputable section

open Finset MvPolynomial

variable {n m : ℕ}

/-! ### The two carriers of area sequences -/

/-- The bundled `ℕ`-valued area sequences of size `n` are the `Fin n`-valued sequences satisfying
`MacdonaldParkingFunctions.DyckArea`. -/
def dyckAreaEquiv (n : ℕ) : TauCeti.DyckArea n ≃ {a : Fin n → Fin n // DyckArea a} where
  toFun a := ⟨fun j ↦ ⟨a j, (a.apply_le j).trans_lt j.isLt⟩,
    (dyckArea_iff _).mpr ⟨a.apply_le, fun _ _ ↦ a.apply_le_apply_add_one⟩⟩
  invFun a := ⟨fun j ↦ a.val j,
    fun j hj ↦ Nat.le_zero.mp (hj ▸ ((dyckArea_iff _).mp a.property).1 j),
    ((dyckArea_iff _).mp a.property).2⟩
  left_inv _ := TauCeti.DyckArea.ext fun _ ↦ rfl
  right_inv _ := rfl

@[simp]
theorem val_dyckAreaEquiv_apply (a : TauCeti.DyckArea n) (j : Fin n) :
    ((dyckAreaEquiv n a).val j).val = a j :=
  (rfl)

@[simp]
theorem dyckAreaEquiv_symm_apply (a : {a : Fin n → Fin n // DyckArea a}) (j : Fin n) :
    (dyckAreaEquiv n).symm a j = (a.val j).val :=
  (rfl)

/-- The two definitions of the area of a Dyck path agree. -/
@[simp]
theorem area_dyckAreaEquiv (a : TauCeti.DyckArea n) : area (dyckAreaEquiv n a).val = a.area := by
  simp [area_def, TauCeti.DyckArea.area_def]

/-- The attacks of a path in terms of its bundled area sequence. -/
theorem attack_dyckAreaEquiv_iff (a : TauCeti.DyckArea n) (i j : Fin n) :
    attack (dyckAreaEquiv n a).val i j ↔ (i < j ∧ a i = a j) ∨ (j < i ∧ a j = a i + 1) := by
  simp [attack_iff, Fin.ext_iff]

/-- A parking word on a path is a word whose labels decrease along successive North steps in the
same column, that is, of the same coarea. -/
theorem wordParking_dyckAreaEquiv_iff (a : TauCeti.DyckArea n) (w : Fin n → Fin m) :
    wordParking (dyckAreaEquiv n a).val w ↔
      ∀ i j : Fin n, j.val = i.val + 1 → a.coarea i = a.coarea j → w j < w i := by
  simp only [wordParking_iff, val_dyckAreaEquiv_apply, TauCeti.DyckArea.coarea_def]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ imp_congr_left ?_
  have hi := a.apply_le i
  have hj := a.apply_le j
  omega

/-! ### Compositional parking polynomials -/

open Classical in
/-- The **compositional parking polynomial** `D_α` in `m` letters: the sum of
`t ^ area * q ^ dinv` times the monomial of the word, over the Dyck paths with touch composition `α`
and their parking words. The blocks of `α` are read along the path from the lower left. -/
def compositionalParkingPolynomial (α : Composition n) (m : ℕ) : ParkingPoly m :=
  ∑ a : TauCeti.DyckArea n with a.touchComposition = α,
    ∑ w : Fin n → Fin m with wordParking (dyckAreaEquiv n a).val w,
      C (q ^ wordDinv (dyckAreaEquiv n a).val w * t ^ a.area) * ∏ i, X (w i)

open Classical in
/-- `compositionalParkingPolynomial` as a double sum over Dyck paths and parking words. -/
theorem compositionalParkingPolynomial_def (α : Composition n) (m : ℕ) :
    compositionalParkingPolynomial α m = ∑ a : TauCeti.DyckArea n with a.touchComposition = α,
      ∑ w : Fin n → Fin m with wordParking (dyckAreaEquiv n a).val w,
        C (q ^ wordDinv (dyckAreaEquiv n a).val w * t ^ a.area) * ∏ i, X (w i) :=
  (rfl)

/-- `D_α` as a sum over Dyck paths of characteristic functions of attack sets, weighted by area. -/
theorem compositionalParkingPolynomial_eq_sum_attackCharacteristic (α : Composition n) (m : ℕ) :
    compositionalParkingPolynomial α m = ∑ a : TauCeti.DyckArea n with a.touchComposition = α,
      C (t ^ a.area) * attackCharacteristic m (attackSet (dyckAreaEquiv n a).val)
        (columnSet (dyckAreaEquiv n a).val) 0 q := by
  classical
  rw [compositionalParkingPolynomial_def]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_wordParking_eq_attackCharacteristic
    ((dyckArea_iff _).mp (dyckAreaEquiv n a).property).1, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [mul_comm (q ^ _), C_mul, mul_assoc]

/-- The compositional parking polynomials refine the parking polynomial: their sum over all
compositions of `n` is the parking polynomial of size `n`. -/
@[simp]
theorem sum_compositionalParkingPolynomial (n m : ℕ) :
    ∑ α : Composition n, compositionalParkingPolynomial α m = parkingPolynomial n m := by
  classical
  simp only [compositionalParkingPolynomial_eq_sum_attackCharacteristic]
  rw [sum_fiberwise, parkingPolynomial_eq_sum_attackCharacteristic,
    sum_subtype (p := DyckArea) _ (fun _ ↦ mem_filter_univ _)]
  exact Fintype.sum_equiv (dyckAreaEquiv n) _ _ fun a ↦ by rw [area_dyckAreaEquiv]

/-- **The compositional parking polynomials are symmetric** in the variables of the alphabet. -/
theorem compositionalParkingPolynomial_isSymmetric (α : Composition n) (m : ℕ) :
    (compositionalParkingPolynomial α m).IsSymmetric := by
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic]
  exact (symmetricSubalgebra (Fin m) Coefficients).sum_mem fun _ _ ↦
    (IsSymmetric.C _).mul (attackCharacteristic_attackSet_isSymmetric _ 0 q)

/-- The compositional parking polynomial of a composition of `n` is homogeneous of degree `n`. -/
theorem compositionalParkingPolynomial_isHomogeneous (α : Composition n) (m : ℕ) :
    (compositionalParkingPolynomial α m).IsHomogeneous n := by
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic]
  refine IsHomogeneous.sum _ _ _ fun a _ ↦ ?_
  simpa using (attackCharacteristic_isHomogeneous (m := m) (attackSet (dyckAreaEquiv n a).val)
    (columnSet (dyckAreaEquiv n a).val) 0 q).C_mul (t ^ a.area)

/-- The compositional parking polynomials are stable: setting the last of `m + 1` variables to zero
gives the compositional parking polynomial in `m` variables. -/
theorem aeval_snoc_zero_compositionalParkingPolynomial (α : Composition n) (m : ℕ) :
    aeval (Fin.snoc (X : Fin m → ParkingPoly m) 0) (compositionalParkingPolynomial α (m + 1)) =
      compositionalParkingPolynomial α m := by
  simp only [compositionalParkingPolynomial_eq_sum_attackCharacteristic, map_sum, map_mul,
    aeval_snoc_zero_attackCharacteristic, algHom_C, algebraMap_eq]

/-! ### Labels increasing in the columns -/

/-- `D_α` in the convention of labels increasing in the columns: the words increase along successive
North steps in one column, and `dinv` counts the attacks along which the labels increase. -/
theorem compositionalParkingPolynomial_eq_sum_increasing (α : Composition n) (m : ℕ) :
    compositionalParkingPolynomial α m = ∑ a : TauCeti.DyckArea n with a.touchComposition = α,
      ∑ w : Fin n → Fin m with ∀ c ∈ columnSet (dyckAreaEquiv n a).val, w c.1 < w c.2,
        C (q ^ #{e ∈ attackSet (dyckAreaEquiv n a).val | w e.1 < w e.2} * t ^ a.area) *
          ∏ i, X (w i) := by
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_increasing_eq_attackCharacteristic, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [mul_comm (q ^ _), C_mul, mul_assoc]

/-! ### Small sizes -/

/-- If `a` is the only Dyck path with touch composition `α`, with attacks `E` and pairs of
successive rows in the same column `K`, then `D_α` is the sum over the parking words of `a`. -/
private theorem compositionalParkingPolynomial_eq_of_forall {α : Composition n}
    (a : TauCeti.DyckArea n) (E K : Finset (Fin n × Fin n))
    (ha : ∀ j, a j = 0 ↔ j.castSucc ∈ α.boundaries)
    (hE : ∀ i j, (i, j) ∈ E ↔ (i < j ∧ a i = a j) ∨ (j < i ∧ a j = a i + 1))
    (hK : ∀ i j, (i, j) ∈ K ↔ j.val = i.val + 1 ∧ a j = a i + 1)
    (h : ∀ b : TauCeti.DyckArea n, (∀ j, b j = 0 ↔ j.castSucc ∈ α.boundaries) → b = a) (m : ℕ) :
    compositionalParkingPolynomial α m = C (t ^ a.area) *
      ∑ w : Fin n → Fin m with ∀ c ∈ K, w c.2 < w c.1, C (q ^ attackInv E w) * ∏ i, X (w i) := by
  obtain rfl : attackSet (dyckAreaEquiv n a).val = E := by
    ext ⟨i, j⟩
    rw [mem_attackSet, attack_dyckAreaEquiv_iff, hE]
  obtain rfl : columnSet (dyckAreaEquiv n a).val = K := by
    ext ⟨i, j⟩
    rw [mem_columnSet, val_dyckAreaEquiv_apply, val_dyckAreaEquiv_apply, hK]
  rw [compositionalParkingPolynomial_eq_sum_attackCharacteristic, ← attackCharacteristic_zero]
  refine sum_eq_single_of_mem a ?_ fun b hb hne ↦ (hne ?_).elim
  · simpa [TauCeti.DyckArea.touchComposition_eq_iff] using ha
  · exact h b ((b.touchComposition_eq_iff).mp (mem_filter.mp hb).2)

/-- The compositional parking polynomial of the empty composition is `1`. -/
@[simp]
theorem compositionalParkingPolynomial_zero (α : Composition 0) (m : ℕ) :
    compositionalParkingPolynomial α m = 1 := by
  rw [compositionalParkingPolynomial_eq_of_forall ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩ ∅ ∅
    (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    fun _ _ ↦ TauCeti.DyckArea.ext fun j ↦ j.elim0]
  simp [TauCeti.DyckArea.area_def]

/-- The parking polynomial of size zero is `1`. -/
@[simp]
theorem parkingPolynomial_zero (m : ℕ) : parkingPolynomial 0 m = 1 := by
  simp [← sum_compositionalParkingPolynomial, composition_card]

/-- The compositional parking polynomial `D_(1,1)`. It equals `m_(2) + (1 + q) m_(1,1)`. -/
theorem compositionalParkingPolynomial_of_blocks_eq_one_one {α : Composition 2}
    (hα : α.blocks = [1, 1]) (m : ℕ) :
    compositionalParkingPolynomial α m =
      psum (Fin m) Coefficients 2 + C (1 + q) * esymm (Fin m) Coefficients 2 := by
  obtain rfl : α = ⟨[1, 1], by decide, by decide⟩ := Composition.ext hα
  let a : TauCeti.DyckArea 2 := ⟨![0, 0], by decide, by decide⟩
  have ha : a.area = 0 := by simp [a, TauCeti.DyckArea.area_def]
  have hpsum : psum (Fin m) Coefficients 2 = ∑ w : Fin 2 → Fin m with w 0 = w 1, ∏ i, X (w i) := by
    rw [sum_filter, ← (finTwoArrowEquiv (Fin m)).symm.sum_comp]
    simp [Fintype.sum_prod_type, psum, sq]
  have h₁ := esymm_eq_sum_strictMono_comp (Fin m) Coefficients 2 (Equiv.refl _)
  have h₂ := esymm_eq_sum_strictMono_comp (Fin m) Coefficients 2 (Equiv.swap 0 1)
  rw [compositionalParkingPolynomial_eq_of_forall a {(0, 1)} ∅
    (by decide) (by decide) (by decide) (fun b hb ↦ ?_), ha, C_add, add_mul,
    C_1, one_mul]
  · nth_rw 1 [h₁]
    rw [h₂, hpsum]
    simp only [sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w _ ↦ ?_
    rcases lt_trichotomy (w 0) (w 1) with h | h | h
    · simp [attackInv_def, Fin.strictMono_iff_lt_succ, filter_singleton, h, h.not_gt, h.ne]
    · simp [attackInv_def, Fin.strictMono_iff_lt_succ, filter_singleton, h]
    · simp [attackInv_def, Fin.strictMono_iff_lt_succ, filter_singleton, h, h.not_gt, h.ne']
  · have h₁ : b 1 = 0 := (hb 1).mpr (by decide)
    ext j
    fin_cases j <;> simp [a, h₁]

/-- The compositional parking polynomial `D_(2)`. It equals `t m_(1,1)`. -/
theorem compositionalParkingPolynomial_of_blocks_eq_two {α : Composition 2}
    (hα : α.blocks = [2]) (m : ℕ) :
    compositionalParkingPolynomial α m = C t * esymm (Fin m) Coefficients 2 := by
  obtain rfl : α = ⟨[2], by decide, by decide⟩ := Composition.ext hα
  let a : TauCeti.DyckArea 2 := ⟨![0, 1], by decide, by decide⟩
  have ha : a.area = 1 := by simp [a, TauCeti.DyckArea.area_def]
  rw [compositionalParkingPolynomial_eq_of_forall a ∅ {(0, 1)}
    (by decide) (by decide) (by decide) (fun b hb ↦ ?_), ha,
    esymm_eq_sum_strictMono_comp _ _ 2 (Equiv.swap 0 1)]
  · simp [Fin.strictMono_iff_lt_succ]
  · have h₁ : b 1 ≠ 0 := fun h ↦ absurd ((hb 1).mp h) (by decide)
    have h₁' := b.apply_le 1
    ext j
    fin_cases j
    · simp [a]
    · simp [a] at h₁' ⊢
      omega

/-- The compositional parking polynomial `D_(1,2)`. Since `e₁ e₂ - e₃ = s_(2,1)` and
`e₃ = s_(1,1,1)`, it is the Schur expansion `t s_(2,1) + q t s_(1,1,1)`. -/
theorem compositionalParkingPolynomial_of_blocks_eq_one_two {α : Composition 3}
    (hα : α.blocks = [1, 2]) (m : ℕ) :
    compositionalParkingPolynomial α m =
      C t * (esymm (Fin m) Coefficients 1 * esymm (Fin m) Coefficients 2 -
        esymm (Fin m) Coefficients 3) + C (q * t) * esymm (Fin m) Coefficients 3 := by
  obtain rfl : α = ⟨[1, 2], by decide, by decide⟩ := Composition.ext hα
  let a : TauCeti.DyckArea 3 := ⟨![0, 0, 1], by decide, by decide⟩
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv.trans (Equiv.swap 1 2)
  have ha : a.area = 1 := by simp [a, TauCeti.DyckArea.area_def, Fin.sum_univ_succ]
  rw [compositionalParkingPolynomial_eq_of_forall a {(0, 1)} {(1, 2)}
    (by decide) (by decide) (by decide) (fun b hb ↦ ?_), ha,
    esymm_mul_esymm _ _ 1 2 e,
    esymm_eq_sum_strictMono_comp _ _ 3 (Equiv.swap 0 2)]
  · simp only [sum_filter, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ ↦ ?_
    have hw₁ : StrictMono (w ∘ e ∘ Sum.inl) := Subsingleton.strictMono _
    have hw₂ : StrictMono (w ∘ e ∘ Sum.inr) ↔ w 2 < w 1 := by
      simp [Fin.strictMono_iff_lt_succ, show e (.inr 0) = 2 by decide,
        show e (.inr 1) = 1 by decide]
    have hw₃ : StrictMono (w ∘ Equiv.swap 0 2) ↔ w 2 < w 1 ∧ w 1 < w 0 := by
      simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, Equiv.swap_apply_def]
    by_cases h : w 2 < w 1 <;> by_cases h' : w 1 < w 0 <;>
      simp [attackInv_def, filter_singleton, hw₁, hw₂, hw₃, h, h']
    ring
  · have h₁ : b 1 = 0 := (hb 1).mpr (by decide)
    have h₂ : b 2 ≠ 0 := fun h ↦ absurd ((hb 2).mp h) (by decide)
    have h₂' := b.apply_le_apply_add_one (i := 1) (j := 2) rfl
    ext j
    fin_cases j
    · simp [a]
    · simp [a, h₁]
    · simp [a] at h₂' ⊢
      omega

/-- The compositional parking polynomial `D_(2,1)`. Since `e₁ e₂ - e₃ = s_(2,1)` and
`e₃ = s_(1,1,1)`, it is the Schur expansion `q t s_(2,1) + q² t s_(1,1,1)`. -/
theorem compositionalParkingPolynomial_of_blocks_eq_two_one {α : Composition 3}
    (hα : α.blocks = [2, 1]) (m : ℕ) :
    compositionalParkingPolynomial α m =
      C (q * t) * (esymm (Fin m) Coefficients 1 * esymm (Fin m) Coefficients 2 -
        esymm (Fin m) Coefficients 3) + C (q ^ 2 * t) * esymm (Fin m) Coefficients 3 := by
  obtain rfl : α = ⟨[2, 1], by decide, by decide⟩ := Composition.ext hα
  let a : TauCeti.DyckArea 3 := ⟨![0, 1, 0], by decide, by decide⟩
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv.trans (Equiv.swap 0 2)
  have ha : a.area = 1 := by simp [a, TauCeti.DyckArea.area_def, Fin.sum_univ_succ]
  rw [compositionalParkingPolynomial_eq_of_forall a {(0, 2), (2, 1)} {(0, 1)}
    (by decide) (by decide) (by decide) (fun b hb ↦ ?_), ha,
    esymm_mul_esymm _ _ 1 2 e,
    esymm_eq_sum_strictMono_comp _ _ 3 (finRotate 3)]
  · simp only [sum_filter, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ ↦ ?_
    have hw₁ : StrictMono (w ∘ e ∘ Sum.inl) := Subsingleton.strictMono _
    have hw₂ : StrictMono (w ∘ e ∘ Sum.inr) ↔ w 1 < w 0 := by
      simp [Fin.strictMono_iff_lt_succ, show e (.inr 0) = 1 by decide,
        show e (.inr 1) = 0 by decide]
    have hw₃ : StrictMono (w ∘ finRotate 3) ↔ w 1 < w 2 ∧ w 2 < w 0 := by
      simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ]
    by_cases h : w 1 < w 0
    · by_cases h' : w 1 < w 2 <;> by_cases h'' : w 2 < w 0 <;>
        first
        | omega
        | simp [attackInv_def, filter_insert, filter_singleton, hw₁, hw₂, hw₃, h, h', h'']; ring
    · have h' : ¬(w 1 < w 2 ∧ w 2 < w 0) := fun h' ↦ h (h'.1.trans h'.2)
      simp [hw₁, hw₂, hw₃, h, h']
  · have h₁ : b 1 ≠ 0 := fun h ↦ absurd ((hb 1).mp h) (by decide)
    have h₁' := b.apply_le 1
    have h₂ : b 2 = 0 := (hb 2).mpr (by decide)
    ext j
    fin_cases j
    · simp [a]
    · simp [a] at h₁' ⊢
      omega
    · simp [a, h₂]

/-- The parking polynomial of size two is `m_(2) + (1 + q + t) m_(1,1)`. -/
theorem parkingPolynomial_two (m : ℕ) :
    parkingPolynomial 2 m = (∑ i : Fin m, X i ^ 2) +
      C (1 + q + t) * ∑ ij : Fin m × Fin m with ij.1 < ij.2, X ij.1 * X ij.2 := by
  have hs : ∑ ij : Fin m × Fin m with ij.1 < ij.2, X ij.1 * X ij.2 =
      esymm (Fin m) Coefficients 2 := by
    rw [esymm_eq_sum_strictMono]
    refine sum_equiv (finTwoArrowEquiv (Fin m)).symm (fun x ↦ ?_) fun x _ ↦ ?_
    · simp [Fin.strictMono_iff_lt_succ]
    · simp
  have hα (α : Composition 2) : α = Composition.ones 2 ∨ α = Composition.single 2 two_pos := by
    rw [Composition.eq_ones_iff_length, Composition.eq_single_iff_length]
    have := α.length_le
    have := α.length_pos_iff.mpr two_pos
    omega
  rw [← sum_compositionalParkingPolynomial, Fintype.sum_eq_add (Composition.ones 2)
    (Composition.single 2 two_pos) (by decide) fun α h ↦ ((hα α).elim h.1 h.2).elim,
    compositionalParkingPolynomial_of_blocks_eq_one_one (by simp),
    compositionalParkingPolynomial_of_blocks_eq_two (by simp), hs, psum, add_assoc, ← add_mul,
    ← C_add]

end

end TauCeti.MacdonaldParkingFunctions
