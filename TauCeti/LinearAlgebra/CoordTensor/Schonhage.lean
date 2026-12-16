/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.BorderRank
public import TauCeti.LinearAlgebra.CoordTensor.MatrixMultiplication
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Schönhage's example

Schönhage's example combines a `k × n` outer product with an independent scalar product
of length `m`. For `k = n = 4` and `m = 9` over a field, 25 exact bilinear products are
necessary, yet 17 approximate products suffice. This saving is an input to the
application of Schönhage's asymptotic sum inequality to matrix multiplication.

## Main results

* `TauCeti.CoordTensor.tensorRank_mmRect_add_mmRect`: the exact tensor rank is `k * n + m`
  over any nontrivial commutative semiring.
* `TauCeti.CoordTensor.hasBorderDecomposition_mmRect_add_mmRect`: when
  `m = (k - 1) * (n - 1)`, there is a degree-two approximation with `k * n + 1` terms
  over any commutative ring, including when either outer dimension is zero.
* `TauCeti.CoordTensor.borderRank_mmRect_add_mmRect_le`: the resulting border rank bound.

## References

* A. Schönhage, *Partial and total matrix multiplication*, SIAM J. Comput. 10 (1981).
* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys
  5 (2013), Lemma 7.1, pp. 29–30.
-/

open Matrix Polynomial Sum

namespace TauCeti.CoordTensor

universe u

variable {F : Type u} {k n m r : ℕ}

-- Drop the singleton indices and read the output pair in input order.
private def leftIndex (k m : ℕ) : (Fin k ⊕ Fin m) ≃ Fin (k * 1 + 1 * m) :=
  (Equiv.sumCongr ((Equiv.prodUnique _ _).symm.trans finProdFinEquiv)
    ((Equiv.uniqueProd _ _).symm.trans finProdFinEquiv)).trans finSumFinEquiv

private def rightIndex (n m : ℕ) : (Fin n ⊕ Fin m) ≃ Fin (1 * n + m * 1) :=
  (Equiv.sumCongr ((Equiv.uniqueProd _ _).symm.trans finProdFinEquiv)
    ((Equiv.prodUnique _ _).symm.trans finProdFinEquiv)).trans finSumFinEquiv

private def outputIndex (k n : ℕ) : (Fin k × Fin n ⊕ Fin 1) ≃ Fin (n * k + 1 * 1) :=
  (Equiv.sumCongr ((Equiv.prodComm _ _).trans finProdFinEquiv) (Equiv.refl _)).trans
    finSumFinEquiv

private def entry (F : Type*) [Zero F] [One F] :
    (Fin k ⊕ Fin m) → (Fin n ⊕ Fin m) → (Fin k × Fin n ⊕ Fin 1) → F
  | inl i, inl j, inl p => if (i, j) = p then 1 else 0
  | inr u, inr v, inr _ => if u = v then 1 else 0
  | _, _, _ => 0

private theorem coeff_mmRect_add_mmRect [AddZeroClass F] [One F] (k n m : ℕ) :
    ∀ x, (mmRect F k 1 n + mmRect F 1 m 1).coeff x =
      entry F ((leftIndex k m).symm (x 0)) ((rightIndex n m).symm (x 1))
        ((outputIndex k n).symm (x 2)) := by
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
  refine (leftIndex k m).surjective.forall.mpr fun i =>
    (rightIndex n m).surjective.forall.mpr fun j =>
    (outputIndex k n).surjective.forall.mpr fun p => ?_
  -- On dependent tuples the three projections of Fin.cons reduce definitionally.
  refine Eq.trans (coeff_add _ _ _) (Eq.trans (b := entry F i j p) ?_ ?_)
  · cases i <;> cases j <;> cases p <;>
      simp only [leftIndex, rightIndex, outputIndex, Equiv.trans_apply, Equiv.sumCongr_apply,
        map_inl, map_inr, Equiv.prodUnique_symm_apply, Equiv.uniqueProd_symm_apply,
        Fin.default_eq_zero, Equiv.prodComm_apply, Equiv.refl_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    case inl.inl.inl i j p =>
      have hi := (finProdFinEquiv (i, (0 : Fin 1))).isLt
      have hj := (finProdFinEquiv ((0 : Fin 1), j)).isLt
      have hp := (finProdFinEquiv p.swap).isLt
      rw [dite_eq_left (by intro a; fin_cases a <;> assumption),
        dite_eq_right (fun h => hi.not_ge (h 0)), add_zero]
      -- The dependent casts into the first block reduce to the original pair indices.
      refine (mmRectArray_apply F k 1 n (finProdFinEquiv (i, 0)) (finProdFinEquiv (0, j))
        (finProdFinEquiv p.swap)).trans ?_
      rcases p with ⟨u, v⟩
      simp [entry, and_comm, eq_comm]
    case inr.inr.inr u v w =>
      have hu := Nat.le_add_right (k * 1) (finProdFinEquiv ((0 : Fin 1), u)).val
      have hv := Nat.le_add_right (1 * n) (finProdFinEquiv (v, (0 : Fin 1))).val
      have hw := Nat.le_add_right (n * k) w.val
      rw [dite_eq_right (fun h => hu.not_gt (h 0)),
        dite_eq_left (by intro a; fin_cases a <;> assumption), zero_add]
      refine Eq.trans (b := mmRectArray F 1 m 1 (finProdFinEquiv (0, u))
        (finProdFinEquiv (v, 0)) w) ?_ (by
          rw [mmRectArray_apply, entry]
          simp [Fin.fin_one_eq_zero])
      -- The second block reads the array after subtracting each offset.
      refine congr (congrArg₂ (mmRectArray F 1 m 1) ?_ ?_) ?_ <;>
        exact Fin.ext (Nat.add_sub_cancel_left _ _)
    all_goals
      rename_i i j p
      rw [dite_eq_right, dite_eq_right, zero_add]
      · rfl
      · intro h
        first | exact (h 0).not_gt (finProdFinEquiv (i, (0 : Fin 1))).isLt
              | exact (h 1).not_gt (finProdFinEquiv ((0 : Fin 1), j)).isLt
              | exact (h 2).not_gt (finProdFinEquiv p.swap).isLt
      · intro h
        first | exact (h 0).not_ge (Nat.le_add_right _ _)
              | exact (h 1).not_ge (Nat.le_add_right _ _)
              | exact (h 2).not_ge (Nat.le_add_right _ _)
  · congr 1 <;> exact (Equiv.symm_apply_apply _ _).symm

-- The three coordinates of each unit entry, shared by both rank bounds.
private def leftCoord (p : Fin k × Fin n ⊕ Fin m) := p.map Prod.fst id

private def rightCoord (p : Fin k × Fin n ⊕ Fin m) := p.map Prod.snd id

private def outputCoord (p : Fin k × Fin n ⊕ Fin m) := p.map id (fun _ => (0 : Fin 1))

private theorem tensorRank_add_le [CommSemiring F] (k n m : ℕ) :
    (mmRect F k 1 n + mmRect F 1 m 1).tensorRank ≤ k * n + m := by
  let A : (Fin k ⊕ Fin m) → (Fin k × Fin n ⊕ Fin m) → F :=
    fun x t => if x = leftCoord t then 1 else 0
  let B : (Fin n ⊕ Fin m) → (Fin k × Fin n ⊕ Fin m) → F :=
    fun y t => if y = rightCoord t then 1 else 0
  let D : (Fin k × Fin n ⊕ Fin 1) → (Fin k × Fin n ⊕ Fin m) → F :=
    fun z t => if z = outputCoord t then 1 else 0
  have h (x y z) : entry F x y z = ∑ t, A x t * B y t * D z t := by
    cases x <;> cases y <;> cases z <;>
      simp only [Fintype.sum_sum_type, A, B, D, leftCoord, rightCoord, outputCoord, entry,
        map_inl, map_inr, inl.injEq, inr.injEq, id_eq, Fin.fin_one_eq_zero, reduceCtorEq,
        ↓reduceIte, mul_ite, mul_one, mul_zero, ite_self, Finset.sum_ite_eq, Finset.mem_univ,
        Finset.sum_const_zero, add_zero, zero_add]
    simp [Prod.ext_iff, ← ite_and, and_comm]
  have hc : Fintype.card (Fin k × Fin n ⊕ Fin m) = k * n + m := by simp
  rw [← hc]
  -- The three dependent projections of Fin.cons reduce to the displayed matrices.
  refine tensorRank_le_card
    (Fin.cons (Matrix.of fun i => A ((leftIndex k m).symm i))
      (Fin.cons (Matrix.of fun j => B ((rightIndex n m).symm j))
        (Fin.cons (Matrix.of fun p => D ((outputIndex k n).symm p)) finZeroElim)))
    (funext fun x => ?_)
  rw [coeff_mmRect_add_mmRect, h]
  simp only [Fin.prod_univ_three]
  rfl

-- If 1 has an additive inverse, pass to a residue field. Otherwise expand the
-- product of all unit entries and choose a summand with no additive inverse.
-- Reusing a term would make that summand a multiple of a summand of zero.
private theorem le_or_exists_field_of_decomposition [CommSemiring F] [Nontrivial F]
    (A : (Fin k ⊕ Fin m) → Fin r → F) (B : (Fin n ⊕ Fin m) → Fin r → F)
    (D : (Fin k × Fin n ⊕ Fin 1) → Fin r → F)
    (h : ∀ x y z, ∑ t, A x t * B y t * D z t = entry F x y z) :
    k * n + m ≤ r ∨ ∃ (K : Type u) (_ : Field K), Nonempty (F →+* K) := by
  by_cases h₁ : IsAddUnit (1 : F)
  · obtain ⟨b, hb⟩ := h₁.exists_neg'
    let _ : Neg F := ⟨(b * ·)⟩
    let _ : CommRing F := { ‹CommSemiring F› with
      neg := (b * ·)
      neg_add_cancel := fun a => by simpa [add_mul] using congrArg (· * a) hb
      zsmul := zsmulRec }
    obtain ⟨I, hI⟩ := Ideal.exists_maximal F
    exact Or.inr ⟨F ⧸ I, Ideal.Quotient.field I, ⟨Ideal.Quotient.mk I⟩⟩
  left
  have hone : (∏ p, ∑ t, A (leftCoord p) t * B (rightCoord p) t * D (outputCoord p) t) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    rw [h]
    cases p <;> simp [leftCoord, rightCoord, outputCoord, entry]
  rw [← hone, Fintype.prod_sum, IsAddUnit.sum_univ_iff] at h₁
  obtain ⟨f, hf⟩ := not_forall.mp h₁
  by_contra! hr
  obtain ⟨p, q, hpq, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hr)
  -- A repeated term also occurs in a zero entry. To find it, swap the output
  -- if p is an outer-product entry and the second input if p is a scalar-product entry.
  obtain ⟨j, l, hj, hl, hz⟩ : ∃ j l, f j = f p ∧ f l = f p ∧
      entry F (leftCoord p) (rightCoord j) (outputCoord l) = 0 := by
    cases p with
    | inl p =>
      refine ⟨inl p, q, rfl, he.symm, ?_⟩
      cases q <;> simp_all [leftCoord, rightCoord, outputCoord, entry]
    | inr p =>
      refine ⟨q, inr p, he.symm, rfl, ?_⟩
      cases q <;> simp_all [leftCoord, rightCoord, outputCoord, entry]
  rw [← h] at hz
  have hu := IsAddUnit.sum_univ_iff.mp (hz.symm ▸ isAddUnit_zero) (f p)
  -- The three factors divide the corresponding products, even in the presence
  -- of zero divisors. Hence the chosen summand has an additive inverse.
  obtain ⟨c, hc⟩ := mul_dvd_mul (mul_dvd_mul
    (Finset.dvd_prod_of_mem (fun i => A (leftCoord i) (f i)) (Finset.mem_univ p))
    (Finset.dvd_prod_of_mem (fun i => B (rightCoord i) (f i)) (Finset.mem_univ j)))
    (Finset.dvd_prod_of_mem (fun i => D (outputCoord i) (f i)) (Finset.mem_univ l))
  apply hf
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hc, hj, hl]
  exact hu.mul_right c

private theorem le_of_decomposition [CommSemiring F] [Nontrivial F]
    (A₀ : (Fin k ⊕ Fin m) → Fin r → F) (B₀ : (Fin n ⊕ Fin m) → Fin r → F)
    (D₀ : (Fin k × Fin n ⊕ Fin 1) → Fin r → F)
    (h₀ : ∀ x y z, ∑ t, A₀ x t * B₀ y t * D₀ z t = entry F x y z) :
    k * n + m ≤ r := by
  obtain hr | ⟨K, _, ⟨φ⟩⟩ := le_or_exists_field_of_decomposition A₀ B₀ D₀ h₀
  · exact hr
  let A x t := φ (A₀ x t)
  let B y t := φ (B₀ y t)
  let D z t := φ (D₀ z t)
  have h (x y z) : ∑ t, A x t * B y t * D z t = entry K x y z := by
    simp only [A, B, D, ← map_mul, ← map_sum, h₀]
    cases x <;> cases y <;> cases z <;> simp [entry, apply_ite φ]
  -- The scalar product forces m independent columns in the bottom block of A.
  let U := Matrix.of fun u => A (inr u)
  let V := Matrix.of fun t v => B (inr v) t * D (inr 0) t
  have huv : U * V = 1 := by
    ext u v
    simpa [U, V, Matrix.mul_apply, Matrix.one_apply, mul_assoc, entry] using
      h (inr u) (inr v) (inr 0)
  have hu := mulVec_surjective_iff_exists_right_inverse.mpr ⟨V, huv⟩
  obtain ⟨e, he⟩ := linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (mulVec_surjective_iff_linearIndependent_row.mp hu)
  let L := Matrix.of fun i => A (inl i)
  -- Subtract combinations of the scalar-product rows to kill the columns indexed by e.
  let G := L.submatrix id e * (U.submatrix id e)⁻¹
  have hG : G * U.submatrix id e = L.submatrix id e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr he)
  rw [mul_submatrix_id_left] at hG
  let W := Matrix.of fun t (p : Fin k × Fin n) => (L - G * U) p.1 t * B (inl p.2) t
  let P := Matrix.of fun p => D (inl p)
  -- The outer-product coordinates still give an identity matrix.
  have hp : P * W = 1 := by
    ext p q
    rw [Matrix.mul_apply]
    simp only [P, W, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, U, L, sub_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_comm (D (inl p) _), mul_assoc (G _ _), ← Finset.mul_sum, h]
    simp [entry, Matrix.one_apply, eq_comm]
  have hw : W.rank ≤ (Finset.univ.map e)ᶜ.card := by
    apply rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_compl, not_not, Finset.mem_map] at ht
    obtain ⟨u, -, rfl⟩ := ht
    funext p
    have hz : (G * U) p.1 (e u) = L p.1 (e u) := by
      simpa only [Matrix.submatrix_apply, id_eq] using congrFun₂ hG p.1 u
    simp [Matrix.row_apply, W, hz]
  have hm : m ≤ r := by simpa using Fintype.card_le_of_embedding e
  apply (Nat.le_sub_iff_add_le hm).mp
  simpa [hp, Finset.card_compl] using (rank_mul_le_right P W).trans hw

/-- The direct sum of a `k × n` outer product and a scalar product of length `m` has
tensor rank `k * n + m` over every nontrivial commutative semiring. -/
@[simp]
public theorem tensorRank_mmRect_add_mmRect (F : Type*) [CommSemiring F] [Nontrivial F]
    (k n m : ℕ) :
    (mmRect F k 1 n + mmRect F 1 m 1).tensorRank = k * n + m := by
  refine le_antisymm (tensorRank_add_le k n m) ?_
  obtain ⟨A, hA⟩ := hasDecomposition_iff.mp
    (tensorRank_le_iff.mp (le_refl (mmRect F k 1 n + mmRect F 1 m 1).tensorRank))
  refine le_of_decomposition (fun i => A 0 (leftIndex k m i))
    (fun j => A 1 (rightIndex n m j)) (fun p => A 2 (outputIndex k n p)) ?_
  intro i j p
  let x : ∀ a, Fin ((mmRect F k 1 n + mmRect F 1 m 1).dim a) :=
    Fin.cons (leftIndex k m i) (Fin.cons (rightIndex n m j)
      (Fin.cons (outputIndex k n p) finZeroElim))
  have hx := (congrFun hA x).symm.trans (coeff_mmRect_add_mmRect k n m x)
  -- Unfold the dependent tuple x at 0, 1 and 2 before cancelling the equivalences.
  have h₀ : x 0 = leftIndex k m i := rfl
  have h₁ : x 1 = rightIndex n m j := rfl
  have h₂ : x 2 = outputIndex k n p := rfl
  simpa only [Fin.prod_univ_three, h₀, h₁, h₂, Equiv.symm_apply_apply] using hx

section Approximation

variable [Ring F]

-- Use row and column zero for the corrections. Each scalar-product variable occurs
-- once with coefficient X in the interior and once with coefficient -X on the boundary.
private noncomputable def leftFactor :
    (Fin (k + 1) ⊕ Fin (k * n)) → Fin (k + 1) × Fin (n + 1) → F[X]
  | inl i, p => if i = p.1 then 1 else 0
  | inr u, p => (if (u.divNat.succ, u.modNat.succ) = p then X else 0) -
      (if (0, u.modNat.succ) = p then X else 0)

private noncomputable def rightFactor :
    (Fin (n + 1) ⊕ Fin (k * n)) → Fin (k + 1) × Fin (n + 1) → F[X]
  | inl j, p => if j = p.2 then 1 else 0
  | inr v, p => (if (v.divNat.succ, v.modNat.succ) = p then X else 0) -
      (if (v.divNat.succ, 0) = p then X else 0)

-- At the scalar output the boundary terms cancel all first-order contributions.
private theorem sum_leftFactor_mul_rightFactor (x : Fin (k + 1) ⊕ Fin (k * n))
    (y : Fin (n + 1) ⊕ Fin (k * n)) :
    (∑ p : Fin (k + 1) × Fin (n + 1), leftFactor x p * rightFactor y p : F[X]) =
      (if x.isLeft ∧ y.isLeft then 1 else 0) + C (entry F x y (inr 0)) * X ^ 2 := by
  cases x <;> cases y
  · simp [leftFactor, rightFactor, entry, Fintype.sum_prod_type, mul_ite]
  · simp [leftFactor, rightFactor, entry, mul_sub, mul_ite, Finset.sum_sub_distrib]
  · simp only [leftFactor, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
    simp [rightFactor, entry]
  · rename_i u v
    have he : u.divNat = v.divNat ∧ u.modNat = v.modNat ↔ u = v := by
      simpa only [finProdFinEquiv_symm_apply, Prod.mk.injEq] using
        (finProdFinEquiv.symm.injective.eq_iff (a := u) (b := v))
    simp [leftFactor, rightFactor, entry, sub_mul, ite_mul, Finset.sum_sub_distrib,
      Prod.mk.injEq, pow_two, he, mul_ite, eq_comm]

-- The extra term (none) subtracts the product of the input sums at the scalar output.
private noncomputable def outputFactor :
    (Fin k × Fin n ⊕ Fin 1) → Option (Fin k × Fin n) → F[X]
  | inl p, t => if t = some p then X ^ 2 else 0
  | inr _, none => -1
  | inr _, some _ => 1

private theorem coeff_approximation (x : Fin (k + 1) ⊕ Fin (k * n))
    (y : Fin (n + 1) ⊕ Fin (k * n)) (z : Fin (k + 1) × Fin (n + 1) ⊕ Fin 1)
    (d : ℕ) (hd : d ≤ 2) :
    (∑ t : Option (Fin (k + 1) × Fin (n + 1)),
      t.elim (if x.isLeft then 1 else 0) (leftFactor x) *
      t.elim (if y.isLeft then 1 else 0) (rightFactor y) *
      outputFactor z t : F[X]).coeff d = if d = 2 then entry F x y z else 0 := by
  cases z with
  | inl p =>
    simp only [outputFactor, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Option.elim_some, Polynomial.coeff_mul_X_pow']
    rcases hd.eq_or_lt with rfl | h
    · have hx : constantCoeff (X : F[X]) = 0 := by simp
      cases x <;> cases y <;>
        simp [leftFactor, rightFactor, entry, ← constantCoeff_apply,
          apply_ite (constantCoeff : F[X] →+* F), hx, Prod.ext_iff, ← ite_and, and_comm]
    · simp [h.not_ge, h.ne]
  | inr w =>
    rw [Fin.fin_one_eq_zero w]
    simp only [Fintype.sum_option, outputFactor, Option.elim_none, Option.elim_some,
      mul_one, mul_neg_one, ite_zero_mul_ite_zero, sum_leftFactor_mul_rightFactor,
      neg_add_cancel_left, Polynomial.coeff_C_mul_X_pow]

end Approximation

private theorem hasBorderDecomposition_mmRect_add_mmRect_succ [CommRing F] (k n : ℕ) :
    (mmRect F (k + 1) 1 (n + 1) + mmRect F 1 (k * n) 1).HasBorderDecomposition 2
      ((k + 1) * (n + 1) + 1) := by
  let A := fun (i : Fin (k + 1) ⊕ Fin (k * n)) (t : Option (Fin (k + 1) × Fin (n + 1))) =>
    (t.elim (if i.isLeft then 1 else 0) (leftFactor i) : F[X])
  let B := fun (j : Fin (n + 1) ⊕ Fin (k * n)) (t : Option (Fin (k + 1) × Fin (n + 1))) =>
    (t.elim (if j.isLeft then 1 else 0) (rightFactor j) : F[X])
  have hc : Fintype.card (Option (Fin (k + 1) × Fin (n + 1))) = (k + 1) * (n + 1) + 1 := by simp
  rw [← hc]
  -- As for exact rank, Fin.cons projects definitionally to the three factor matrices.
  refine hasBorderDecomposition_card
    (Fin.cons (Matrix.of fun i => A ((leftIndex (k + 1) (k * n)).symm i))
      (Fin.cons (Matrix.of fun j => B ((rightIndex (n + 1) (k * n)).symm j))
        (Fin.cons (Matrix.of fun p => outputFactor ((outputIndex (k + 1) (n + 1)).symm p))
          finZeroElim))) fun x => ?_
  simp only [Fin.prod_univ_three, coeff_mmRect_add_mmRect]
  have h := coeff_approximation (F := F) ((leftIndex (k + 1) (k * n)).symm (x 0))
    ((rightIndex (n + 1) (k * n)).symm (x 1)) ((outputIndex (k + 1) (n + 1)).symm (x 2))
  exact ⟨(h 2 le_rfl).trans (ite_eq_left rfl), fun j hj =>
    (h j hj.le).trans (ite_eq_right hj.ne)⟩

/-- Schönhage's simultaneous outer and scalar products have a degree-two approximation
with one extra term beyond the outer-product entries. -/
public theorem hasBorderDecomposition_mmRect_add_mmRect (F : Type*) [CommRing F] (k n : ℕ) :
    (mmRect F k 1 n + mmRect F 1 ((k - 1) * (n - 1)) 1).HasBorderDecomposition 2
      (k * n + 1) := by
  cases k <;> cases n
  case succ.succ k n =>
    simpa only [Nat.add_sub_cancel] using
      hasBorderDecomposition_mmRect_add_mmRect_succ (F := F) k n
  all_goals
    apply HasBorderDecomposition.mono_degree _ (Nat.zero_le 2)
    rw [hasBorderDecomposition_zero_iff, ← tensorRank_le_iff]
    exact (tensorRank_add_le _ _ _).trans (by simp)

/-- Schönhage's bound on the border rank of an outer product computed simultaneously
with a scalar product of length `(k - 1) * (n - 1)`. -/
public theorem borderRank_mmRect_add_mmRect_le (F : Type*) [CommRing F] (k n : ℕ) :
    (mmRect F k 1 n + mmRect F 1 ((k - 1) * (n - 1)) 1).borderRank ≤ k * n + 1 :=
  (hasBorderDecomposition_mmRect_add_mmRect F k n).borderRank_le

end TauCeti.CoordTensor
