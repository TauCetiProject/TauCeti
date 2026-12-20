/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.MatrixMultiplication
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Schönhage's example

We combine a `k × n` outer product with an independent scalar product of length `m`.
Schönhage chooses `m = (k - 1) * (n - 1)`, with subtraction in `ℕ`. For `k = n = 4`
this gives `m = 9`. Over a nontrivial commutative ring, the exact rank is then 25 and
the border rank is 17. The summands have border ranks 16 and 9, so border rank fails
to be additive. This saving is an input to the application of
Schönhage's asymptotic sum inequality to matrix multiplication.

## Main results

* `TauCeti.CoordTensor.tensorRank_mmRect_add_mmRect`: the exact tensor rank is `k * n + m`
  over any nontrivial commutative semiring.
* `TauCeti.CoordTensor.hasBorderDecomposition_mmRect_add_mmRect`: when
  `m = (k - 1) * (n - 1)`, there is a degree-two approximation with `k * n + 1` terms
  over any commutative ring, including when either outer dimension is zero.
* `TauCeti.CoordTensor.borderRank_mmRect_add_mmRect_le`: the resulting border rank bound.
* `TauCeti.CoordTensor.le_borderRank_mmRect_add_mmRect`: the border rank is at least
  `k * n + 1` for every `m > 0` over a nontrivial commutative semiring.
* `TauCeti.CoordTensor.borderRank_mmRect_add_mmRect_eq`: over a nontrivial commutative ring,
  the bound is sharp when `k, n ≥ 2`, giving border ranks `10` and `17` for `k = n = 3`
  and `k = n = 4`, respectively.
* `TauCeti.CoordTensor.borderRank_mmRect_add_mmRect_lt`: over the same rings, border rank
  is strictly subadditive in this example whenever `(k - 1) * (n - 1) > 1`.

## References

* A. Schönhage, *Partial and total matrix multiplication*, SIAM J. Comput. 10 (1981).
* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys
  5 (2013), Lemma 7.1, pp. 29–30.
-/

open Matrix Polynomial Sum

namespace TauCeti.CoordTensor

universe u

variable {F : Type u} {k n m r : ℕ}

namespace Schonhage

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

private theorem mmRect_add_mmRect_eq_ofArray3 [AddZeroClass F] [One F] (k n m : ℕ) :
    mmRect F k 1 n + mmRect F 1 m 1 =
      ofArray3 F (k * 1 + 1 * m) (1 * n + m * 1) (n * k + 1 * 1) fun i j p =>
        entry F ((leftIndex k m).symm i) ((rightIndex n m).symm j) ((outputIndex k n).symm p) := by
  rw [mmRect_eq_ofArray3, mmRect_eq_ofArray3, ofArray3_add_ofArray3]
  congr 1
  funext x y z
  obtain ⟨i, rfl⟩ := (leftIndex k m).surjective x
  obtain ⟨j, rfl⟩ := (rightIndex n m).surjective y
  obtain ⟨p, rfl⟩ := (outputIndex k n).surjective z
  simp only [Equiv.symm_apply_apply]
  simp only [leftIndex, rightIndex, outputIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases i <;> cases j <;> cases p <;>
    simp [entry, mmRectArray_apply, Fin.fin_one_eq_zero, Prod.swap, Prod.ext_iff, and_comm, eq_comm]

-- The three coordinates of each unit entry in the two blocks.
private def leftCoord (p : Fin k × Fin n ⊕ Fin m) := p.map Prod.fst id

private def rightCoord (p : Fin k × Fin n ⊕ Fin m) := p.map Prod.snd id

private def outputCoord (p : Fin k × Fin n ⊕ Fin m) := p.map id (fun _ => (0 : Fin 1))

private theorem tensorRank_mmRect_add_mmRect_le [CommSemiring F] (k n m : ℕ) :
    (mmRect F k 1 n + mmRect F 1 m 1).tensorRank ≤ k * n + m := by
  have outer := hasBorderDecomposition_zero_iff.mpr (tensorRank_le_iff.mp
    (tensorRank_mmRect_le F k 1 n))
  have scalar := hasBorderDecomposition_zero_iff.mpr (tensorRank_le_iff.mp
    (tensorRank_mmRect_le F 1 m 1))
  simpa only [mul_one, one_mul] using
    tensorRank_le_iff.mpr (hasBorderDecomposition_zero_iff.mp (outer.add scalar))

-- If 1 has an additive inverse, pass to a residue field. Otherwise expand the
-- product of all unit entries and choose a summand with no additive inverse.
-- Reusing a term would make that summand a multiple of a summand of zero.
private theorem le_or_exists_field_of_sum_eq_entry [CommSemiring F] [Nontrivial F]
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

private theorem le_of_sum_eq_entry [CommSemiring F] [Nontrivial F]
    (A₀ : (Fin k ⊕ Fin m) → Fin r → F) (B₀ : (Fin n ⊕ Fin m) → Fin r → F)
    (D₀ : (Fin k × Fin n ⊕ Fin 1) → Fin r → F)
    (h₀ : ∀ x y z, ∑ t, A₀ x t * B₀ y t * D₀ z t = entry F x y z) :
    k * n + m ≤ r := by
  obtain hr | ⟨K, _, ⟨φ⟩⟩ := le_or_exists_field_of_sum_eq_entry A₀ B₀ D₀ h₀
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
  have hG : G * U.submatrix id e = L.submatrix id e := by
    dsimp only [G]
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr he)]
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

end Schonhage

open Schonhage

/-- The direct sum of a `k × n` outer product and a scalar product of length `m` has
tensor rank `k * n + m` over every nontrivial commutative semiring. -/
@[simp]
public theorem tensorRank_mmRect_add_mmRect (F : Type*) [CommSemiring F] [Nontrivial F]
    (k n m : ℕ) :
    (mmRect F k 1 n + mmRect F 1 m 1).tensorRank = k * n + m := by
  refine le_antisymm (tensorRank_mmRect_add_mmRect_le k n m) ?_
  have h := hasDecomposition_ofArray3_equiv_iff (Fin (mmRect F k 1 n + mmRect F 1 m 1).tensorRank)
    (leftIndex k m) (rightIndex n m) (outputIndex k n) (entry F)
  rw [Fintype.card_fin, ← mmRect_add_mmRect_eq_ofArray3] at h
  obtain ⟨A, B, D, hA⟩ := h.mp (tensorRank_le_iff.mp le_rfl)
  exact le_of_sum_eq_entry A B D hA

namespace Schonhage

section Approximation

variable [Ring F]

-- Use row and column zero for the corrections. Each scalar-product variable occurs
-- once with coefficient X in the interior and once with coefficient -X on the boundary.
private noncomputable def leftFactor :
    (Fin (k + 1) ⊕ Fin (k * n)) → Option (Fin (k + 1) × Fin (n + 1)) → F[X]
  | x, none => if x.isLeft then 1 else 0
  | inl i, some p => if i = p.1 then 1 else 0
  | inr u, some p => (if (u.divNat.succ, u.modNat.succ) = p then X else 0) -
      (if (0, u.modNat.succ) = p then X else 0)

private noncomputable def rightFactor :
    (Fin (n + 1) ⊕ Fin (k * n)) → Option (Fin (k + 1) × Fin (n + 1)) → F[X]
  | x, none => if x.isLeft then 1 else 0
  | inl j, some p => if j = p.2 then 1 else 0
  | inr v, some p => (if (v.divNat.succ, v.modNat.succ) = p then X else 0) -
      (if (v.divNat.succ, 0) = p then X else 0)

-- At the scalar output the boundary terms cancel all first-order contributions.
private theorem sum_leftFactor_mul_rightFactor (x : Fin (k + 1) ⊕ Fin (k * n))
    (y : Fin (n + 1) ⊕ Fin (k * n)) :
    (∑ p : Fin (k + 1) × Fin (n + 1), leftFactor x (some p) * rightFactor y (some p) : F[X]) =
      (if x.isLeft ∧ y.isLeft then 1 else 0) + C (entry F x y (inr 0)) * X ^ 2 := by
  cases x <;> cases y
  · simp [leftFactor, rightFactor, entry, Fintype.sum_prod_type, mul_ite]
  · simp [leftFactor, rightFactor, entry, mul_sub, mul_ite, Finset.sum_sub_distrib]
  · simp only [leftFactor, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
    simp [rightFactor, entry]
  case inr.inr u v =>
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

private noncomputable def approximation (x : Fin (k + 1) ⊕ Fin (k * n))
    (y : Fin (n + 1) ⊕ Fin (k * n)) (z : Fin (k + 1) × Fin (n + 1) ⊕ Fin 1) : F[X] :=
  ∑ t, leftFactor x t * rightFactor y t * outputFactor z t

private theorem coeff_approximation (x : Fin (k + 1) ⊕ Fin (k * n))
    (y : Fin (n + 1) ⊕ Fin (k * n)) (z : Fin (k + 1) × Fin (n + 1) ⊕ Fin 1)
    (d : ℕ) (hd : d ≤ 2) :
    (approximation x y z : F[X]).coeff d = if d = 2 then entry F x y z else 0 := by
  rw [approximation]
  cases z with
  | inl p =>
    simp only [outputFactor, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Polynomial.coeff_mul_X_pow']
    rcases hd.eq_or_lt with rfl | h
    · have hx : constantCoeff (X : F[X]) = 0 := by simp
      cases x <;> cases y <;>
        simp [leftFactor, rightFactor, entry, ← constantCoeff_apply,
          apply_ite (constantCoeff : F[X] →+* F), hx, Prod.ext_iff, ← ite_and, and_comm]
    · simp [h.not_ge, h.ne]
  | inr w =>
    rw [Fin.fin_one_eq_zero w]
    simp only [Fintype.sum_option, outputFactor, mul_one, mul_neg_one,
      sum_leftFactor_mul_rightFactor]
    simp only [leftFactor, rightFactor, ite_zero_mul_ite_zero, mul_one, neg_add_cancel_left,
      Polynomial.coeff_C_mul_X_pow]

end Approximation

-- Read polynomial factors in the same block coordinates as the exact decomposition.
private theorem hasBorderDecomposition_mmRect_add_mmRect_of_coeff [CommSemiring F]
    {κ : Type*} [Fintype κ] {h : ℕ}
    (A : (Fin k ⊕ Fin m) → κ → F[X]) (B : (Fin n ⊕ Fin m) → κ → F[X])
    (D : (Fin k × Fin n ⊕ Fin 1) → κ → F[X])
    (hc : ∀ x y z d, d ≤ h →
      (∑ t, A x t * B y t * D z t).coeff d = if d = h then entry F x y z else 0) :
    (mmRect F k 1 n + mmRect F 1 m 1).HasBorderDecomposition h (Fintype.card κ) := by
  have hT := (hasDecomposition_ofArray3_equiv_iff κ (leftIndex k m) (rightIndex n m)
    (outputIndex k n) fun x y z => ∑ t, A x t * B y t * D z t).mpr ⟨A, B, D, fun _ _ _ => rfl⟩
  rw [mmRect_add_mmRect_eq_ofArray3, hasBorderDecomposition_iff]
  -- Evaluate the coordinates before identifying both formats with the same dimension vector.
  simp only [hasDecomposition_iff, funext_iff, coeff_ofArray3] at hT ⊢
  simp only [dim_ofArray3] at hT ⊢
  obtain ⟨M, hM⟩ := hT
  refine ⟨M, fun x => ?_⟩
  simp only [← hM x, hc _ _ _ h le_rfl, ↓reduceIte, true_and]
  intro j hj
  rw [hc _ _ _ j hj.le, ite_eq_right hj.ne]

private theorem hasBorderDecomposition_mmRect_add_mmRect_succ [CommRing F] (k n : ℕ) :
    (mmRect F (k + 1) 1 (n + 1) + mmRect F 1 (k * n) 1).HasBorderDecomposition 2
      ((k + 1) * (n + 1) + 1) := by
  have hc := coeff_approximation (F := F) (k := k) (n := n)
  simp only [approximation] at hc
  simpa only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] using
    hasBorderDecomposition_mmRect_add_mmRect_of_coeff
      (leftFactor (F := F) (k := k) (n := n)) rightFactor outputFactor hc

end Schonhage

/-- Over any commutative ring, the direct sum of a `k × n` outer product and a scalar product
of length `(k - 1) * (n - 1)` has a degree-two approximate decomposition with `k * n + 1` terms. -/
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
    exact (tensorRank_mmRect_add_mmRect_le _ _ _).trans (by simp)

/-- Schönhage's bound on the border rank of an outer product computed simultaneously
with a scalar product of length `(k - 1) * (n - 1)`. -/
public theorem borderRank_mmRect_add_mmRect_le (F : Type*) [CommRing F] (k n : ℕ) :
    (mmRect F k 1 n + mmRect F 1 ((k - 1) * (n - 1)) 1).borderRank ≤ k * n + 1 :=
  (hasBorderDecomposition_mmRect_add_mmRect F k n).borderRank_le

/-- An outer product and an independent scalar product of positive length have border
rank at least the number of outputs over a nontrivial commutative semiring. -/
public theorem le_borderRank_mmRect_add_mmRect (F : Type*) [CommSemiring F] [Nontrivial F]
    (k n m : ℕ) (hm : 0 < m) :
    k * n + 1 ≤ (mmRect F k 1 n + mmRect F 1 m 1).borderRank := by
  -- Choose the input pair belonging to each outer-product output, and the first
  -- matching scalar-product pair for the last output.
  let select (p : Fin k × Fin n ⊕ Fin 1) : Fin k × Fin n ⊕ Fin m :=
    p.map id (fun _ => ⟨0, hm⟩)
  rw [mmRect_add_mmRect_eq_ofArray3]
  have hcard : Fintype.card (Fin k × Fin n ⊕ Fin 1) = k * n + 1 := by simp
  refine hcard.symm.trans_le (card_le_borderRank_ofArray3_of_eq_ite _ 2
    (fun p => leftIndex k m (leftCoord (select p)))
    (fun p => rightIndex n m (rightCoord (select p))) (outputIndex k n) fun i j => ?_)
  cases i <;> cases j <;>
    simp [select, leftCoord, rightCoord, entry, Fin.fin_one_eq_zero, eq_comm]

/-- Over a nontrivial commutative ring, Schönhage's upper bound is attained when both outer
dimensions are at least two. -/
@[simp↓]
public theorem borderRank_mmRect_add_mmRect_eq (F : Type*) [CommRing F] [Nontrivial F]
    (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (mmRect F k 1 n + mmRect F 1 ((k - 1) * (n - 1)) 1).borderRank = k * n + 1 :=
  le_antisymm (borderRank_mmRect_add_mmRect_le F k n)
    (le_borderRank_mmRect_add_mmRect F k n _ (Nat.mul_pos (by omega) (by omega)))

/-- Over a nontrivial commutative ring, border rank is strictly subadditive in Schönhage's
example when the scalar product has length greater than one.
In particular, at `k = n = 3` the comparison is `10 < 9 + 4`. -/
public theorem borderRank_mmRect_add_mmRect_lt (F : Type*) [CommRing F] [Nontrivial F]
    (k n : ℕ) (h : 1 < (k - 1) * (n - 1)) :
    (mmRect F k 1 n + mmRect F 1 ((k - 1) * (n - 1)) 1).borderRank <
      (mmRect F k 1 n).borderRank + (mmRect F 1 ((k - 1) * (n - 1)) 1).borderRank := by
  rw [borderRank_mmRect_one_middle, borderRank_mmRect_one_left_one_right]
  exact (borderRank_mmRect_add_mmRect_le F k n).trans_lt (Nat.add_lt_add_left h _)

end TauCeti.CoordTensor
