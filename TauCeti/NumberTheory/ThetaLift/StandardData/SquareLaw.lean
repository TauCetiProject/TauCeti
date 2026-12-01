/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block

/-!
# Finite averaging for the theta-lift square law

Pair a column frame given by the graph of `X` with the complementary row frame
`[-X | 1]`. Summing on each orbit of bases cancels the determinant characters and
leaves the orders of the two general linear groups. A determinant-one shear transfers
the identity to the next descent datum. The free-block sum is normalized when its
cardinality is nonzero in the coefficient semifield; otherwise both sides vanish.

The source statements are `New.Exchange.nextDatum`,
`New.Exchange.SquareLaw.card_mul_apply_fromRows_eq`, and
`New.Exchange.SquareLaw.sum_eq_nextDatum` in
[lsernau/grh-lean, `New/Determinant/Chain/SquareLaw.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean).
-/

public section

noncomputable section

open Matrix Finset

namespace TauCeti

variable {R C a d n b : Type*} [CommRing R] [Semifield C]
  [Fintype a] [Fintype d] [DecidableEq a] [DecidableEq d]
  (O : Subring R) (χ : MulChar O C) [Fintype O]

/-- A determinant-equivariant exchange on matched test functions exchanges the values on a
column graph and its complementary row frame, with their respective numbers of bases. -/
theorem _root_.Subring.natCard_mul_apply_fromRows_eq {c : C}
    {L : Matrix d (a ⊕ d) O → C} {L' : Matrix (a ⊕ d) a O → C}
    (hL : ∀ k : GL d O, ∀ x, L ((k : Matrix d d O) * x) = χ (k : Matrix d d O).det * L x)
    (hL' : ∀ k : GL a O, ∀ y, L' (y * (k : Matrix a a O)) = χ (k : Matrix a a O).det * L' y)
    (h : ∀ Φ Ψ, O.AreMatrixPartners χ Φ Ψ →
      ∑ y, Ψ (y.map Subtype.val) * L' y = c * ∑ x, Φ (x.map Subtype.val) * L x)
    (X : Matrix d a O) :
    (Nat.card (GL a O) : C) * L' (fromRows 1 X) =
      c * ((Nat.card (GL d O) : C) * L (fromCols (-X) 1)) := by
  classical
  let := Fintype.ofFinite (GL a O)
  let := Fintype.ofFinite (GL d O)
  let er (k : GL d O) := fromCols (-((k : Matrix d d O) * X)) (k : Matrix d d O)
  let ec (k : GL a O) := fromRows (k : Matrix a a O) (X * (k : Matrix a a O))
  have hir : Function.Injective er := fun _ _ e ↦ Units.ext
    (by simpa only [er, toCols₂_fromCols] using congrArg Matrix.toCols₂ e)
  have hic : Function.Injective ec := fun _ _ e ↦ Units.ext
    (by simpa only [ec, toRows₁_fromRows] using congrArg Matrix.toRows₁ e)
  have hr : ∑ _k : GL d O, L (fromCols (-X) 1) =
      ∑ x, O.graphRowDatum χ X (x.map Subtype.val) * L x := by
    refine Fintype.sum_of_injective er hir _ _ (fun x hx ↦ ?_) (fun k ↦ ?_)
    · rw [O.graphRowDatum_map]
      by_cases hX : x.toCols₁ = -(x.toCols₂ * X)
      · have hu : ¬IsUnit x.toCols₂ := fun ⟨k, hk⟩ ↦ hx ⟨k, by
          simp only [er, hk, ← hX, fromCols_toCols]⟩
        simp [hX, χ.map_nonunit ((isUnit_iff_isUnit_det _).not.mp hu)]
      · simp [hX]
    · have hk : χ (k : Matrix d d O).det ≠ 0 := MulChar.apply_ne_zero_iff.mpr k.det.isUnit
      have hrow : L (er k) = χ (k : Matrix d d O).det * L (fromCols (-X) 1) := by
        simpa [er, mul_fromCols] using hL k (fromCols (-X) 1)
      simp [O.graphRowDatum_map, hrow, er, hk]
  have hc : ∑ _k : GL a O, L' (fromRows 1 X) =
      ∑ y, O.graphColDatum χ X (y.map Subtype.val) * L' y := by
    refine Fintype.sum_of_injective ec hic _ _ (fun y hy ↦ ?_) (fun k ↦ ?_)
    · rw [O.graphColDatum_map]
      by_cases hX : y.toRows₂ = X * y.toRows₁
      · have hu : ¬IsUnit y.toRows₁ := fun ⟨k, hk⟩ ↦ hy ⟨k, by
          simp only [ec, hk, ← hX, fromRows_toRows]⟩
        simp [hX, χ.map_nonunit ((isUnit_iff_isUnit_det _).not.mp hu)]
      · simp [hX]
    · have hk : χ (k : Matrix a a O).det ≠ 0 := MulChar.apply_ne_zero_iff.mpr k.det.isUnit
      have hcol : L' (ec k) = χ (k : Matrix a a O).det * L' (fromRows 1 X) := by
        simpa [ec, fromRows_mul] using hL' k (fromRows 1 X)
      simp [O.graphColDatum_map, hcol, ec, hk]
  have hsum := h _ _ (O.areMatrixPartners_graphData χ X)
  rw [← hr, ← hc] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] using hsum

section NextDatum

variable {S j V : Type*} [Neg S] [Zero S] [One S] [DecidableEq b] [Zero V]

open Classical in
/-- The unnormalized next datum on blocks `[η s; 0 1]` is `p (-η)` and it is zero off these blocks.
To obtain the next descent datum, divide by the cast cardinality of the free `n × b` block. -/
def nextDatumNumerator (p : Matrix n j S → V) (x : Matrix (n ⊕ b) (j ⊕ b) S) : V :=
  if x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1 then p (-x.toBlocks₁₁) else 0

/-- On the supported blocks the numerator reads the negative of the upper-left block. -/
@[simp] theorem nextDatumNumerator_fromBlocks (p : Matrix n j S → V) (η : Matrix n j S)
    (s : Matrix n b S) : nextDatumNumerator p (fromBlocks η s 0 1) = p (-η) := by
  simp [nextDatumNumerator]

/-- The numerator vanishes off the standard last block row. -/
@[simp] theorem nextDatumNumerator_eq_zero_of_not_supported (p : Matrix n j S → V)
    (x : Matrix (n ⊕ b) (j ⊕ b) S) (hx : ¬ (x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1)) :
    nextDatumNumerator p x = 0 := by
  simp [nextDatumNumerator, hx]

end NextDatum

variable [Fintype n] [Fintype b] [DecidableEq n] [DecidableEq b]

private theorem natCast_card_GL_eq_zero_of_card_matrix
    (hcard : (Fintype.card (Matrix n b O) : C) = 0) : (Nat.card (GL (n ⊕ b) O) : C) = 0 := by
  let e : n × b ≃ {p : (n ⊕ b) × (n ⊕ b) // p.1.isRight < p.2.isRight} :=
    { toFun := fun (i, j) ↦ ⟨(.inl i, .inr j), Bool.false_lt_true⟩
      invFun := fun ⟨(i, j), h⟩ ↦ match i, j with
        | .inl i, .inr j => (i, j)
        | .inl _, .inl _ => (lt_irrefl _ h).elim
        | .inr _, _ => Bool.noConfusion (Bool.lt_iff.mp h).1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨i | i, j | j⟩, h⟩
        · exact (lt_irrefl _ h).elim
        · rfl
        · exact Bool.noConfusion (Bool.lt_iff.mp h).1
        · exact (lt_irrefl _ h).elim }
  have hcount : Nat.card (unitriangularSubgroup (Sum.isRight : n ⊕ b → Bool) O) =
      Fintype.card (Matrix n b O) := by
    rw [natCard_unitriangularSubgroup, ← Nat.card_congr e, Nat.card_prod,
      mul_comm (Nat.card n) (Nat.card b), ← Matrix.card_matrix, Nat.card_eq_fintype_card]
  obtain ⟨k, hk⟩ := (unitriangularSubgroup (Sum.isRight : n ⊕ b → Bool) O).card_subgroup_dvd_card
  rw [hk, hcount, Nat.cast_mul, hcard, zero_mul]

/-- The finite square law transfers the exchange identity to the next descent datum. In ambient
column order `a ⊕ (n ⊕ b)`, evaluate the column function at `[1; y; 0]` and the row function
with standard `n` columns inserted between the two column blocks of `x`. The free-block sum is
averaged if its cardinality is nonzero in `C`; otherwise both sides vanish. -/
theorem _root_.Subring.sum_eq_nextDatum {c : C}
    {L : Matrix (n ⊕ b) (a ⊕ (n ⊕ b)) O → C} {L' : Matrix (a ⊕ (n ⊕ b)) a O → C}
    (hL : ∀ k : GL (n ⊕ b) O, ∀ x,
      L ((k : Matrix (n ⊕ b) (n ⊕ b) O) * x) = χ (k : Matrix (n ⊕ b) (n ⊕ b) O).det * L x)
    (hL' : ∀ k : GL a O, ∀ y, L' (y * (k : Matrix a a O)) = χ (k : Matrix a a O).det * L' y)
    (h : ∀ Φ Ψ, O.AreMatrixPartners χ Φ Ψ →
      ∑ y, Ψ (y.map Subtype.val) * L' y = c * ∑ x, Φ (x.map Subtype.val) * L x)
    (p : Matrix n a O → C) :
    (Nat.card (GL a O) : C) * ∑ y, p y * L' (fromRows 1 (fromRows y 0)) =
      c * (Nat.card (GL (n ⊕ b) O) : C) *
        ∑ x, (nextDatumNumerator p x / (Fintype.card (Matrix n b O) : C)) *
          L (fromCols x.toCols₁ (fromCols (fromRows 1 0) x.toCols₂)) := by
  classical
  by_cases hcard : (Fintype.card (Matrix n b O) : C) = 0
  · have hz := natCast_card_GL_eq_zero_of_card_matrix O hcard
    rw [hz, mul_zero, zero_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hg := O.natCard_mul_apply_fromRows_eq χ hL hL' h (fromRows y 0)
    rw [hz, zero_mul, mul_zero] at hg
    simpa [mul_left_comm] using congrArg (p y * ·) hg
  let e (w : Matrix n a O × Matrix n b O) :=
    fromBlocks (-w.1) w.2 (0 : Matrix b a O) (1 : Matrix b b O)
  have he : Function.Injective e := by
    intro u v hv
    exact Prod.ext
      (neg_injective (by simpa only [e, toBlocks_fromBlocks₁₁] using
        (congrArg Matrix.toBlocks₁₁ hv)))
      (by simpa only [e, toBlocks_fromBlocks₁₂] using congrArg Matrix.toBlocks₁₂ hv)
  have hshear (y : Matrix n a O) (s : Matrix n b O) :
      L (fromCols (fromRows (-y) 0) (fromBlocks 1 s 0 1)) =
        L (fromCols (-(fromRows y 0)) 1) := by
    have hmult : (fromBlocks (1 : Matrix n n O) s 0 (1 : Matrix b b O)) *
        fromRows (-y) 0 = fromRows (-y) 0 := by simp [fromBlocks_mul_fromRows]
    rw [fromRows_neg, neg_zero]
    simpa [coe_upperBlockGL, mul_fromCols, hmult] using
      hL (upperBlockGL s) (fromCols (fromRows (-y) 0) 1)
  have haver : ∑ w : Matrix n a O × Matrix n b O,
      (p w.1 / (Fintype.card (Matrix n b O) : C)) *
        L (fromCols (-(fromRows w.1 0)) 1) =
      ∑ x, (nextDatumNumerator p x / (Fintype.card (Matrix n b O) : C)) *
        L (fromCols x.toCols₁ (fromCols (fromRows 1 0) x.toCols₂)) := by
    refine Fintype.sum_of_injective e he _ _ (fun x hx ↦ ?_) (fun w ↦ ?_)
    · have hn : ¬ (x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1) := fun ⟨h₁, h₂⟩ ↦
        hx ⟨(-x.toBlocks₁₁, x.toBlocks₁₂), by
          simpa only [e, neg_neg, h₁, h₂] using x.fromBlocks_toBlocks⟩
      simp [hn]
    · rw [show e w = fromBlocks (-w.1) w.2 0 1 from rfl, nextDatumNumerator_fromBlocks, neg_neg,
        ← fromCols_fromRows_eq_fromBlocks, toCols₁_fromCols, toCols₂_fromCols,
        fromCols_fromRows_eq_fromBlocks, hshear]
  rw [Fintype.sum_prod_type] at haver
  have hcancel (z : C) : (Fintype.card (Matrix n b O) : C) *
      (z / (Fintype.card (Matrix n b O) : C)) = z := by
    rw [mul_comm, div_mul_cancel₀ _ hcard]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hcancel] at haver
  rw [← haver, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simpa [mul_left_comm, mul_comm, mul_assoc] using
    congrArg (p y * ·) (O.natCard_mul_apply_fromRows_eq χ hL hL' h (fromRows y 0))

end TauCeti
