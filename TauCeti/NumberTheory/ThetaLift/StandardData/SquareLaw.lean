/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Finite averaging for the theta-lift square law

Pair a column frame given by the graph of `X` with the complementary row frame
`[-X | 1]`. Summing on each orbit of bases cancels the determinant characters and
leaves the orders of the two general linear groups. A determinant-one shear then
allows averaging over the free block in the next descent datum.

The target identity is `New.Exchange.SquareLaw.sum_eq_nextDatum` in
[lsernau/grh-lean, `New/Determinant/Chain/SquareLaw.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/SquareLaw.lean).
-/

public section

noncomputable section

open Matrix Finset

namespace TauCeti

variable {R C a d n b : Type*} [CommRing R] [Field C]
  [Fintype a] [Fintype d] [DecidableEq a] [DecidableEq d]
  (O : Subring R) (χ : MulChar O C)

private theorem graph_equations (X : Matrix d a O) (g : GL (a ⊕ d) O) :
    (↑g⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₁ =
      -((↑g⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₂ * X) ↔
    (g : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₁ =
      X * (g : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₁₁ := by
  let g' := lowerBlockGL (-X) * g
  have h₁ : (g' : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₁ =
      -(X * (g : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₁₁) +
        (g : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₁ := by
    dsimp only [g']
    rw [Units.val_mul, coe_lowerBlockGL]
    conv_lhs => rw [← (g : Matrix (a ⊕ d) (a ⊕ d) O).fromBlocks_toBlocks]
    simp [fromBlocks_multiply]
  have h₂ : (↑g'⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₁ =
      (↑g⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₁ +
        (↑g⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₂ * X := by
    dsimp only [g']
    rw [_root_.mul_inv_rev, lowerBlockGL_inv, neg_neg, Units.val_mul, coe_lowerBlockGL]
    conv_lhs => rw [← (↑g⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).fromBlocks_toBlocks]
    simp [fromBlocks_multiply]
  -- The shear turns the two graph equations into upper triangularity of inverse matrices.
  have hinv (k : GL (a ⊕ d) O) (hk : (k : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₁ = 0) :
      (↑k⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₁ = 0 := by
    have h := (k : Matrix (a ⊕ d) (a ⊕ d) O).fromBlocks_toBlocks
    rw [hk] at h
    have hu := isUnit_fromBlocks_zero₂₁.mp (h ▸ k.isUnit : IsUnit
      (fromBlocks (k : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₁₁
        (k : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₁₂ 0
        (k : Matrix (a ⊕ d) (a ⊕ d) O).toBlocks₂₂))
    rw [GeneralLinearGroup.coe_inv, ← h, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _
      ⟨fun _ ↦ hu.2, fun _ ↦ hu.1⟩, toBlocks_fromBlocks₂₁]
  constructor
  · intro hx
    have hz := hinv g'⁻¹ (by rw [h₂, hx, neg_add_cancel])
    rwa [inv_inv, h₁, neg_add_eq_sub, sub_eq_zero] at hz
  · intro hy
    have hz := hinv g' (by rw [h₁, hy, neg_add_cancel])
    rwa [h₂, add_eq_zero_iff_eq_neg] at hz

open Classical in
private theorem graph_weights_match (X : Matrix d a O) (g : GL (a ⊕ d) O) :
    let x := (↑g⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toRows₂
    let y := (g : Matrix (a ⊕ d) (a ⊕ d) O).toCols₁
    (if x.toCols₁ = -(x.toCols₂ * X) then (χ x.toCols₂.det)⁻¹ else 0) =
      χ (g : Matrix (a ⊕ d) (a ⊕ d) O).det *
        (if y.toRows₂ = X * y.toRows₁ then (χ y.toRows₁.det)⁻¹ else 0) := by
  dsimp only
  have he : ((↑g⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toRows₂.toCols₁ =
      -((↑g⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toRows₂.toCols₂ * X)) ↔
      ((g : Matrix (a ⊕ d) (a ⊕ d) O).toCols₁.toRows₂ =
        X * (g : Matrix (a ⊕ d) (a ⊕ d) O).toCols₁.toRows₁) := graph_equations O X g
  by_cases h : (g : Matrix (a ⊕ d) (a ⊕ d) O).toCols₁.toRows₂ =
      X * (g : Matrix (a ⊕ d) (a ⊕ d) O).toCols₁.toRows₁
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]
    have hdet := det_fromRows_toRows₂_inv_mul_det
      ((1 : Matrix (a ⊕ d) (a ⊕ d) O).toRows₁) g
    have hblocks (M : Matrix (a ⊕ d) (a ⊕ d) O) :
        fromRows (1 : Matrix (a ⊕ d) (a ⊕ d) O).toRows₁ M.toRows₂ =
          fromBlocks 1 0 M.toRows₂.toCols₁ M.toRows₂.toCols₂ := by
      rw [← fromBlocks_one, ← fromCols_toCols M.toRows₂]
      rfl
    have hprod : (1 : Matrix (a ⊕ d) (a ⊕ d) O).toRows₁ *
        (g : Matrix (a ⊕ d) (a ⊕ d) O).toCols₁ =
          (g : Matrix (a ⊕ d) (a ⊕ d) O).toCols₁.toRows₁ := by
      rw [← fromBlocks_one]
      conv_lhs => rw [← fromRows_toRows (g : Matrix (a ⊕ d) (a ⊕ d) O).toCols₁]
      have htop : (fromBlocks (1 : Matrix a a O) 0 0 (1 : Matrix d d O)).toRows₁ =
          fromCols 1 0 := rfl
      rw [htop, fromCols_mul_fromRows]
      simp
    rw [hblocks, det_fromBlocks_zero₁₂, det_one, one_mul, hprod] at hdet
    rw [← hdet, map_mul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀, one_mul]
    exact MulChar.apply_ne_zero_iff.mpr g.det.isUnit
  · simp only [ite_eq_right (mt he.mp h), ite_eq_right h, mul_zero]

open Classical in
private theorem graph_partners (X : Matrix d a O) :
    let Φ : Matrix d (a ⊕ d) O → C := fun x ↦
      if x.toCols₁ = -(x.toCols₂ * X) then (χ x.toCols₂.det)⁻¹ else 0
    let Ψ : Matrix (a ⊕ d) a O → C := fun y ↦
      if y.toRows₂ = X * y.toRows₁ then (χ y.toRows₁.det)⁻¹ else 0
    O.AreMatrixPartners χ
      (Function.extend (fun M : Matrix d (a ⊕ d) O ↦ M.map Subtype.val) Φ 0)
      (Function.extend (fun M : Matrix (a ⊕ d) a O ↦ M.map Subtype.val) Ψ 0) := by
  classical
  dsimp only
  refine ⟨?_, ?_, fun g ↦ ?_⟩
  · intro x hx
    obtain ⟨x₀, rfl⟩ := not_not.mp (mt (fun hn ↦ Function.extend_apply' _ _ x hn) hx)
    have hinj := Matrix.map_injective (m := d) (n := a ⊕ d)
      (f := (Subtype.val : O → R)) O.subtype_injective
    rw [hinj.extend_apply] at hx
    split_ifs at hx with h <;> try contradiction
    obtain ⟨v, hv⟩ := (isUnit_iff_isUnit_det _).mpr
      (MulChar.apply_ne_zero_iff.mp (by simpa only [ne_eq, inv_eq_zero] using hx))
    refine ⟨((fromBlocksGL (1, v)) * lowerBlockGL (-X))⁻¹, ?_⟩
    have hmat : ((fromBlocksGL ((1 : GL a O), v) * lowerBlockGL (-X) : GL (a ⊕ d) O) :
        Matrix (a ⊕ d) (a ⊕ d) O).toRows₂ = x₀ := by
      conv_rhs => rw [← fromCols_toCols x₀, h]
      rw [Units.val_mul, coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply, hv]
      simp [fromBlocks, toRows₂, fromCols]
    simpa only [inv_inv] using congrArg (fun M ↦ M.map Subtype.val) hmat
  · intro y hy
    obtain ⟨y₀, rfl⟩ := not_not.mp (mt (fun hn ↦ Function.extend_apply' _ _ y hn) hy)
    have hinj := Matrix.map_injective (m := a ⊕ d) (n := a)
      (f := (Subtype.val : O → R)) O.subtype_injective
    rw [hinj.extend_apply] at hy
    split_ifs at hy with h <;> try contradiction
    obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).mpr
      (MulChar.apply_ne_zero_iff.mp (by simpa only [ne_eq, inv_eq_zero] using hy))
    have hmat : ((lowerBlockGL X * fromBlocksGL (u, (1 : GL d O)) : GL (a ⊕ d) O) :
        Matrix (a ⊕ d) (a ⊕ d) O).toCols₁ = y₀ := by
      conv_rhs => rw [← fromRows_toRows y₀, h]
      rw [Units.val_mul, coe_fromBlocksGL, coe_lowerBlockGL, fromBlocks_multiply, hu]
      ext1 i j
      cases i <;> simp [fromBlocks, toCols₁, fromRows] <;> rfl
    exact ⟨lowerBlockGL X * fromBlocksGL (u, 1), congrArg (fun M ↦ M.map Subtype.val) hmat⟩
  · rw [(Matrix.map_injective (f := (Subtype.val : O → R)) O.subtype_injective).extend_apply
      _ _ ((↑g⁻¹ : Matrix (a ⊕ d) (a ⊕ d) O).toRows₂),
      (Matrix.map_injective (f := (Subtype.val : O → R)) O.subtype_injective).extend_apply
      _ _ ((g : Matrix (a ⊕ d) (a ⊕ d) O).toCols₁)]
    exact graph_weights_match O χ X g

variable [Fintype O]

/-- A determinant-equivariant exchange on matched test functions exchanges the values on a
column graph and its complementary row frame, with their respective numbers of bases. -/
theorem _root_.Subring.card_mul_apply_graph_eq {c : C}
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
  have hir : Function.Injective er := fun _ _ e ↦ Units.ext (congrArg Matrix.toCols₂ e)
  have hic : Function.Injective ec := fun _ _ e ↦ Units.ext (congrArg Matrix.toRows₁ e)
  let fr : Matrix d (a ⊕ d) O → C := fun x ↦
    (if x.toCols₁ = -(x.toCols₂ * X) then (χ x.toCols₂.det)⁻¹ else 0) * L x
  let fc : Matrix (a ⊕ d) a O → C := fun y ↦
    (if y.toRows₂ = X * y.toRows₁ then (χ y.toRows₁.det)⁻¹ else 0) * L' y
  have hr : ∑ _k : GL d O, L (fromCols (-X) 1) = ∑ x, fr x := by
    refine Fintype.sum_of_injective er hir _ _ (fun x hx ↦ ?_) (fun k ↦ ?_)
    · by_cases hX : x.toCols₁ = -(x.toCols₂ * X)
      · have hu : ¬IsUnit x.toCols₂ := fun ⟨k, hk⟩ ↦ hx ⟨k, by
          simp only [er, hk, ← hX, fromCols_toCols]⟩
        simp [fr, hX, χ.map_nonunit ((isUnit_iff_isUnit_det _).not.mp hu)]
      · simp [fr, hX]
    · have hk : χ (k : Matrix d d O).det ≠ 0 := MulChar.apply_ne_zero_iff.mpr k.det.isUnit
      have hrow : L (er k) = χ (k : Matrix d d O).det * L (fromCols (-X) 1) := by
        simpa [er, mul_fromCols] using hL k (fromCols (-X) 1)
      simp only [fr, hrow]
      simp [er, hk]
  have hc : ∑ _k : GL a O, L' (fromRows 1 X) = ∑ y, fc y := by
    refine Fintype.sum_of_injective ec hic _ _ (fun y hy ↦ ?_) (fun k ↦ ?_)
    · by_cases hX : y.toRows₂ = X * y.toRows₁
      · have hu : ¬IsUnit y.toRows₁ := fun ⟨k, hk⟩ ↦ hy ⟨k, by
          simp only [ec, hk, ← hX, fromRows_toRows]⟩
        simp [fc, hX, χ.map_nonunit ((isUnit_iff_isUnit_det _).not.mp hu)]
      · simp [fc, hX]
    · have hk : χ (k : Matrix a a O).det ≠ 0 := MulChar.apply_ne_zero_iff.mpr k.det.isUnit
      have hcol : L' (ec k) = χ (k : Matrix a a O).det * L' (fromRows 1 X) := by
        simpa [ec, fromRows_mul] using hL' k (fromRows 1 X)
      simp only [fc, hcol]
      simp [ec, hk]
  have hh := h _ _ (graph_partners O χ X)
  have hsum : ∑ y, fc y = c * ∑ x, fr x := by
    simpa only [Function.Injective.extend_apply (Matrix.map_injective
      (f := (Subtype.val : O → R)) O.subtype_injective), fr, fc] using hh
  rw [← hr, ← hc] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] using hsum

section NextDatum

variable {S j : Type*} [AddGroupWithOne S] [Fintype S] [Fintype n] [Fintype b]
  [DecidableEq n] [DecidableEq b]

open Classical in
/-- Extend a datum on `n × a` matrices to block matrices `[η s; 0 1]`, reversing the sign
of `η` and averaging over the free `n × b` block `s`. Off these blocks the datum is zero. -/
def nextDatum (p : Matrix n j S → C) (x : Matrix (n ⊕ b) (j ⊕ b) S) : C :=
  if x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1 then
    p (-x.toBlocks₁₁) / (Fintype.card (Matrix n b S) : C) else 0

open Classical in
/-- The next datum is supported on matrices with standard last block row. -/
theorem nextDatum_apply (p : Matrix n j S → C) (x : Matrix (n ⊕ b) (j ⊕ b) S) :
    nextDatum p x = if x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1 then
      p (-x.toBlocks₁₁) / (Fintype.card (Matrix n b S) : C) else 0 := (rfl)

/-- On a supported matrix the next datum reads the negative of the upper left block. -/
@[simp] theorem nextDatum_fromBlocks (p : Matrix n j S → C) (η : Matrix n j S)
    (s : Matrix n b S) :
    nextDatum p (fromBlocks η s 0 1) = p (-η) / (Fintype.card (Matrix n b S) : C) := by
  simp [nextDatum]

end NextDatum

variable [Fintype n] [Fintype b] [DecidableEq n] [DecidableEq b]

/-- The finite square law with the next descent datum. The ambient column order is
`a ⊕ (n ⊕ b)`: on the column side evaluate at `[1; y; 0]`, and on the row side insert the
standard `n` columns between the two column blocks of `x`. The free block is averaged,
not summed, so the only factors are the orders of the two general linear groups. -/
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
        ∑ x, nextDatum p x * L (fromCols x.toCols₁ (fromCols (fromRows 1 0) x.toCols₂)) := by
  classical
  by_cases hcard : (Fintype.card (Matrix n b O) : C) = 0
  · -- In this characteristic the shear subgroup forces the whole right-hand factor to vanish.
    obtain ⟨k, hk⟩ := natCard_matrix_dvd_natCard_GL_sum n b O
    have hz : (Nat.card (GL (n ⊕ b) O) : C) = 0 := by
      rw [hk, Nat.card_eq_fintype_card, Nat.cast_mul, hcard, zero_mul]
    rw [hz, mul_zero, zero_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hg := O.card_mul_apply_graph_eq χ hL hL' h (fromRows y 0)
    rw [hz, zero_mul, mul_zero] at hg
    linear_combination p y * hg
  let e (w : Matrix n a O × Matrix n b O) :=
    fromBlocks (-w.1) w.2 (0 : Matrix b a O) (1 : Matrix b b O)
  have he : Function.Injective e := by
    intro u v hv
    exact Prod.ext (neg_injective (congrArg Matrix.toBlocks₁₁ hv))
      (congrArg Matrix.toBlocks₁₂ hv)
  have hshear (y : Matrix n a O) (s : Matrix n b O) :
      L (fromCols (fromRows (-y) 0) (fromBlocks 1 s 0 1)) =
        L (fromCols (-(fromRows y 0)) 1) := by
    have hmult : (fromBlocks (1 : Matrix n n O) s 0 (1 : Matrix b b O)) *
        fromRows (-y) 0 = fromRows (-y) 0 := by simp [fromBlocks_mul_fromRows]
    rw [fromRows_neg, neg_zero]
    simpa [coe_upperBlockGL, mul_fromCols, hmult, det_fromBlocks_zero₂₁] using
      hL (upperBlockGL s) (fromCols (fromRows (-y) 0) 1)
  have haver : ∑ w : Matrix n a O × Matrix n b O,
      (p w.1 / (Fintype.card (Matrix n b O) : C)) *
        L (fromCols (-(fromRows w.1 0)) 1) =
      ∑ x, nextDatum p x * L (fromCols x.toCols₁ (fromCols (fromRows 1 0) x.toCols₂)) := by
    refine Fintype.sum_of_injective e he _ _ (fun x hx ↦ ?_) (fun w ↦ ?_)
    · have hn : ¬ (x.toBlocks₂₁ = 0 ∧ x.toBlocks₂₂ = 1) := fun ⟨h₁, h₂⟩ ↦
        hx ⟨(-x.toBlocks₁₁, x.toBlocks₁₂), by
          simpa only [e, neg_neg, h₁, h₂] using x.fromBlocks_toBlocks⟩
      simp [nextDatum, hn]
    · have hblocks : ∀ (y : Matrix n a O) (s : Matrix n b O),
          (fromBlocks (-y) s (0 : Matrix b a O) 1).toCols₁ = fromRows (-y) 0 ∧
          fromCols (fromRows (1 : Matrix n n O) (0 : Matrix b n O))
            (fromBlocks (-y) s (0 : Matrix b a O) 1).toCols₂ = fromBlocks 1 s 0 1 :=
        fun _ _ ↦ ⟨by ext1 i j; cases i <;> rfl,
          by ext1 i j; cases i <;> cases j <;> rfl⟩
      simp only [e, nextDatum_fromBlocks, neg_neg, (hblocks _ _).1, (hblocks _ _).2, hshear,
        ← Nat.card_eq_fintype_card]
  rw [Fintype.sum_prod_type] at haver
  have hcancel (z : C) : (Fintype.card (Matrix n b O) : C) *
      (z / (Fintype.card (Matrix n b O) : C)) = z := by
    rw [mul_comm, div_mul_cancel₀ _ hcard]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hcancel] at haver
  rw [← haver, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  linear_combination p y * O.card_mul_apply_graph_eq χ hL hL' h (fromRows y 0)

end TauCeti
