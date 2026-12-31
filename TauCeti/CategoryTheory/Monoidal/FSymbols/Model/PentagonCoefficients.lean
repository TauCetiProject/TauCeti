/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Tensor

/-!
# Coefficients of the F-symbol model associator

For arbitrary pre-F-symbols, the model associator has transposed inverse-F entries,
and its inverse has transposed F entries, with grade and spectator deltas. These formulas compute
the short pentagon path without assuming the pentagon and are used by the model pentagon proof in
`TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Pentagon`; the inverse entries compute the
F-symbols of the model in its standard fusion basis.
-/
public section

noncomputable section

open CategoryTheory Matrix

open scoped MonoidalCategory Kronecker

namespace TauCeti

namespace FSymbols

namespace Model

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : PreFSymbols R N}

/-- An associator entry in a fixed block is its inverse F-symbol coefficient times the
Kronecker delta on the three unchanged basis vectors. -/
public theorem associator_hom_entry (X Y Z : Model P) (a b c d e f : ι)
    (x x' : X.basis a) (y y' : Y.basis b) (z z' : Z.basis c)
    (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    (α_ X Y Z).hom d ⟨e, c, ⟨a, b, x, y, i⟩, z, j⟩
        ⟨a, f, x', ⟨b, c, y', z', k⟩, l⟩ =
      if x = x' ∧ y = y' ∧ z = z' then P.Finv a b c d ⟨f, k, l⟩ ⟨e, i, j⟩ else 0 := by
  rw [associator_hom_apply, submatrix_apply, leftEquiv_apply, rightEquiv_apply,
    Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, Matrix.one_apply, transpose_apply]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> by_cases hz : z = z' <;> simp [*]

/-- An inverse associator entry in a fixed block is its F-symbol coefficient times the
Kronecker delta on the three unchanged basis vectors. -/
public theorem associator_inv_entry (X Y Z : Model P) (a b c d e f : ι)
    (x x' : X.basis a) (y y' : Y.basis b) (z z' : Z.basis c)
    (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    (α_ X Y Z).inv d ⟨a, f, x, ⟨b, c, y, z, k⟩, l⟩
        ⟨e, c, ⟨a, b, x', y', i⟩, z', j⟩ =
      if x = x' ∧ y = y' ∧ z = z' then P.F a b c d ⟨e, i, j⟩ ⟨f, k, l⟩ else 0 := by
  rw [associator_inv_apply, submatrix_apply, leftEquiv_apply, rightEquiv_apply,
    Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, Matrix.one_apply, transpose_apply]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> by_cases hz : z = z' <;> simp [*]

/-- Associator entries between distinct outer-grade blocks vanish. -/
public theorem associator_hom_entry_of_grade_ne (X Y Z : Model P)
    (a b c a' b' c' d e f : ι)
    (x : X.basis a) (x' : X.basis a') (y : Y.basis b) (y' : Y.basis b')
    (z : Z.basis c) (z' : Z.basis c') (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (k : Fin (N.N b' c' f)) (l : Fin (N.N a' f d))
    (h : a ≠ a' ∨ b ≠ b' ∨ c ≠ c') :
    (α_ X Y Z).hom d ⟨e, c, ⟨a, b, x, y, i⟩, z, j⟩
        ⟨a', f, x', ⟨b', c', y', z', k⟩, l⟩ = 0 := by
  rw [associator_hom_apply, submatrix_apply, leftEquiv_apply, rightEquiv_apply]
  rcases h with ha | hb | hc
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ (by simp [ha])
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ (by simp [hb])
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ (by simp [hc])

/-- The complete Kronecker-delta formula for an associator entry, including its outer-grade
block. -/
public theorem associator_hom_entry_delta (X Y Z : Model P)
    (a b c a' b' c' d e f : ι)
    (x : X.basis a) (x' : X.basis a') (y : Y.basis b) (y' : Y.basis b')
    (z : Z.basis c) (z' : Z.basis c') (i : Fin (N.N a b e)) (j : Fin (N.N e c d))
    (k : Fin (N.N b' c' f)) (l : Fin (N.N a' f d)) :
    (α_ X Y Z).hom d ⟨e, c, ⟨a, b, x, y, i⟩, z, j⟩
        ⟨a', f, x', ⟨b', c', y', z', k⟩, l⟩ =
      dite (a = a' ∧ b = b' ∧ c = c')
        (fun h => match h with
          | ⟨rfl, rfl, rfl⟩ =>
              if x = x' ∧ y = y' ∧ z = z' then P.Finv a b c d ⟨f, k, l⟩ ⟨e, i, j⟩ else 0)
        (fun _ => 0) := by
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      by_cases hc : c = c'
      · subst c'
        simpa using associator_hom_entry X Y Z a b c d e f x x' y y' z z' i j k l
      · rw [associator_hom_entry_of_grade_ne X Y Z a b c a b c' d e f x x' y y' z z' i j k l
          (Or.inr (Or.inr hc))]
        simp [hc]
    · rw [associator_hom_entry_of_grade_ne X Y Z a b c a b' c' d e f x x' y y' z z' i j k l
        (Or.inr (Or.inl hb))]
      simp [hb]
  · rw [associator_hom_entry_of_grade_ne X Y Z a b c a' b' c' d e f x x' y y' z z' i j k l
      (Or.inl ha)]
    simp [ha]

/-- Exclude an intermediate left tensor basis vector not carried by the short path. -/
private theorem short_first_basis_support
    (W X Y Z : Model P) (A B C D E p q r : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (xx : (W ⊗ X).basis p) (yy : (Y ⊗ Z).basis r) (l : Fin (N.N p r E))
    (hxx : xx ≠ ⟨A, B, w, x, i₁⟩) :
    (α_ (W ⊗ X) Y Z).hom E
      ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩ ⟨p, r, xx, yy, l⟩ = 0 := by
  rcases yy with ⟨C', D', y', z', k'⟩
  by_cases hC : C = C'
  · subst C'
    by_cases hD : D = D'
    · subst D'
      simp [associator_hom_entry, Ne.symm hxx]
    · simp [associator_hom_entry_delta, hD]
  · simp [associator_hom_entry_delta, hC]

/-- Exclude an intermediate right tensor basis vector not carried by the short path. -/
private theorem short_second_basis_support
    (W X Y Z : Model P) (A B C D E p r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E))
    (xx : (W ⊗ X).basis p) (yy : (Y ⊗ Z).basis r) (l : Fin (N.N p r E))
    (hyy : yy ≠ ⟨C, D, y, z, k⟩) :
    (α_ W X (Y ⊗ Z)).hom E ⟨p, r, xx, yy, l⟩ ⟨A, s, w, ⟨B, r, x, ⟨C, D, y, z, k⟩, m⟩, n⟩ = 0 := by
  rcases xx with ⟨A', B', w', x', j'⟩
  by_cases hA : A' = A
  · subst A'
    by_cases hB : B' = B
    · subst B'
      simp [associator_hom_entry, hyy]
    · simp [associator_hom_entry_delta, hB]
  · simp [associator_hom_entry_delta, hA]

/-- The short-path summand is supported on the two intermediate tensor grades. -/
private theorem short_sum_grade_support
    (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A) (x' : X.basis B) (y' : Y.basis C) (z' : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    (∑ a : ι, ∑ b : ι, ∑ xx : (W ⊗ X).basis a, ∑ yy : (Y ⊗ Z).basis b,
      ∑ l : Fin (N.N a b E),
        (α_ (W ⊗ X) Y Z).hom E ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩ ⟨a, b, xx, yy, l⟩ *
          (α_ W X (Y ⊗ Z)).hom E ⟨a, b, xx, yy, l⟩
            ⟨A, s, w', ⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩, n⟩) =
      ∑ xx : (W ⊗ X).basis p, ∑ yy : (Y ⊗ Z).basis r,
        ∑ l : Fin (N.N p r E),
          (α_ (W ⊗ X) Y Z).hom E
            ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩ ⟨p, r, xx, yy, l⟩ *
            (α_ W X (Y ⊗ Z)).hom E ⟨p, r, xx, yy, l⟩
              ⟨A, s, w', ⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩, n⟩ := by
  rw [Fintype.sum_eq_single p]
  · rw [Fintype.sum_eq_single r]
    intro b hb
    apply Finset.sum_eq_zero; intro xx _
    apply Finset.sum_eq_zero; intro yy _
    apply Finset.sum_eq_zero; intro l _
    rcases xx with ⟨A₀, B₀, w₀, x₀, j'⟩
    rw [associator_hom_entry_of_grade_ne W X (Y ⊗ Z)
      A₀ B₀ b A B r E p s w₀ w' x₀ x' yy ⟨C, D, y', z', k⟩ j' l m n
      (Or.inr (Or.inr hb)), mul_zero]
  · intro a ha
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro xx _
    apply Finset.sum_eq_zero; intro yy _
    apply Finset.sum_eq_zero; intro l _
    rcases yy with ⟨C₀, D₀, y₀, z₀, k'⟩
    rw [associator_hom_entry_of_grade_ne (W ⊗ X) Y Z
      p C D a C₀ D₀ E q b ⟨A, B, w, x, i₁⟩ xx y y₀ z z₀ i₂ i₃ k' l
      (Or.inl (Ne.symm ha)), zero_mul]

/-- Collapse the two intermediate native bases using the existing spectator support lemmas. -/
private theorem short_sum_basis_support
    (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A) (x' : X.basis B) (y' : Y.basis C) (z' : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    (∑ xx : (W ⊗ X).basis p, ∑ yy : (Y ⊗ Z).basis r,
      ∑ l : Fin (N.N p r E),
        (α_ (W ⊗ X) Y Z).hom E ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩ ⟨p, r, xx, yy, l⟩ *
          (α_ W X (Y ⊗ Z)).hom E ⟨p, r, xx, yy, l⟩
            ⟨A, s, w', ⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩, n⟩) =
      ∑ l : Fin (N.N p r E),
        (α_ (W ⊗ X) Y Z).hom E
          ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩
          ⟨p, r, ⟨A, B, w, x, i₁⟩, ⟨C, D, y', z', k⟩, l⟩ *
        (α_ W X (Y ⊗ Z)).hom E
          ⟨p, r, ⟨A, B, w, x, i₁⟩, ⟨C, D, y', z', k⟩, l⟩
          ⟨A, s, w', ⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩, n⟩ := by
  let f (xx : (W ⊗ X).basis p) (yy : (Y ⊗ Z).basis r)
      (l : Fin (N.N p r E)) : R :=
    (α_ (W ⊗ X) Y Z).hom E
      ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩ ⟨p, r, xx, yy, l⟩ *
      (α_ W X (Y ⊗ Z)).hom E ⟨p, r, xx, yy, l⟩
        ⟨A, s, w', ⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩, n⟩
  -- Folding into the typed summand keeps the native dependent basis carriers intact.
  change (∑ xx, ∑ yy, ∑ l, f xx yy l) = _
  calc
    (∑ xx, ∑ yy, ∑ l, f xx yy l) =
        ∑ yy, ∑ l, f ⟨A, B, w, x, i₁⟩ yy l :=
      Fintype.sum_eq_single _ fun xx hxx ↦ by
        apply Finset.sum_eq_zero; intro yy _
        apply Finset.sum_eq_zero; intro l _
        dsimp only [f]
        rw [short_first_basis_support W X Y Z A B C D E p q r
          w x y z i₁ i₂ i₃ xx yy l hxx, zero_mul]
    _ = ∑ l, f ⟨A, B, w, x, i₁⟩ ⟨C, D, y', z', k⟩ l :=
      Fintype.sum_eq_single _ fun yy hyy ↦ by
        apply Finset.sum_eq_zero; intro l _
        dsimp only [f]
        rw [short_second_basis_support W X Y Z A B C D E p r s
          w' x' y' z' k m n _ yy l hyy, mul_zero]
    _ = _ := rfl

/-- The short pentagon path vanishes if one of the four unchanged basis vectors differs. -/
private theorem pentagon_short_apply_of_basis_ne
    (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A) (x' : X.basis B) (y' : Y.basis C) (z' : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E))
    (h : ¬ (w = w' ∧ x = x' ∧ y = y' ∧ z = z')) :
    ((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) E
        ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩
        ⟨A, s, w', ⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩, n⟩ = 0 := by
  rw [comp_apply, Matrix.mul_apply, sum_tensorObj_basis,
    short_sum_grade_support W X Y Z A B C D E p q r s
      w x y z w' x' y' z' i₁ i₂ i₃ k m n,
    short_sum_basis_support W X Y Z A B C D E p q r s
      w x y z w' x' y' z' i₁ i₂ i₃ k m n]
  apply Finset.sum_eq_zero; intro l _
  rw [associator_hom_entry, associator_hom_entry]
  simp only [true_and, and_true]
  split_ifs with h₁ h₂
  · exact False.elim (h ⟨h₂.1, h₂.2, h₁.1, h₁.2⟩)
  all_goals simp only [zero_mul, mul_zero]

/-- Contract the two actual spectator bases, leaving only the shared fusion channel. -/
private theorem short_sum_basis_contract
    (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    (∑ xx : (W ⊗ X).basis p, ∑ yy : (Y ⊗ Z).basis r,
      ∑ l : Fin (N.N p r E),
        (α_ (W ⊗ X) Y Z).hom E ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩ ⟨p, r, xx, yy, l⟩ *
          (α_ W X (Y ⊗ Z)).hom E ⟨p, r, xx, yy, l⟩ ⟨A, s, w, ⟨B, r, x, ⟨C, D, y, z, k⟩, m⟩, n⟩) =
      ∑ l : Fin (N.N p r E),
        P.Finv A B r E ⟨s, m, n⟩ ⟨p, i₁, l⟩ *
          P.Finv p C D E ⟨r, k, l⟩ ⟨q, i₂, i₃⟩ := by
  rw [short_sum_basis_support W X Y Z A B C D E p q r s
    w x y z w x y z i₁ i₂ i₃ k m n]
  apply Finset.sum_congr rfl; intro l _
  rw [associator_hom_entry, associator_hom_entry]
  simp only [and_self, ite_true, mul_comm]

/-- The short pentagon path on equal outer basis vectors. -/
private theorem pentagon_short_apply_eq_basis
    (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    ((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) E
        ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩
        ⟨A, s, w, ⟨B, r, x, ⟨C, D, y, z, k⟩, m⟩, n⟩ =
      ∑ l : Fin (N.N p r E),
        P.Finv A B r E ⟨s, m, n⟩ ⟨p, i₁, l⟩ * P.Finv p C D E ⟨r, k, l⟩ ⟨q, i₂, i₃⟩ := by
  rw [comp_apply, Matrix.mul_apply]
  conv_lhs => rw [sum_tensorObj_basis]
  rw [short_sum_grade_support W X Y Z A B C D E p q r s
    w x y z w x y z i₁ i₂ i₃ k m n]
  exact short_sum_basis_contract W X Y Z A B C D E p q r s w x y z i₁ i₂ i₃ k m n

/-- The entry of the short path around the model pentagon. -/
public theorem pentagon_short_apply (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A) (x' : X.basis B) (y' : Y.basis C) (z' : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    ((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) E
        ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩
        ⟨A, s, w', ⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩, n⟩ =
      if w = w' ∧ x = x' ∧ y = y' ∧ z = z' then
        ∑ l : Fin (N.N p r E),
          P.Finv A B r E ⟨s, m, n⟩ ⟨p, i₁, l⟩ * P.Finv p C D E ⟨r, k, l⟩ ⟨q, i₂, i₃⟩
      else 0 := by
  by_cases hw : w = w' <;> by_cases hx : x = x' <;> by_cases hy : y = y' <;>
    by_cases hz : z = z'
  · subst w'
    subst x'
    subst y'
    subst z'
    simpa only [and_self, ite_true] using
      pentagon_short_apply_eq_basis W X Y Z A B C D E p q r s w x y z i₁ i₂ i₃ k m n
  all_goals
    have h : ¬ (w = w' ∧ x = x' ∧ y = y' ∧ z = z') := by
      rintro ⟨hW, hX, hY, hZ⟩
      contradiction
    simp only [h, ↓reduceIte]
    exact pentagon_short_apply_of_basis_ne W X Y Z A B C D E p q r s
      w x y z w' x' y' z' i₁ i₂ i₃ k m n h

end Model

end FSymbols

end TauCeti
