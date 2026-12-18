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
with grade and spectator deltas. These formulas compute the short pentagon path
without assuming the pentagon and supply the full model-pentagon proof.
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
  rw [comp_apply, Matrix.mul_apply]
  conv_lhs =>
    change (∑ j : Σ a b, (W ⊗ X).basis a × (Y ⊗ Z).basis b × Fin (N.N a b E), _)
    rw [Fintype.sum_sigma]
    arg 2; ext a
    rw [Fintype.sum_sigma]
    arg 2; ext b
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro xx _
  apply Finset.sum_eq_zero; intro yy _
  apply Finset.sum_eq_zero; intro l _
  rcases xx with ⟨A₀, B₀, w₀, x₀, j₀⟩
  rcases yy with ⟨C₀, D₀, y₀, z₀, k₀⟩
  by_cases hL : p = a ∧ C = C₀ ∧ D = D₀
  · rcases hL with ⟨hp, hC, hD⟩
    subst a
    subst C₀
    subst D₀
    by_cases hR : A₀ = A ∧ B₀ = B ∧ b = r
    · rcases hR with ⟨hA, hB, hr⟩
      subst A₀
      subst B₀
      subst b
      rw [associator_hom_entry, associator_hom_entry]
      split_ifs with h₁ h₂
      · exfalso
        apply h
        have hwx := (tensorObj_mk_eq_mk_iff w x i₁ w₀ x₀ j₀).mp h₁.1
        have hyz := (tensorObj_mk_eq_mk_iff y₀ z₀ k₀ y' z' k).mp h₂.2.2
        exact ⟨(eq_of_heq hwx.2.2.1).trans h₂.1,
          (eq_of_heq hwx.2.2.2.1).trans h₂.2.1,
          h₁.2.1.trans (eq_of_heq hyz.2.2.1),
          h₁.2.2.trans (eq_of_heq hyz.2.2.2.1)⟩
      all_goals first | exact mul_zero _ | exact zero_mul _
    · simp [associator_hom_entry_delta, hR]
  · by_cases hR : A₀ = A ∧ B₀ = B ∧ b = r
    · rcases hR with ⟨hA, hB, hr⟩
      subst A₀
      subst B₀
      subst b
      simp [associator_hom_entry_delta, hL]
    · simp [associator_hom_entry_delta, hL]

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
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    (∑ a : ι, ∑ b : ι, ∑ xx : (W ⊗ X).basis a, ∑ yy : (Y ⊗ Z).basis b,
      ∑ l : Fin (N.N a b E),
        (α_ (W ⊗ X) Y Z).hom E ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩ ⟨a, b, xx, yy, l⟩ *
          (α_ W X (Y ⊗ Z)).hom E ⟨a, b, xx, yy, l⟩ ⟨A, s, w, ⟨B, r, x, ⟨C, D, y, z, k⟩, m⟩, n⟩) =
      ∑ xx : (W ⊗ X).basis p, ∑ yy : (Y ⊗ Z).basis r,
        ∑ l : Fin (N.N p r E),
          (α_ (W ⊗ X) Y Z).hom E
            ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩ ⟨p, r, xx, yy, l⟩ *
            (α_ W X (Y ⊗ Z)).hom E ⟨p, r, xx, yy, l⟩
              ⟨A, s, w, ⟨B, r, x, ⟨C, D, y, z, k⟩, m⟩, n⟩ := by
  rw [Fintype.sum_eq_single p]
  · rw [Fintype.sum_eq_single r]
    intro b hb
    apply Finset.sum_eq_zero; intro xx _
    apply Finset.sum_eq_zero; intro yy _
    apply Finset.sum_eq_zero; intro l _
    rcases xx with ⟨A', B', w', x', j'⟩
    rw [associator_hom_entry_of_grade_ne W X (Y ⊗ Z)
      A' B' b A B r E p s w' w x' x yy ⟨C, D, y, z, k⟩ j' l m n
      (Or.inr (Or.inr hb)), mul_zero]
  · intro a ha
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro xx _
    apply Finset.sum_eq_zero; intro yy _
    apply Finset.sum_eq_zero; intro l _
    rcases yy with ⟨C', D', y', z', k'⟩
    rw [associator_hom_entry_of_grade_ne (W ⊗ X) Y Z
      p C D a C' D' E q b ⟨A, B, w, x, i₁⟩ xx y y' z z' i₂ i₃ k' l
      (Or.inl (Ne.symm ha)), zero_mul]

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
  let f (xx : (W ⊗ X).basis p) (yy : (Y ⊗ Z).basis r)
      (l : Fin (N.N p r E)) : R :=
    (α_ (W ⊗ X) Y Z).hom E
      ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩ ⟨p, r, xx, yy, l⟩ *
        (α_ W X (Y ⊗ Z)).hom E ⟨p, r, xx, yy, l⟩
          ⟨A, s, w, ⟨B, r, x, ⟨C, D, y, z, k⟩, m⟩, n⟩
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
    _ = ∑ l, f ⟨A, B, w, x, i₁⟩ ⟨C, D, y, z, k⟩ l :=
      Fintype.sum_eq_single _ fun yy hyy ↦ by
        apply Finset.sum_eq_zero; intro l _
        dsimp only [f]
        rw [short_second_basis_support W X Y Z A B C D E p r s
          w x y z k m n _ yy l hyy, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl; intro l _
      dsimp only [f]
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
  conv_lhs =>
    change (∑ j : Σ a b, (W ⊗ X).basis a × (Y ⊗ Z).basis b × Fin (N.N a b E), _)
    rw [Fintype.sum_sigma]
    arg 2; ext a
    rw [Fintype.sum_sigma]
    arg 2; ext b
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    rw [Fintype.sum_prod_type]
  rw [short_sum_grade_support W X Y Z A B C D E p q r s w x y z i₁ i₂ i₃ k m n]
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

/-- A right-whiskering entry keeps the spectator basis vector and fusion channel fixed. -/
public theorem whiskerRight_entry_delta {U V : Model P}
    (f : U ⟶ V) (Y : Model P) (a b a' b' d : ι)
    (x : U.basis a) (x' : V.basis a') (y : Y.basis b) (y' : Y.basis b')
    (i : Fin (N.N a b d)) (i' : Fin (N.N a' b' d)) :
    (f ▷ Y) d ⟨a, b, x, y, i⟩ ⟨a', b', x', y', i'⟩ =
      dite (a = a' ∧ b = b')
        (fun h => match h with
          | ⟨rfl, rfl⟩ => if y = y' ∧ i = i' then f a x x' else 0)
        (fun _ => 0) := by
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      by_cases hy : y = y' <;> by_cases hi : i = i' <;>
        simp [whiskerRight_apply, Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, hy, hi]
    · simp [whiskerRight_apply, Matrix.blockDiagonal'_apply, hb]
  · simp [whiskerRight_apply, Matrix.blockDiagonal'_apply, ha]

/-- A left-whiskering entry keeps the spectator basis vector and fusion channel fixed. -/
public theorem whiskerLeft_entry_delta (X : Model P)
    {U V : Model P} (g : U ⟶ V) (a b a' b' d : ι)
    (x : X.basis a) (x' : X.basis a') (y : U.basis b) (y' : V.basis b')
    (i : Fin (N.N a b d)) (i' : Fin (N.N a' b' d)) :
    (X ◁ g) d ⟨a, b, x, y, i⟩ ⟨a', b', x', y', i'⟩ =
      dite (a = a' ∧ b = b')
        (fun h => match h with
          | ⟨rfl, rfl⟩ => if x = x' ∧ i = i' then g b y y' else 0)
        (fun _ => 0) := by
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      by_cases hx : x = x' <;> by_cases hi : i = i' <;>
        simp [whiskerLeft_apply, Matrix.blockDiagonal'_apply_eq, kroneckerMap_apply, hx, hi]
    · simp [whiskerLeft_apply, Matrix.blockDiagonal'_apply, hb]
  · simp [whiskerLeft_apply, Matrix.blockDiagonal'_apply, ha]

end Model

end FSymbols

end TauCeti
