/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.InversePentagon
public import TauCeti.CategoryTheory.Monoidal.FSymbols.ModelPentagonCoefficients

/-!
# The pentagon for the F-symbol model

An F-symbol system equips its model category with a monoidal category structure.  The only
coherence axiom not proved in
`TauCeti.CategoryTheory.Monoidal.FSymbols.Tensor` is the pentagon.  On basis vectors, its short
path is a sum over one fusion channel of products of two inverse F-matrix entries.
The long path is a sum over t, a, b and c of products of three inverse F-matrix entries.
Their equality is exactly `TauCeti.FSymbols.pentagon_inv`.

## Main result

* `TauCeti.FSymbols.Model.instMonoidalCategory`: the model of an F-symbol system is monoidal.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1, eq. (177) and Fig. 17a.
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

/-- The three entries of the long path on fixed intermediate basis vectors. -/
private theorem pentagon_long_entry_product
    (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A) (x' : X.basis B) (y' : Y.basis C) (z' : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E))
    (q₀ D₀ A₀ t B₀ C₀ A₁ s₀ t₁ D₁ B₁ C₁ : ι)
    (w₀ : W.basis A₀) (x₀ : X.basis B₀) (y₀ : Y.basis C₀) (z₀ : Z.basis D₀)
    (w₁ : W.basis A₁) (x₁ : X.basis B₁) (y₁ : Y.basis C₁) (z₁ : Z.basis D₁)
    (a₀ : Fin (N.N B₀ C₀ t)) (b₀ : Fin (N.N A₀ t q₀))
    (j₀ : Fin (N.N q₀ D₀ E)) (a₁ : Fin (N.N B₁ C₁ t₁))
    (c₀ : Fin (N.N t₁ D₁ s₀)) (n₀ : Fin (N.N A₁ s₀ E)) :
    ((α_ W X Y).hom ▷ Z) E
        ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ : ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
        ⟨q₀, D₀, (⟨A₀, t, w₀, ⟨B₀, C₀, x₀, y₀, a₀⟩, b₀⟩ :
          (W ⊗ (X ⊗ Y)).basis q₀), z₀, j₀⟩ *
      (α_ W (X ⊗ Y) Z).hom E
        ⟨q₀, D₀, ⟨A₀, t, w₀, ⟨B₀, C₀, x₀, y₀, a₀⟩, b₀⟩, z₀, j₀⟩
        ⟨A₁, s₀, w₁, ⟨t₁, D₁, ⟨B₁, C₁, x₁, y₁, a₁⟩, z₁, c₀⟩, n₀⟩ *
      (W ◁ (α_ X Y Z).hom) E
        ⟨A₁, s₀, w₁, (⟨t₁, D₁, ⟨B₁, C₁, x₁, y₁, a₁⟩, z₁, c₀⟩ :
          ((X ⊗ Y) ⊗ Z).basis s₀), n₀⟩
        ⟨A, s, w', (⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩ :
          (X ⊗ (Y ⊗ Z)).basis s), n⟩ =
      dite (q = q₀ ∧ D = D₀)
        (fun hR => match hR with
          | ⟨rfl, rfl⟩ =>
            dite (A = A₀ ∧ B = B₀ ∧ C = C₀)
              (fun hI => match hI with
                | ⟨rfl, rfl, rfl⟩ =>
                  dite (A = A₁ ∧ t = t₁ ∧ D = D₁)
                    (fun hM => match hM with
                      | ⟨rfl, rfl, rfl⟩ =>
                        dite (s = s₀ ∧ B = B₁ ∧ C = C₁)
                          (fun hL => match hL with
                            | ⟨rfl, rfl, rfl⟩ =>
                              if (((z = z₀ ∧ i₃ = j₀) ∧
                                  (w = w₀ ∧ x = x₀ ∧ y = y₀)) ∧
                                  (w₀ = w₁ ∧
                                    (⟨B, C, x₀, y₀, a₀⟩ : (X ⊗ Y).basis t) =
                                      ⟨B, C, x₁, y₁, a₁⟩ ∧ z₀ = z₁)) ∧
                                  ((w₁ = w' ∧ n₀ = n) ∧
                                    (x₁ = x' ∧ y₁ = y' ∧ z₁ = z')) then
                                P.Finv A B C q ⟨t, a₀, b₀⟩ ⟨p, i₁, i₂⟩ *
                                  P.Finv A t D E ⟨s, c₀, n₀⟩ ⟨q, b₀, j₀⟩ *
                                  P.Finv B C D s ⟨r, k, m⟩ ⟨t, a₁, c₀⟩
                              else 0)
                          (fun _ => 0))
                    (fun _ => 0))
              (fun _ => 0))
        (fun _ => 0) := by
  by_cases hR : q = q₀ ∧ D = D₀
  · rcases hR with ⟨hq, hD⟩
    subst q₀
    subst D₀
    by_cases hI : A = A₀ ∧ B = B₀ ∧ C = C₀
    · rcases hI with ⟨hA, hB, hC⟩
      subst A₀
      subst B₀
      subst C₀
      by_cases hM : A = A₁ ∧ t = t₁ ∧ D = D₁
      · rcases hM with ⟨hA, ht, hD⟩
        subst A₁
        subst t₁
        subst D₁
        by_cases hL : s = s₀ ∧ B = B₁ ∧ C = C₁
        · rcases hL with ⟨hs, hB, hC⟩
          subst s₀
          subst B₁
          subst C₁
          simp only [whiskerRight_entry_delta, whiskerLeft_entry_delta,
            associator_hom_entry, and_self, dite_true]
          rw [← ite_and, ← ite_and, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero]
        · by_cases hs : s = s₀
          · subst s₀
            have hL' : ¬ (B = B₁ ∧ C = C₁) := by
              intro h
              exact hL ⟨rfl, h.1, h.2⟩
            have hBC' : ¬ (B₁ = B ∧ C₁ = C) := by
              intro h
              exact hL' ⟨h.1.symm, h.2.symm⟩
            simp [whiskerLeft_entry_delta, associator_hom_entry_delta, hBC', hL']
          · simp [whiskerLeft_entry_delta, Ne.symm hs, hL]
      · simp [associator_hom_entry_delta, hM]
    · simp [whiskerRight_entry_delta, associator_hom_entry_delta, hI]
  · simp [whiskerRight_entry_delta, hR]

/-- A nonmatching first intermediate grade annihilates the product with any remaining path. -/
private theorem pentagon_long_sum_q_ne
    (W X Y Z : Model P) (A B C D E p q q₀ : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (f : ((W ⊗ (X ⊗ Y)) ⊗ Z).basis E → R) (hq : q₀ ≠ q) :
    (∑ D₀ : ι, ∑ u : (W ⊗ (X ⊗ Y)).basis q₀, ∑ z₀ : Z.basis D₀,
      ∑ j₀ : Fin (N.N q₀ D₀ E),
        ((α_ W X Y).hom ▷ Z) E
          ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
            ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
          ⟨q₀, D₀, u, z₀, j₀⟩ * f ⟨q₀, D₀, u, z₀, j₀⟩) = 0 := by
  repeat' (apply Finset.sum_eq_zero; intro _ _)
  rw [whiskerRight_entry_delta]
  simp only [Ne.symm hq, false_and, dite_false, zero_mul]

/-- A nonmatching spectator grade annihilates the product with the remaining long path. -/
private theorem pentagon_long_sum_D_ne
    (W X Y Z : Model P) (A B C D D₀ E p q : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (f : ((W ⊗ (X ⊗ Y)) ⊗ Z).basis E → R) (hD : D₀ ≠ D) :
    (∑ u : (W ⊗ (X ⊗ Y)).basis q, ∑ z₀ : Z.basis D₀,
      ∑ j₀ : Fin (N.N q D₀ E),
        ((α_ W X Y).hom ▷ Z) E
          ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
            ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
          ⟨q, D₀, u, z₀, j₀⟩ * f ⟨q, D₀, u, z₀, j₀⟩) = 0 := by
  repeat' (apply Finset.sum_eq_zero; intro _ _)
  rw [whiskerRight_entry_delta]
  simp only [Ne.symm hD, and_false, dite_false, zero_mul]

/-- A nonmatching W-grade annihilates the first associator, with the remaining path opaque. -/
private theorem pentagon_long_sum_A_ne
    (W X Y Z : Model P) (A A₀ B C D E p q : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (f : ((W ⊗ (X ⊗ Y)) ⊗ Z).basis E → R) (hA : A₀ ≠ A) :
    (∑ t : ι, ∑ w₀ : W.basis A₀, ∑ u : (X ⊗ Y).basis t,
      ∑ b : Fin (N.N A₀ t q), ∑ z₀ : Z.basis D, ∑ j₀ : Fin (N.N q D E),
        ((α_ W X Y).hom ▷ Z) E
          ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
            ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
          ⟨q, D, (⟨A₀, t, w₀, u, b⟩ : (W ⊗ (X ⊗ Y)).basis q), z₀, j₀⟩ *
            f ⟨q, D, (⟨A₀, t, w₀, u, b⟩ : (W ⊗ (X ⊗ Y)).basis q), z₀, j₀⟩) = 0 := by
  apply Finset.sum_eq_zero; intro t _
  apply Finset.sum_eq_zero; intro w₀ _
  apply Finset.sum_eq_zero; intro u _
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro z₀ _
  apply Finset.sum_eq_zero; intro j₀ _
  rcases u with ⟨B₀, C₀, x₀, y₀, a₀⟩
  rw [whiskerRight_entry_delta]
  simp only [and_self, dite_true]
  rw [associator_hom_entry_of_grade_ne W X Y A B C A₀ B₀ C₀ q p t
    w w₀ x x₀ y y₀ i₁ i₂ a₀ b (Or.inl (Ne.symm hA))]
  simp only [ite_self, zero_mul]

/-- At fixed intermediate grades, a different W-basis vector kills the first entry. -/
private theorem pentagon_long_first_w_ne
    (W X Y Z : Model P) (A B C D E p q t : ι)
    (w w₀ : W.basis A) (x : X.basis B) (y : Y.basis C) (z z₀ : Z.basis D)
    (u : (X ⊗ Y).basis t) (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (i₃ j₀ : Fin (N.N q D E)) (b : Fin (N.N A t q)) (hw : w₀ ≠ w) :
    ((α_ W X Y).hom ▷ Z) E
      ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
            ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
      ⟨q, D, (⟨A, t, w₀, u, b⟩ : (W ⊗ (X ⊗ Y)).basis q), z₀, j₀⟩ = 0 := by
  rcases u with ⟨B₀, C₀, x₀, y₀, a₀⟩
  rw [whiskerRight_entry_delta]
  simp only [and_self, dite_true]
  by_cases hB : B = B₀
  · subst B₀
    by_cases hC : C = C₀
    · subst C₀
      rw [associator_hom_entry]
      simp only [Ne.symm hw, false_and, ite_false, ite_self]
    · rw [associator_hom_entry_of_grade_ne W X Y A B C A B C₀ q p t
        w w₀ x x₀ y y₀ i₁ i₂ a₀ b (Or.inr (Or.inr hC))]
      simp only [ite_self]
  · rw [associator_hom_entry_of_grade_ne W X Y A B C A B₀ C₀ q p t
      w w₀ x x₀ y y₀ i₁ i₂ a₀ b (Or.inr (Or.inl hB))]
    simp only [ite_self]

/-- Collapse only the W-basis sum at fixed q, D, A and t. -/
private theorem pentagon_long_sum_w
    (W X Y Z : Model P) (A B C D E p q t : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (f : ((W ⊗ (X ⊗ Y)) ⊗ Z).basis E → R) :
    (∑ w₀ : W.basis A, ∑ u : (X ⊗ Y).basis t, ∑ b : Fin (N.N A t q),
      ∑ z₀ : Z.basis D, ∑ j₀ : Fin (N.N q D E),
        ((α_ W X Y).hom ▷ Z) E
          ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
            ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
          ⟨q, D, (⟨A, t, w₀, u, b⟩ : (W ⊗ (X ⊗ Y)).basis q), z₀, j₀⟩ *
            f ⟨q, D, (⟨A, t, w₀, u, b⟩ : (W ⊗ (X ⊗ Y)).basis q), z₀, j₀⟩) =
    ∑ u : (X ⊗ Y).basis t, ∑ b : Fin (N.N A t q),
      ∑ z₀ : Z.basis D, ∑ j₀ : Fin (N.N q D E),
        ((α_ W X Y).hom ▷ Z) E
          ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
            ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
          ⟨q, D, (⟨A, t, w, u, b⟩ : (W ⊗ (X ⊗ Y)).basis q), z₀, j₀⟩ *
            f ⟨q, D, (⟨A, t, w, u, b⟩ : (W ⊗ (X ⊗ Y)).basis q), z₀, j₀⟩ := by
  apply Fintype.sum_eq_single w
  intro w₀ hw
  apply Finset.sum_eq_zero; intro u _
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro z₀ _
  apply Finset.sum_eq_zero; intro j₀ _
  rw [pentagon_long_first_w_ne W X Y Z A B C D E p q t w w₀ x y z z₀ u
    i₁ i₂ i₃ j₀ b hw, zero_mul]

/-- Contract q, D, A and W-basis sums without expanding the remaining path. -/
private theorem pentagon_long_sum_first
    (W X Y Z : Model P) (A B C D E p q : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (f : ((W ⊗ (X ⊗ Y)) ⊗ Z).basis E → R) :
    (∑ q₀ : ι, ∑ D₀ : ι, ∑ u : (W ⊗ (X ⊗ Y)).basis q₀,
      ∑ z₀ : Z.basis D₀, ∑ j₀ : Fin (N.N q₀ D₀ E),
        ((α_ W X Y).hom ▷ Z) E
          ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
            ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
          ⟨q₀, D₀, u, z₀, j₀⟩ * f ⟨q₀, D₀, u, z₀, j₀⟩) =
    ∑ t : ι, ∑ u : (X ⊗ Y).basis t, ∑ b : Fin (N.N A t q),
      ∑ z₀ : Z.basis D, ∑ j₀ : Fin (N.N q D E),
        ((α_ W X Y).hom ▷ Z) E
          ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
            ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
          ⟨q, D, (⟨A, t, w, u, b⟩ : (W ⊗ (X ⊗ Y)).basis q), z₀, j₀⟩ *
            f ⟨q, D, (⟨A, t, w, u, b⟩ : (W ⊗ (X ⊗ Y)).basis q), z₀, j₀⟩ := by
  rw [Fintype.sum_eq_single q]
  · rw [Fintype.sum_eq_single D]
    · conv_lhs =>
        change (∑ j : Σ a b, W.basis a × (X ⊗ Y).basis b × Fin (N.N a b q), _)
        rw [Fintype.sum_sigma]
        arg 2; ext a
        rw [Fintype.sum_sigma]
        arg 2; ext b
        rw [Fintype.sum_prod_type]
        arg 2; ext x
        rw [Fintype.sum_prod_type]
      rw [Fintype.sum_eq_single A]
      · apply Finset.sum_congr rfl; intro t _
        exact pentagon_long_sum_w W X Y Z A B C D E p q t w x y z i₁ i₂ i₃ f
      · intro A₀ hA
        exact pentagon_long_sum_A_ne W X Y Z A A₀ B C D E p q
          w x y z i₁ i₂ i₃ f hA
    · intro D₀ hD
      exact pentagon_long_sum_D_ne W X Y Z A B C D D₀ E p q
        w x y z i₁ i₂ i₃ f hD
  · intro q₀ hq
    exact pentagon_long_sum_q_ne W X Y Z A B C D E p q q₀
      w x y z i₁ i₂ i₃ f hq

/-- Contract the spectator basis and channel in a right-whiskering product sum. -/
public theorem whiskerRight_sum_spectator {U V : Model P}
    (g : U ⟶ V) (Z : Model P) (q D E : ι)
    (u : U.basis q) (v : V.basis q) (z : Z.basis D) (i : Fin (N.N q D E))
    (f : (V ⊗ Z).basis E → R) :
    (∑ z₀ : Z.basis D, ∑ j : Fin (N.N q D E),
      (g ▷ Z) E ⟨q, D, u, z, i⟩ ⟨q, D, v, z₀, j⟩ *
        f ⟨q, D, v, z₀, j⟩) = g q u v * f ⟨q, D, v, z, i⟩ := by
  rw [Fintype.sum_eq_single z]
  · rw [Fintype.sum_eq_single i]
    · rw [whiskerRight_entry_delta]
      simp only [and_self, dite_true, ite_true]
    · intro j hj
      rw [whiskerRight_entry_delta]
      simp only [and_self, dite_true, Ne.symm hj, and_false, ite_false, zero_mul]
  · intro z₀ hz
    apply Finset.sum_eq_zero; intro j _
    rw [whiskerRight_entry_delta]
    simp only [and_self, dite_true, Ne.symm hz, false_and, ite_false, zero_mul]

/-- A different X-grade kills the first associator product sum. -/
private theorem pentagon_long_sum_B_ne
    (W X Y : Model P) (A B B₀ C p q t : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (f : (X ⊗ Y).basis t → Fin (N.N A t q) → R) (hB : B₀ ≠ B) :
    (∑ C₀ : ι, ∑ x₀ : X.basis B₀, ∑ y₀ : Y.basis C₀,
      ∑ a : Fin (N.N B₀ C₀ t), ∑ b : Fin (N.N A t q),
        (α_ W X Y).hom q
          ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩
          ⟨A, t, w, (⟨B₀, C₀, x₀, y₀, a⟩ : (X ⊗ Y).basis t), b⟩ *
            f ⟨B₀, C₀, x₀, y₀, a⟩ b) = 0 := by
  apply Finset.sum_eq_zero; intro C₀ _
  apply Finset.sum_eq_zero; intro x₀ _
  apply Finset.sum_eq_zero; intro y₀ _
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro b _
  rw [associator_hom_entry_of_grade_ne W X Y A B C A B₀ C₀ q p t
    w w x x₀ y y₀ i₁ i₂ a b (Or.inr (Or.inl (Ne.symm hB))), zero_mul]

/-- A different Y-grade kills the first associator product sum. -/
private theorem pentagon_long_sum_C_ne
    (W X Y : Model P) (A B C C₀ p q t : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (f : (X ⊗ Y).basis t → Fin (N.N A t q) → R) (hC : C₀ ≠ C) :
    (∑ x₀ : X.basis B, ∑ y₀ : Y.basis C₀,
      ∑ a : Fin (N.N B C₀ t), ∑ b : Fin (N.N A t q),
        (α_ W X Y).hom q
          ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩
          ⟨A, t, w, (⟨B, C₀, x₀, y₀, a⟩ : (X ⊗ Y).basis t), b⟩ *
            f ⟨B, C₀, x₀, y₀, a⟩ b) = 0 := by
  apply Finset.sum_eq_zero; intro x₀ _
  apply Finset.sum_eq_zero; intro y₀ _
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro b _
  rw [associator_hom_entry_of_grade_ne W X Y A B C A B C₀ q p t
    w w x x₀ y y₀ i₁ i₂ a b (Or.inr (Or.inr (Ne.symm hC))), zero_mul]

/-- Collapse the X-basis sum without inspecting the remaining path. -/
private theorem pentagon_long_sum_x
    (W X Y : Model P) (A B C p q t : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (f : (X ⊗ Y).basis t → Fin (N.N A t q) → R) :
    (∑ x₀ : X.basis B, ∑ y₀ : Y.basis C,
      ∑ a : Fin (N.N B C t), ∑ b : Fin (N.N A t q),
        (α_ W X Y).hom q
          ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩
          ⟨A, t, w, (⟨B, C, x₀, y₀, a⟩ : (X ⊗ Y).basis t), b⟩ *
            f ⟨B, C, x₀, y₀, a⟩ b) =
    ∑ y₀ : Y.basis C, ∑ a : Fin (N.N B C t), ∑ b : Fin (N.N A t q),
      (α_ W X Y).hom q
        ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩
        ⟨A, t, w, (⟨B, C, x, y₀, a⟩ : (X ⊗ Y).basis t), b⟩ *
          f ⟨B, C, x, y₀, a⟩ b := by
  apply Fintype.sum_eq_single x
  intro x₀ hx
  repeat' (apply Finset.sum_eq_zero; intro _ _)
  rw [associator_hom_entry]
  simp only [Ne.symm hx, false_and, and_false, ite_false, zero_mul]

/-- Collapse the Y-basis sum and retain both fusion indices. -/
private theorem pentagon_long_sum_y
    (W X Y : Model P) (A B C p q t : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (f : (X ⊗ Y).basis t → Fin (N.N A t q) → R) :
    (∑ y₀ : Y.basis C, ∑ a : Fin (N.N B C t), ∑ b : Fin (N.N A t q),
      (α_ W X Y).hom q
        ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩
        ⟨A, t, w, (⟨B, C, x, y₀, a⟩ : (X ⊗ Y).basis t), b⟩ *
          f ⟨B, C, x, y₀, a⟩ b) =
    ∑ a : Fin (N.N B C t), ∑ b : Fin (N.N A t q),
      P.Finv A B C q ⟨t, a, b⟩ ⟨p, i₁, i₂⟩ * f ⟨B, C, x, y, a⟩ b := by
  rw [Fintype.sum_eq_single y]
  · apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [associator_hom_entry]
    simp only [and_self, ite_true]
  · intro y₀ hy
    repeat' (apply Finset.sum_eq_zero; intro _ _)
    rw [associator_hom_entry]
    simp only [Ne.symm hy, and_false, ite_false, zero_mul]

/-- Contract the X and Y basis and grade sums, preserving a and b. -/
private theorem pentagon_long_sum_xy
    (W X Y : Model P) (A B C p q t : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q))
    (f : (X ⊗ Y).basis t → Fin (N.N A t q) → R) :
    (∑ u : (X ⊗ Y).basis t, ∑ b : Fin (N.N A t q),
      (α_ W X Y).hom q
        ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ ⟨A, t, w, u, b⟩ * f u b) =
    ∑ a : Fin (N.N B C t), ∑ b : Fin (N.N A t q),
      P.Finv A B C q ⟨t, a, b⟩ ⟨p, i₁, i₂⟩ * f ⟨B, C, x, y, a⟩ b := by
  conv_lhs =>
    change (∑ j : Σ a b, X.basis a × Y.basis b × Fin (N.N a b t), _)
    rw [Fintype.sum_sigma]
    arg 2; ext a
    rw [Fintype.sum_sigma]
    arg 2; ext b
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single B]
  · rw [Fintype.sum_eq_single C]
    · rw [pentagon_long_sum_x, pentagon_long_sum_y]
    · intro C₀ hC
      exact pentagon_long_sum_C_ne W X Y A B C C₀ p q t w x y i₁ i₂ f hC
  · intro B₀ hB
    exact pentagon_long_sum_B_ne W X Y A B B₀ C p q t w x y i₁ i₂ f hB

/-- Contract the first long-path intermediate basis, keeping t, a and b. -/
private theorem pentagon_long_contract_first
    (W X Y Z : Model P) (A B C D E p q : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (f : ((W ⊗ (X ⊗ Y)) ⊗ Z).basis E → R) :
    (∑ u : ((W ⊗ (X ⊗ Y)) ⊗ Z).basis E,
      ((α_ W X Y).hom ▷ Z) E
        ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
          ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩ u * f u) =
    ∑ t : ι, ∑ a : Fin (N.N B C t), ∑ b : Fin (N.N A t q),
      P.Finv A B C q ⟨t, a, b⟩ ⟨p, i₁, i₂⟩ *
        f ⟨q, D, ⟨A, t, w, ⟨B, C, x, y, a⟩, b⟩, z, i₃⟩ := by
  conv_lhs =>
    change (∑ j : Σ a b, (W ⊗ (X ⊗ Y)).basis a × Z.basis b × Fin (N.N a b E), _)
    rw [Fintype.sum_sigma]
    arg 2; ext a
    rw [Fintype.sum_sigma]
    arg 2; ext b
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    rw [Fintype.sum_prod_type]
  rw [pentagon_long_sum_first]
  apply Finset.sum_congr rfl; intro t _
  conv_lhs =>
    arg 2; ext u
    arg 2; ext b
    rw [whiskerRight_sum_spectator]
  exact pentagon_long_sum_xy W X Y A B C p q t w x y i₁ i₂
    (fun u b => f ⟨q, D, ⟨A, t, w, u, b⟩, z, i₃⟩)

/-- Contract a left-whiskered target while keeping the preceding factor opaque. -/
public theorem whiskerLeft_product_sum (W : Model P)
    {U V : Model P} (g : U ⟶ V) (A s E : ι)
    (w : W.basis A) (y : V.basis s) (n : Fin (N.N A s E))
    (f : (W ⊗ U).basis E → R) :
    (∑ v : (W ⊗ U).basis E, f v * (W ◁ g) E v ⟨A, s, w, y, n⟩) =
    ∑ u : U.basis s, f ⟨A, s, w, u, n⟩ * g s u y := by
  conv_lhs =>
    change (∑ j : Σ a b, W.basis a × U.basis b × Fin (N.N a b E), _)
    rw [Fintype.sum_sigma]
    arg 2; ext a
    rw [Fintype.sum_sigma]
    arg 2; ext b
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single A]
  · rw [Fintype.sum_eq_single s]
    · rw [Fintype.sum_eq_single w]
      · apply Finset.sum_congr rfl; intro u _
        rw [Fintype.sum_eq_single n]
        · rw [whiskerLeft_entry_delta]
          simp only [and_self, dite_true, ite_true]
        · intro n₀ hn
          rw [whiskerLeft_entry_delta]
          simp only [and_self, dite_true, hn, and_false, ite_false, mul_zero]
      · intro w₀ hw
        repeat' (apply Finset.sum_eq_zero; intro _ _)
        rw [whiskerLeft_entry_delta]
        simp only [and_self, dite_true, hw, false_and, ite_false, mul_zero]
    · intro s₀ hs
      repeat' (apply Finset.sum_eq_zero; intro _ _)
      rw [whiskerLeft_entry_delta]
      simp only [hs, and_false, dite_false, mul_zero]
  · intro A₀ hA
    repeat' (apply Finset.sum_eq_zero; intro _ _)
    rw [whiskerLeft_entry_delta]
    simp only [hA, false_and, dite_false, mul_zero]

/-- Contract an associator target with fixed W-basis and final channel, retaining c. -/
private theorem associator_sum_fixed_W
    (W U Z : Model P) (A t D q E s : ι)
    (w : W.basis A) (u : U.basis t) (z : Z.basis D)
    (b : Fin (N.N A t q)) (j : Fin (N.N q D E)) (n : Fin (N.N A s E))
    (f : (U ⊗ Z).basis s → R) :
    (∑ v : (U ⊗ Z).basis s,
      (α_ W U Z).hom E ⟨q, D, (⟨A, t, w, u, b⟩ : (W ⊗ U).basis q), z, j⟩
        ⟨A, s, w, v, n⟩ * f v) =
    ∑ c : Fin (N.N t D s),
      P.Finv A t D E ⟨s, c, n⟩ ⟨q, b, j⟩ * f ⟨t, D, u, z, c⟩ := by
  conv_lhs =>
    change (∑ j : Σ a b, U.basis a × Z.basis b × Fin (N.N a b s), _)
    rw [Fintype.sum_sigma]
    arg 2; ext a
    rw [Fintype.sum_sigma]
    arg 2; ext b
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single t]
  · rw [Fintype.sum_eq_single D]
    · rw [Fintype.sum_eq_single u]
      · rw [Fintype.sum_eq_single z]
        · apply Finset.sum_congr rfl; intro c _
          rw [associator_hom_entry]
          simp only [and_self, ite_true]
        · intro z₀ hz
          apply Finset.sum_eq_zero; intro c _
          rw [associator_hom_entry]
          simp only [Ne.symm hz, and_false, ite_false, zero_mul]
      · intro u₀ hu
        repeat' (apply Finset.sum_eq_zero; intro _ _)
        rw [associator_hom_entry]
        simp only [Ne.symm hu, false_and, and_false, ite_false, zero_mul]
    · intro D₀ hD
      apply Finset.sum_eq_zero; intro u₀ _
      apply Finset.sum_eq_zero; intro z₀ _
      apply Finset.sum_eq_zero; intro c _
      rw [associator_hom_entry_of_grade_ne W U Z A t D A t D₀ E q s
        w w u u₀ z z₀ b j c n (Or.inr (Or.inr (Ne.symm hD))), zero_mul]
  · intro t₀ ht
    apply Finset.sum_eq_zero; intro D₀ _
    apply Finset.sum_eq_zero; intro u₀ _
    apply Finset.sum_eq_zero; intro z₀ _
    apply Finset.sum_eq_zero; intro c _
    rw [associator_hom_entry_of_grade_ne W U Z A t D A t₀ D₀ E q s
      w w u u₀ z z₀ b j c n (Or.inr (Or.inl (Ne.symm ht))), zero_mul]

/-- The last two entries of the long path after the first intermediate basis is contracted. -/
private theorem pentagon_long_tail_eq_basis
    (W X Y Z : Model P) (A B C D E q r s t : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (a : Fin (N.N B C t)) (b : Fin (N.N A t q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    ((α_ W (X ⊗ Y) Z).hom ≫ (W ◁ (α_ X Y Z).hom)) E
      ⟨q, D, (⟨A, t, w, ⟨B, C, x, y, a⟩, b⟩ :
        (W ⊗ (X ⊗ Y)).basis q), z, i₃⟩
      ⟨A, s, w, (⟨B, r, x, ⟨C, D, y, z, k⟩, m⟩ :
        (X ⊗ (Y ⊗ Z)).basis s), n⟩ =
    ∑ c : Fin (N.N t D s),
      P.Finv A t D E ⟨s, c, n⟩ ⟨q, b, i₃⟩ *
        P.Finv B C D s ⟨r, k, m⟩ ⟨t, a, c⟩ := by
  rw [comp_apply, Matrix.mul_apply, whiskerLeft_product_sum, associator_sum_fixed_W]
  apply Finset.sum_congr rfl; intro c _
  rw [associator_hom_entry]
  simp only [and_self, ite_true]

/-- A different fixed W-basis annihilates the middle associator product sum. -/
private theorem associator_sum_fixed_W_of_ne
    (W U Z : Model P) (A t D q E s : ι)
    (w w' : W.basis A) (u : U.basis t) (z : Z.basis D)
    (b : Fin (N.N A t q)) (j : Fin (N.N q D E)) (n : Fin (N.N A s E))
    (f : (U ⊗ Z).basis s → R) (hw : w ≠ w') :
    (∑ v : (U ⊗ Z).basis s,
      (α_ W U Z).hom E ⟨q, D, (⟨A, t, w, u, b⟩ : (W ⊗ U).basis q), z, j⟩
        ⟨A, s, w', v, n⟩ * f v) = 0 := by
  conv_lhs =>
    change (∑ j : Σ a b, U.basis a × Z.basis b × Fin (N.N a b s), _)
    rw [Fintype.sum_sigma]
    arg 2; ext a
    rw [Fintype.sum_sigma]
    arg 2; ext b
    rw [Fintype.sum_prod_type]
    arg 2; ext x
    rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero; intro t₀ _
  apply Finset.sum_eq_zero; intro D₀ _
  apply Finset.sum_eq_zero; intro u₀ _
  apply Finset.sum_eq_zero; intro z₀ _
  apply Finset.sum_eq_zero; intro c _
  by_cases ht : t = t₀
  · subst t₀
    by_cases hD : D = D₀
    · subst D₀
      rw [associator_hom_entry]
      simp only [hw, false_and, ite_false, zero_mul]
    · rw [associator_hom_entry_of_grade_ne W U Z A t D A t D₀ E q s
        w w' u u₀ z z₀ b j c n (Or.inr (Or.inr hD)), zero_mul]
  · rw [associator_hom_entry_of_grade_ne W U Z A t D A t₀ D₀ E q s
      w w' u u₀ z z₀ b j c n (Or.inr (Or.inl ht)), zero_mul]

/-- The remaining long path vanishes when any outer basis vector differs. -/
private theorem pentagon_long_tail_of_basis_ne
    (W X Y Z : Model P) (A B C D E q r s t : ι)
    (w w' : W.basis A) (x x' : X.basis B) (y y' : Y.basis C) (z z' : Z.basis D)
    (a : Fin (N.N B C t)) (b : Fin (N.N A t q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E))
    (h : ¬ (w = w' ∧ x = x' ∧ y = y' ∧ z = z')) :
    ((α_ W (X ⊗ Y) Z).hom ≫ (W ◁ (α_ X Y Z).hom)) E
      ⟨q, D, (⟨A, t, w, ⟨B, C, x, y, a⟩, b⟩ :
        (W ⊗ (X ⊗ Y)).basis q), z, i₃⟩
      ⟨A, s, w', (⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩ :
        (X ⊗ (Y ⊗ Z)).basis s), n⟩ = 0 := by
  rw [comp_apply, Matrix.mul_apply, whiskerLeft_product_sum]
  by_cases hw : w = w'
  · subst w'
    rw [associator_sum_fixed_W]
    have hxyz : ¬ (x = x' ∧ y = y' ∧ z = z') := by
      intro h'
      exact h ⟨rfl, h'⟩
    apply Finset.sum_eq_zero; intro c _
    rw [associator_hom_entry]
    simp only [hxyz, ite_false, mul_zero]
  · exact associator_sum_fixed_W_of_ne W (X ⊗ Y) Z A t D q E s
      w w' ⟨B, C, x, y, a⟩ z b i₃ n _ hw

/-- The long pentagon path vanishes at distinct outer basis vectors. -/
public theorem pentagon_long_apply_of_basis_ne
    (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w w' : W.basis A) (x x' : X.basis B) (y y' : Y.basis C) (z z' : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E))
    (h : ¬ (w = w' ∧ x = x' ∧ y = y' ∧ z = z')) :
    (((α_ W X Y).hom ▷ Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (W ◁ (α_ X Y Z).hom)) E
      ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
        ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
      ⟨A, s, w', (⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩ :
        (X ⊗ (Y ⊗ Z)).basis s), n⟩ = 0 := by
  rw [comp_apply, Matrix.mul_apply, pentagon_long_contract_first]
  apply Finset.sum_eq_zero; intro t _
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro b _
  rw [pentagon_long_tail_of_basis_ne W X Y Z A B C D E q r s t
    w w' x x' y y' z z' a b i₃ k m n h, mul_zero]

/-- The long pentagon path on equal outer basis vectors. -/
public theorem pentagon_long_apply_eq_basis
    (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    (((α_ W X Y).hom ▷ Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (W ◁ (α_ X Y Z).hom)) E
        ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
            ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
        ⟨A, s, w, ⟨B, r, x, ⟨C, D, y, z, k⟩, m⟩, n⟩ =
      ∑ t : ι, ∑ a : Fin (N.N B C t), ∑ b : Fin (N.N A t q),
        ∑ c : Fin (N.N t D s),
          P.Finv B C D s ⟨r, k, m⟩ ⟨t, a, c⟩ * P.Finv A t D E ⟨s, c, n⟩ ⟨q, b, i₃⟩ *
            P.Finv A B C q ⟨t, a, b⟩ ⟨p, i₁, i₂⟩ := by
  rw [comp_apply, Matrix.mul_apply, pentagon_long_contract_first]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [pentagon_long_tail_eq_basis, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  ac_rfl

/-- The entry of the long path around the model pentagon. -/
public theorem pentagon_long_apply (W X Y Z : Model P) (A B C D E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A) (x' : X.basis B) (y' : Y.basis C) (z' : Z.basis D)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C D r)) (m : Fin (N.N B r s)) (n : Fin (N.N A s E)) :
    (((α_ W X Y).hom ▷ Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (W ◁ (α_ X Y Z).hom)) E
        ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩
        ⟨A, s, w', ⟨B, r, x', ⟨C, D, y', z', k⟩, m⟩, n⟩ =
      if w = w' ∧ x = x' ∧ y = y' ∧ z = z' then
        ∑ t : ι, ∑ a : Fin (N.N B C t), ∑ b : Fin (N.N A t q),
          ∑ c : Fin (N.N t D s),
            P.Finv B C D s ⟨r, k, m⟩ ⟨t, a, c⟩ * P.Finv A t D E ⟨s, c, n⟩ ⟨q, b, i₃⟩ *
              P.Finv A B C q ⟨t, a, b⟩ ⟨p, i₁, i₂⟩
      else 0 := by
  by_cases h : w = w' ∧ x = x' ∧ y = y' ∧ z = z'
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    simp only [and_self, ite_true]
    exact pentagon_long_apply_eq_basis W X Y Z A B C D E p q r s
      w x y z i₁ i₂ i₃ k m n
  · simp only [h, ite_false]
    exact pentagon_long_apply_of_basis_ne W X Y Z A B C D E p q r s
      w w' x x' y y' z z' i₁ i₂ i₃ k m n h

/-- The last two long-path entries vanish across distinct outer-grade blocks. -/
private theorem pentagon_long_tail_entry_of_grade_ne
    (W X Y Z : Model P)
    (A B C D A' B' C' D' E q r s t A₁ s₀ t₁ D₁ B₁ C₁ : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A') (x' : X.basis B') (y' : Y.basis C') (z' : Z.basis D')
    (w₁ : W.basis A₁) (x₁ : X.basis B₁) (y₁ : Y.basis C₁) (z₁ : Z.basis D₁)
    (a : Fin (N.N B C t)) (b : Fin (N.N A t q)) (j : Fin (N.N q D E))
    (a₁ : Fin (N.N B₁ C₁ t₁)) (c : Fin (N.N t₁ D₁ s₀))
    (n₁ : Fin (N.N A₁ s₀ E))
    (k : Fin (N.N C' D' r)) (m : Fin (N.N B' r s)) (n : Fin (N.N A' s E))
    (h : A ≠ A' ∨ B ≠ B' ∨ C ≠ C' ∨ D ≠ D') :
    (α_ W (X ⊗ Y) Z).hom E
      ⟨q, D, (⟨A, t, w, ⟨B, C, x, y, a⟩, b⟩ :
        (W ⊗ (X ⊗ Y)).basis q), z, j⟩
      ⟨A₁, s₀, w₁, ⟨t₁, D₁, ⟨B₁, C₁, x₁, y₁, a₁⟩, z₁, c⟩, n₁⟩ *
    (W ◁ (α_ X Y Z).hom) E
      ⟨A₁, s₀, w₁, (⟨t₁, D₁, ⟨B₁, C₁, x₁, y₁, a₁⟩, z₁, c⟩ :
        ((X ⊗ Y) ⊗ Z).basis s₀), n₁⟩
      ⟨A', s, w', (⟨B', r, x', ⟨C', D', y', z', k⟩, m⟩ :
        (X ⊗ (Y ⊗ Z)).basis s), n⟩ = 0 := by
  by_cases hM : A = A₁ ∧ t = t₁ ∧ D = D₁
  · rcases hM with ⟨hA, ht, hD⟩
    subst A₁
    subst t₁
    subst D₁
    by_cases hL : A = A' ∧ s₀ = s
    · rcases hL with ⟨hA', hs⟩
      subst A'
      subst s₀
      by_cases hXYZ : B₁ = B' ∧ C₁ = C' ∧ D = D'
      · rcases hXYZ with ⟨hB', hC', hD'⟩
        subst B₁
        subst C₁
        subst D'
        have hu : (⟨B, C, x, y, a⟩ : (X ⊗ Y).basis t) ≠
            ⟨B', C', x₁, y₁, a₁⟩ := by
          intro heq
          have hh := (tensorObj_mk_eq_mk_iff x y a x₁ y₁ a₁).mp heq
          rcases h with hA | hB | hC | hD
          · exact hA rfl
          · exact hB hh.1
          · exact hC hh.2.1
          · exact hD rfl
        rw [associator_hom_entry]
        simp only [hu, false_and, and_false, ite_false, zero_mul]
      · rw [whiskerLeft_entry_delta]
        simp only [and_self, dite_true]
        rw [associator_hom_entry_delta (X := X) (Y := Y) (Z := Z)]
        simp only [hXYZ, dite_false, ite_self, mul_zero]
    · rw [whiskerLeft_entry_delta]
      simp only [hL, dite_false, mul_zero]
  · rw [associator_hom_entry_delta]
    simp only [hM, dite_false, zero_mul]

/-- Each complete three-entry long-path summand vanishes across distinct outer grades. -/
private theorem pentagon_long_entry_of_grade_ne
    (W X Y Z : Model P)
    (A B C D A' B' C' D' E p q r s q₀ D₀ A₀ t B₀ C₀ A₁ s₀ t₁ D₁ B₁ C₁ : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A') (x' : X.basis B') (y' : Y.basis C') (z' : Z.basis D')
    (w₀ : W.basis A₀) (x₀ : X.basis B₀) (y₀ : Y.basis C₀) (z₀ : Z.basis D₀)
    (w₁ : W.basis A₁) (x₁ : X.basis B₁) (y₁ : Y.basis C₁) (z₁ : Z.basis D₁)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (a₀ : Fin (N.N B₀ C₀ t)) (b₀ : Fin (N.N A₀ t q₀))
    (j₀ : Fin (N.N q₀ D₀ E)) (a₁ : Fin (N.N B₁ C₁ t₁))
    (c : Fin (N.N t₁ D₁ s₀)) (n₁ : Fin (N.N A₁ s₀ E))
    (k : Fin (N.N C' D' r)) (m : Fin (N.N B' r s)) (n : Fin (N.N A' s E))
    (h : A ≠ A' ∨ B ≠ B' ∨ C ≠ C' ∨ D ≠ D') :
    ((α_ W X Y).hom ▷ Z) E
      ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
        ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
      ⟨q₀, D₀, (⟨A₀, t, w₀, ⟨B₀, C₀, x₀, y₀, a₀⟩, b₀⟩ :
        (W ⊗ (X ⊗ Y)).basis q₀), z₀, j₀⟩ *
    (α_ W (X ⊗ Y) Z).hom E
      ⟨q₀, D₀, ⟨A₀, t, w₀, ⟨B₀, C₀, x₀, y₀, a₀⟩, b₀⟩, z₀, j₀⟩
      ⟨A₁, s₀, w₁, ⟨t₁, D₁, ⟨B₁, C₁, x₁, y₁, a₁⟩, z₁, c⟩, n₁⟩ *
    (W ◁ (α_ X Y Z).hom) E
      ⟨A₁, s₀, w₁, (⟨t₁, D₁, ⟨B₁, C₁, x₁, y₁, a₁⟩, z₁, c⟩ :
        ((X ⊗ Y) ⊗ Z).basis s₀), n₁⟩
      ⟨A', s, w', (⟨B', r, x', ⟨C', D', y', z', k⟩, m⟩ :
        (X ⊗ (Y ⊗ Z)).basis s), n⟩ = 0 := by
  by_cases hR : q = q₀ ∧ D = D₀
  · rcases hR with ⟨hq, hD⟩
    subst q₀
    subst D₀
    by_cases hI : A = A₀ ∧ B = B₀ ∧ C = C₀
    · rcases hI with ⟨hA, hB, hC⟩
      subst A₀
      subst B₀
      subst C₀
      rw [mul_assoc, pentagon_long_tail_entry_of_grade_ne W X Y Z
        A B C D A' B' C' D' E q r s t A₁ s₀ t₁ D₁ B₁ C₁
        w₀ x₀ y₀ z₀ w' x' y' z' w₁ x₁ y₁ z₁ a₀ b₀ j₀ a₁ c n₁ k m n h,
        mul_zero]
    · rw [whiskerRight_entry_delta]
      simp only [and_self, dite_true]
      rw [associator_hom_entry_delta (X := W) (Y := X) (Z := Y)]
      simp only [hI, dite_false, ite_self, zero_mul]
  · rw [whiskerRight_entry_delta]
    simp only [hR, dite_false, zero_mul]

/-- The remaining long-path composite vanishes across distinct outer-grade blocks. -/
private theorem pentagon_long_tail_of_grade_ne
    (W X Y Z : Model P) (A B C D A' B' C' D' E q r s t : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A') (x' : X.basis B') (y' : Y.basis C') (z' : Z.basis D')
    (a : Fin (N.N B C t)) (b : Fin (N.N A t q)) (j : Fin (N.N q D E))
    (k : Fin (N.N C' D' r)) (m : Fin (N.N B' r s)) (n : Fin (N.N A' s E))
    (h : A ≠ A' ∨ B ≠ B' ∨ C ≠ C' ∨ D ≠ D') :
    ((α_ W (X ⊗ Y) Z).hom ≫ (W ◁ (α_ X Y Z).hom)) E
      ⟨q, D, (⟨A, t, w, ⟨B, C, x, y, a⟩, b⟩ :
        (W ⊗ (X ⊗ Y)).basis q), z, j⟩
      ⟨A', s, w', (⟨B', r, x', ⟨C', D', y', z', k⟩, m⟩ :
        (X ⊗ (Y ⊗ Z)).basis s), n⟩ = 0 := by
  rw [comp_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro v _
  rcases v with ⟨A₁, s₀, w₁, v, n₁⟩
  rcases v with ⟨t₁, D₁, u, z₁, c⟩
  rcases u with ⟨B₁, C₁, x₁, y₁, a₁⟩
  exact pentagon_long_tail_entry_of_grade_ne W X Y Z
    A B C D A' B' C' D' E q r s t A₁ s₀ t₁ D₁ B₁ C₁
    w x y z w' x' y' z' w₁ x₁ y₁ z₁ a b j a₁ c n₁ k m n h

/-- All three long-path entries contract to zero across distinct outer-grade blocks. -/
public theorem pentagon_long_apply_of_grade_ne
    (W X Y Z : Model P) (A B C D A' B' C' D' E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A') (x' : X.basis B') (y' : Y.basis C') (z' : Z.basis D')
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C' D' r)) (m : Fin (N.N B' r s)) (n : Fin (N.N A' s E))
    (h : A ≠ A' ∨ B ≠ B' ∨ C ≠ C' ∨ D ≠ D') :
    (((α_ W X Y).hom ▷ Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (W ◁ (α_ X Y Z).hom)) E
      ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
        ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
      ⟨A', s, w', (⟨B', r, x', ⟨C', D', y', z', k⟩, m⟩ :
        (X ⊗ (Y ⊗ Z)).basis s), n⟩ = 0 := by
  rw [comp_apply, Matrix.mul_apply, pentagon_long_contract_first]
  apply Finset.sum_eq_zero; intro t _
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro b _
  rw [pentagon_long_tail_of_grade_ne W X Y Z A B C D A' B' C' D' E q r s t
    w x y z w' x' y' z' a b i₃ k m n h, mul_zero]

/-- The two short-path entries vanish across distinct outer-grade blocks. -/
private theorem pentagon_short_entry_of_grade_ne
    (W X Y Z : Model P)
    (A B C D A' B' C' D' E p q r s p₀ r₀ A₀ B₀ C₀ D₀ : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A') (x' : X.basis B') (y' : Y.basis C') (z' : Z.basis D')
    (w₀ : W.basis A₀) (x₀ : X.basis B₀) (y₀ : Y.basis C₀) (z₀ : Z.basis D₀)
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (j₀ : Fin (N.N A₀ B₀ p₀)) (k₀ : Fin (N.N C₀ D₀ r₀))
    (l₀ : Fin (N.N p₀ r₀ E))
    (k : Fin (N.N C' D' r)) (m : Fin (N.N B' r s)) (n : Fin (N.N A' s E))
    (h : A ≠ A' ∨ B ≠ B' ∨ C ≠ C' ∨ D ≠ D') :
    (α_ (W ⊗ X) Y Z).hom E
      ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
        ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
      ⟨p₀, r₀, ⟨A₀, B₀, w₀, x₀, j₀⟩, ⟨C₀, D₀, y₀, z₀, k₀⟩, l₀⟩ *
    (α_ W X (Y ⊗ Z)).hom E
      ⟨p₀, r₀, (⟨A₀, B₀, w₀, x₀, j₀⟩ : (W ⊗ X).basis p₀),
        ⟨C₀, D₀, y₀, z₀, k₀⟩, l₀⟩
      ⟨A', s, w', (⟨B', r, x', ⟨C', D', y', z', k⟩, m⟩ :
        (X ⊗ (Y ⊗ Z)).basis s), n⟩ = 0 := by
  by_cases hL : p = p₀ ∧ C = C₀ ∧ D = D₀
  · rcases hL with ⟨rfl, rfl, rfl⟩
    by_cases hR : A₀ = A' ∧ B₀ = B' ∧ r₀ = r
    · rcases hR with ⟨rfl, rfl, rfl⟩
      rw [associator_hom_entry, associator_hom_entry]
      split_ifs with h₁ h₂
      · exfalso
        have hWX := (tensorObj_mk_eq_mk_iff w x i₁ w₀ x₀ j₀).mp h₁.1
        have hYZ := (tensorObj_mk_eq_mk_iff y₀ z₀ k₀ y' z' k).mp h₂.2.2
        rcases h with hA | hB | hC | hD
        · exact hA hWX.1
        · exact hB hWX.2.1
        · exact hC hYZ.1
        · exact hD hYZ.2.1
      all_goals first | exact mul_zero _ | exact zero_mul _
    · rw [associator_hom_entry_delta (X := W) (Y := X) (Z := Y ⊗ Z)]
      simp only [hR, dite_false, mul_zero]
  · rw [associator_hom_entry_delta (X := W ⊗ X) (Y := Y) (Z := Z)]
    simp only [hL, dite_false, zero_mul]

/-- The short-path composite vanishes across distinct outer-grade blocks. -/
public theorem pentagon_short_apply_of_grade_ne
    (W X Y Z : Model P) (A B C D A' B' C' D' E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A') (x' : X.basis B') (y' : Y.basis C') (z' : Z.basis D')
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C' D' r)) (m : Fin (N.N B' r s)) (n : Fin (N.N A' s E))
    (h : A ≠ A' ∨ B ≠ B' ∨ C ≠ C' ∨ D ≠ D') :
    ((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) E
      ⟨q, D, (⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩ :
        ((W ⊗ X) ⊗ Y).basis q), z, i₃⟩
      ⟨A', s, w', (⟨B', r, x', ⟨C', D', y', z', k⟩, m⟩ :
        (X ⊗ (Y ⊗ Z)).basis s), n⟩ = 0 := by
  rw [comp_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro u _
  rcases u with ⟨p₀, r₀, u, v, l₀⟩
  rcases u with ⟨A₀, B₀, w₀, x₀, j₀⟩
  rcases v with ⟨C₀, D₀, y₀, z₀, k₀⟩
  exact pentagon_short_entry_of_grade_ne W X Y Z
    A B C D A' B' C' D' E p q r s p₀ r₀ A₀ B₀ C₀ D₀
    w x y z w' x' y' z' w₀ x₀ y₀ z₀ i₁ i₂ i₃ j₀ k₀ l₀ k m n h

/-- If an outer grade differs, both paths around the model pentagon have zero at the given
entry. -/
public theorem pentagon_apply_of_grade_ne (W X Y Z : Model P)
    (A B C D A' B' C' D' E p q r s : ι)
    (w : W.basis A) (x : X.basis B) (y : Y.basis C) (z : Z.basis D)
    (w' : W.basis A') (x' : X.basis B') (y' : Y.basis C') (z' : Z.basis D')
    (i₁ : Fin (N.N A B p)) (i₂ : Fin (N.N p C q)) (i₃ : Fin (N.N q D E))
    (k : Fin (N.N C' D' r)) (m : Fin (N.N B' r s)) (n : Fin (N.N A' s E))
    (h : A ≠ A' ∨ B ≠ B' ∨ C ≠ C' ∨ D ≠ D') :
    (((α_ W X Y).hom ▷ Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (W ◁ (α_ X Y Z).hom)) E
        ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩
        ⟨A', s, w', ⟨B', r, x', ⟨C', D', y', z', k⟩, m⟩, n⟩ =
      ((α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom) E
        ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩
        ⟨A', s, w', ⟨B', r, x', ⟨C', D', y', z', k⟩, m⟩, n⟩ := by
  rw [pentagon_long_apply_of_grade_ne W X Y Z A B C D A' B' C' D' E p q r s
    w x y z w' x' y' z' i₁ i₂ i₃ k m n h,
    pentagon_short_apply_of_grade_ne W X Y Z A B C D A' B' C' D' E p q r s
      w x y z w' x' y' z' i₁ i₂ i₃ k m n h]

variable {P : FSymbols R N}

/-- The pentagon in the model category, obtained entrywise from the inverse F-symbol pentagon. -/
public theorem model_pentagon (W X Y Z : Model P.toPreFSymbols) :
    ((α_ W X Y).hom ▷ Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (W ◁ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  ext E
    ⟨q, D, ⟨p, C, ⟨A, B, w, x, i₁⟩, y, i₂⟩, z, i₃⟩
    ⟨A', s, w', ⟨B', r, x', ⟨C', D', y', z', k⟩, m⟩, n⟩
  by_cases hA : A = A'
  · subst A'
    by_cases hB : B = B'
    · subst B'
      by_cases hC : C = C'
      · subst C'
        by_cases hD : D = D'
        · subst D'
          rw [pentagon_long_apply, pentagon_short_apply]
          split_ifs with h
          · exact (P.pentagon_inv A B C D E p q r s i₁ i₂ i₃ k m n).symm
          · rfl
        · exact pentagon_apply_of_grade_ne W X Y Z A B C D A B C D' E p q r s
            w x y z w' x' y' z' i₁ i₂ i₃ k m n (Or.inr (Or.inr (Or.inr hD)))
      · exact pentagon_apply_of_grade_ne W X Y Z A B C D A B C' D' E p q r s
          w x y z w' x' y' z' i₁ i₂ i₃ k m n (Or.inr (Or.inr (Or.inl hC)))
    · exact pentagon_apply_of_grade_ne W X Y Z A B C D A B' C' D' E p q r s
        w x y z w' x' y' z' i₁ i₂ i₃ k m n (Or.inr (Or.inl hB))
  · exact pentagon_apply_of_grade_ne W X Y Z A B C D A' B' C' D' E p q r s
      w x y z w' x' y' z' i₁ i₂ i₃ k m n (Or.inl hA)

/-- The model category of an F-symbol system is monoidal.  Its pentagon is the inverse
F-symbol pentagon because the model associator uses transposed inverse F-matrices. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (Model P.toPreFSymbols) :=
  .ofTensorHom
    (id_tensorHom_id := fun X Y ↦
      TauCeti.FSymbols.Model.id_tensorHom_id (P := P.toPreFSymbols) X Y)
    (id_tensorHom := fun X _ _ g ↦
      TauCeti.FSymbols.Model.id_tensorHom (P := P.toPreFSymbols) X g)
    (tensorHom_id := fun f Y ↦
      TauCeti.FSymbols.Model.tensorHom_id (P := P.toPreFSymbols) f Y)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦
      TauCeti.FSymbols.Model.tensorHom_comp_tensorHom (P := P.toPreFSymbols) f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ ↦
      TauCeti.FSymbols.Model.associator_naturality (P := P.toPreFSymbols) f₁ f₂ f₃)
    (leftUnitor_naturality := fun f ↦
      TauCeti.FSymbols.Model.leftUnitor_naturality (P := P.toPreFSymbols) f)
    (rightUnitor_naturality := fun f ↦
      TauCeti.FSymbols.Model.rightUnitor_naturality (P := P.toPreFSymbols) f)
    (pentagon := fun W X Y Z ↦
      TauCeti.FSymbols.Model.model_pentagon (P := P) W X Y Z)
    (triangle := fun X Y ↦
      TauCeti.FSymbols.Model.triangle (P := P.toPreFSymbols) X Y)

end Model

end FSymbols

end TauCeti
