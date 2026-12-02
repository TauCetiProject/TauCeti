/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.RankTwo.FiniteType
public import TauCeti.LinearAlgebra.RootSystem.RankTwo

/-!
# Dynkin types of rank-two exchange matrices

A connected skew-symmetrizable exchange matrix on two indices has a unique valid Dynkin
type exactly when its absolute off-diagonal entry product is at most three. A single
simultaneous relabelling identifies its companion at every mutation word with the transpose
of the native Cartan matrix. The types `A₂`, `B₂` and `G₂` have products one, two and three
respectively. The transpose converts the Bourbaki convention of the native matrices to the
column exchange convention of Fomin and Zelevinsky.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §1, Theorems 1.4 and 1.8.
-/

public section

open scoped Matrix

namespace Matrix

open TauCeti

variable {K : Type*} [DecidableEq K]

/-- A rank-two exchange matrix with a transposed Dynkin companion has type `A₂`, `B₂` or
`G₂`, as determined by the absolute product of its two off-diagonal entries. -/
theorem dynkinType_cases_of_cartanCompanion_eq_transpose_of_card_eq_two
    (B : Matrix K K ℤ) (hK : Nat.card K = 2) {t : DynkinType} (ht : t.Valid)
    (e : K ≃ Fin t.rank)
    (he : ∀ i j, B.cartanCompanion i j = t.cartanMatrixᵀ (e i) (e j))
    {x y : K} (hxy : x ≠ y) :
    (t = .A 2 ∧ |B x y * B y x| = 1) ∨ (t = .B 2 ∧ |B x y * B y x| = 2) ∨
      (t = .G2 ∧ |B x y * B y x| = 3) := by
  have hrank : t.rank = 2 := by rw [← Nat.card_fin t.rank, ← Nat.card_congr e, hK]
  rw [← B.cartanCompanion_apply_mul_apply_of_ne hxy]
  rcases DynkinType.valid_and_rank_eq_two_iff.mp ⟨ht, hrank⟩ with rfl | rfl | rfl
  · have hp := TauCeti.Matrix.mul_apply_mul_apply_eq_of_equiv_fin_two e he hxy
    refine Or.inl ⟨rfl, ?_⟩
    rw [hp]
    simp only [DynkinType.cartanMatrix_A_two_eq]
    decide
  · have hp := TauCeti.Matrix.mul_apply_mul_apply_eq_of_equiv_fin_two e he hxy
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    rw [hp]
    simp only [DynkinType.cartanMatrix_B_two_eq]
    decide
  · have hp := TauCeti.Matrix.mul_apply_mul_apply_eq_of_equiv_fin_two e he hxy
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    rw [hp]
    simp only [DynkinType.cartanMatrix_G2_eq]
    decide

namespace IsSkewSymmetrizer

/-- On two indices with a nonzero entry, the absolute off-diagonal product is at most three
exactly when one valid Dynkin type matches every companion in the mutation class, with a
single relabelling and the Cartan transpose convention. -/
theorem existsUnique_dynkinType_cartanCompanion_matrixMutationWord_iff_of_card_eq_two
    {B : Matrix K K ℤ} {s : K → ℤ} (h : B.IsSkewSymmetrizer s) (hK : Nat.card K = 2)
    {x y : K} (hB : B x y ≠ 0) :
    (∃! t : DynkinType, t.Valid ∧
      ∃ e : K ≃ Fin t.rank, ∀ (w : List K) i j,
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion i j =
          t.cartanMatrixᵀ (e i) (e j)) ↔ |B x y * B y x| ≤ 3 := by
  have hxy : x ≠ y := by
    rintro rfl
    exact hB (h.apply_self x)
  constructor
  · rintro ⟨t, ⟨ht, e, he⟩, _⟩
    have he₀ (i j : K) : B.cartanCompanion i j = t.cartanMatrixᵀ (e i) (e j) := by
      simpa only [matrixMutationWord_nil] using he [] i j
    rcases B.dynkinType_cases_of_cartanCompanion_eq_transpose_of_card_eq_two hK ht e he₀ hxy with
      ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ <;> omega
  · intro hbound
    have : Finite K := Nat.finite_of_card_ne_zero (by simp [hK])
    let := Fintype.ofFinite K
    have hKle : Nat.card K ≤ 2 := hK.le
    have hproduct := (forall_abs_matrixMutationWord_mul_le_iff_of_card_le_two_of_ne
      hKle B 3 hxy).2 hbound
    have hft := (h.isFiniteType_cartanCompanion_iff_of_card_le_two hKle).2
      ((forall_abs_matrixMutationWord_mul_le_iff_of_card_le_two hKle B 3).1 hproduct)
    have hB' : B y x ≠ 0 := fun hyx ↦ hB (h.apply_eq_zero_iff.mpr hyx)
    have hconn (i j : K) (hij : i ≠ j) : B.cartanCompanionᵀ i j ≠ 0 := by
      intro hz
      have hzero := ((B.cartanCompanion_apply_eq_zero_iff j i).1
        (by simpa only [transpose_apply] using hz)).2
      rcases Finite.eq_or_eq_of_card_le_two hKle hxy i with rfl | rfl <;>
        rcases Finite.eq_or_eq_of_card_le_two hKle hxy j with rfl | rfl <;>
        contradiction
    have hcard : Fintype.card K = 2 := by simpa only [Nat.card_eq_fintype_card] using hK
    obtain ⟨t, ⟨ht, e, he⟩, huniq⟩ :=
      hft.transpose.existsUnique_dynkinType_of_card_eq_two hcard hconn
    refine ⟨t, ⟨ht, e, fun w i j ↦ ?_⟩, fun u ⟨hu, f, hf⟩ ↦ ?_⟩
    · rw [cartanCompanion_matrixMutationWord_of_card_le_two hKle]
      simpa only [transpose_apply] using he j i
    · refine huniq u ⟨hu, f, fun i j ↦ ?_⟩
      simpa only [matrixMutationWord_nil, transpose_apply] using hf [] j i

end IsSkewSymmetrizer

end Matrix
