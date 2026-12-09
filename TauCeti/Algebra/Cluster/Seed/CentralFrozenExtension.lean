/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Mutation
public import TauCeti.LinearAlgebra.Matrix.FinsuppBilinForm

/-!
# Central frozen extensions of seeds

A central frozen extension enlarges the exponent lattice by extra frozen coordinates while
retaining the original exchange data on the original rows and pulling the alternating form
back along projection to those rows. The added coordinates commute with all normalized
monomials of the extended chart, the compatibility weights agree with those of the original
seed, and simultaneous mutations preserve the extension relation along single steps and paths.
-/

public section

namespace TauCeti.Seed

variable {𝕂 R I J K B D : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
  [Fintype I] [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

local notation "π" => Finsupp.lcomapDomain (R := ℤ) Sum.inl Sum.inl_injective

attribute [local simp] Finsupp.comapDomain_single Finsupp.comapDomain_single_of_notMem_range

variable [Fintype J] [DecidableEq J] [Semiring D] [Algebra R D] in
/-- The enlarged seed restricts to the given exchange data and its form pairs only
the original exponents. The two charts can lie in different ambient algebras. -/
structure IsCentralFrozenExtension
    (t : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D)
    (s : Seed c row u B) : Prop where
  /-- All exchange data restrict to the original rows. -/
  restrictRows_state : t.state.restrictRows Function.Embedding.inl = s.state
  /-- The form on the extended lattice is the pullback from the original lattice. -/
  form_eq : t.form = s.form.comp π π

section Properties

variable [Fintype J] [DecidableEq J] [Semiring D] [Algebra R D]
  {s s' : Seed c row u B}
  {t t' : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D}

/-- The form matrix has zero blocks in all the added directions. -/
theorem IsCentralFrozenExtension.formMatrix_eq (h : t.IsCentralFrozenExtension s) :
    t.formMatrix = Matrix.fromBlocks s.formMatrix 0 0 0 := by
  rw [t.formMatrix_def, h.form_eq, LinearMap.BilinForm.toMatrix_comp_lcomapDomain_inl,
    s.formMatrix_def]

/-- Each added coordinate commutes with every normalized monomial of the extended chart. -/
theorem IsCentralFrozenExtension.commute_frozen_monomial (h : t.IsCentralFrozenExtension s)
    (j : J) (a : I ⊕ J →₀ ℤ) :
    Commute (t.chart.monomial (Finsupp.single (Sum.inr j) 1) : D) (t.chart.monomial a : D) := by
  have hleft : t.form (Finsupp.single (Sum.inr j) 1) a = 0 := by
    simp [h.form_eq, LinearMap.BilinForm.comp_apply, Finsupp.lcomapDomain_apply]
  have hright : t.form a (Finsupp.single (Sum.inr j) 1) = 0 := by
    simp [h.form_eq, LinearMap.BilinForm.comp_apply, Finsupp.lcomapDomain_apply]
  rw [Commute, SemiconjBy, t.chart.val_monomial_mul, t.chart.val_monomial_mul]
  simp [hleft, hright, add_comm]

/-- Restricting the extended exchange matrix to the original rows recovers the original
exchange matrix. -/
theorem IsCentralFrozenExtension.submatrix_matrix_inl (h : t.IsCentralFrozenExtension s) :
    t.state.exchange.matrix.submatrix Sum.inl id = s.state.exchange.matrix := by
  rw [← h.restrictRows_state, ExchangeData.restrictRows_exchange, ExchangeMatrix.submatrix_matrix]
  ext i k
  simp only [Matrix.submatrix_apply, Function.Embedding.inl_apply]

/-- The original rows of the extended exchange matrix agree with the original matrix. -/
theorem IsCentralFrozenExtension.matrix_inl (h : t.IsCentralFrozenExtension s)
    (i : I) (k : K) :
    t.state.exchange.matrix (Sum.inl i) k = s.state.exchange.matrix i k :=
  congrFun (congrFun h.submatrix_matrix_inl i) k

/-- A central frozen extension has the same exchange polynomials as the original seed. -/
theorem IsCentralFrozenExtension.polynomial_eq (h : t.IsCentralFrozenExtension s) :
    t.state.polynomial = s.state.polynomial := by
  simpa using congrArg ExchangeData.polynomial h.restrictRows_state

/-- Projecting an exchange exponent of a central frozen extension to the original rows
recovers the corresponding exchange exponent of the original seed. -/
theorem IsCentralFrozenExtension.lcomapDomain_exchangeExponent
    (h : t.IsCentralFrozenExtension s) (k : K) (l : ℕ) :
    π (t.state.exchangeExponent k l) = s.state.exchangeExponent k l := by
  rw [Finsupp.lcomapDomain_apply]
  exact (ExchangeData.comapDomain_exchangeExponent_restrictRows
    Function.Embedding.inl t.state k l).trans
      (congrArg (fun d : ExchangeData 𝕂 row ↦ d.exchangeExponent k l) h.restrictRows_state)

/-- A central frozen extension has the same compatibility weights as the original seed. -/
theorem IsCentralFrozenExtension.weights_eq (h : t.IsCentralFrozenExtension s) :
    t.weights = s.weights := by
  funext k
  rw [t.weights_apply, s.weights_apply, h.formMatrix_eq, Fintype.sum_sum_type]
  simp [h.matrix_inl]

variable [DecidableEq K] in
/-- Simultaneous mutations preserve the restriction of the exchange data and the pullback
of the form. -/
theorem IsCentralFrozenExtension.mutation (h : t.IsCentralFrozenExtension s)
    {k : K} (ht : t.IsMutation k t') (hs : s.IsMutation k s') :
    t'.IsCentralFrozenExtension s' := by
  refine ⟨?_, ?_⟩
  · rw [ht.state_eq, ExchangeData.restrictRows_mutation, h.restrictRows_state, hs.state_eq]
  · apply (LinearMap.BilinForm.toMatrix Finsupp.basisSingleOne).injective
    rw [← t'.formMatrix_def, LinearMap.BilinForm.toMatrix_comp_lcomapDomain_inl,
      ← s'.formMatrix_def]
    calc
      t'.formMatrix =
          formMutation (row.trans Function.Embedding.inl) t.state.exchange.matrix
            (Matrix.fromBlocks s.formMatrix 0 0 0) k := by
        rw [ht.formMatrix_eq, h.formMatrix_eq]
      _ = Matrix.fromBlocks s'.formMatrix 0 0 0 := by
        rw [formMutation_fromBlocks_zero, h.submatrix_matrix_inl, hs.formMatrix_eq]

end Properties

section Path

variable [Fintype J] [DecidableEq J] [Semiring D] [Algebra R D] [DecidableEq K]

/-- One simultaneous mutation step of an extended seed and an original seed in the same
mutable direction. -/
def SimultaneousMutationStep
    (p q : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D × Seed c row u B) :
    Prop :=
  ∃ k : K, p.1.IsMutation k q.1 ∧ p.2.IsMutation k q.2

/-- A simultaneous mutation step mutates both seeds in a common mutable direction. -/
theorem simultaneousMutationStep_iff
    {p q : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D × Seed c row u B} :
    SimultaneousMutationStep p q ↔
      ∃ k : K, p.1.IsMutation k q.1 ∧ p.2.IsMutation k q.2 :=
  Iff.rfl

/-- Simultaneous mutations along any finite path preserve the central frozen extension
relation, without requiring Laurent representatives for the exchanged coordinates. -/
theorem IsCentralFrozenExtension.of_path
    {s s' : Seed c row u B}
    {t t' : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D}
    (h : t.IsCentralFrozenExtension s)
    (hw : Relation.ReflTransGen SimultaneousMutationStep (t, s) (t', s')) :
    t'.IsCentralFrozenExtension s' := by
  suffices ∀ q, Relation.ReflTransGen SimultaneousMutationStep (t, s) q →
      q.1.IsCentralFrozenExtension q.2 from this (t', s') hw
  intro q hq
  induction hq with
  | refl => exact h
  | tail _ step ih =>
    obtain ⟨k, ht', hs'⟩ := step
    exact ih.mutation ht' hs'

end Path

end TauCeti.Seed
