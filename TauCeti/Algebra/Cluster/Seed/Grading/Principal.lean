/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.GVector
public import TauCeti.Algebra.Cluster.Seed.Grading.Word
public import TauCeti.Algebra.Cluster.Seed.Principal

/-!
# Principal cluster gradings along mutation words

For seeds with principal extension valued in a division ring, including `principalQuantum E`,
the degrees of the mutable coordinates along any admitted mutation word are the corresponding
g-vectors, as in Fomin and Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143
(2007), §6, Proposition 6.6.
-/

public section

namespace TauCeti.Seed

variable {𝕂 R K B' D : Type*} [CommMonoidWithZero 𝕂] [Fintype K] [DecidableEq K]

/-- The initial principal degree map is a cluster grading for every seed whose extended
exchange matrix is `E.principalExtension`. -/
theorem isGrading_principalDegree [CommSemiring R] [Semiring B'] [Algebra R B']
    {c : CoefficientSystem 𝕂 R} {u : Rˣ} {E : ExchangeMatrix (Function.Embedding.refl K)}
    {s : Seed c (Function.Embedding.inl : K ↪ K ⊕ K) u B'}
    (hE : s.state.exchange = E.principalExtension) :
    s.IsGrading (E.principalDegree []) := by
  rw [s.isGrading_iff_of_isAddTorsionFree]
  intro k
  simpa only [hE, ExchangeMatrix.mutationWord_nil] using E.principalDegree_column_eq_zero [] k

/-- Over a division ring, every mutable coordinate reached from a seed with principal
extension `E.principalExtension` is homogeneous of degree equal to its `g`-vector. -/
theorem IsMutationWord.principal_coordinate_mem_grade [CommRing R] [DivisionRing D] [Algebra R D]
    {c : CoefficientSystem 𝕂 R} {u : Rˣ} {E : ExchangeMatrix (Function.Embedding.refl K)}
    {s t : Seed c (Function.Embedding.inl : K ↪ K ⊕ K) u D}
    (hE : s.state.exchange = E.principalExtension)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single (Sum.inl j) 1) : D) ∈
      s.chart.grade (E.principalDegree []).toAddMonoidHom ((E.gMatrix w).col j) := by
  have hmem := h.coordinate_mem_grade (isGrading_principalDegree hE) (Sum.inl j)
  have hdeg : s.state.exchange.degreeMutationWord (E.principalDegree []) w =
      E.principalDegree w := by
    rw [hE, E.degreeMutationWord_principalDegree_nil]
  rwa [hdeg, ← E.gMatrix_col w j] at hmem

/-- Over a division ring, the finite Laurent expansion of a mutable coordinate reached from a
seed with principal extension is homogeneous of degree equal to its `g`-vector. -/
theorem IsMutationWord.principal_laurentExpansion_mem_grade [CommRing R] [DivisionRing D]
    [Algebra R D] {c : CoefficientSystem 𝕂 R} {u : Rˣ}
    {E : ExchangeMatrix (Function.Embedding.refl K)}
    {s t : Seed c (Function.Embedding.inl : K ↪ K ⊕ K) u D}
    (hE : s.state.exchange = E.principalExtension)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    s.chart.laurentExpansion
        ⟨t.chart.monomial (Finsupp.single (Sum.inl j) 1),
          s.chartAlgebra_univ_eq_range ▸ h.reachable.coordinate_mem_chartAlgebra (Sum.inl j)⟩ ∈
      TwistedMonoidAlgebra.gradeByAddHom R (K ⊕ K →₀ ℤ) (QuantumTorus.factorSet u s.form)
        (E.principalDegree []).toAddMonoidHom ((E.gMatrix w).col j) := by
  rw [← s.chart.mem_grade_iff_eval_mem, s.chart.eval_laurentExpansion]
  exact h.principal_coordinate_mem_grade hE j

/-- The initial principal degree map is a cluster grading for `principalQuantum E`. -/
theorem isGrading_principalQuantum (E : ExchangeMatrix (Function.Embedding.refl K)) :
    (principalQuantum E).IsGrading (E.principalDegree []) :=
  isGrading_principalDegree (by simp)

/-- Every mutable coordinate reached from `principalQuantum E` is homogeneous in the initial
quantum chart of degree equal to its `g`-vector. -/
theorem IsMutationWord.principalQuantum_coordinate_mem_grade
    {E : ExchangeMatrix (Function.Embedding.refl K)}
    {t} {w : List K} (h : (principalQuantum E).IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single (Sum.inl j) 1)).val ∈
      (principalQuantum E).chart.grade (E.principalDegree []).toAddMonoidHom
        ((E.gMatrix w).col j) :=
  h.principal_coordinate_mem_grade (by simp) j

/-- Rank-one principal check: with initial degrees `deg(e₁) = 1` and `deg(e₂) = 0`, the mutated
mutable coordinate `X₁'` is homogeneous of degree `-1` in the initial quantum chart. -/
theorem principalQuantum_rankOne_coordinate_mem_grade
    (E : ExchangeMatrix (Function.Embedding.refl Unit)) {t}
    (h : (principalQuantum E).IsMutation () t) :
    (E.principalDegree [] (Finsupp.single (Sum.inl ()) 1) = fun _ ↦ 1) ∧
    (E.principalDegree [] (Finsupp.single (Sum.inr ()) 1) = 0) ∧
    (t.chart.monomial (Finsupp.single (Sum.inl ()) 1)).val ∈
      (principalQuantum E).chart.grade (E.principalDegree []).toAddMonoidHom (fun _ ↦ -1) := by
  have hm : E.principalDegree [] (Finsupp.single (Sum.inl ()) 1) = fun _ ↦ 1 := by
    rw [← E.gMatrix_col [] (), E.gMatrix_nil]
    ext i
    simp
  have hf : E.principalDegree [] (Finsupp.single (Sum.inr ()) 1) = 0 := by
    rw [E.principalDegree_single_inr]
    ext i
    rw [Subsingleton.elim i ()]
    simpa using E.matrix_row_self ()
  have hcol : (E.gMatrix [()]).col () = fun _ ↦ -1 := by
    have hrec := E.gMatrix_col_append_singleton_self [] ()
    rw [List.nil_append, E.gMatrix_nil] at hrec
    ext i
    rw [Subsingleton.elim i (), hrec]
    have hez : ∀ j : Unit, E.matrix j () = 0 := fun j ↦ by
      rw [Subsingleton.elim j ()]
      exact E.matrix_row_self ()
    simp [Matrix.mulVec, dotProduct, E.mutationWord_nil, hez]
  refine ⟨hm, hf, ?_⟩
  have hword : (principalQuantum E).IsMutationWord [()] t :=
    IsMutationWord.cons h (IsMutationWord.nil _)
  simpa only [hcol] using hword.principalQuantum_coordinate_mem_grade ()

end TauCeti.Seed
