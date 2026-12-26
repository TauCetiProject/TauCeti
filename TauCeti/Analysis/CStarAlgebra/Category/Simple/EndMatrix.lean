/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Category.Hom.Inner
public import TauCeti.CategoryTheory.Dagger.Biproduct.EndMatrix
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Endomorphism algebras in C*-categories as products of matrix algebras

Let an object `X` of a C*-category be the orthogonal sum of `n k` copies of `t k`, where the `t k`
are finitely many pairwise non-isomorphic objects with scalar endomorphisms. Then `End X` is
isomorphic, as a star algebra, to the product over `k` of the matrix algebras
`CStarMatrix (n k) (n k) ℂ` (`TauCeti.IsOrthogonalSum.endStarAlgEquivPiCStarMatrix`). The entries
of the matrices of `a` are the inner products `⟪v_i, a v_j⟫` in the space `t k ⟶ X`. They are the
scalars of the entries, in `End (t k)`, of the matrix form in a dagger category
(`TauCeti.IsOrthogonalSum.algebraMap_endStarAlgEquivPiCStarMatrix_apply`).

The size of the matrix algebra at `k` is the multiplicity of `t k` in `X`, which is the dimension of
`t k ⟶ X` (`TauCeti.IsOrthogonalSum.finrank_hom`). An object which is a finite orthogonal sum of
objects with scalar endomorphisms has such a description, with `t` a choice of representatives of
the isomorphism classes of its summands
(`TauCeti.IsOrthogonalSum.exists_nonempty_end_starAlgEquiv_pi_cstarMatrix`). With unitary
splittings this applies to every object with finite-dimensional endomorphism algebra
(`TauCeti.CStarCategory.exists_nonempty_end_starAlgEquiv_pi_cstarMatrix`).

The isomorphism for a given decomposition depends on the isometries and not only on `X`, by a
unitary conjugation in each matrix algebra. To obtain it from chosen orthonormal bases of the spaces
`t k ⟶ X`, use `TauCeti.IsOrthogonalSum.isOrthogonalSum_orthonormalBasis`.
-/

public noncomputable section

open CategoryTheory Limits Module

universe w v u

namespace TauCeti

attribute [local instance] CStarCategory.normedAddCommGroup CStarCategory.normedSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {X : C}

namespace IsOrthogonalSum

open CStarCategory

section Equiv

variable {κ : Type*} [Fintype κ] {n : κ → Type*} [∀ k, Fintype (n k)]
  {t : κ → C} {v : ∀ p : Σ k, n k, t p.1 ⟶ X}

/-- The matrix at `k` of an endomorphism `a`, with entries `⟪v_i, a v_j⟫`. -/
private def innerMatrix (v : ∀ p : Σ k, n k, t p.1 ⟶ X)
    (ht : ∀ k, Function.Bijective (algebraMap ℂ (End (t k)))) (a : End X) (k : κ) :
    CStarMatrix (n k) (n k) ℂ :=
  .ofMatrix <| .of fun i j ↦
    letI := homInnerProductSpace X (ht k)
    inner ℂ (v ⟨k, i⟩) (v ⟨k, j⟩ ≫ a.asHom)

omit [Fintype κ] [∀ k, Fintype (n k)] in
private theorem innerMatrix_apply (ht : ∀ k, Function.Bijective (algebraMap ℂ (End (t k))))
    (a : End X) (k : κ) (i j : n k) :
    letI := homInnerProductSpace X (ht k)
    innerMatrix v ht a k i j = inner ℂ (v ⟨k, i⟩) (v ⟨k, j⟩ ≫ a.asHom) := by
  rw [innerMatrix, CStarMatrix.ofMatrix_apply, Matrix.of_apply]

private theorem algebraMap_innerMatrix_apply (h : IsOrthogonalSum v)
    (ht : ∀ k, Function.Bijective (algebraMap ℂ (End (t k)))) (o : HomOrthogonal t) (a : End X)
    (k : κ) (i j : n k) :
    algebraMap ℂ (End (t k)) (innerMatrix v ht a k i j) =
      h.endStarAlgEquivPiMatrix ℂ o a k i j := by
  ext
  rw [innerMatrix_apply, End.algebraMap_asHom, homInner_smul_id,
    endStarAlgEquivPiMatrix_apply_asHom, Category.assoc]

/-- **The endomorphism algebra of an orthogonal sum as a product of matrix algebras.** In a
C*-category, let `X` be the orthogonal sum of `n k` copies of `t k` for each `k`, where the objects
`t k` have scalar endomorphisms and there are no nonzero arrows between distinct ones. Then `End X`
is the product of the matrix algebras `CStarMatrix (n k) (n k) ℂ` as a star algebra. The entry at
`(i, j)` of the matrix of `a` at `k` is the inner product of `v ⟨k, i⟩` and `v ⟨k, j⟩ ≫ a`. -/
def endStarAlgEquivPiCStarMatrix (h : IsOrthogonalSum v)
    (ht : ∀ k, Function.Bijective (algebraMap ℂ (End (t k)))) (o : HomOrthogonal t) :
    End X ≃⋆ₐ[ℂ] ∀ k, CStarMatrix (n k) (n k) ℂ where
  toFun := innerMatrix v ht
  invFun M := (h.endStarAlgEquivPiMatrix ℂ o).symm fun k ↦
    .of fun i j ↦ algebraMap ℂ (End (t k)) (M k i j)
  left_inv a := by
    rw [StarAlgEquiv.symm_apply_eq]
    ext1 k
    ext1 i j
    rw [Matrix.of_apply, h.algebraMap_innerMatrix_apply ht o]
  right_inv M := by
    ext k i j
    apply (ht k).1
    rw [h.algebraMap_innerMatrix_apply ht o, StarAlgEquiv.apply_symm_apply, Matrix.of_apply]
  map_mul' a a' := by
    ext k i j
    apply (ht k).1
    simp only [h.algebraMap_innerMatrix_apply ht o, map_mul, Pi.mul_apply, Matrix.mul_apply,
      CStarMatrix.mul_apply, map_sum]
  map_add' a a' := by
    ext k i j
    apply (ht k).1
    simp only [h.algebraMap_innerMatrix_apply ht o, map_add, Pi.add_apply, Matrix.add_apply,
      CStarMatrix.add_apply]
  map_star' a := by
    ext k i j
    apply (ht k).1
    rw [h.algebraMap_innerMatrix_apply ht o, map_star, Pi.star_apply, Matrix.star_apply,
      Pi.star_apply, CStarMatrix.star_apply, algebraMap_star_comm,
      h.algebraMap_innerMatrix_apply ht o]
  map_smul' c a := by
    ext k i j
    apply (ht k).1
    rw [h.algebraMap_innerMatrix_apply ht o, map_smul, Pi.smul_apply, Matrix.smul_apply,
      Pi.smul_apply, CStarMatrix.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def,
      h.algebraMap_innerMatrix_apply ht o]

/-- The entry at `(i, j)` of the matrix at `k` of an endomorphism `a` under
`TauCeti.IsOrthogonalSum.endStarAlgEquivPiCStarMatrix` is the inner product of `v ⟨k, i⟩` and
`v ⟨k, j⟩ ≫ a` in the space `t k ⟶ X`. -/
@[simp]
theorem endStarAlgEquivPiCStarMatrix_apply (h : IsOrthogonalSum v)
    (ht : ∀ k, Function.Bijective (algebraMap ℂ (End (t k)))) (o : HomOrthogonal t) (a : End X)
    (k : κ) (i j : n k) :
    letI := homInnerProductSpace X (ht k)
    h.endStarAlgEquivPiCStarMatrix ht o a k i j = inner ℂ (v ⟨k, i⟩) (v ⟨k, j⟩ ≫ a.asHom) :=
  innerMatrix_apply ht a k i j

/-- The entries of `TauCeti.IsOrthogonalSum.endStarAlgEquivPiCStarMatrix` are the scalars of the
entries, in `End (t k)`, of `TauCeti.IsOrthogonalSum.endStarAlgEquivPiMatrix`. -/
theorem algebraMap_endStarAlgEquivPiCStarMatrix_apply (h : IsOrthogonalSum v)
    (ht : ∀ k, Function.Bijective (algebraMap ℂ (End (t k)))) (o : HomOrthogonal t) (a : End X)
    (k : κ) (i j : n k) :
    algebraMap ℂ (End (t k)) (h.endStarAlgEquivPiCStarMatrix ht o a k i j) =
      h.endStarAlgEquivPiMatrix ℂ o a k i j :=
  h.algebraMap_innerMatrix_apply ht o a k i j

/-- The endomorphism with given matrices `M k` is the linear combination of the arrows
`dagger (v ⟨k, j⟩) ≫ v ⟨k, i⟩` with coefficients `M k i j`. -/
@[simp]
theorem endStarAlgEquivPiCStarMatrix_symm_apply_asHom (h : IsOrthogonalSum v)
    (ht : ∀ k, Function.Bijective (algebraMap ℂ (End (t k)))) (o : HomOrthogonal t)
    (M : ∀ k, CStarMatrix (n k) (n k) ℂ) :
    ((h.endStarAlgEquivPiCStarMatrix ht o).symm M).asHom =
      ∑ k, ∑ i, ∑ j, M k i j • (dagger (v ⟨k, j⟩) ≫ v ⟨k, i⟩) := by
  refine (h.endStarAlgEquivPiMatrix_symm_apply_asHom ℂ o _).trans ?_
  simp

end Equiv

/-- Let `X` be a finite orthogonal sum of objects with scalar endomorphisms in a C*-category. There
are finitely many objects `t k` with scalar endomorphisms, no nonzero arrows between distinct ones,
which represent the isomorphism classes of objects `z` with scalar endomorphisms and positive
multiplicity `finrank ℂ (z ⟶ X)`, such that `End X` is isomorphic as a star algebra to the product
of the matrix algebras of sizes `finrank ℂ (t k ⟶ X)`. -/
theorem exists_nonempty_end_starAlgEquiv_pi_cstarMatrix {ι : Type w} [Fintype ι] {s : ι → C}
    {v : ∀ i, s i ⟶ X} (h : IsOrthogonalSum v)
    (hs : ∀ i, Function.Bijective (algebraMap ℂ (End (s i)))) :
    ∃ (κ : Type w) (_ : Fintype κ) (t : κ → C),
      (∀ k, Function.Bijective (algebraMap ℂ (End (t k)))) ∧ HomOrthogonal t ∧
      (∀ k, 0 < finrank ℂ (t k ⟶ X)) ∧
      (∀ z : C, Function.Bijective (algebraMap ℂ (End z)) → 0 < finrank ℂ (z ⟶ X) →
        ∃ k, Nonempty (t k ≅ z)) ∧
      Nonempty (End X ≃⋆ₐ[ℂ]
        ∀ k, CStarMatrix (Fin (finrank ℂ (t k ⟶ X))) (Fin (finrank ℂ (t k ⟶ X))) ℂ) := by
  classical
  -- Choose a representative of each isomorphism class of summands.
  let S : Setoid ι := ⟨fun i j ↦ Nonempty (s i ≅ s j), fun i ↦ ⟨.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩⟩
  let t : Quotient S → C := fun k ↦ s k.out
  have ht (k : Quotient S) : Function.Bijective (algebraMap ℂ (End (t k))) := hs k.out
  have o : HomOrthogonal t := homOrthogonal_of_pairwise_isEmpty_iso (fun k ↦ (ht k).2)
    fun k l hkl ↦ ⟨fun e ↦ hkl (Quotient.out_equiv_out.1 ⟨e⟩)⟩
  have hpos (k : Quotient S) : 0 < finrank ℂ (t k ⟶ X) := by
    have : Nonempty {i // Nonempty (t k ≅ s i)} := ⟨k.out, ⟨.refl _⟩⟩
    rw [h.finrank_hom (ht k) fun i ↦ (hs i).2]
    exact Nat.card_pos
  refine ⟨Quotient S, inferInstance, t, ht, o, hpos, fun z hz hzX ↦ ?_, ?_⟩
  · rw [h.finrank_hom hz fun i ↦ (hs i).2] at hzX
    obtain ⟨⟨i, ⟨e⟩⟩⟩ := (Nat.card_pos_iff.1 hzX).1
    obtain ⟨e'⟩ : Nonempty (s (⟦i⟧ : Quotient S).out ≅ s i) := Quotient.mk_out i
    exact ⟨⟦i⟧, ⟨e' ≪≫ e.symm⟩⟩
  let := fun k ↦ homInnerProductSpace X (ht k)
  have (k : Quotient S) : FiniteDimensional ℂ (t k ⟶ X) := FiniteDimensional.of_finrank_pos (hpos k)
  exact ⟨(h.isOrthogonalSum_orthonormalBasis ht o (fun i ↦ ⟨⟦i⟧, Quotient.mk_out (s := S) i⟩)
    fun k ↦ stdOrthonormalBasis ℂ (t k ⟶ X)).endStarAlgEquivPiCStarMatrix ht o⟩

end IsOrthogonalSum

variable (X) in
/-- **Finite-dimensional endomorphism algebras are products of matrix algebras.** In a C*-category
with unitary splittings, let `X` have finite-dimensional endomorphism algebra. There are finitely
many objects `t k` with scalar endomorphisms, no nonzero arrows between distinct ones, which
represent the isomorphism classes of objects `z` with scalar endomorphisms and positive multiplicity
`finrank ℂ (z ⟶ X)`, such that `End X` is isomorphic as a star algebra to the product of the matrix
algebras of sizes `finrank ℂ (t k ⟶ X)`. -/
theorem CStarCategory.exists_nonempty_end_starAlgEquiv_pi_cstarMatrix [HasUnitarySplittings C]
    [FiniteDimensional ℂ (X ⟶ X)] :
    ∃ (κ : Type) (_ : Fintype κ) (t : κ → C),
      (∀ k, Function.Bijective (algebraMap ℂ (End (t k)))) ∧ HomOrthogonal t ∧
      (∀ k, 0 < finrank ℂ (t k ⟶ X)) ∧
      (∀ z : C, Function.Bijective (algebraMap ℂ (End z)) → 0 < finrank ℂ (z ⟶ X) →
        ∃ k, Nonempty (t k ≅ z)) ∧
      Nonempty (End X ≃⋆ₐ[ℂ]
        ∀ k, CStarMatrix (Fin (finrank ℂ (t k ⟶ X))) (Fin (finrank ℂ (t k ⟶ X))) ℂ) := by
  obtain ⟨ι, _, s, v, hs, h⟩ := exists_isOrthogonalSum X
  exact h.exists_nonempty_end_starAlgEquiv_pi_cstarMatrix hs

end TauCeti
