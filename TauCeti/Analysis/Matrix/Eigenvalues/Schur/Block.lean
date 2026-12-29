/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.LinearAlgebra.Charpoly.InvariantSubspace
import TauCeti.LinearAlgebra.Charpoly.OrthogonalCompression
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Block triangularization with prescribed characteristic polynomials of the blocks

Let `A` be a square matrix over `𝕜 = ℝ` or `ℂ` and suppose that its characteristic polynomial is
written as a product `∏ a, p a` of monic polynomials indexed by a finite linear order. Then `A` is
unitarily similar to a block upper triangular matrix whose diagonal block at `a` has characteristic
polynomial `p a`. The factors may be any monic polynomials, in any order; no splitting over `𝕜` is
assumed. For linear factors `X - d i` this is Schur's triangularization with prescribed diagonal.
Over `ℝ`, with irreducible factors, it gives the real Schur form.

The blocks are the fibres of a map `b : ι → α` whose fibre over `a` has as many elements as the
degree of `p a`. The indices need no order: the block structure is carried by `α`.

## Main results

* `LinearMap.exists_orthonormalBasis_blockTriangular_charpoly_iff`: the block triangularization of
  an operator on a finite-dimensional inner product space in an orthonormal basis.
* `Matrix.exists_unitary_blockTriangular_charpoly_iff`: the block triangularization of a matrix by
  a unitary similarity.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985: §2.3, for the
  triangularization theorems that this block form contains.
-/

public section

open Module Polynomial

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Orthonormal bases of an invariant subspace `W` and of `Wᗮ`, indexed by the two halves of `ι`,
glue to an orthonormal basis in which the matrix of `T` is block triangular, with diagonal blocks
the matrices of the restriction of `T` to `W` and of the compression of `T` to `Wᗮ`. -/
private theorem exists_orthonormalBasis_toMatrix_of_invariant {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Fintype ι] [DecidableEq ι] (T : E →ₗ[𝕜] E)
    {W : Submodule 𝕜 E} (hW : ∀ x ∈ W, T x ∈ W) (q : ι → Prop) [DecidablePred q]
    (e₁ : OrthonormalBasis {i // q i} 𝕜 W) (e₂ : OrthonormalBasis {i // ¬ q i} 𝕜 Wᗮ) :
    ∃ e : OrthonormalBasis ι 𝕜 E,
      (∀ i j : {i // q i}, toMatrix e.toBasis e.toBasis T i j =
        toMatrix e₁.toBasis e₁.toBasis (T.restrict hW) i j) ∧
      (∀ (i : {i // ¬ q i}) (j : {i // q i}), toMatrix e.toBasis e.toBasis T i j = 0) ∧
      ∀ i j : {i // ¬ q i}, toMatrix e.toBasis e.toBasis T i j =
        toMatrix e₂.toBasis e₂.toBasis (Wᗮ.orthogonalCompression T) i j := by
  let e : OrthonormalBasis ι 𝕜 E :=
    ((e₁.prod e₂).map W.orthogonalDecomposition.symm).reindex (Equiv.sumCompl q)
  have h₁ (i : {i // q i}) : e i = e₁ i := by simp [e]
  have h₂ (i : {i // ¬ q i}) : e i = e₂ i := by simp [e]
  refine ⟨e, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp [toMatrix_orthonormalBasis_apply, h₁]
  · rw [toMatrix_orthonormalBasis_apply, h₁, h₂]
    exact Submodule.inner_left_of_mem_orthogonal (hW _ (e₁ j).property) (e₂ i).property
  · simp only [toMatrix_orthonormalBasis_apply, h₂, Submodule.inner_orthogonalCompression_apply]

/-- Block triangularization for blocks labelled by `Fin k`, by induction on `k`: an invariant
subspace `W` on which `T` has characteristic polynomial `p 0` carries the first block, and the
compression of `T` to `Wᗮ` the others. -/
private theorem exists_orthonormalBasis_blockTriangular_charpoly_fin {k : ℕ} :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
      {ι : Type*} [Fintype ι] [DecidableEq ι] (T : E →ₗ[𝕜] E) (b : ι → Fin k) (p : Fin k → 𝕜[X])
      (_ : ∀ a, (p a).Monic ∧ (p a).natDegree = Fintype.card {i // b i = a})
      (_ : T.charpoly = ∏ a, p a),
      ∃ e : OrthonormalBasis ι 𝕜 E, (toMatrix e.toBasis e.toBasis T).BlockTriangular b ∧
        ∀ a, ((toMatrix e.toBasis e.toBasis T).toSquareBlock b a).charpoly = p a := by
  induction k with
  | zero =>
    intro E _ _ _ ι _ _ T b p _ hT
    have : IsEmpty ι := ⟨fun i ↦ (b i).elim0⟩
    have hE : finrank 𝕜 E = Fintype.card ι := by simp [← T.charpoly_natDegree, hT]
    exact ⟨(stdOrthonormalBasis 𝕜 E).reindex (Fintype.equivOfCardEq (by simpa using hE)),
      fun i ↦ isEmptyElim i, fun a ↦ a.elim0⟩
  | succ k ih =>
    intro E _ _ _ ι _ _ T b p hp hT
    rw [Fin.prod_univ_succ] at hT
    obtain ⟨W, hW, hW₀⟩ := T.exists_invariant_charpoly_restrict_eq_iff.2
      ⟨(hp 0).1, Dvd.intro _ hT.symm⟩
    have hT' : (Wᗮ.orthogonalCompression T).charpoly = ∏ a : Fin k, p a.succ := by
      rw [T.charpoly_eq_charpoly_restrict_mul_charpoly_orthogonalCompression hW, hW₀] at hT
      exact mul_left_cancel₀ (hp 0).1.ne_zero hT
    -- the remaining indices, with their blocks shifted down by one
    let b' : {i // ¬ b i = 0} → Fin k := fun i ↦ (b i).pred i.property
    let eb (a : Fin k) : {i // b' i = a} ≃ {i // b i = a.succ} :=
      { toFun i := ⟨i.val, by simp [← i.property, b']⟩
        invFun i := ⟨⟨i.val, by simp [i.property]⟩, by simp [b', i.property]⟩ }
    obtain ⟨e₂, he₂, hc₂⟩ := ih (Wᗮ.orthogonalCompression T) b' (fun a ↦ p a.succ)
      (fun a ↦ ⟨(hp _).1, (hp _).2.trans (Fintype.card_congr (eb a)).symm⟩) hT'
    let e₁ : OrthonormalBasis {i // b i = 0} 𝕜 W := (stdOrthonormalBasis 𝕜 W).reindex
      (Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, ← (hp 0).2, ← hW₀, (T.restrict hW).charpoly_natDegree]))
    obtain ⟨e, h₁₁, h₂₁, h₂₂⟩ :=
      T.exists_orthonormalBasis_toMatrix_of_invariant hW (b · = 0) e₁ e₂
    refine ⟨e, fun i j hij ↦ ?_, fun a ↦ ?_⟩
    · have hi : ¬ b i = 0 := ((Fin.zero_le _).trans_lt hij).ne'
      by_cases hj : b j = 0
      · exact h₂₁ ⟨i, hi⟩ ⟨j, hj⟩
      · exact (h₂₂ ⟨i, hi⟩ ⟨j, hj⟩).trans (he₂ (by simpa [b'] using hij))
    · cases a using Fin.cases with
      | zero =>
        rw [← hW₀, ← charpoly_toMatrix (T.restrict hW) e₁.toBasis]
        exact congrArg Matrix.charpoly (Matrix.ext h₁₁)
      | succ a =>
        rw [← hc₂ a, ← Matrix.charpoly_reindex (eb a)]
        exact congrArg Matrix.charpoly (Matrix.ext fun i j ↦
          h₂₂ ⟨i, by simp [i.property]⟩ ⟨j, by simp [j.property]⟩)

variable {E ι α : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [Fintype ι] [DecidableEq ι] [LinearOrder α] [Fintype α]

/-- **Block triangularization of an operator.** Let `b : ι → α` assign the indices to blocks. The
operator `T` has, in some orthonormal basis indexed by `ι`, a block upper triangular matrix whose
diagonal block at `a` has characteristic polynomial `p a` for every `a`, exactly when each `p a` is
monic of degree the order of the block at `a` and the characteristic polynomial of `T` is
`∏ a, p a`. -/
theorem exists_orthonormalBasis_blockTriangular_charpoly_iff (T : E →ₗ[𝕜] E) (b : ι → α)
    (p : α → 𝕜[X]) :
    (∃ e : OrthonormalBasis ι 𝕜 E, (toMatrix e.toBasis e.toBasis T).BlockTriangular b ∧
      ∀ a, ((toMatrix e.toBasis e.toBasis T).toSquareBlock b a).charpoly = p a) ↔
    (∀ a, (p a).Monic ∧ (p a).natDegree = Fintype.card {i // b i = a}) ∧
      T.charpoly = ∏ a, p a := by
  constructor
  · rintro ⟨e, he, hp⟩
    refine ⟨fun a ↦ hp a ▸ ⟨Matrix.charpoly_monic _, Matrix.charpoly_natDegree_eq_dim _⟩, ?_⟩
    rw [← charpoly_toMatrix T e.toBasis, he.charpoly_fintype]
    exact Finset.prod_congr rfl fun a _ ↦ hp a
  · rintro ⟨hp, hT⟩
    -- relabel the blocks by `Fin k`, in the same order
    let f : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
    let eb (a : Fin (Fintype.card α)) : {i // (f.symm ∘ b) i = a} ≃ {i // b i = f a} :=
      Equiv.subtypeEquivRight fun _ ↦ f.symm_apply_eq
    obtain ⟨e, he, hc⟩ := T.exists_orthonormalBasis_blockTriangular_charpoly_fin (f.symm ∘ b)
      (p ∘ f) (fun a ↦ ⟨(hp (f a)).1, (hp (f a)).2.trans (Fintype.card_congr (eb a)).symm⟩)
      (hT.trans (Fintype.prod_equiv f.toEquiv _ _ fun _ ↦ rfl).symm)
    refine ⟨e, fun i j hij ↦ he (f.symm.strictMono hij), fun a ↦ ?_⟩
    obtain ⟨a, rfl⟩ := f.surjective a
    rw [← Function.comp_apply (f := p), ← hc a, ← Matrix.charpoly_reindex (eb a)]
    exact congrArg Matrix.charpoly (Matrix.ext fun i j ↦ by simp [eb, Matrix.toSquareBlock_def])

end LinearMap

namespace Matrix

variable {𝕜 ι α : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [LinearOrder α] [Fintype α]

/-- **Unitary block triangularization.** Let `b : ι → α` assign the indices to blocks. The matrix
`A` is unitarily similar to a block upper triangular matrix whose diagonal block at `a` has
characteristic polynomial `p a` for every `a`, exactly when each `p a` is monic of degree the order
of the block at `a` and the characteristic polynomial of `A` is `∏ a, p a`. -/
theorem exists_unitary_blockTriangular_charpoly_iff (A : Matrix ι ι 𝕜) (b : ι → α)
    (p : α → 𝕜[X]) :
    (∃ U : unitaryGroup ι 𝕜, (star U.val * A * U.val).BlockTriangular b ∧
      ∀ a, ((star U.val * A * U.val).toSquareBlock b a).charpoly = p a) ↔
    (∀ a, (p a).Monic ∧ (p a).natDegree = Fintype.card {i // b i = a}) ∧
      A.charpoly = ∏ a, p a := by
  constructor
  · rintro ⟨U, hU, hp⟩
    refine ⟨fun a ↦ hp a ▸ ⟨charpoly_monic _, charpoly_natDegree_eq_dim _⟩, ?_⟩
    rw [← charpoly_unitary_conj A U, hU.charpoly_fintype]
    exact Finset.prod_congr rfl fun a _ ↦ hp a
  · rintro ⟨hp, hA⟩
    let std := EuclideanSpace.basisFun ι 𝕜
    have hT : LinearMap.toMatrix std.toBasis std.toBasis A.toEuclideanLin = A := by
      rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    obtain ⟨e, he⟩ := (A.toEuclideanLin.exists_orthonormalBasis_blockTriangular_charpoly_iff b p).2
      ⟨hp, by rw [← hA, ← LinearMap.charpoly_toMatrix _ std.toBasis, hT]⟩
    let U : unitaryGroup ι 𝕜 :=
      ⟨std.toBasis.toMatrix e.toBasis, std.toMatrix_orthonormalBasis_mem_unitary e⟩
    have hstar : star U.val = e.toBasis.toMatrix std.toBasis :=
      left_inv_eq_right_inv (Unitary.coe_star_mul_self U)
        (std.toBasis.toMatrix_mul_toMatrix_flip e.toBasis)
    have hU : star U.val * A * U.val = LinearMap.toMatrix e.toBasis e.toBasis A.toEuclideanLin := by
      rw [hstar, ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
        e.toBasis std.toBasis e.toBasis std.toBasis, hT]
    exact ⟨U, hU ▸ he⟩

end Matrix
