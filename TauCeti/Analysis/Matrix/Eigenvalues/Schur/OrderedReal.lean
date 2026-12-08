/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Projection.InvariantSubspace
import TauCeti.LinearAlgebra.Eigenspace.RealInvariantPlane
import TauCeti.LinearAlgebra.Eigenspace.Triangularization

/-!
# Real Schur forms with prescribed block order

A real matrix can be brought to real Schur form in any prescribed order of its real roots and
nonreal conjugate pairs. An invariant line or plane supplies the first block, and the compression
to its orthogonal complement carries the remaining characteristic roots.

The main result is `Matrix.exists_orthogonal_isRealSchurForm`, which also identifies the spectrum
of every diagonal block with its prescribed multiset.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985,
  Theorem 2.3.4, pp. 82–83.
-/

public section

open Module Polynomial
open scoped InnerProductSpace

namespace Matrix

private theorem exists_schur_invariant_subspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) {s : Multiset ℂ} (hsub : s ≤ T.charpoly.aroots ℂ)
    (hs : (∃ r : ℝ, s = {(r : ℂ)}) ∨ ∃ z : ℂ, z.im ≠ 0 ∧ s = {z, star z}) :
    ∃ (V : Submodule ℝ E) (hV : ∀ x ∈ V, T x ∈ V),
      (T.restrict hV).charpoly.aroots ℂ = s := by
  rcases hs with ⟨r, rfl⟩ | ⟨z, him, rfl⟩
  · have h := mem_aroots.mp (Multiset.singleton_le.mp hsub)
    have hr : r ∈ T.charpoly.roots := by
      apply (mem_roots T.charpoly_monic.ne_zero).mpr
      apply (FaithfulSMul.algebraMap_injective ℝ ℂ)
      rw [map_zero, ← eval_map_apply, eval_map_algebraMap]
      exact h.2
    obtain ⟨V, hV, hdim, hroots⟩ :=
      T.exists_invariant_finrank_eq_roots_charpoly_restrict (Multiset.singleton_le.mpr hr)
    have hsplit : (T.restrict hV).charpoly.Splits :=
      splits_iff_card_roots.mpr (by simpa [hroots, LinearMap.charpoly_natDegree] using hdim.symm)
    refine ⟨V, hV, ?_⟩
    rw [aroots_def, hsplit.roots_map, hroots, Complex.coe_algebraMap, Multiset.map_singleton]
  · obtain ⟨V, hV, -, hroots⟩ := T.exists_invariant_finrank_two_aroots_charpoly_restrict
      (Multiset.mem_of_le hsub (by simp)) him
    exact ⟨V, hV, hroots⟩

-- Prepending the first Schur block shifts the labels of the trailing blocks by one.
private theorem exists_schur_blocks_prepend {p q k : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (D : Matrix (Fin q) (Fin q) ℝ)
    {b : Fin q → Fin k} (hb : Monotone b) (hD : D.BlockTriangular b) {s : Fin (k + 1) → Multiset ℂ}
    (hA : A.charpoly.aroots ℂ = s 0)
    (hs : ∀ j : Fin k, (D.toSquareBlock b j).charpoly.aroots ℂ = s j.succ) :
    let M := reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B 0 D)
    ∃ c : Fin (p + q) → Fin (k + 1), Monotone c ∧ M.BlockTriangular c ∧
      ∀ j, (M.toSquareBlock c j).charpoly.aroots ℂ = s j := by
  let M := reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B 0 D)
  let c : Fin (p + q) → Fin (k + 1) := Fin.addCases (fun _ ↦ 0) (Fin.succ ∘ b)
  have hleft (i : Fin p) : c (Fin.castAdd q i) = 0 := Fin.addCases_left i
  have hright (i : Fin q) : c (Fin.natAdd p i) = (b i).succ := Fin.addCases_right i
  refine ⟨c, ?_, ?_, Fin.cases ?_ (fun j ↦ ?_)⟩
  · intro i j
    refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) i
    · simp [hleft]
    · refine Fin.addCases (fun l h ↦ ?_) (fun r' h ↦ ?_) j
      · simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at h
        omega
      · simpa only [hright, Fin.succ_le_succ_iff] using hb (by simpa using h)
  · intro i j
    refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) i
    · refine Fin.addCases (fun l' ↦ ?_) (fun r' ↦ ?_) j <;> simp [hleft, hright]
    · refine Fin.addCases (fun l _ ↦ ?_) (fun r' h ↦ ?_) j
      · simp [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
      · simpa [M, ← finSumFinEquiv_apply_right] using
          hD (Fin.succ_lt_succ_iff.mp (by simpa only [hright] using h))
  · let e : Fin p ≃ {i // c i = 0} := Equiv.ofBijective
      (fun i ↦ ⟨Fin.castAdd q i, hleft i⟩) ⟨fun _ _ h ↦ Fin.castAdd_injective _ _ (congrArg
        Subtype.val h), fun ⟨i, hi⟩ ↦ by
          revert hi
          refine Fin.addCases (fun l _ ↦ ⟨l, rfl⟩) (fun r h ↦ ?_) i
          simp [hright] at h⟩
    have he : (M.toSquareBlock c 0).submatrix e e = A := by
      ext i j
      simp [M, e, ← finSumFinEquiv_apply_left]
    rwa [← charpoly_reindex e.symm, reindex_apply, Equiv.symm_symm, he]
  · let e : {i // b i = j} ≃ {i // c i = j.succ} := Equiv.ofBijective
      (fun i ↦ ⟨Fin.natAdd p i, by simp [hright, i.property]⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Fin.natAdd_injective _ _ (congrArg Subtype.val h)),
        fun ⟨i, hi⟩ ↦ by
          revert hi
          refine Fin.addCases (fun l h ↦ ?_) (fun r h ↦ ?_) i
          · exact (Fin.succ_ne_zero j (by simpa only [hleft] using h.symm)).elim
          · exact ⟨⟨r, Fin.succ_injective _ (by simpa only [hright] using h)⟩, rfl⟩⟩
    have he : (M.toSquareBlock c j.succ).submatrix e e = D.toSquareBlock b j := by
      ext i i'
      simp [M, e, ← finSumFinEquiv_apply_right]
    rw [← charpoly_reindex e.symm, reindex_apply, Equiv.symm_symm, he, hs]

private theorem exists_orthonormalBasis_realSchur (k : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {n : ℕ} (_ : finrank ℝ E = n) (T : E →ₗ[ℝ] E) (s : Fin k → Multiset ℂ)
      (_ : ∀ j, (∃ r : ℝ, s j = {(r : ℂ)}) ∨ ∃ z : ℂ, z.im ≠ 0 ∧ s j = {z, star z})
      (_ : ∑ j, s j = T.charpoly.aroots ℂ),
    ∃ (d : OrthonormalBasis (Fin n) ℝ E) (b : Fin n → Fin k),
      let M := LinearMap.toMatrix d.toBasis d.toBasis T
      Monotone b ∧ M.BlockTriangular b ∧ ∀ j, (M.toSquareBlock b j).charpoly.aroots ℂ = s j := by
  induction k with
  | zero =>
    intro E _ _ _ n hn T s _ hsum
    subst n
    have hz : finrank ℝ E = 0 := by
      simpa [IsAlgClosed.card_aroots_eq_natDegree, LinearMap.charpoly_natDegree] using
        (congrArg Multiset.card hsum).symm
    rw [hz]
    exact ⟨(stdOrthonormalBasis ℝ E).reindex (finCongr hz), Fin.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | succ k ih =>
    intro E _ _ _ n hn T s hs hsum
    have hsub : s 0 ≤ T.charpoly.aroots ℂ := by rw [← hsum, Fin.sum_univ_succ]; simp
    obtain ⟨V, hV, hroots⟩ := exists_schur_invariant_subspace T hsub (hs 0)
    let b := stdOrthonormalBasis ℝ V
    let C := Vᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ Vᗮ.subtype
    have hsplit : T.charpoly = (T.restrict hV).charpoly * C.charpoly := by
      let d := (b.prod (stdOrthonormalBasis ℝ Vᗮ)).map V.orthogonalDecomposition.symm
      rw [← T.charpoly_toMatrix d.toBasis,
        T.toMatrix_prod_map_orthogonalDecomposition hV b (stdOrthonormalBasis ℝ Vᗮ),
        charpoly_fromBlocks_zero₂₁,
        LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
    have htail : ∑ j : Fin k, s j.succ = C.charpoly.aroots ℂ := by
      rw [Fin.sum_univ_succ, hsplit, aroots_mul
        (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero),
        hroots] at hsum
      exact add_left_cancel hsum
    obtain ⟨c, a, ha, htri, hspec⟩ := ih rfl C (s ∘ Fin.succ) (fun j ↦ hs j.succ) htail
    let d := (b.prod c).map V.orthogonalDecomposition.symm
    let B := (V.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ Vᗮ.subtype).toMatrix
      c.toBasis b.toBasis
    have hd := T.toMatrix_prod_map_orthogonalDecomposition hV b c
    obtain ⟨a', ha', htri', hspec'⟩ := exists_schur_blocks_prepend
      (LinearMap.toMatrix b.toBasis b.toBasis (T.restrict hV)) B
      (LinearMap.toMatrix c.toBasis c.toBasis C) ha htri
      (by rwa [LinearMap.charpoly_toMatrix]) hspec
    rw [← V.finrank_add_finrank_orthogonal] at hn
    subst n
    let d' := d.reindex finSumFinEquiv
    have hd' : LinearMap.toMatrix d'.toBasis d'.toBasis T =
        reindex finSumFinEquiv finSumFinEquiv (LinearMap.toMatrix d.toBasis d.toBasis T) := by
      ext i j
      simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply, d', reindex_apply]
    refine ⟨d', a', ha', ?_, ?_⟩
    · rwa [hd', hd]
    · rwa [hd', hd]

/-- A real square matrix has an orthogonal conjugate in real Schur form with any prescribed
ordering of its real roots and nonreal conjugate pairs. Each diagonal block has precisely its
prescribed complex characteristic roots, including multiplicities. -/
theorem exists_orthogonal_isRealSchurForm {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin k → Multiset ℂ)
    (hs : ∀ j, (∃ r : ℝ, s j = {(r : ℂ)}) ∨ ∃ z : ℂ, z.im ≠ 0 ∧ s j = {z, star z})
    (hsum : ∑ j, s j = (A.map (algebraMap ℝ ℂ)).charpoly.roots) :
    ∃ Q ∈ orthogonalGroup (Fin n) ℝ, ∃ b : Fin n → Fin k,
      IsRealSchurForm (Qᵀ * A * Q) b ∧
        ∀ j, (((Qᵀ * A * Q).toSquareBlock b j).map (algebraMap ℝ ℂ)).charpoly.roots = s j := by
  let std := EuclideanSpace.basisFun (Fin n) ℝ
  let T := A.toEuclideanLin
  have hA : LinearMap.toMatrix std.toBasis std.toBasis T = A := by
    simp only [T, std, toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hsum' : ∑ j, s j = T.charpoly.aroots ℂ := by
    rwa [aroots_def, ← LinearMap.charpoly_toMatrix _ std.toBasis, hA, ← charpoly_map]
  obtain ⟨d, b, hmono, htri, hspec⟩ := exists_orthonormalBasis_realSchur k
    (by rw [finrank_euclideanSpace, Fintype.card_fin]) T s hs hsum'
  let Q := std.toBasis.toMatrix d.toBasis
  have hQ : Q ∈ orthogonalGroup (Fin n) ℝ := std.toMatrix_orthonormalBasis_mem_orthogonal d
  have hQt : Qᵀ = d.toBasis.toMatrix std.toBasis :=
    left_inv_eq_right_inv ((mem_orthogonalGroup_iff' _ _).1 hQ)
      (std.toBasis.toMatrix_mul_toMatrix_flip _)
  have hM : Qᵀ * A * Q = LinearMap.toMatrix d.toBasis d.toBasis T := by
    rw [hQt, ← hA]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _
  refine ⟨Q, hQ, b, ?_, ?_⟩
  · rw [hM]
    refine ⟨hmono, htri, fun j ↦ ?_⟩
    let P := ((LinearMap.toMatrix d.toBasis d.toBasis T).toSquareBlock b j).charpoly
    have hP : P.aroots ℂ = s j := hspec j
    have hcard : (s j).card = Fintype.card {i // b i = j} := by
      rw [← hP, IsAlgClosed.card_aroots_eq_natDegree]
      exact charpoly_natDegree_eq_dim _
    rcases hs j with ⟨r, hr⟩ | ⟨z, him, hz⟩
    · exact .inl (by simpa [hr] using hcard.symm)
    · refine .inr ⟨by simpa [hz] using hcard.symm, fun x hx ↦ ?_⟩
      have hx' : (x : ℂ) ∈ P.aroots ℂ := by
        apply mem_aroots.mpr
        refine ⟨?_, ?_⟩
        · exact (charpoly_monic _).ne_zero
        · have hcast : (algebraMap ℝ ℂ) x = (x : ℂ) := congrFun Complex.coe_algebraMap x
          rw [← eval_map_algebraMap, ← hcast, eval_map_apply, hx, map_zero]
      rw [hP, hz] at hx'
      have hx'' := Multiset.mem_cons.mp hx'
      rcases hx'' with h | h
      · exact him (by simpa using (congrArg Complex.im h).symm)
      · have h' := Multiset.mem_singleton.mp h
        exact him (by simpa using congrArg Complex.im h')
  · intro j
    rw [hM, charpoly_map, ← aroots_def, hspec]

end Matrix
