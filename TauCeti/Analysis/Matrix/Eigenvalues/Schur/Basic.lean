/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.LinearAlgebra.Matrix.Triangular.Intertwining
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RingTheory.Polynomial.RootEnumeration
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Unitary Schur triangularization

Every complex square matrix is unitarily similar to an upper triangular matrix. Any prescribed
ordering of the characteristic roots, with their algebraic multiplicities, can be put on the
diagonal. When the eigenvalues are distinct and their order is fixed, the unitary matrix is
determined up to right multiplication by the diagonal torus. Every representative of the coset
gives the same ordered diagonal. This is the triangular representation used in the spectral
change of variables for complex Ginibre matrices. Existence also holds for real matrices with
split characteristic polynomial.

The same holds for an operator `T` on a finite-dimensional inner product space: its matrix in
some orthonormal basis is upper triangular with a prescribed diagonal `d` exactly when the
characteristic polynomial of `T` factors as `∏ i, (X - C (d i))` over the scalar field
(`LinearMap.exists_orthonormalBasis_isUpperTriangular_diag_iff`). The triangularizing basis is
obtained by applying `Matrix.exists_unitary_isUpperTriangular_diag_iff` to the matrix of `T` in a
reference orthonormal basis and transporting that basis along the unitary matrix, viewed as a
linear isometry via `Matrix.UnitaryGroup.toLinearIsometryEquiv`. Over `ℂ` the characteristic
polynomial always splits, so every enumeration of its roots with multiplicity occurs
(`LinearMap.exists_orthonormalBasis_isUpperTriangular_diag`). More generally, any invariant
subspace of `A.toEuclideanLin` yields a unitary block upper triangularization with that
subspace's restricted characteristic polynomial on the upper-left block
(`Matrix.exists_unitary_submatrix_fromBlocks_of_le_comap`).

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág,
  *Zeros of Gaussian Analytic Functions and Determinantal Point Processes*, §6.3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985:
  Theorem 2.3.1 (p. 79).
-/

public section

open Module.End Polynomial

namespace Matrix

section Ordered

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem exists_unitary_schur_first_column {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) {z : 𝕜} (hz : A.charpoly.IsRoot z) :
    ∃ U : unitaryGroup (Fin (n + 1)) 𝕜,
      ∀ i : Fin (n + 1),
        (star U.val * A * U.val : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) i 0 =
          if i = 0 then z else 0 := by
  let std := EuclideanSpace.basisFun (Fin (n + 1)) 𝕜
  let T : Module.End 𝕜 (EuclideanSpace 𝕜 (Fin (n + 1))) := A.toEuclideanLin
  have hA : LinearMap.toMatrix std.toBasis std.toBasis T = A := by
    dsimp only [T, std]
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have heig : T.HasEigenvalue z := by
    rw [hasEigenvalue_iff_isRoot_charpoly, ← LinearMap.charpoly_toMatrix _ std.toBasis, hA]
    exact hz
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hTw : T (NormedSpace.normalize v) = z • NormedSpace.normalize v := by
    simpa only [NormedSpace.normalize, LinearMap.restrictScalars_apply, hv.apply_eq_smul,
      smul_comm (‖v‖⁻¹ : ℝ) z v] using (T.restrictScalars ℝ).map_smul ‖v‖⁻¹ v
  obtain ⟨b, hb⟩ := TauCeti.exists_orthonormalBasis_fin_apply_zero_eq
    (by rw [finrank_euclideanSpace, Fintype.card_fin]) (NormedSpace.norm_normalize hv.2)
  let U : unitaryGroup (Fin (n + 1)) 𝕜 :=
    ⟨std.toBasis.toMatrix b.toBasis, std.toMatrix_orthonormalBasis_mem_unitary b⟩
  have hstar : star U.val = b.toBasis.toMatrix std.toBasis :=
    left_inv_eq_right_inv (Unitary.coe_star_mul_self U)
      (std.toBasis.toMatrix_mul_toMatrix_flip b.toBasis)
  have hmatrix : star U.val * A * U.val = LinearMap.toMatrix b.toBasis b.toBasis T := by
    rw [hstar, ← hA]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      b.toBasis std.toBasis b.toBasis std.toBasis T
  refine ⟨U, fun i ↦ ?_⟩
  have hTb : T (b.toBasis 0) = z • b.toBasis 0 := by
    simpa only [OrthonormalBasis.coe_toBasis, hb] using hTw
  rw [hmatrix, LinearMap.toMatrix_apply, hTb, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply, eq_comm]

private theorem exists_unitary_initial_schur_block {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (d : Fin (n + 1) → 𝕜)
    (hd : A.charpoly = ∏ i, (X - C (d i))) :
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    ∃ (U : unitaryGroup (Fin (n + 1)) 𝕜) (F : Matrix (Fin 1) (Fin n) 𝕜)
      (D : Matrix (Fin n) (Fin n) 𝕜),
      (star U.val * A * U.val).submatrix e e =
        fromBlocks (diagonal fun _ : Fin 1 ↦ d 0) F 0 D ∧
      D.charpoly = ∏ i : Fin n, (X - C (d i.succ)) := by
  have hz : A.charpoly.IsRoot (d 0) := by
    simp [Polynomial.IsRoot, hd, Fin.prod_univ_succ]
  obtain ⟨U, hcol⟩ := exists_unitary_schur_first_column A hz
  let B := star U.val * A * U.val
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
  have he₀ (i : Fin 1) : e (Sum.inl i) = 0 := by
    apply Fin.ext
    simp [e, Fin.eq_zero i]
  let D := (B.submatrix e e).toBlocks₂₂
  let F := (B.submatrix e e).toBlocks₁₂
  have hB : B.submatrix e e = fromBlocks (diagonal fun _ : Fin 1 ↦ d 0) F 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [he₀, Fin.eq_zero i, Fin.eq_zero j] using hcol (0 : Fin (n + 1))
    · rfl
    · have hi : e (Sum.inr i) ≠ 0 := fun h ↦
        Sum.inr_ne_inl (e.injective (h.trans (he₀ 0).symm))
      simpa [he₀, hi] using hcol (e (Sum.inr i))
    · rfl
  refine ⟨U, F, D, hB, ?_⟩
  have hc : (B.submatrix e e).charpoly = A.charpoly := calc
    _ = (reindex e.symm e.symm B).charpoly := by simp [reindex_apply]
    _ = B.charpoly := charpoly_reindex e.symm B
    _ = A.charpoly := charpoly_unitary_conj A U
  rw [hB, charpoly_fromBlocks_zero₂₁, charpoly_diagonal, Fin.prod_univ_one, hd,
    Fin.prod_univ_succ] at hc
  exact mul_left_cancel₀ (X_sub_C_ne_zero (d 0)) hc

private theorem exists_unitary_isUpperTriangular_diag_fin {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → 𝕜)
    (hd : A.charpoly = ∏ i, (X - C (d i))) :
    ∃ U : unitaryGroup (Fin n) 𝕜,
      (star U.val * A * U.val).IsUpperTriangular ∧ (star U.val * A * U.val).diag = d := by
  induction n with
  | zero => exact ⟨1, fun i ↦ i.elim0, funext fun i ↦ i.elim0⟩
  | succ n ih =>
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    have he₀ (i : Fin 1) : e (Sum.inl i) = 0 := by
      apply Fin.ext
      simp [e, Fin.eq_zero i]
    have he₁ (i : Fin n) : e (Sum.inr i) = i.succ := by
      apply Fin.ext
      simp [e]
    obtain ⟨U, F, D, hB, hD⟩ := exists_unitary_initial_schur_block A d hd
    obtain ⟨V, hV, hdiag⟩ := ih D (d ∘ Fin.succ) hD
    let W := UnitaryGroup.prodBlockSucc 𝕜 n (1, V)
    have hW : W.val.submatrix e e =
        fromBlocks 1 0 0 V.val := by
      rw [UnitaryGroup.coe_prodBlockSucc]
      exact (reindex e e).symm_apply_apply _
    let B := star (U * W).val * A * (U * W).val
    have hC : B.submatrix e e =
        fromBlocks (diagonal fun _ : Fin 1 ↦ d 0) (F * V.val) 0 (star V.val * D * V.val) := by
      have h : B = star W.val * (star U.val * A * U.val) * W.val := by
        simp only [B, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
      rw [h, ← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e]
      rw [star_eq_conjTranspose, ← conjTranspose_submatrix, hW, hB]
      simp [fromBlocks_conjTranspose, fromBlocks_multiply, star_eq_conjTranspose]
    have hUpper : B.IsUpperTriangular := by
      intro i j hij
      refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun a h ↦ ?_) i hij
      refine Fin.cases (fun _ ↦ ?_) (fun b h ↦ ?_) j h
      · simpa [he₀, he₁] using
          congr_fun₂ hC (Sum.inr a) (Sum.inl (0 : Fin 1))
      · simpa [he₁, hV (Fin.succ_lt_succ_iff.mp h)] using
          congr_fun₂ hC (Sum.inr a) (Sum.inr b)
    have hDiag : B.diag = d := funext fun i ↦ by
      refine Fin.cases ?_ (fun a ↦ ?_) i
      · simpa [he₀] using congr_fun₂ hC (Sum.inl (0 : Fin 1)) (Sum.inl (0 : Fin 1))
      · simpa [he₁, diag_apply, Function.comp_apply] using
          (congr_fun₂ hC (Sum.inr a) (Sum.inr a)).trans (congrFun hdiag a)
    exact ⟨U * W, hUpper, hDiag⟩

/-- **Ordered Schur triangularization.** A tuple is the diagonal of an upper triangular unitary
conjugate of A exactly when it lists the characteristic roots of A with their multiplicities. -/
theorem exists_unitary_isUpperTriangular_diag_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι 𝕜) (d : ι → 𝕜) :
    (∃ U : unitaryGroup ι 𝕜,
      (star U.val * A * U.val).IsUpperTriangular ∧ (star U.val * A * U.val).diag = d) ↔
    A.charpoly = ∏ i, (X - C (d i)) := by
  constructor
  · rintro ⟨U, hU, hdiag⟩
    rw [← charpoly_unitary_conj A U, charpoly_of_isUpperTriangular _ hU]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg (fun z ↦ X - C z) (congrFun hdiag i)
  · intro hd
    let e := Fintype.orderIsoFinOfCardEq ι rfl
    have he : (A.submatrix e e).charpoly = ∏ i, (X - C ((d ∘ e) i)) := by
      calc
        _ = (reindex e.symm.toEquiv e.symm.toEquiv A).charpoly := by simp [reindex_apply]
        _ = _ := (charpoly_reindex _ A).trans (hd.trans
          (Fintype.prod_equiv e.toEquiv _ _ fun _ ↦ rfl).symm)
    obtain ⟨U, hU, hdiag⟩ := exists_unitary_isUpperTriangular_diag_fin _ _ he
    let V : unitaryGroup ι 𝕜 :=
      ⟨U.val.submatrix e.symm e.symm, submatrix_equiv_mem_unitary.mpr (SetLike.coe_mem U)⟩
    have hA : (A.submatrix e e).submatrix e.symm e.symm = A :=
      (reindex e.toEquiv e.toEquiv).apply_symm_apply A
    have hmatrix : star V.val * A * V.val =
        (star U.val * A.submatrix e e * U.val).submatrix e.symm e.symm := by
      simp only [V, star_eq_conjTranspose, conjTranspose_submatrix]
      rw [← submatrix_mul_equiv _ _ _ e.symm.toEquiv _,
        ← submatrix_mul_equiv _ _ _ e.symm.toEquiv _]
      simp only [OrderIso.coe_toEquiv, hA]
    refine ⟨V, ?_, ?_⟩
    · rw [hmatrix]
      exact hU.submatrix_of_strictMono e.symm.strictMono
    · rw [hmatrix]
      ext i
      simpa using congrFun hdiag (e.symm i)

/-- A square matrix over an `RCLike` field with split characteristic polynomial has an upper
triangular unitary conjugate. -/
theorem exists_unitary_isUpperTriangular_of_splits {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι 𝕜) (hs : A.charpoly.Splits) :
    ∃ U : unitaryGroup ι 𝕜, (star U.val * A * U.val).IsUpperTriangular := by
  have hdeg : (A.charpoly.map (algebraMap 𝕜 𝕜)).natDegree = Fintype.card ι := by
    simp
  obtain ⟨d, hd⟩ := (exists_isRootEnumeration_iff_splits hdeg).mpr (by simpa using hs)
  have hprod : A.charpoly = ∏ i, (X - C (d i)) := by
    simpa [A.charpoly_monic.leadingCoeff] using hd.eq_C_mul_prod_X_sub_C hdeg.le
  obtain ⟨U, hU, -⟩ := (exists_unitary_isUpperTriangular_diag_iff A d).mpr hprod
  exact ⟨U, hU⟩

/-- **Unitary block reduction along an invariant subspace.** If `W` is an `r`-dimensional
subspace of `EuclideanSpace 𝕜 (Fin (r + m))` invariant under `A.toEuclideanLin`, then `A` is
unitarily similar to a block upper triangular matrix whose upper-left `r × r` block has the
characteristic polynomial of the restriction of `A.toEuclideanLin` to `W`, and whose
characteristic polynomial factors as `C.charpoly * D.charpoly`. -/
theorem exists_unitary_submatrix_fromBlocks_of_le_comap {r m : ℕ}
    (A : Matrix (Fin (r + m)) (Fin (r + m)) 𝕜)
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (r + m)))}
    (hW : ∀ x ∈ W, A.toEuclideanLin x ∈ W) (hr : Module.finrank 𝕜 W = r) :
    ∃ (U : unitaryGroup (Fin (r + m)) 𝕜) (C : Matrix (Fin r) (Fin r) 𝕜)
      (F : Matrix (Fin r) (Fin m) 𝕜) (D : Matrix (Fin m) (Fin m) 𝕜),
      (star U.val * A * U.val).submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks C F 0 D ∧
      C.charpoly = (A.toEuclideanLin.restrict hW).charpoly ∧
      A.charpoly = C.charpoly * D.charpoly := by
  let std := EuclideanSpace.basisFun (Fin (r + m)) 𝕜
  let T : Module.End 𝕜 (EuclideanSpace 𝕜 (Fin (r + m))) := A.toEuclideanLin
  let eW : OrthonormalBasis (Fin r) 𝕜 W :=
    (stdOrthonormalBasis 𝕜 W).reindex (Fintype.equivFinOfCardEq (by simp [hr]))
  obtain ⟨b, hb⟩ := TauCeti.exists_orthonormalBasis_fin_apply_castLE_eq
    (by rw [finrank_euclideanSpace, Fintype.card_fin]) (Nat.le_add_right r m)
    (eW.orthonormal.comp_linearIsometry W.subtypeₗᵢ)
  let U : unitaryGroup (Fin (r + m)) 𝕜 :=
    ⟨std.toBasis.toMatrix b.toBasis, std.toMatrix_orthonormalBasis_mem_unitary b⟩
  have hstar : star U.val = b.toBasis.toMatrix std.toBasis :=
    left_inv_eq_right_inv (Unitary.coe_star_mul_self U)
      (std.toBasis.toMatrix_mul_toMatrix_flip b.toBasis)
  have hA : LinearMap.toMatrix std.toBasis std.toBasis T = A := by
    dsimp only [T, std]; rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hmatrix : star U.val * A * U.val = LinearMap.toMatrix b.toBasis b.toBasis T := by
    rw [hstar, ← hA]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      b.toBasis std.toBasis b.toBasis std.toBasis T
  let C := LinearMap.toMatrix eW.toBasis eW.toBasis (T.restrict hW)
  let B := (star U.val * A * U.val).submatrix finSumFinEquiv finSumFinEquiv
  have hcol (j : Fin r) : b.repr (T (b (Fin.castAdd m j))) =
      ∑ k : Fin r, C k j • EuclideanSpace.single (Fin.castAdd m k) 1 := by
    have hb' (i : Fin r) : b (Fin.castAdd m i) = (eW i : EuclideanSpace 𝕜 (Fin (r + m))) := hb i
    have hTinl : T (b (Fin.castAdd m j)) = ∑ k : Fin r, C k j • b (Fin.castAdd m k) := by
      simpa [C, LinearMap.toMatrix_apply, ← hb'] using
        congrArg W.subtype (eW.toBasis.sum_repr ((T.restrict hW) (eW j))).symm
    rw [hTinl, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, b.repr_self]
  have hB : B = fromBlocks C B.toBlocks₁₂ 0 B.toBlocks₂₂ := by
    ext u v
    rcases v with j | j
    · simp only [B, submatrix_apply, hmatrix, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
        finSumFinEquiv_apply_left, hcol j]
      rcases u with i | i
      · simp [Pi.single_apply]
      · have hne (x : Fin r) : Fin.castAdd m x ≠ Fin.natAdd r i := fun h ↦ by
          have hval : (Fin.castAdd m x : ℕ) = (Fin.natAdd r i : ℕ) := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
        simp [hne]
    · rcases u with i | i <;> simp [toBlocks₁₂, toBlocks₂₂]
  refine ⟨U, C, B.toBlocks₁₂, B.toBlocks₂₂, hB, LinearMap.charpoly_toMatrix _ eW.toBasis, ?_⟩
  rw [← (charpoly_reindex finSumFinEquiv.symm (star U.val * A * U.val)).trans
    (charpoly_unitary_conj A U), reindex_apply]
  exact (congrArg charpoly hB).trans (charpoly_fromBlocks_zero₂₁ _ _ _)

end Ordered

/-- **Schur triangularization.** Every complex square matrix has an upper triangular unitary
conjugate. -/
theorem exists_unitary_isUpperTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) : ∃ U : unitaryGroup ι ℂ, (star U.val * A * U.val).IsUpperTriangular :=
  A.exists_unitary_isUpperTriangular_of_splits (IsAlgClosed.splits A.charpoly)

/-- Every representative of the same diagonal torus coset as a unitary triangularizer also
triangularizes the matrix and gives the same ordered diagonal, even with repeated roots. -/
theorem isUpperTriangular_diag_of_inv_mul_mem_unitaryTorus {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LT ι] (A : Matrix ι ι ℂ) {U V : unitaryGroup ι ℂ}
    (hU : (star U.val * A * U.val).IsUpperTriangular) (hV : U⁻¹ * V ∈ TauCeti.unitaryTorus ι) :
    (star V.val * A * V.val).IsUpperTriangular ∧
      (star V.val * A * V.val).diag = (star U.val * A * U.val).diag := by
  obtain ⟨z, hz⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp hV
  have hVeq : V = U * TauCeti.unitaryTorusHom ι z := by
    rw [hz]
    simp
  have hconj : star V.val * A * V.val =
      diagonal (star fun i ↦ (z i : ℂ)) * (star U.val * A * U.val) *
        diagonal (fun i ↦ (z i : ℂ)) := by
    rw [hVeq]
    simp only [Submonoid.coe_mul, star_mul, TauCeti.coe_unitaryTorusHom, Matrix.mul_assoc]
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
  rw [hconj]
  refine ⟨fun i j hji ↦ ?_, funext fun i ↦ ?_⟩
  · simp [hU hji]
  · simp only [diag_apply, mul_diagonal, diagonal_mul, Pi.star_apply, mul_right_comm _ _ (z i : ℂ),
      Complex.star_def, Circle.conj_coe_mul_self, one_mul]

/-- Two unitary triangularizations with the same distinct diagonal entries in the same order
differ by a diagonal unitary change of basis. -/
theorem inv_mul_mem_unitaryTorus_of_isUpperTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) {U V : unitaryGroup ι ℂ}
    (hU : (star U.val * A * U.val).IsUpperTriangular)
    (hV : (star V.val * A * V.val).IsUpperTriangular)
    (hdiag : (star U.val * A * U.val).diag = (star V.val * A * V.val).diag)
    (hinj : Function.Injective (star U.val * A * U.val).diag) :
    U⁻¹ * V ∈ TauCeti.unitaryTorus ι := by
  let P := U⁻¹ * V
  have hP : P.val = star U.val * V.val := by
    simp only [P, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  have hintertwine : (star U.val * A * U.val) * P.val = P.val * (star V.val * A * V.val) := by
    calc
      _ = star U.val * A * V.val := by
        simp only [hP, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U.val (star U.val), mem_unitaryGroup_iff.mp U.property,
          Matrix.one_mul]
      _ = _ := by
        simp only [hP, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V.val (star V.val), mem_unitaryGroup_iff.mp V.property,
          Matrix.one_mul]
  have htri := hU.isUpperTriangular_of_mul_eq_mul hV hintertwine fun {i j} hji ↦ by
    rw [← diag_apply (star U.val * A * U.val), ← diag_apply (star V.val * A * V.val), ← hdiag]
    exact hinj.ne hji.ne'
  rw [← TauCeti.comap_toUnits_upperTriangularGroup_eq_unitaryTorus]
  simpa only [Subgroup.mem_comap, TauCeti.UpperTriangularGroup.mem_iff, Unitary.val_toUnits_apply]
    using htri

/-- When the characteristic roots are listed in a fixed order and are distinct, there is a
unique coset of unitary matrices, modulo right multiplication by the diagonal torus, admitting
an upper triangular conjugate with the prescribed diagonal. -/
theorem existsUnique_schurFlag {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (d : ι → ℂ) (hd : A.charpoly = ∏ i, (X - C (d i)))
    (hinj : Function.Injective d) :
    ∃! q : unitaryGroup ι ℂ ⧸ TauCeti.unitaryTorus ι,
      ∃ U : unitaryGroup ι ℂ, QuotientGroup.mk U = q ∧
        (star U.val * A * U.val).IsUpperTriangular ∧ (star U.val * A * U.val).diag = d := by
  obtain ⟨U, hU, hdU⟩ := (exists_unitary_isUpperTriangular_diag_iff A d).mpr hd
  refine ⟨QuotientGroup.mk U, ⟨U, rfl, hU, hdU⟩, ?_⟩
  rintro q ⟨V, rfl, hV, hdV⟩
  have h := A.inv_mul_mem_unitaryTorus_of_isUpperTriangular hU hV (hdU.trans hdV.symm)
    (hdU.symm ▸ hinj)
  exact (QuotientGroup.eq.mpr h).symm

end Matrix

namespace LinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι] [LinearOrder ι]

/-- **Schur triangularization of an operator.** A tuple `d` is the diagonal of an upper
triangular matrix of `T` in some orthonormal basis exactly when the characteristic polynomial of
`T` is `∏ i, (X - C (d i))`, that is, when it splits over `𝕜` and `d` lists its roots with their
multiplicities. -/
theorem exists_orthonormalBasis_isUpperTriangular_diag_iff (T : E →ₗ[𝕜] E) (d : ι → 𝕜) :
    (∃ e : OrthonormalBasis ι 𝕜 E, (toMatrix e.toBasis e.toBasis T).IsUpperTriangular ∧
      (toMatrix e.toBasis e.toBasis T).diag = d) ↔
    T.charpoly = ∏ i, (X - C (d i)) := by
  constructor
  · rintro ⟨e, he, hdiag⟩
    rw [← charpoly_toMatrix T e.toBasis, Matrix.charpoly_of_isUpperTriangular _ he]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← congrFun hdiag i, Matrix.diag_apply]
  · intro hd
    have hcard : Fintype.card ι = Module.finrank 𝕜 E := by
      rw [← T.charpoly_natDegree, hd, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ]
    let b : OrthonormalBasis ι 𝕜 E :=
      (stdOrthonormalBasis 𝕜 E).reindex (Fintype.equivFinOfCardEq hcard).symm
    obtain ⟨U, hU, hdU⟩ := (Matrix.exists_unitary_isUpperTriangular_diag_iff
      (toMatrix b.toBasis b.toBasis T) d).mpr (by rwa [charpoly_toMatrix])
    -- The orthonormal basis whose coordinate columns in `b` are the columns of `U`.
    let e : OrthonormalBasis ι 𝕜 E := (EuclideanSpace.basisFun ι 𝕜).map
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv U).trans b.repr.symm)
    have hbe : b.toBasis.toMatrix e.toBasis = U.val := by
      ext i j
      simp [e, Module.Basis.toMatrix_apply]
    have heb : e.toBasis.toMatrix b.toBasis = star U.val := by
      rw [← hbe]
      simpa [Matrix.star_eq_conjTranspose] using toMatrix_adjoint e b LinearMap.id
    have hmatrix : toMatrix e.toBasis e.toBasis T =
        star U.val * toMatrix b.toBasis b.toBasis T * U.val := by
      rw [← heb, ← hbe, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    exact ⟨e, hmatrix ▸ hU, hmatrix ▸ hdU⟩

/-- **Schur triangularization of a complex operator.** For every enumeration `α` of the
characteristic roots of `T`, with their multiplicities, the matrix of `T` in some orthonormal
basis is upper triangular with diagonal `α`. -/
theorem exists_orthonormalBasis_isUpperTriangular_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) {α : ι → ℂ}
    (hα : Multiset.map α Finset.univ.val = T.charpoly.roots) :
    ∃ e : OrthonormalBasis ι ℂ E, (toMatrix e.toBasis e.toBasis T).IsUpperTriangular ∧
      (toMatrix e.toBasis e.toBasis T).diag = α := by
  refine (T.exists_orthonormalBasis_isUpperTriangular_diag_iff α).mpr <|
    eq_prod_X_sub_C_of_monic_of_roots_eq T.charpoly_monic ?_ hα.symm
  rw [← IsAlgClosed.card_roots_eq_natDegree, ← hα, Multiset.card_map, Finset.card_val]

end LinearMap
