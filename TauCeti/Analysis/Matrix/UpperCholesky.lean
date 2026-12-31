/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Coefficients
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.LowerGram
import TauCeti.Analysis.Matrix.Triangular

/-!
# The upper triangular Cholesky factor and its smoothness

A positive definite matrix `S` over `𝕜 = ℝ` or `ℂ` is `Bᴴ * B` for exactly one upper triangular
matrix `B` with positive diagonal. This file names that factor, `Matrix.upperCholesky S`, and proves
that it depends smoothly on `S`.

The factor carries out Gram–Schmidt orthonormalization at the level of Gram matrices: if `S` is the
Gram matrix of a linearly independent family `f`, then the entry `(j, i)` of the factor is the
component `⟪u j, f i⟫` of `f i` along the `j`th vector of the orthonormalized family `u`
(`Matrix.upperCholesky_gram_apply`). So the smoothness of the factor says that Gram–Schmidt depends
smoothly on the Hermitian form, with the vectors held fixed.

The proof of smoothness applies the inverse function theorem to the triangular Gram map
`TauCeti.SelfAdjointMatrix.lowerGram`, whose derivative has positive determinant. That map is
defined for matrices indexed by `Fin m`; the order isomorphism with `Fin m` gives the result for
every finite linear order.

## Main definitions

* `Matrix.upperCholesky S`: the upper triangular factor `B` with positive diagonal of a positive
  definite matrix `S = Bᴴ * B`.

## Main results

* `Matrix.PosDef.conjTranspose_upperCholesky_mul_self`, `Matrix.isUpperTriangular_upperCholesky`,
  `Matrix.PosDef.upperCholesky_apply_self_pos`: the defining properties of the factor.
* `Matrix.IsUpperTriangular.eq_upperCholesky`: these properties determine the factor.
* `Matrix.upperCholesky_gram_apply`: the factor of a Gram matrix is given by Gram–Schmidt.
* `Matrix.upperCholesky_submatrix_orderIso`: the factor is compatible with relabelling the indices
  by an order isomorphism.
* `Matrix.upperCholesky_coe_posDefMatrix`: over `ℝ` it is the transpose of `TauCeti.cholesky`.
* `Matrix.PosDef.contDiffAt_upperCholesky_apply`: the factor of a `C^r` family of Hermitian matrices
  is `C^r` at the parameters where the matrix is positive definite.
* `Matrix.PosDef.hasFDerivAt_upperCholesky_apply_zero`: if the derivative of such a family vanishes
  at a parameter, then so does that of the factor.
-/

public section

noncomputable section

open Filter Matrix
open scoped ComplexOrder ContDiff InnerProductSpace Topology

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

section Algebra

variable {n : Type*} [Fintype n] [LinearOrder n] [LocallyFiniteOrderBot n] {S B : Matrix n n 𝕜}

open Classical in
/-- The **upper triangular Cholesky factor** of a positive definite matrix `S` over `ℝ` or `ℂ`: the
upper triangular matrix `B` with positive diagonal and `Bᴴ * B = S`. It is `0` if `S` is not
positive definite. -/
def upperCholesky (S : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  if hS : S.PosDef then hS.exists_isUpperTriangular_conjTranspose_mul_self_eq.choose else 0

private theorem PosDef.upperCholesky_spec (hS : S.PosDef) :
    S.upperCholesky.IsUpperTriangular ∧ (∀ i, 0 < S.upperCholesky i i) ∧
      S.upperCholeskyᴴ * S.upperCholesky = S := by
  rw [upperCholesky, dite_eq_left hS]
  exact hS.exists_isUpperTriangular_conjTranspose_mul_self_eq.choose_spec

/-- The Cholesky factor of a matrix that is not positive definite is `0` by convention. -/
theorem upperCholesky_of_not_posDef (hS : ¬S.PosDef) : S.upperCholesky = 0 :=
  dite_eq_right hS

/-- The Cholesky factor `B` of a positive definite matrix `S` satisfies `Bᴴ * B = S`. -/
@[simp]
theorem PosDef.conjTranspose_upperCholesky_mul_self (hS : S.PosDef) :
    S.upperCholeskyᴴ * S.upperCholesky = S :=
  hS.upperCholesky_spec.2.2

/-- The diagonal of the Cholesky factor of a positive definite matrix is positive. -/
theorem PosDef.upperCholesky_apply_self_pos (hS : S.PosDef) (i : n) : 0 < S.upperCholesky i i :=
  hS.upperCholesky_spec.2.1 i

/-- The Cholesky factor is upper triangular. -/
theorem isUpperTriangular_upperCholesky (S : Matrix n n 𝕜) : S.upperCholesky.IsUpperTriangular := by
  by_cases hS : S.PosDef
  · exact hS.upperCholesky_spec.1
  · rw [upperCholesky_of_not_posDef hS]
    exact BlockTriangular.zero

/-- **Uniqueness of the Cholesky factor**: an upper triangular matrix `B` with positive diagonal is
the Cholesky factor of `Bᴴ * B`. -/
theorem IsUpperTriangular.eq_upperCholesky (hB : B.IsUpperTriangular) (hpos : ∀ i, 0 < B i i)
    (h : Bᴴ * B = S) : B = S.upperCholesky := by
  have hS : S.PosDef := h ▸ PosDef.conjTranspose_mul_self B (mulVec_injective_iff_isUnit.2 (by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hB.det_ne_zero_iff]
    exact fun i ↦ (hpos i).ne'))
  exact hB.eq_of_conjTranspose_mul_self_eq S.isUpperTriangular_upperCholesky hpos
    hS.upperCholesky_apply_self_pos (h.trans hS.conjTranspose_upperCholesky_mul_self.symm)

/-- The Cholesky factor of the identity matrix is the identity matrix. -/
@[simp]
theorem upperCholesky_one : (1 : Matrix n n 𝕜).upperCholesky = 1 :=
  (IsUpperTriangular.eq_upperCholesky blockTriangular_one (fun i ↦ by simp) (by simp)).symm

/-- **The Cholesky factor of a Gram matrix is given by Gram–Schmidt**: for a linearly independent
family `f`, its entry `(j, i)` is the component of `f i` along the `j`th vector of the
orthonormalized family. -/
theorem upperCholesky_gram_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {f : n → E} (hf : LinearIndependent 𝕜 f) (j i : n) :
    (gram 𝕜 f).upperCholesky j i = ⟪InnerProductSpace.gramSchmidtNormed 𝕜 f j, f i⟫_𝕜 := by
  open InnerProductSpace in
  have hne (j : n) : (‖gramSchmidt 𝕜 f j‖ : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero j hf))
  let D : Matrix n n 𝕜 := diagonal fun i ↦ (‖gramSchmidt 𝕜 f i‖ : 𝕜)
  have hG := isUpperUnitriangular_gramSchmidtCoeffs hf
  have hentry (j i : n) : (D * gramSchmidtCoeffs (𝕜 := 𝕜) f) j i =
      ‖gramSchmidt 𝕜 f j‖ * gramSchmidtCoeffs (𝕜 := 𝕜) f j i := diagonal_mul _ _ _ _
  have hD : Dᴴ * D = diagonal fun i ↦ (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2 := by
    simp [D, diagonal_conjTranspose, Pi.star_def, sq]
  have hB : D * gramSchmidtCoeffs (𝕜 := 𝕜) f = (gram 𝕜 f).upperCholesky := by
    refine IsUpperTriangular.eq_upperCholesky
      ((blockTriangular_diagonal _).mul (isUpperTriangular_gramSchmidtCoeffs f)) (fun i ↦ ?_) ?_
    · rw [hentry, ((isUpperUnitriangular_def _).1 hG).2 i, mul_one, RCLike.ofReal_pos]
      exact norm_pos_iff.2 (gramSchmidt_ne_zero i hf)
    · rw [gram_eq_conjTranspose_gramSchmidtCoeffs_mul, ← hD, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  rw [← hB, hentry, gramSchmidtCoeffs_apply, gramSchmidtNormed, inner_smul_left, map_inv₀,
    RCLike.conj_ofReal]
  have := hne j
  field_simp

/-- The Cholesky factor is compatible with relabelling the indices by an order isomorphism. -/
@[simp]
theorem upperCholesky_submatrix_orderIso {m : Type*} [Fintype m] [LinearOrder m]
    [LocallyFiniteOrderBot m] (S : Matrix n n 𝕜) (e : m ≃o n) :
    (S.submatrix e e).upperCholesky = S.upperCholesky.submatrix e e := by
  by_cases hS : S.PosDef
  · have hU : (S.upperCholesky.submatrix e e).IsUpperTriangular :=
      fun i j hij ↦ S.isUpperTriangular_upperCholesky (e.lt_iff_lt.2 hij)
    refine (hU.eq_upperCholesky (fun i ↦ hS.upperCholesky_apply_self_pos (e i)) ?_).symm
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ e.bijective,
      hS.conjTranspose_upperCholesky_mul_self]
  · rw [upperCholesky_of_not_posDef hS, upperCholesky_of_not_posDef fun h ↦ hS ?_]
    · rfl
    · have h' := h.submatrix e.symm.injective
      have he : e ∘ e.symm = id := funext e.apply_symm_apply
      rwa [submatrix_submatrix, he, submatrix_id_id] at h'

open TauCeti in
/-- For real symmetric matrices, the upper triangular factor is the transpose of the lower
triangular Cholesky factor `TauCeti.cholesky`. -/
theorem upperCholesky_coe_posDefMatrix {p : ℕ} (A : PosDefMatrix p) :
    (A.val : Matrix (Fin p) (Fin p) ℝ).upperCholesky = (cholesky A).valᵀ := by
  have key (L : Matrix (Fin p) (Fin p) ℝ) (hL : L.IsLowerTriangular) (hpos : ∀ i, 0 < L i i)
      {S : Matrix (Fin p) (Fin p) ℝ} (h : L * Lᵀ = S) : S.upperCholesky = Lᵀ := by
    have hU : Lᵀ.IsUpperTriangular := hL.transpose
    have hS : Lᵀᴴ * Lᵀ = S := by rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    exact (hU.eq_upperCholesky hpos hS).symm
  exact key _ (cholesky A).property.1 (cholesky A).property.2 (cholesky_mul_transpose A)

end Algebra

section Smooth

variable {m : ℕ}

open TauCeti TauCeti.SelfAdjointMatrix in
/-- Near a positive definite matrix the Cholesky factor of Hermitian matrices, indexed by `Fin m`,
is the restriction of an analytic map on all matrices. -/
private theorem PosDef.exists_contDiffAt_upperCholesky_eq_fin {S : Matrix (Fin m) (Fin m) 𝕜}
    (hS : S.PosDef) :
    ∃ Φ : (Fin m → Fin m → 𝕜) → Fin m → Fin m → 𝕜, ContDiffAt ℝ ω Φ (of.symm S) ∧
      ∀ᶠ T in 𝓝 (of.symm S), (of T).IsHermitian → (of T).upperCholesky = of (Φ T) := by
  -- The projection onto the self-adjoint matrices, and the conjugate transpose of the lower part.
  let P : (Fin m → Fin m → 𝕜) →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
    LinearMap.toContinuousLinearMap
      (selfAdjointPart ℝ ∘ₗ (ofLinearEquiv ℝ : (Fin m → Fin m → 𝕜) ≃ₗ[ℝ] _).toLinearMap)
  have hP {T : Fin m → Fin m → 𝕜} (hT : (of T).IsHermitian) :
      (P T : Matrix (Fin m) (Fin m) 𝕜) = of T :=
    hT.isSelfAdjoint.coe_selfAdjointPart_apply ℝ
  let U : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) →L[ℝ] Fin m → Fin m → 𝕜 :=
    LinearMap.toContinuousLinearMap
      { toFun A := of.symm (lowerPart A)ᴴ
        map_add' A B := by simp [conjTranspose_add]
        map_smul' c A := by simp [conjTranspose_smul] }
  -- The inverse function theorem for the Gram map at the code `A` of `S`.
  obtain ⟨A, ⟨hA, hAS⟩, -⟩ := existsUnique_lowerGram (X := P S) (by rwa [hP hS.isHermitian])
  let L := (lowerGramPolar A).toContinuousLinearEquivOfDetNeZero (by
    rw [det_lowerGramPolar]; exact (lowerJacobian_pos hA).ne')
  have hsmooth : ContDiff ℝ ω (lowerGram (𝕜 := 𝕜) (m := m)) := by
    have h : lowerGram (𝕜 := 𝕜) (m := m) = fun A ↦ (2⁻¹ : ℝ) • lowerGramPolar A A :=
      funext fun B ↦ by rw [lowerGramPolar_self, inv_smul_smul₀ two_ne_zero]
    rw [h]
    exact ((lowerGramPolar (𝕜 := 𝕜) (m := m)).contDiff.clm_apply contDiff_id).const_smul (2⁻¹ : ℝ)
  have hL : HasFDerivAt lowerGram (L : _ →L[ℝ] _) A := hasFDerivAt_lowerGram A
  let G := hsmooth.contDiffAt.localInverse hL (by simp)
  have hGA : G (P S) = A := hAS ▸ hsmooth.contDiffAt.localInverse_apply_image hL (by simp)
  have hG : ContDiffAt ℝ ω G (P S) := hAS ▸ hsmooth.contDiffAt.to_localInverse hL (by simp)
  have hGP : ContDiffAt ℝ ω (fun T ↦ G (P T)) (of.symm S) :=
    ContDiffAt.comp (of.symm S) hG P.contDiff.contDiffAt
  refine ⟨fun T ↦ U (G (P T)), U.contDiff.contDiffAt.comp _ hGP, ?_⟩
  have hinv : ∀ᶠ X in 𝓝 (P S), lowerGram (G X) = X := hAS ▸
    (hsmooth.contDiffAt.hasStrictFDerivAt hL (by simp)).eventually_right_inverse
  have hchart : ∀ᶠ X in 𝓝 (P S), G X ∈ lowerChart 𝕜 m :=
    hG.continuousAt.eventually_mem ((isOpen_lowerChart 𝕜 m).mem_nhds (hGA.symm ▸ hA))
  filter_upwards [P.continuous.continuousAt.eventually (hinv.and hchart)] with T hT hTH
  refine (IsUpperTriangular.eq_upperCholesky
    (isLowerTriangular_lowerPart _).conjTranspose_of_toDual (fun i ↦ ?_) ?_).symm
  · have hpos := mem_lowerChart_iff_lowerPart.1 hT.2 i
    rwa [conjTranspose_apply, (IsSelfAdjoint.of_nonneg hpos.le).star_eq]
  · rw [conjTranspose_conjTranspose, ← coe_lowerGram, hT.1, hP hTH]

variable {n : Type*} [Fintype n] [LinearOrder n] [LocallyFiniteOrderBot n]

/-- Near a positive definite matrix the Cholesky factor of Hermitian matrices, indexed by any finite
linear order, is the restriction of an analytic map on all matrices. -/
private theorem PosDef.exists_contDiffAt_upperCholesky_eq {S : Matrix n n 𝕜} (hS : S.PosDef) :
    ∃ Φ : (n → n → 𝕜) → n → n → 𝕜, ContDiffAt ℝ ω Φ (of.symm S) ∧
      ∀ᶠ T in 𝓝 (of.symm S), (of T).IsHermitian → (of T).upperCholesky = of (Φ T) := by
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  obtain ⟨Φ, hΦ, h⟩ := (hS.submatrix e.injective).exists_contDiffAt_upperCholesky_eq_fin
  have hR : ContDiff ℝ ω fun (T : n → n → 𝕜) i j ↦ T (e i) (e j) :=
    contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦
      contDiff_pi.1 (contDiff_pi.1 contDiff_id (e i)) (e j)
  refine ⟨fun T i j ↦ Φ (fun i j ↦ T (e i) (e j)) (e.symm i) (e.symm j),
    contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦ contDiffAt_pi.1 (contDiffAt_pi.1
      (hΦ.comp (of.symm S) hR.contDiffAt) (e.symm i)) (e.symm j), ?_⟩
  filter_upwards [hR.continuous.continuousAt.eventually h] with T hT hTH
  have key := (upperCholesky_submatrix_orderIso (of T) e).symm.trans (hT (hTH.submatrix e))
  ext i j
  simpa using congrFun₂ key (e.symm i) (e.symm j)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → Matrix n n 𝕜} {x : X}

/-- **The Cholesky factor depends smoothly on the matrix.** If the entries of a family `f` of
Hermitian matrices are `C^r` at a parameter where `f` is positive definite, then so are the entries
of the Cholesky factor. -/
theorem PosDef.contDiffAt_upperCholesky_apply {r : ℕ∞ω} (hx : (f x).PosDef)
    (hH : ∀ᶠ y in 𝓝 x, (f y).IsHermitian) (hf : ∀ i j, ContDiffAt ℝ r (fun y ↦ f y i j) x)
    (i j : n) : ContDiffAt ℝ r (fun y ↦ (f y).upperCholesky i j) x := by
  obtain ⟨Φ, hΦ, h⟩ := hx.exists_contDiffAt_upperCholesky_eq
  have hf' : ContDiffAt ℝ r (fun y ↦ of.symm (f y)) x :=
    contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 (hf i)
  refine (contDiffAt_pi.1 (contDiffAt_pi.1 ((hΦ.of_le le_top).comp x hf') i) j)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hH, hf'.continuousAt.eventually h] with y hy hy'
  exact congrFun₂ (hy' hy) i j

/-- If the entries of a family `f` of Hermitian matrices have vanishing derivative at a parameter
where `f` is positive definite, then so do the entries of the Cholesky factor. -/
theorem PosDef.hasFDerivAt_upperCholesky_apply_zero (hx : (f x).PosDef)
    (hH : ∀ᶠ y in 𝓝 x, (f y).IsHermitian)
    (hf : ∀ i j, HasFDerivAt (𝕜 := ℝ) (fun y ↦ f y i j) 0 x) (i j : n) :
    HasFDerivAt (𝕜 := ℝ) (fun y ↦ (f y).upperCholesky i j) 0 x := by
  obtain ⟨Φ, hΦ, h⟩ := hx.exists_contDiffAt_upperCholesky_eq
  have hf' : HasFDerivAt (𝕜 := ℝ) (fun y ↦ of.symm (f y)) 0 x :=
    hasFDerivAt_pi'.2 fun i ↦ hasFDerivAt_pi'.2 (hf i)
  have hcomp := (hΦ.differentiableAt (by simp)).hasFDerivAt.comp x hf'
  rw [ContinuousLinearMap.comp_zero] at hcomp
  refine (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hcomp i) j).congr_of_eventuallyEq ?_
  filter_upwards [hH, hf'.continuousAt.eventually h] with y hy hy'
  exact congrFun₂ (hy' hy) i j

end Smooth

end Matrix
