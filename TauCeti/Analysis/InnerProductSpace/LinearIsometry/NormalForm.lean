/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.NormalForm

/-!
# The real normal form of an orthogonal transformation

Every orthogonal transformation `U` of a finite-dimensional real inner product space `E` is, in a
suitable orthonormal basis, block diagonal with `1 × 1` blocks `±1` and `2 × 2` rotation blocks
`!![cos θ, -sin θ; sin θ, cos θ]` with `0 < θ < π`: the space splits orthogonally into lines that
`U` fixes or reverses and planes that `U` rotates. Equivalently, every real orthogonal matrix is
conjugate, by an orthogonal matrix, to such a block matrix,
`TauCeti.orthogonalBlockMatrix ε θ`. Over `ℂ` the rotation by `θ` has the eigenvalues
`e^(±iθ)`, so the angles record the nonreal eigenvalues of `U` in conjugate pairs and the signs
`ε` its real eigenvalues.

This is the conjugacy statement behind the detection of representations of the orthogonal group
`O(n)` by its block subgroups `O(1)^a × SO(2)^b`: every element of `O(n)` is conjugate into one
of them.

The proof reduces to the real normal form of commuting skew-symmetric maps,
`TauCeti.exists_orthonormal_apply_eq_smul_of_skew`. Write `U†` for the adjoint, so that
`U† U = U U† = 1`. The maps `A = U - U†` and `A ∘ S`, with `S = U + U†`, are skew-symmetric and
commute, and their common kernel is `ker A`. On each plane `span(q, p)` of their normal form, `A`
acts as a nonzero multiple of the quarter turn and `S` as a scalar, so `U = (S + A) / 2` acts as a
rotation. On `ker A` the map `U` agrees with `U†`, so it is a self-adjoint isometry, and its
eigenvalues are `±1`.

## Main definitions

* `TauCeti.orthogonalBlockMatrix ε θ`: the block matrix with diagonal entries `ε j` and
  `2 × 2` rotation blocks by the angles `θ k`.

## Main results

* `LinearIsometry.exists_orthonormalBasis_apply_eq_cos_smul_add_sin_smul`: the normal form of an
  orthogonal transformation, stated on an orthonormal basis.
* `LinearIsometry.exists_orthonormalBasis_toMatrix_eq_orthogonalBlockMatrix`: the same, as the
  matrix of the transformation in that basis.
* `Matrix.exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_orthogonalBlockMatrix`: every
  real orthogonal matrix is orthogonally conjugate to an `orthogonalBlockMatrix`.
* `TauCeti.orthogonalBlockMatrix_mem_orthogonalGroup_iff`,
  `TauCeti.det_orthogonalBlockMatrix`: the block matrix is orthogonal exactly when every `ε j` is
  `±1`, and its determinant is `∏ j, ε j`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Section 2.5 (real normal matrices and their block-diagonal normal form).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. **87** (1968),
  484–530, §4.
-/

public section

open Module Real Matrix
open scoped InnerProductSpace

namespace TauCeti

section BlockMatrix

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The real normal form of an orthogonal matrix: the block matrix with the diagonal entries
`ε j` on the first summand of the index, and, for each `k`, the rotation block
`!![cos (θ k), -sin (θ k); sin (θ k), cos (θ k)]` on the coordinates `(0, k)` and `(1, k)`. -/
noncomputable def orthogonalBlockMatrix (ε : ι → ℝ) (θ : κ → ℝ) :
    Matrix (ι ⊕ Fin 2 × κ) (ι ⊕ Fin 2 × κ) ℝ :=
  fromBlocks (diagonal ε) 0 0
    (blockDiagonal fun k ↦ !![cos (θ k), -sin (θ k); sin (θ k), cos (θ k)])

variable (ε : ι → ℝ) (θ : κ → ℝ)

@[simp]
theorem orthogonalBlockMatrix_apply_inl_inl (i j : ι) :
    orthogonalBlockMatrix ε θ (.inl i) (.inl j) = diagonal ε i j :=
  (rfl)

@[simp]
theorem orthogonalBlockMatrix_apply_inl_inr (i : ι) (k : Fin 2 × κ) :
    orthogonalBlockMatrix ε θ (.inl i) (.inr k) = 0 :=
  (rfl)

@[simp]
theorem orthogonalBlockMatrix_apply_inr_inl (k : Fin 2 × κ) (j : ι) :
    orthogonalBlockMatrix ε θ (.inr k) (.inl j) = 0 :=
  (rfl)

@[simp]
theorem orthogonalBlockMatrix_apply_inr_inr (k l : Fin 2 × κ) :
    orthogonalBlockMatrix ε θ (.inr k) (.inr l) =
      blockDiagonal (fun k ↦ !![cos (θ k), -sin (θ k); sin (θ k), cos (θ k)]) k l :=
  (rfl)

/-- A rotation matrix is orthogonal. -/
private theorem rotation_transpose_mul_self (t : ℝ) :
    (!![cos t, -sin t; sin t, cos t])ᵀ * !![cos t, -sin t; sin t, cos t] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [sin_sq_add_cos_sq t]

/-- The Gram matrix of the columns of `orthogonalBlockMatrix ε θ`: the rotation blocks are
orthogonal, so only the squares of the diagonal entries `ε j` remain. -/
theorem orthogonalBlockMatrix_transpose_mul_self [Fintype ι] [Fintype κ] :
    (orthogonalBlockMatrix ε θ)ᵀ * orthogonalBlockMatrix ε θ =
      fromBlocks (diagonal fun j ↦ ε j * ε j) 0 0 1 := by
  simp only [orthogonalBlockMatrix, fromBlocks_transpose, fromBlocks_multiply, diagonal_transpose,
    diagonal_mul_diagonal, blockDiagonal_transpose, ← blockDiagonal_mul,
    rotation_transpose_mul_self, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add]
  exact congrArg (fromBlocks _ 0 0) blockDiagonal_one

/-- The block matrix `orthogonalBlockMatrix ε θ` is orthogonal exactly when every diagonal entry
`ε j` is `1` or `-1`. -/
theorem orthogonalBlockMatrix_mem_orthogonalGroup_iff [Fintype ι] [Fintype κ] :
    orthogonalBlockMatrix ε θ ∈ orthogonalGroup (ι ⊕ Fin 2 × κ) ℝ ↔ ∀ j, ε j = 1 ∨ ε j = -1 := by
  rw [mem_orthogonalGroup_iff', orthogonalBlockMatrix_transpose_mul_self, ← fromBlocks_one,
    fromBlocks_inj]
  simp only [and_true, ← diagonal_one, diagonal_eq_diagonal_iff, ← mul_self_eq_one_iff]

/-- The determinant of `orthogonalBlockMatrix ε θ` is the product of its diagonal entries `ε j`:
every rotation block has determinant `1`. -/
theorem det_orthogonalBlockMatrix [Fintype ι] [Fintype κ] :
    (orthogonalBlockMatrix ε θ).det = ∏ j, ε j := by
  simp [orthogonalBlockMatrix, det_fromBlocks_zero₂₁, det_blockDiagonal, det_fin_two_of,
    ← sq, cos_sq_add_sin_sq]

end BlockMatrix

end TauCeti

namespace LinearIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (U : E →ₗᵢ[ℝ] E)

/-- In finite dimension the adjoint of a linear isometry `U` is its inverse
(`LinearIsometryEquiv.adjoint_toLinearMap_eq_symm`). -/
private theorem adjoint_toLinearMap_eq :
    LinearMap.adjoint U.toLinearMap = (U.toLinearIsometryEquiv rfl).symm.toLinearMap := by
  rw [← LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  refine congrArg LinearMap.adjoint (LinearMap.ext fun x ↦ ?_)
  simp

private theorem adjoint_apply_apply (x : E) : LinearMap.adjoint U.toLinearMap (U x) = x := by
  simpa [adjoint_toLinearMap_eq] using (U.toLinearIsometryEquiv rfl).symm_apply_apply x

private theorem apply_adjoint_apply (x : E) : U (LinearMap.adjoint U.toLinearMap x) = x := by
  simp only [adjoint_toLinearMap_eq, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv]
  nth_rw 1 [← U.coe_toLinearIsometryEquiv rfl]
  exact (U.toLinearIsometryEquiv rfl).apply_symm_apply x

omit [FiniteDimensional ℝ E] in
/-- If an orthogonal transformation `U` acts on an orthonormal pair `q, p` by
`U q = c q + d p` and `U p = -d q + c p` with `d ≠ 0`, it is a rotation of the plane
`span(q, p)` by an angle in `(0, π)`, after possibly replacing `p` by `-p`. -/
private theorem exists_rotation_of_apply_eq {q p : E} {c d : ℝ} (hq : ‖q‖ = 1) (hp : ‖p‖ = 1)
    (hqp : ⟪q, p⟫_ℝ = 0) (hd : d ≠ 0) (h₁ : U q = c • q + d • p) (h₂ : U p = -d • q + c • p) :
    ∃ θ ∈ Set.Ioo 0 π, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      U q = cos θ • q + sin θ • σ • p ∧ U (σ • p) = -sin θ • q + cos θ • σ • p := by
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    have h := U.inner_map_map q q
    rw [h₁] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, norm_eq_abs, mul_pow, sq_abs, hq, hp, hqp,
      real_inner_comm q p] at h
    linear_combination h
  have hd2 : 0 < d ^ 2 := by positivity
  have hc₁ : -1 < c := by nlinarith
  have hc₂ : c < 1 := by nlinarith
  have hcos : cos (arccos c) = c := cos_arccos hc₁.le hc₂.le
  have hsin : sin (arccos c) = |d| := by
    rw [sin_arccos, ← sqrt_sq_eq_abs]
    congr 1
    linarith
  refine ⟨arccos c, ⟨arccos_pos.2 hc₂, arccos_lt_pi.2 hc₁⟩, ?_⟩
  rcases hd.lt_or_gt with hd | hd
  · refine ⟨-1, .inr rfl, ?_, ?_⟩ <;>
      simp only [hcos, hsin, abs_of_neg hd, map_smul, h₁, h₂] <;> module
  · refine ⟨1, .inl rfl, ?_, ?_⟩ <;>
      simp only [hcos, hsin, abs_of_pos hd, map_smul, h₁, h₂] <;> module

/-- The real eigenvalue part of the normal form: on the subspace where `U` agrees with its adjoint,
`U` is self-adjoint, so it has an orthonormal basis of eigenvectors, with eigenvalues `±1`. -/
private theorem exists_orthonormalBasis_ker_sub_adjoint :
    ∃ (e : OrthonormalBasis (Fin (finrank ℝ (LinearMap.ker (U.toLinearMap -
        LinearMap.adjoint U.toLinearMap)))) ℝ
        (LinearMap.ker (U.toLinearMap - LinearMap.adjoint U.toLinearMap))) (ε : _ → ℝ),
      (∀ j, ε j = 1 ∨ ε j = -1) ∧ ∀ j, U (e j) = ε j • (e j : E) := by
  set v := LinearMap.adjoint U.toLinearMap
  set K := LinearMap.ker (U.toLinearMap - v)
  have hvU (x : E) : v (U x) = x := adjoint_apply_apply U x
  have hUv (x : E) : U (v x) = x := apply_adjoint_apply U x
  have hmaps : ∀ x ∈ K, U.toLinearMap x ∈ K := fun x hx ↦ by
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, coe_toLinearMap] at hx ⊢
    rw [hvU, sub_eq_zero.1 hx, hUv, sub_self]
  have hv (x : K) : v x = U x := by
    have h := LinearMap.mem_ker.1 x.property
    rw [LinearMap.sub_apply, coe_toLinearMap, sub_eq_zero] at h
    exact h.symm
  set T : K →ₗ[ℝ] K := U.toLinearMap.restrict hmaps
  have hT : T.IsSymmetric := fun x y ↦ by
    simp only [T, Submodule.coe_inner, LinearMap.coe_restrict_apply, coe_toLinearMap]
    rw [← hv y, LinearMap.adjoint_inner_right, coe_toLinearMap]
  refine ⟨hT.eigenvectorBasis rfl, hT.eigenvalues rfl, fun j ↦ ?_, fun j ↦ ?_⟩
  all_goals have h := congrArg Subtype.val (hT.apply_eigenvectorBasis rfl j)
  all_goals simp only [T, LinearMap.coe_restrict_apply, coe_toLinearMap, RCLike.ofReal_real_eq_id,
    id_eq, Submodule.coe_smul] at h
  · have hn := U.norm_map (hT.eigenvectorBasis rfl j : E)
    rw [h, norm_smul, Submodule.norm_coe, (hT.eigenvectorBasis rfl).orthonormal.1 j, mul_one,
      norm_eq_abs] at hn
    exact (abs_eq zero_le_one).1 hn
  · exact h

/-- `U - U†` is skew-symmetric. -/
private theorem inner_sub_adjoint_apply (x y : E) :
    ⟪(U.toLinearMap - LinearMap.adjoint U.toLinearMap) x, y⟫_ℝ =
      -⟪x, (U.toLinearMap - LinearMap.adjoint U.toLinearMap) y⟫_ℝ := by
  simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]
  ring

/-- `U + U†` is symmetric. -/
private theorem inner_add_adjoint_apply (x y : E) :
    ⟪(U.toLinearMap + LinearMap.adjoint U.toLinearMap) x, y⟫_ℝ =
      ⟪x, (U.toLinearMap + LinearMap.adjoint U.toLinearMap) y⟫_ℝ := by
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]
  ring

/-- `U - U†` and `U + U†` commute, since `U† U = U U† = 1`. -/
private theorem sub_adjoint_apply_add_adjoint_apply (x : E) :
    (U.toLinearMap - LinearMap.adjoint U.toLinearMap)
        ((U.toLinearMap + LinearMap.adjoint U.toLinearMap) x) =
      (U.toLinearMap + LinearMap.adjoint U.toLinearMap)
        ((U.toLinearMap - LinearMap.adjoint U.toLinearMap) x) := by
  simp only [LinearMap.sub_apply, LinearMap.add_apply, map_add, map_sub, coe_toLinearMap,
    adjoint_apply_apply, apply_adjoint_apply]
  abel

omit [FiniteDimensional ℝ E] in
/-- Let `S` be a symmetric map commuting with `A`, and `u` a map with `S + A = 2 u`. On an
orthonormal pair `q, p` orthogonal to `ker A`, on which `A` and `A ∘ S` act as the multiples `a₀`
and `a₁` of the quarter turn `q ↦ p ↦ -q`, the factor `a₀` is nonzero, `S` is the scalar
`a₁ / a₀`, and so `u` acts as `c • 1 + d • J` with `c = a₁ / a₀ / 2` and `d = a₀ / 2`. -/
private theorem apply_eq_of_skew {A S u : E →ₗ[ℝ] E} (hS : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (hAS : ∀ x, A (S x) = S (A x)) (hu : ∀ x, S x + A x = (2 : ℝ) • u x) {q p : E}
    (hq : ‖q‖ = 1) (hqA : ∀ z, A z = 0 → ⟪z, q⟫_ℝ = 0) (hpA : ∀ z, A z = 0 → ⟪z, p⟫_ℝ = 0)
    {a₀ a₁ : ℝ} (h₀q : A q = a₀ • p) (h₀p : A p = -a₀ • q) (h₁q : A (S q) = a₁ • p)
    (h₁p : A (S p) = -a₁ • q) :
    a₀ ≠ 0 ∧ u q = (a₁ / a₀ / 2) • q + (a₀ / 2) • p ∧ u p = -(a₀ / 2) • q + (a₁ / a₀ / 2) • p := by
  have ha₀ : a₀ ≠ 0 := fun h ↦ by
    have := hqA q (by rw [h₀q, h, zero_smul])
    rw [real_inner_self_eq_norm_sq, hq] at this
    norm_num at this
  -- A vector `w ⊥ ker A` with `A (S w) = μ A w` has `S w - μ w ∈ ker A ∩ (ker A)ᗮ = 0`.
  have hSsmul {w : E} (hw : ∀ z, A z = 0 → ⟪z, w⟫_ℝ = 0) {μ : ℝ} (h : A (S w) = μ • A w) :
      S w = μ • w := by
    have hx : A (S w - μ • w) = 0 := by rw [map_sub, map_smul, h, sub_self]
    have hxx : ⟪S w - μ • w, S w - μ • w⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, ← hS, hw _ (by rw [hAS, hx, map_zero]),
        hw _ hx, mul_zero, sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 hxx)
  have hSq := hSsmul hqA (μ := a₁ / a₀) (by rw [h₁q, h₀q, smul_smul, div_mul_cancel₀ _ ha₀])
  have hSp := hSsmul hpA (μ := a₁ / a₀)
    (by rw [h₁p, h₀p, smul_smul, mul_neg, div_mul_cancel₀ _ ha₀])
  have hq' := hu q
  have hp' := hu p
  rw [hSq, h₀q] at hq'
  rw [hSp, h₀p] at hp'
  exact ⟨ha₀, by linear_combination (norm := module) (1 / 2 : ℝ) • hq'.symm,
    by linear_combination (norm := module) (1 / 2 : ℝ) • hp'.symm⟩

omit [FiniteDimensional ℝ E] in
/-- Multiplying the vectors `p k` of an orthonormal family `Sum.elim q p` by signs `σ k`, with
`σ k * σ k = 1`, keeps it orthonormal and does not change its span. -/
private theorem orthonormal_sum_elim_smul {ι : Type*} {q p : ι → E} {σ : ι → ℝ}
    (hσ : ∀ k, σ k * σ k = 1) (hon : Orthonormal ℝ (Sum.elim q p)) :
    Orthonormal ℝ (Sum.elim q fun k ↦ σ k • p k) ∧
      Submodule.span ℝ (Set.range (Sum.elim q fun k ↦ σ k • p k)) =
        Submodule.span ℝ (Set.range (Sum.elim q p)) := by
  classical
  refine ⟨?_, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rw [orthonormal_iff_ite] at hon ⊢
    rintro (k | k) (l | l)
    · exact hon (.inl k) (.inl l)
    · simpa [real_inner_smul_right] using Or.inr (hon (.inl k) (.inr l))
    · simpa [real_inner_smul_left] using Or.inr (hon (.inr k) (.inl l))
    · have h := hon (.inr k) (.inr l)
      simp only [Sum.elim_inr, Sum.inr.injEq] at h ⊢
      rw [real_inner_smul_left, real_inner_smul_right, h]
      split_ifs with hkl
      · rw [hkl, mul_one, hσ]
      · rw [mul_zero, mul_zero]
  all_goals rintro _ ⟨k | k, rfl⟩
  · exact Submodule.subset_span ⟨.inl k, rfl⟩
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr k, rfl⟩)
  · exact Submodule.subset_span ⟨.inl k, rfl⟩
  · rw [Sum.elim_inr, ← one_smul ℝ (p k), ← hσ k, ← smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr k, rfl⟩)

/-- The rotation part of the normal form: there are pairwise orthogonal planes with orthonormal
bases `(q k, p k)` that `U` rotates by angles in `(0, π)`, and the orthogonal complement of all of
them is the subspace where `U` agrees with its adjoint. -/
private theorem exists_orthonormal_rotation :
    ∃ (r : ℕ) (q p : Fin r → E) (θ : Fin r → ℝ), Orthonormal ℝ (Sum.elim q p) ∧
      (∀ k, θ k ∈ Set.Ioo 0 π) ∧
      (∀ k, U (q k) = cos (θ k) • q k + sin (θ k) • p k ∧
        U (p k) = -sin (θ k) • q k + cos (θ k) • p k) ∧
      (Submodule.span ℝ (Set.range (Sum.elim q p)))ᗮ =
        LinearMap.ker (U.toLinearMap - LinearMap.adjoint U.toLinearMap) := by
  -- `A = U - U†` and `A ∘ S`, with `S = U + U†`, are commuting skew-symmetric maps.
  set A := U.toLinearMap - LinearMap.adjoint U.toLinearMap
  set S := U.toLinearMap + LinearMap.adjoint U.toLinearMap
  have hA : ∀ x y, ⟪A x, y⟫_ℝ = -⟪x, A y⟫_ℝ := inner_sub_adjoint_apply U
  have hS : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ := inner_add_adjoint_apply U
  have hAS : ∀ x, A (S x) = S (A x) := sub_adjoint_apply_add_adjoint_apply U
  have hSA (x : E) : S x + A x = (2 : ℝ) • U.toLinearMap x := by
    simp only [S, A, LinearMap.add_apply, LinearMap.sub_apply]
    module
  set B : Fin 2 → E →ₗ[ℝ] E := ![A, A * S]
  have hB1 (x : E) : B 1 x = A (S x) := rfl
  have hB (i : Fin 2) (x y : E) : ⟪B i x, y⟫_ℝ = -⟪x, B i y⟫_ℝ := by
    fin_cases i
    · exact hA x y
    · simp only [Fin.mk_one, hB1]
      rw [hA, hS, hAS]
  have hc : Pairwise fun i j ↦ Commute (B i) (B j) := by
    have h : Commute A (A * S) := (Commute.refl A).mul_right (LinearMap.ext hAS)
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h, h.symm, absurd rfl hij]
  obtain ⟨r, q, p, a, hon, hact, -, hker⟩ :=
    TauCeti.exists_orthonormal_apply_eq_smul_of_skew B hB hc
  have hWK : (Submodule.span ℝ (Set.range (Sum.elim q p)))ᗮ = LinearMap.ker A := by
    rw [hker]
    refine le_antisymm (iInf_le _ 0) (le_iInf fun i x hx ↦ ?_)
    rw [LinearMap.mem_ker] at hx ⊢
    fin_cases i
    · exact hx
    · simp only [Fin.mk_one, hB1, hAS, hx, map_zero]
  have horth {w : E} (hw : w ∈ Set.range (Sum.elim q p)) (z : E) (hz : A z = 0) :
      ⟪z, w⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hw) (by rw [hWK]; exact hz)
  -- On each plane `U = (S + A) / 2` acts as `c • 1 + d • J` with `d ≠ 0`.
  have hplane (k : Fin r) := apply_eq_of_skew hS hAS hSA (by simpa using hon.1 (.inl k))
    (horth ⟨.inl k, rfl⟩) (horth ⟨.inr k, rfl⟩) (hact k 0).1 (hact k 0).2 (hact k 1).1
    (hact k 1).2
  choose θ hθ σ hσ hrot using fun k ↦ exists_rotation_of_apply_eq U
    (by simpa using hon.1 (.inl k)) (by simpa using hon.1 (.inr k))
    (by simpa using hon.2 (i := .inl k) (j := .inr k) (by simp)) (by simpa using (hplane k).1)
    (hplane k).2.1 (hplane k).2.2
  obtain ⟨hon', hspan⟩ := orthonormal_sum_elim_smul (σ := σ)
    (fun k ↦ by rcases hσ k with h | h <;> simp [h]) hon
  exact ⟨r, q, _, θ, hon', hθ, hrot, by rw [hspan, hWK]⟩

/-- **Real normal form of an orthogonal transformation.** Every linear isometry `U` of a
finite-dimensional real inner product space has an orthonormal basis, indexed by
`Fin s ⊕ Fin 2 × Fin r`, consisting of eigenvectors `b (.inl j)` with eigenvalues `ε j = ±1` and
of `r` pairs `b (.inr (0, k))`, `b (.inr (1, k))` spanning planes that `U` rotates by angles
`θ k ∈ (0, π)`. -/
theorem exists_orthonormalBasis_apply_eq_cos_smul_add_sin_smul :
    ∃ (s r : ℕ) (b : OrthonormalBasis (Fin s ⊕ Fin 2 × Fin r) ℝ E) (ε : Fin s → ℝ)
      (θ : Fin r → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) ∧ (∀ k, θ k ∈ Set.Ioo 0 π) ∧
      (∀ j, U (b (.inl j)) = ε j • b (.inl j)) ∧
      ∀ k, U (b (.inr (0, k))) = cos (θ k) • b (.inr (0, k)) + sin (θ k) • b (.inr (1, k)) ∧
        U (b (.inr (1, k))) = -sin (θ k) • b (.inr (0, k)) + cos (θ k) • b (.inr (1, k)) := by
  obtain ⟨r, q, p, θ, hon, hθ, hrot, hK⟩ := exists_orthonormal_rotation U
  obtain ⟨e, ε, hε, he⟩ := exists_orthonormalBasis_ker_sub_adjoint U
  set W := Submodule.span ℝ (Set.range (Sum.elim q p))
  -- The plane vectors, reindexed by `Fin 2 × Fin r`.
  set g : Fin 2 × Fin r → E := fun ik ↦ ![q ik.2, p ik.2] ik.1
  have hg : g = Sum.elim q p ∘
      (finTwoEquiv.prodCongr (Equiv.refl _)).trans (Equiv.boolProdEquivSum _) := by
    funext ⟨i, k⟩
    fin_cases i <;> rfl
  have hgW (ik : Fin 2 × Fin r) : g ik ∈ W := by
    rw [hg]
    exact Submodule.subset_span ⟨_, rfl⟩
  have horth (j : Fin _) (ik : Fin 2 × Fin r) : ⟪(e j : E), g ik⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hgW ik) (by rw [hK]; exact (e j).property)
  set f := Sum.elim (fun j ↦ (e j : E)) g
  have hfon : Orthonormal ℝ f := by
    have hgon := orthonormal_iff_ite.1 (hg ▸ hon.comp _ (Equiv.injective _))
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · simpa [f, Submodule.coe_inner] using orthonormal_iff_ite.1 e.orthonormal i j
    · simpa [f] using horth i j
    · simpa [f, real_inner_comm] using horth j i
    · simpa [f] using hgon i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rw [← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := W), hK]
    refine sup_le (Submodule.span_le.2 ?_) fun x hx ↦ ?_
    · rintro _ ⟨k | k, rfl⟩
      exacts [Submodule.subset_span ⟨.inr (0, k), rfl⟩, Submodule.subset_span ⟨.inr (1, k), rfl⟩]
    · have h := congrArg Subtype.val (e.sum_repr' ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      rw [← h]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨.inl j, rfl⟩)
  refine ⟨_, r, OrthonormalBasis.mk hfon hspan, ε, θ, hε, hθ, fun j ↦ ?_, fun k ↦ ?_⟩
  · simpa [f] using he j
  · simpa [f, g] using hrot k

/-- **Real normal form of an orthogonal transformation**, as a matrix. Every linear isometry `U`
of a finite-dimensional real inner product space has, in a suitable orthonormal basis, the matrix
`TauCeti.orthogonalBlockMatrix ε θ`, with signs `ε j = ±1` and rotation angles `θ k ∈ (0, π)`. -/
theorem exists_orthonormalBasis_toMatrix_eq_orthogonalBlockMatrix :
    ∃ (s r : ℕ) (b : OrthonormalBasis (Fin s ⊕ Fin 2 × Fin r) ℝ E) (ε : Fin s → ℝ)
      (θ : Fin r → ℝ), (∀ j, ε j = 1 ∨ ε j = -1) ∧ (∀ k, θ k ∈ Set.Ioo 0 π) ∧
      LinearMap.toMatrix b.toBasis b.toBasis U.toLinearMap =
        TauCeti.orthogonalBlockMatrix ε θ := by
  obtain ⟨s, r, b, ε, θ, hε, hθ, he, hrot⟩ :=
    U.exists_orthonormalBasis_apply_eq_cos_smul_add_sin_smul
  refine ⟨s, r, b, ε, θ, hε, hθ, ?_⟩
  ext i j
  rcases j with j | ⟨l, k⟩
  · rcases i with i | ⟨m, k'⟩ <;>
      simp +contextual [LinearMap.toMatrix_apply, he, diagonal_apply]
  · fin_cases l <;> rcases i with i | ⟨m, k'⟩ <;> (try fin_cases m) <;>
      simp +contextual [LinearMap.toMatrix_apply, hrot, blockDiagonal_apply, neg_ite]

end LinearIsometry

open TauCeti in
/-- **Real normal form of an orthogonal matrix.** Every real orthogonal matrix `A` is conjugate by
an orthogonal matrix `P` to a block matrix `TauCeti.orthogonalBlockMatrix ε θ` with signs
`ε j = ±1` and rotation angles `θ k ∈ (0, π)`, after reindexing its rows and columns along an
equivalence `Fin s ⊕ Fin 2 × Fin r ≃ n`. -/
theorem Matrix.exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_orthogonalBlockMatrix
    {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A ∈ orthogonalGroup n ℝ) :
    ∃ (s r : ℕ) (e : Fin s ⊕ Fin 2 × Fin r ≃ n) (ε : Fin s → ℝ) (θ : Fin r → ℝ),
      (∀ j, ε j = 1 ∨ ε j = -1) ∧ (∀ k, θ k ∈ Set.Ioo 0 π) ∧
      ∃ P ∈ orthogonalGroup n ℝ, Pᵀ * A * P = reindex e e (orthogonalBlockMatrix ε θ) := by
  -- `A` acts isometrically on `EuclideanSpace ℝ n`, since `Aᵀ A = 1`.
  have hinner (x y : EuclideanSpace ℝ n) :
      ⟪toEuclideanLin A x, toEuclideanLin A y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← toLpLin_mul (q := 2), conjTranspose_eq_transpose_of_trivial,
      (mem_orthogonalGroup_iff' _ _).1 hA, toLpLin_one, LinearMap.id_apply]
  set U := LinearMap.isometryOfInner (toEuclideanLin A) hinner
  obtain ⟨s, r, b, ε, θ, hε, hθ, hb⟩ :=
    U.exists_orthonormalBasis_toMatrix_eq_orthogonalBlockMatrix
  have hcard : Fintype.card (Fin s ⊕ Fin 2 × Fin r) = Fintype.card n := by
    rw [← finrank_eq_card_basis b.toBasis, finrank_euclideanSpace]
  set e := Fintype.equivOfCardEq hcard
  set c := EuclideanSpace.basisFun n ℝ
  set b' := b.reindex e
  refine ⟨s, r, e, ε, θ, hε, hθ, c.toBasis.toMatrix b'.toBasis,
    c.toMatrix_orthonormalBasis_mem_unitary b', ?_⟩
  -- The transpose of the orthogonal change-of-basis matrix is the inverse change of basis.
  have hPt : (c.toBasis.toMatrix b'.toBasis)ᵀ = b'.toBasis.toMatrix c.toBasis :=
    left_inv_eq_right_inv ((mem_orthogonalGroup_iff' _ _).1
      (c.toMatrix_orthonormalBasis_mem_unitary b')) (c.toBasis.toMatrix_mul_toMatrix_flip _)
  have hA' : LinearMap.toMatrix c.toBasis c.toBasis U.toLinearMap = A :=
    LinearMap.toMatrix_toLin _ _ A
  rw [hPt, ← hA', basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, ← hb]
  ext i j
  simp [b', LinearMap.toMatrix_apply]
