/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Coordinate isometries of orthonormal families

The synthesis map of an orthonormal family is an isometry from Euclidean coefficient space into
the ambient inner-product space. Its coordinate formula and action on the standard basis make the
identified finite-dimensional subspace directly usable in operator constructions. In the other
direction, Bessel's inequality makes the analysis map of an orthonormal family a contraction.

The orthogonal projection onto the span of a finite orthonormal family is `x ↦ ∑ᵢ ⟪vᵢ, x⟫ vᵢ`,
synthesis after analysis, that is, the frame operator of the family. So Bessel's inequality
becomes an equality on the span: `‖P x‖² = ∑ᵢ ‖⟪vᵢ, x⟫‖²`. The same formula shows that the
projection onto the span of a continuous family of orthonormal families depends continuously on
the parameter (`Orthonormal.continuous_starProjection`).

Combining an orthonormal family with the rows of a matrix `A` gives an orthonormal family exactly
when `A * Aᴴ = 1` (`Orthonormal.orthonormal_sum_smul_iff`); for square matrices this
identifies the changes of orthonormal frame with the unitary group
(`Orthonormal.orthonormal_sum_smul_iff_mem_unitaryGroup`), and a unitary change of frame
preserves and reflects orthonormality (`TauCeti.orthonormal_sum_smul_iff_of_mem_unitaryGroup`).
In particular two real orthonormal frames of the same subspace differ by the orthogonal overlap
matrix `(⟪τ i, τ' j⟫)`, of determinant `±1` (`Orthonormal.det_inner_eq_one_or_eq_neg_one`).
Two finite orthonormal families with the same span give the same sum `∑ ⟪T x, x⟫` for every linear
map `T`, the trace of its compression to the span
(`Orthonormal.sum_inner_apply_self_eq_of_span_eq`).

A `k`-dimensional subspace `U` that meets each member `X j` of a family of subspaces in dimension
at least `j + 1` is spanned by an orthonormal family `v` with `v j ∈ X j`
(`TauCeti.exists_orthonormal_mem_span_eq`): choose the vectors one at a time, each orthogonal to
the ones before.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Orthonormal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] {v : ι → E}

/-- The synthesis map of an orthonormal family is a linear isometry from Euclidean coefficient
space into its ambient inner-product space. -/
def synthesisMapIsometry (hv : Orthonormal 𝕜 v) :
    EuclideanSpace 𝕜 ι →ₗᵢ[𝕜] E :=
  (TauCeti.synthesisMap 𝕜 v).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun ι 𝕜).toBasis)
    (EuclideanSpace.basisFun ι 𝕜).orthonormal <| by
    classical
    simpa only [OrthonormalBasis.coe_toBasis, Function.comp_def,
      EuclideanSpace.basisFun_apply, TauCeti.synthesisMap_single, one_smul] using hv

/-- The underlying linear map of the coordinate isometry is the synthesis map. -/
@[simp]
theorem synthesisMapIsometry_toLinearMap (hv : Orthonormal 𝕜 v) :
    hv.synthesisMapIsometry.toLinearMap = TauCeti.synthesisMap 𝕜 v := by
  unfold synthesisMapIsometry
  exact LinearMap.isometryOfOrthonormal_toLinearMap _ _ _

/-- The coordinate isometry sends a coefficient vector to the corresponding linear combination
of the orthonormal family. -/
@[simp]
theorem synthesisMapIsometry_apply (hv : Orthonormal 𝕜 v)
    (a : EuclideanSpace 𝕜 ι) :
    hv.synthesisMapIsometry a = ∑ i, a i • v i := by
  rw [← LinearIsometry.coe_toLinearMap, synthesisMapIsometry_toLinearMap,
    TauCeti.synthesisMap_apply]

/-- The coordinate isometry sends the single-coordinate vector supported at `i` with coefficient
`c` to `c • v i`. -/
@[simp high]
theorem synthesisMapIsometry_single [DecidableEq ι] (hv : Orthonormal 𝕜 v) (i : ι) (c : 𝕜) :
    hv.synthesisMapIsometry (EuclideanSpace.single i c) = c • v i := by
  rw [synthesisMapIsometry_apply]
  simp

/-- The range of the coordinate synthesis isometry is the span of the orthonormal family. -/
theorem range_synthesisMapIsometry (hv : Orthonormal 𝕜 v) :
    LinearMap.range hv.synthesisMapIsometry.toLinearMap = Submodule.span 𝕜 (Set.range v) := by
  rw [synthesisMapIsometry_toLinearMap, TauCeti.range_synthesisMap]

/-- The adjoint of the coordinate synthesis isometry reads inner products with the family. -/
@[simp]
theorem adjoint_synthesisMapIsometry_apply [CompleteSpace E] (hv : Orthonormal 𝕜 v)
    (y : E) (i : ι) :
    (ContinuousLinearMap.adjoint hv.synthesisMapIsometry.toContinuousLinearMap y) i =
      ⟪v i, y⟫_𝕜 := by
  classical
  have h := EuclideanSpace.inner_single_left i (1 : 𝕜)
    (ContinuousLinearMap.adjoint hv.synthesisMapIsometry.toContinuousLinearMap y)
  rw [map_one, one_mul, ContinuousLinearMap.adjoint_inner_right] at h
  simpa using h.symm

/-- **Bessel's inequality** for the analysis map of an orthonormal family: the coefficient vector
`(⟪vᵢ, x⟫)ᵢ` has norm at most `‖x‖`. -/
theorem norm_analysisMap_le (hv : Orthonormal 𝕜 v) (x : E) :
    ‖TauCeti.analysisMap 𝕜 v x‖ ≤ ‖x‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg x) two_ne_zero).mp <| by
    rw [TauCeti.norm_analysisMap_sq]
    exact hv.sum_inner_products_le x

/-- The orthogonal projection onto the span `U` of a finite orthonormal family is
`x ↦ ∑ᵢ ⟪vᵢ, x⟫ vᵢ`. -/
theorem starProjection_apply_eq_sum (hv : Orthonormal 𝕜 v) {U : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] (hU : Submodule.span 𝕜 (Set.range v) = U) (x : E) :
    U.starProjection x = ∑ i, ⟪v i, x⟫_𝕜 • v i := by
  subst hU
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hw
  simp [inner_sum, inner_smul_right, inner_sub_left, hv.inner_left_fintype]

omit [Fintype ι] in
/-- The orthogonal projection onto the spans `U x` of a continuous family of finite orthonormal
families `f x` depends continuously on `x`. -/
theorem continuous_starProjection [Finite ι] {X : Type*} [TopologicalSpace X]
    {f : X → ι → E} (hf : Continuous f) (ho : ∀ x, Orthonormal 𝕜 (f x))
    {U : X → Submodule 𝕜 E} [∀ x, (U x).HasOrthogonalProjection]
    (hU : ∀ x, Submodule.span 𝕜 (Set.range (f x)) = U x) :
    Continuous fun x ↦ (U x).starProjection := by
  have := Fintype.ofFinite ι
  have h x : (U x).starProjection = ∑ i, (innerSL 𝕜 (f x i)).smulRight (f x i) := by
    ext w
    simp [(ho x).starProjection_apply_eq_sum (hU x)]
  simp only [h]
  fun_prop

/-- The orthogonal projection onto the span `U` of a finite orthonormal family is its frame
operator, synthesis after analysis. -/
theorem toLinearMap_starProjection_eq_frameOperator (hv : Orthonormal 𝕜 v) {U : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] (hU : Submodule.span 𝕜 (Set.range v) = U) :
    (U.starProjection : E →ₗ[𝕜] E) = TauCeti.frameOperator 𝕜 v := by
  ext x
  simp [hv.starProjection_apply_eq_sum hU]

omit [Fintype ι] in
/-- **Bessel's identity**: subtracting from `x` its components `⟪vᵢ, x⟫ vᵢ` along finitely many
members of an orthonormal family removes their squared lengths `‖⟪vᵢ, x⟫‖²` from `‖x‖²`. This is
the identity behind Mathlib's Bessel inequality `Orthonormal.sum_inner_products_le`, and the proof
is the computation inside the proof of that lemma in
`Mathlib/Analysis/InnerProductSpace/Orthonormal.lean`. -/
theorem norm_sub_sum_inner_smul_sq (hv : Orthonormal 𝕜 v) (s : Finset ι) (x : E) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_𝕜 • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, ⟪v i, x⟫_𝕜 * ⟪x, v j⟫_𝕜 * ⟪v j, v i⟫_𝕜) =
      (∑ k ∈ s, ⟪v k, x⟫_𝕜 * ⟪x, v k⟫_𝕜 : 𝕜) :=
    hv.inner_left_right_finset
  have h₃ (z : 𝕜) : RCLike.re (z * (starRingEnd 𝕜) z) = ‖z‖ ^ 2 := by
    simp only [RCLike.mul_conj]
    norm_cast
  rw [@norm_sub_sq 𝕜, sub_add]
  simp only [@InnerProductSpace.norm_sq_eq_re_inner 𝕜 E, inner_sum, sum_inner]
  simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
    add_sub_cancel_right, sub_right_inj]
  simp only [map_sum, ← inner_conj_symm x, ← h₃]

/-- Bessel's inequality against a unit vector: the squared lengths `‖⟪x, vᵢ⟫‖²` of the components
of a unit vector `x` along an orthonormal family add up to at most `1`. -/
theorem sum_sq_norm_inner_left_le_one (hv : Orthonormal 𝕜 v) {x : E} (hx : ‖x‖ = 1) :
    ∑ i, ‖⟪x, v i⟫_𝕜‖ ^ 2 ≤ 1 := by
  simpa [norm_inner_symm, hx] using hv.sum_inner_products_le (s := Finset.univ) (x := x)

/-- The squared lengths `‖⟪bⱼ, vᵢ⟫‖²` of the coordinates of the members of an orthonormal family
`v` in an orthonormal basis `b` add up to the number of members of `v`. -/
theorem sum_sum_sq_norm_inner_eq_card {κ : Type*} [Fintype κ] (hv : Orthonormal 𝕜 v)
    (b : OrthonormalBasis κ 𝕜 E) : ∑ j, ∑ i, ‖⟪b j, v i⟫_𝕜‖ ^ 2 = Fintype.card ι := by
  rw [Finset.sum_comm]
  simp [b.sum_sq_norm_inner_right, hv.1]

/-- **Parseval's identity** on the span `U` of a finite orthonormal family: the orthogonal
projection of `x` onto `U` has squared norm `∑ᵢ ‖⟪vᵢ, x⟫‖²`. -/
theorem norm_starProjection_sq_eq_sum (hv : Orthonormal 𝕜 v) {U : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] (hU : Submodule.span 𝕜 (Set.range v) = U) (x : E) :
    ‖U.starProjection x‖ ^ 2 = ∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  have h : U.starProjection x = hv.synthesisMapIsometry (TauCeti.analysisMap 𝕜 v x) := by
    simp [hv.starProjection_apply_eq_sum hU, TauCeti.analysisMap_apply]
  rw [h, LinearIsometry.norm_map, TauCeti.norm_analysisMap_sq]

/-- Taking combinations of an orthonormal family with the rows of a matrix `A` produces an
orthonormal family exactly when `A` has orthonormal rows, that is, `A * Aᴴ = 1`. For a square
matrix this says that `A` is unitary. -/
theorem orthonormal_sum_smul_iff {κ : Type*} [DecidableEq κ] (hv : Orthonormal 𝕜 v)
    (A : Matrix κ ι 𝕜) :
    Orthonormal 𝕜 (fun j ↦ ∑ i, A j i • v i) ↔ A * Aᴴ = 1 := by
  classical
  rw [orthonormal_iff_ite, ← Matrix.ext_iff, forall_comm]
  refine forall_congr' fun j ↦ forall_congr' fun k ↦ ?_
  simp only [hv.inner_sum, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, mul_comm, eq_comm (a := k)]

/-- Combining an orthonormal family with the rows of a square matrix `A` produces an orthonormal
family exactly when `A` is unitary. -/
theorem orthonormal_sum_smul_iff_mem_unitaryGroup [DecidableEq ι] (hv : Orthonormal 𝕜 v)
    (A : Matrix ι ι 𝕜) :
    Orthonormal 𝕜 (fun j ↦ ∑ i, A j i • v i) ↔ A ∈ Matrix.unitaryGroup ι 𝕜 := by
  rw [hv.orthonormal_sum_smul_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]

/-- A vector in the span of a finite orthonormal family is the sum of its coordinates against the
family. -/
theorem sum_inner_smul_eq_of_mem_span (hv : Orthonormal 𝕜 v) {x : E}
    (hx : x ∈ Submodule.span 𝕜 (Set.range v)) : ∑ i, ⟪v i, x⟫_𝕜 • v i = x := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hx
  simp_rw [hv.inner_right_fintype]

/-- Two finite orthonormal families with the same span give the same sum of diagonal entries
`⟪T x, x⟫` of a linear map `T`: both sums are the trace of the compression of `T` to the span. -/
theorem sum_inner_apply_self_eq_of_span_eq {κ : Type*} [Fintype κ] {w : κ → E}
    (hv : Orthonormal 𝕜 v) (hw : Orthonormal 𝕜 w)
    (h : Submodule.span 𝕜 (Set.range v) = Submodule.span 𝕜 (Set.range w)) (T : E →ₗ[𝕜] E) :
    ∑ i, ⟪T (v i), v i⟫_𝕜 = ∑ j, ⟪T (w j), w j⟫_𝕜 := by
  have hvw (i : ι) : v i ∈ Submodule.span 𝕜 (Set.range w) := h ▸ Submodule.subset_span ⟨i, rfl⟩
  have hwv (j : κ) : w j ∈ Submodule.span 𝕜 (Set.range v) := h ▸ Submodule.subset_span ⟨j, rfl⟩
  calc ∑ i, ⟪T (v i), v i⟫_𝕜 = ∑ i, ∑ j, ⟪w j, v i⟫_𝕜 * ⟪T (v i), w j⟫_𝕜 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : ⟪T (v i), v i⟫_𝕜 = ⟪T (v i), ∑ j, ⟪w j, v i⟫_𝕜 • w j⟫_𝕜 := by
          rw [hw.sum_inner_smul_eq_of_mem_span (hvw i)]
        simp [hi, inner_sum, inner_smul_right]
    _ = ∑ j, ∑ i, ⟪w j, v i⟫_𝕜 * ⟪T (v i), w j⟫_𝕜 := Finset.sum_comm
    _ = ∑ j, ⟪T (w j), w j⟫_𝕜 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : ⟪T (w j), w j⟫_𝕜 = ⟪T (∑ i, ⟪v i, w j⟫_𝕜 • v i), w j⟫_𝕜 := by
          rw [hv.sum_inner_smul_eq_of_mem_span (hwv j)]
        rw [hj]
        simp [map_sum, sum_inner, inner_smul_left, inner_conj_symm]

/-- The overlap matrix `(⟪τ i, τ' j⟫)` of two real orthonormal families with the same index, the
second in the span of the first, is orthogonal, so its determinant is `±1`. -/
theorem det_inner_eq_one_or_eq_neg_one {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [DecidableEq ι] {τ τ' : ι → F} (hτ : Orthonormal ℝ τ) (hτ' : Orthonormal ℝ τ')
    (h : ∀ j, τ' j ∈ Submodule.span ℝ (Set.range τ)) :
    (Matrix.of fun j i ↦ ⟪τ i, τ' j⟫_ℝ).det = 1 ∨ (Matrix.of fun j i ↦ ⟪τ i, τ' j⟫_ℝ).det = -1 := by
  set A : Matrix ι ι ℝ := Matrix.of fun j i ↦ ⟪τ i, τ' j⟫_ℝ
  -- The rows of `A` are the coordinates of the orthonormal vectors `τ' j`.
  have hA : A ∈ Matrix.unitaryGroup ι ℝ := (hτ.orthonormal_sum_smul_iff_mem_unitaryGroup A).1 <| by
    convert hτ' using 1
    funext j
    exact hτ.sum_inner_smul_eq_of_mem_span (h j)
  -- The determinant of `A` is unitary, and the unitary reals are `±1`.
  have hdet := Unitary.star_mul_self_of_mem (Matrix.det_of_mem_unitary hA)
  rw [star_trivial] at hdet
  exact mul_self_eq_one_iff.1 hdet

end Orthonormal

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] {v : ι → E}

/-- A unitary change of frame `vⱼ ↦ ∑ i, A j i • vᵢ` preserves and reflects orthonormality. -/
theorem orthonormal_sum_smul_iff_of_mem_unitaryGroup {A : Matrix ι ι 𝕜}
    (hA : A ∈ Matrix.unitaryGroup ι 𝕜) :
    Orthonormal 𝕜 (fun j ↦ ∑ i, A j i • v i) ↔ Orthonormal 𝕜 v := by
  refine ⟨fun hw ↦ ?_, fun hv ↦ (hv.orthonormal_sum_smul_iff_mem_unitaryGroup A).2 hA⟩
  -- The inverse change of frame is the one by `star A`, which is unitary too.
  have := (hw.orthonormal_sum_smul_iff_mem_unitaryGroup (star A)).2 (Unitary.star_mem hA)
  simp_rw [← Matrix.sum_mul_apply_smul, (Matrix.mem_unitaryGroup_iff').1 hA] at this
  simpa [Matrix.one_apply] using this

end TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

/-- The synthesis isometry of an orthonormal basis is the inverse of its coordinate map. -/
@[simp]
theorem OrthonormalBasis.synthesisMapIsometry_orthonormal (b : OrthonormalBasis ι 𝕜 E) :
    b.orthonormal.synthesisMapIsometry = b.repr.symm.toLinearIsometry := by
  ext x
  simp [Orthonormal.synthesisMapIsometry_apply, OrthonormalBasis.sum_repr_symm]

namespace TauCeti

open Module (finrank)

/-- If a `k`-dimensional subspace `U` meets each member of a family `X` of `k` subspaces in
dimension at least `j + 1`, then `U` is spanned by an orthonormal family `v` with
`v j ∈ X j`. -/
theorem exists_orthonormal_mem_span_eq :
    ∀ {k : ℕ} {U : Submodule 𝕜 E} [FiniteDimensional 𝕜 U] {X : Fin k → Submodule 𝕜 E},
    finrank 𝕜 U = k → (∀ j : Fin k, (j : ℕ) + 1 ≤ finrank 𝕜 (U ⊓ X j : Submodule 𝕜 E)) →
    ∃ v : Fin k → E, Orthonormal 𝕜 v ∧ (∀ j, v j ∈ X j) ∧
      Submodule.span 𝕜 (Set.range v) = U
  | 0, U, _, _, hU, _ => ⟨Fin.elim0, by simp [Orthonormal], fun j ↦ j.elim0, by
      simpa [eq_comm] using hU⟩
  | k + 1, U, _, X, hU, h => by
    have h0 := h 0
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U ⊓ X 0) fun hb ↦ by
      rw [hb, finrank_bot] at h0
      simp at h0
    set v₀ : E := (‖x‖⁻¹ : 𝕜) • x
    have hv₀ : ‖v₀‖ = 1 := norm_smul_inv_norm hx0
    have hv₀ne : v₀ ≠ 0 := by rintro h; simp [h] at hv₀
    have hv₀UX : v₀ ∈ U ⊓ X 0 := Submodule.smul_mem _ _ hx
    have hLU : 𝕜 ∙ v₀ ≤ U :=
      (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_inf.1 hv₀UX).1
    have hdim := Submodule.finrank_add_inf_finrank_orthogonal hLU
    rw [finrank_span_singleton hv₀ne] at hdim
    -- Recurse inside the orthogonal complement of `v₀` in `U`.
    obtain ⟨v, hvo, hvX, hvspan⟩ := exists_orthonormal_mem_span_eq (U := (𝕜 ∙ v₀)ᗮ ⊓ U)
      (X := X ∘ Fin.succ) (by omega) fun j ↦ by
        -- Both `(𝕜 ∙ v₀)ᗮ ⊓ U` and `U ⊓ X j.succ` lie in `U`, so they meet in dimension
        -- at least `k + (j + 2) - (k + 1)`.
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq ((𝕜 ∙ v₀)ᗮ ⊓ U) (U ⊓ X j.succ)
        have h2 := Submodule.finrank_mono (sup_le (inf_le_right : (𝕜 ∙ v₀)ᗮ ⊓ U ≤ U)
          (inf_le_left : U ⊓ X j.succ ≤ U))
        have h3 := Submodule.finrank_mono
          (inf_le_inf_left ((𝕜 ∙ v₀)ᗮ ⊓ U) (inf_le_right : U ⊓ X j.succ ≤ X j.succ))
        have h4 := h j.succ
        simp only [Fin.val_succ] at h4
        simp only [Function.comp_apply]
        omega
    have hvperp (j : Fin k) : v j ∈ (𝕜 ∙ v₀)ᗮ :=
      (Submodule.mem_inf.1 (hvspan ▸ Submodule.subset_span ⟨j, rfl⟩ : v j ∈ (𝕜 ∙ v₀)ᗮ ⊓ U)).1
    refine ⟨Fin.cons v₀ v, ?_, fun j ↦ ?_, ?_⟩
    · classical
      rw [orthonormal_iff_ite] at hvo ⊢
      intro a b
      refine Fin.cases (Fin.cases ?_ (fun b ↦ ?_) b) (fun a ↦ Fin.cases ?_ (fun b ↦ ?_) b) a
      · simp [inner_self_eq_norm_sq_to_K, hv₀]
      · simpa [(Fin.succ_ne_zero b).symm] using
          Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hvperp b)
      · simpa [Fin.succ_ne_zero a] using
          Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hvperp a)
      · simpa using hvo a b
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · simpa using (Submodule.mem_inf.1 hv₀UX).2
      · simpa using hvX j
    · rw [Fin.range_cons, Submodule.span_insert, hvspan]
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hLU

end TauCeti
