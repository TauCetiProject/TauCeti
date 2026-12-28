/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Finite frames: analysis, synthesis, frame and Gram operators

A finite family `v : ι → E` in an inner product space sits between `E` and the coefficient space
`EuclideanSpace 𝕜 ι` through two maps:

* the *analysis map* `x ↦ (⟪vᵢ, x⟫)ᵢ`, from `E` to coefficient space;
* the *synthesis map* `a ↦ ∑ᵢ aᵢ vᵢ`, from coefficient space to `E`.

They are adjoint to each other. Composing them in the two orders gives the *frame operator*
`x ↦ ∑ᵢ ⟪vᵢ, x⟫ vᵢ` on `E` and the *Gram operator* on coefficient space, whose matrix is Mathlib's
Gram matrix `Matrix.gram 𝕜 v`. Both are positive. They record the same quadratic data on opposite
carriers: the frame operator's form is `x ↦ ∑ᵢ ‖⟪vᵢ, x⟫‖²`, and since the two operators are
`A† A` and `A A†` for the analysis map `A`, their sorted eigenvalues agree through the smaller
dimension (`LinearMap.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint`).

This turns lower frame bounds into Gram-spectrum bounds and back: the inequality
`a ‖x‖² ≤ ∑ᵢ ‖⟪vᵢ, x⟫‖²` for all `x` holds exactly when the sorted Gram eigenvalues below
`finrank 𝕜 E` are at least `a`, provided the family has at least `finrank 𝕜 E` members.

For two finite families `u` and `v`, analysis by `u` after synthesis by `v` is their *overlap
operator*, whose matrix is `(⟪uᵢ, vⱼ⟫)ᵢⱼ`; on the diagonal it is the Gram operator.

A *Parseval frame* is a family whose frame operator is the identity. Its analysis map is an
isometry and its synthesis map a contraction. A weighted decomposition `∑ᵢ cᵢ ⟪uᵢ, x⟫ uᵢ = x` with
nonnegative weights, such as the contact-point decomposition of John's theorem, makes `√cᵢ • uᵢ` a
Parseval frame, which gives the synthesis bound `‖∑ᵢ cᵢ bᵢ uᵢ‖ ≤ (∑ᵢ cᵢ ‖bᵢ‖²)^(1/2)`.

The definitions and the algebraic identities need no finiteness of `E`. The comparisons with
adjoints need completeness (bounded-map forms) or finite dimension (linear-map forms), and those
with eigenvalues assume `E` finite-dimensional.

## Main declarations

* `TauCeti.analysisMap`, `TauCeti.synthesisMap`: the analysis and synthesis maps of a family.
* `TauCeti.inner_synthesisMap_left`, `TauCeti.adjoint_analysisMap`: synthesis is the adjoint of
  analysis.
* `TauCeti.linearIndependent_iff_injective_synthesisMap`: synthesis is injective exactly for a
  linearly independent family.
* `TauCeti.bijective_synthesisMap`: synthesis is bijective for a linearly independent spanning
  family.
* `TauCeti.bilinearComp_synthesisMap_eq_sum`: a bilinear form read through synthesis, expanded in
  coordinates.
* `TauCeti.frameOperator`, `TauCeti.gramOperator`: the frame and Gram operators.
* `TauCeti.frameOperator_eq_sum_smulRight`: the frame operator is the sum of the rank-one maps
  `x ↦ ⟪vᵢ, x⟫ vᵢ`.
* `TauCeti.gramOperator_eq_toEuclideanLin_gram`: the Gram operator is the Gram matrix acting on
  coefficient space.
* `Matrix.toEuclideanLin_mul_conjTranspose_eq_frameOperator`: `A * Aᴴ` represents the frame
  operator of the columns of `A`.
* `OrthonormalBasis.toMatrix_frameOperator`: in an orthonormal basis, the matrix of the frame
  operator is `A * Aᴴ`, where `A` is the matrix of the family. So the frame operator is `c I`
  exactly when `A * Aᴴ = c • 1`
  (`OrthonormalBasis.frameOperator_eq_smul_id_iff_toMatrix_mul_conjTranspose`).
* `TauCeti.trace_frameOperator`: in finite dimension the trace of the frame operator is `∑ᵢ ‖vᵢ‖²`.
* `TauCeti.frameOperator_eq_id_iff_sum_mul_conj`: a family of coordinate vectors is a Parseval
  frame exactly when its coordinates satisfy `∑ j, v j x * conj (v j y) = δ_{x y}`.
* `ContinuousLinearMap.frameOperator_comp`, `LinearMap.frameOperator_comp`: applying a map `G`
  to the family transports its frame operator to `G S G†`.
* `TauCeti.overlapOperator`: the overlap operator `a ↦ (⟪uᵢ, ∑ⱼ aⱼ vⱼ⟫)ᵢ` of two families,
  with matrix `(⟪uᵢ, vⱼ⟫)ᵢⱼ` (`TauCeti.overlapOperator_eq_toEuclideanLin`); swapping the families
  gives the adjoint (`TauCeti.adjoint_overlapOperator`), and it is `S_u† S_v`
  (`TauCeti.adjoint_synthesisMap_comp_synthesisMap`).
* `TauCeti.isPositive_frameOperator`, `TauCeti.isPositive_gramOperator`: both are positive.
* `TauCeti.norm_sum_inner_smul_le`, `TauCeti.norm_sum_inner_smul_le_of_forall_norm_mul_le`: the
  two-family upper bound `‖∑ i ∈ s, ⟪uᵢ, x⟫ wᵢ‖ ≤ (∑ i ∈ s, ‖uᵢ‖ ‖wᵢ‖) ‖x‖` and its uniform-bound
  form `‖∑ i ∈ s, ⟪uᵢ, x⟫ wᵢ‖ ≤ (card s) B ‖x‖`, specializing to the upper frame bounds
  `TauCeti.norm_frameOperator_apply_le` (`‖Sᵥ x‖ ≤ (∑ᵢ ‖vᵢ‖²) ‖x‖`) and
  `TauCeti.norm_frameOperator_apply_le_of_forall_norm_sq_le` (`‖Sᵥ x‖ ≤ (card ι) B ‖x‖`).
* `TauCeti.frameOperator_eq_zero_iff`: the frame operator is zero only for the zero family.
* `TauCeti.gram_mul_gram_of_frameOperator_eq_smul_id`: if the frame operator is `c I`, then the
  Gram matrix `G` satisfies `G * G = c • G`.
* `TauCeti.span_range_eq_top_of_frameOperator_eq_smul_id`: if the frame operator is `c I` with
  `c ≠ 0`, then the family spans the space.
* `TauCeti.mul_finrank_eq_sum_norm_sq_of_frameOperator_eq_smul_id`: if the frame operator is `c I`,
  then `c * finrank 𝕜 E = ∑ᵢ ‖vᵢ‖²`.
* `OrthonormalBasis.frameOperator_eq_id`: an orthonormal basis has the identity as frame
  operator.
* `TauCeti.exists_orthonormalBasis_of_frameOperator_eq_id`: a unit-norm Parseval frame is an
  orthonormal basis with the same vectors.
* `OrthonormalBasis.synthesisMap_eq_repr_symm`: the synthesis map of an orthonormal basis is the
  inverse of its coordinate map.
* `TauCeti.norm_analysisMap_sq`: `‖analysis x‖² = ∑ᵢ ‖⟪vᵢ, x⟫‖²`.
* `TauCeti.norm_analysisMap_of_frameOperator_eq_id`,
  `TauCeti.norm_synthesisMap_le_of_frameOperator_eq_id`: for a Parseval frame, analysis is an
  isometry and synthesis a contraction.
* `TauCeti.frameOperator_sqrt_smul_eq_id`: a weighted decomposition of the identity gives a
  Parseval frame.
* `TauCeti.norm_sum_mul_smul_le_sqrt`, `TauCeti.norm_sum_mul_smul_le_sqrt_mul`: the resulting
  bounds on weighted combinations.
* `TauCeti.inner_eq_sum_mul_inner_mul_inner`, `TauCeti.sum_mul_norm_sq_eq_finrank`: a weighted
  decomposition `∑ᵢ cᵢ ⟪vᵢ, x⟫ vᵢ = x` expands inner products as `∑ᵢ cᵢ ⟪x, vᵢ⟫ ⟪vᵢ, y⟫`,
  and its weighted squared norms add up to the dimension.
* `TauCeti.eigenvalues_frameOperator_eq_eigenvalues_gramOperator`: the two sorted spectra agree
  through the smaller dimension.
* `TauCeti.le_eigenvalues_gramOperator`: a lower frame bound `a` bounds the Gram eigenvalues
  below `finrank 𝕜 E` from below by `a`.
* `TauCeti.mul_norm_sq_le_sum_norm_inner_sq_of_le_eigenvalues_gramOperator`: conversely, such
  a Gram-spectrum bound gives the lower frame bound when the family has at least `finrank 𝕜 E`
  members.

## References

* O. Christensen, *An Introduction to Frames and Riesz Bases*, second edition, Birkhäuser, 2016,
  Chapter 1 (frames in finite-dimensional inner product spaces, the frame operator and the
  Gram matrix).
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-! ### Analysis and synthesis -/

variable (𝕜) in
/-- The analysis map `x ↦ (⟪vᵢ, x⟫)ᵢ` of a finite family `v`, from the ambient space to
coefficient space. -/
noncomputable def analysisMap (v : ι → E) : E →ₗ[𝕜] EuclideanSpace 𝕜 ι where
  toFun x := WithLp.toLp 2 fun i ↦ ⟪v i, x⟫_𝕜
  map_add' x y := by ext i; simp [inner_add_right]
  map_smul' c x := by ext i; simp [inner_smul_right]

variable (𝕜) in
/-- The synthesis map `a ↦ ∑ᵢ aᵢ vᵢ` of a finite family `v`, from coefficient space to the ambient
space. -/
noncomputable def synthesisMap (v : ι → E) : EuclideanSpace 𝕜 ι →ₗ[𝕜] E :=
  Fintype.linearCombination 𝕜 v ∘ₗ (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).toLinearMap

/-- The range of synthesis is the span of the finite family. -/
theorem range_synthesisMap (v : ι → E) :
    LinearMap.range (synthesisMap 𝕜 v) = Submodule.span 𝕜 (Set.range v) := by
  rw [synthesisMap, LinearEquiv.range_comp, Fintype.range_linearCombination]

omit [Fintype ι] in
@[simp]
theorem analysisMap_apply (v : ι → E) (x : E) (i : ι) : analysisMap 𝕜 v x i = ⟪v i, x⟫_𝕜 :=
  (rfl)

@[simp]
theorem synthesisMap_apply (v : ι → E) (a : EuclideanSpace 𝕜 ι) :
    synthesisMap 𝕜 v a = ∑ i, a i • v i := by
  simp [synthesisMap, Fintype.linearCombination_apply]

/-- A finite family is linearly independent exactly when its synthesis map is injective. -/
theorem linearIndependent_iff_injective_synthesisMap (v : ι → E) :
    LinearIndependent 𝕜 v ↔ Function.Injective (synthesisMap 𝕜 v) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination, synthesisMap, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, EquivLike.injective_comp]

theorem synthesisMap_single [DecidableEq ι] (v : ι → E) (i : ι) (c : 𝕜) :
    synthesisMap 𝕜 v (EuclideanSpace.single i c) = c • v i := by
  simp

/-- The synthesis map of a linearly independent family spanning the space is bijective. -/
theorem bijective_synthesisMap {v : ι → E} (hv : LinearIndependent 𝕜 v)
    (hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range v)) : Function.Bijective (synthesisMap 𝕜 v) :=
  ⟨(linearIndependent_iff_injective_synthesisMap v).mp hv,
    LinearMap.range_eq_top.mp ((range_synthesisMap v).trans (top_unique hsp))⟩

/-- A bilinear form read through the synthesis map of a family is the sum of its values on pairs
of members of the family times the elementary bilinear forms. -/
theorem bilinearComp_synthesisMap_eq_sum (Q : E →L[𝕜] E →L[𝕜] 𝕜) (v : ι → E) :
    Q.bilinearComp (synthesisMap 𝕜 v).toContinuousLinearMap
        (synthesisMap 𝕜 v).toContinuousLinearMap =
      ∑ i, ∑ j, Q (v i) (v j) •
        (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).smulRight
          (EuclideanSpace.proj j : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) := by
  ext u w
  simp only [LinearMap.coe_toContinuousLinearMap', synthesisMap_apply,
    ContinuousLinearMap.bilinearComp_apply, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The synthesis map is adjoint to the analysis map:
`⟪∑ᵢ aᵢ vᵢ, x⟫ = ⟪a, (⟪vᵢ, x⟫)ᵢ⟫`. -/
theorem inner_synthesisMap_left (v : ι → E) (a : EuclideanSpace 𝕜 ι) (x : E) :
    ⟪synthesisMap 𝕜 v a, x⟫_𝕜 = ⟪a, analysisMap 𝕜 v x⟫_𝕜 := by
  simp [sum_inner, inner_smul_left, PiLp.inner_apply, mul_comm]

/-- `‖analysis x‖² = ∑ᵢ ‖⟪vᵢ, x⟫‖²`. -/
theorem norm_analysisMap_sq (v : ι → E) (x : E) :
    ‖analysisMap 𝕜 v x‖ ^ 2 = ∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-! ### The frame and Gram operators -/

variable (𝕜) in
/-- The frame operator `x ↦ ∑ᵢ ⟪vᵢ, x⟫ vᵢ` of a finite family: synthesis after analysis. -/
noncomputable def frameOperator (v : ι → E) : E →ₗ[𝕜] E :=
  synthesisMap 𝕜 v ∘ₗ analysisMap 𝕜 v

variable (𝕜) in
/-- The Gram operator of a finite family on coefficient space: analysis after synthesis. Its
matrix is the Gram matrix `Matrix.gram 𝕜 v` (`TauCeti.gramOperator_eq_toEuclideanLin_gram`). -/
noncomputable def gramOperator (v : ι → E) : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι :=
  analysisMap 𝕜 v ∘ₗ synthesisMap 𝕜 v

theorem frameOperator_def (v : ι → E) :
    frameOperator 𝕜 v = synthesisMap 𝕜 v ∘ₗ analysisMap 𝕜 v :=
  (rfl)

theorem gramOperator_def (v : ι → E) :
    gramOperator 𝕜 v = analysisMap 𝕜 v ∘ₗ synthesisMap 𝕜 v :=
  (rfl)

@[simp]
theorem frameOperator_apply (v : ι → E) (x : E) :
    frameOperator 𝕜 v x = ∑ i, ⟪v i, x⟫_𝕜 • v i := by
  simp [frameOperator_def]

/-- The frame operator of a family is the sum of the rank-one maps `x ↦ ⟪vᵢ, x⟫ vᵢ`. -/
theorem frameOperator_eq_sum_smulRight (v : ι → E) :
    frameOperator 𝕜 v = ∑ i, (innerₛₗ 𝕜 (v i)).smulRight (v i) := by
  ext x
  simp

/-- The frame operator of the concatenation is the sum of the two frame operators. -/
@[simp] theorem frameOperator_sum_elim {κ : Type*} [Fintype κ] (u : ι → E) (v : κ → E) :
    frameOperator 𝕜 (Sum.elim u v) = frameOperator 𝕜 u + frameOperator 𝕜 v := by
  ext x
  simp [Fintype.sum_sum_type]

/-- Indexing each vector by a second, independent index repeats its contribution to the
frame operator once per element of that index type. -/
@[simp] theorem frameOperator_comp_snd (u : ι → E) (κ : Type*) [Fintype κ] :
    frameOperator 𝕜 (u ∘ (Prod.snd : κ × ι → ι)) = Fintype.card κ • frameOperator 𝕜 u := by
  ext x
  simp [Fintype.sum_prod_type, Finset.smul_sum, smul_comm (Fintype.card κ)]

@[simp]
theorem gramOperator_apply (v : ι → E) (a : EuclideanSpace 𝕜 ι) (i : ι) :
    gramOperator 𝕜 v a i = ∑ j, ⟪v i, v j⟫_𝕜 * a j := by
  simp [gramOperator_def, mul_comm]

/-- The Gram operator is the Gram matrix `Matrix.gram 𝕜 v` acting on coefficient space. -/
theorem gramOperator_eq_toEuclideanLin_gram [DecidableEq ι] (v : ι → E) :
    gramOperator 𝕜 v = Matrix.toEuclideanLin (Matrix.gram 𝕜 v) := by
  ext a i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.gram_apply]

open scoped Matrix in
/-- In an orthonormal basis, the matrix of the frame operator of a family is `A * Aᴴ`, where `A` is
the matrix of the coordinates of the family, with one column for each vector. -/
theorem _root_.OrthonormalBasis.toMatrix_frameOperator {m : Type*} [Fintype m] [DecidableEq m]
    (b : OrthonormalBasis m 𝕜 E) (v : ι → E) :
    LinearMap.toMatrix b.toBasis b.toBasis (frameOperator 𝕜 v) =
      b.toBasis.toMatrix v * (b.toBasis.toMatrix v)ᴴ := by
  ext p q
  simp [LinearMap.toMatrix_apply, Matrix.mul_apply, Module.Basis.toMatrix_apply,
    OrthonormalBasis.repr_apply_apply, mul_comm]

open scoped Matrix in
/-- For the matrix `A` of the coordinates of a family in an orthonormal basis, with one column for
each vector, the frame operator of the family is `c` times the identity exactly when
`A * Aᴴ = c • 1`. -/
theorem _root_.OrthonormalBasis.frameOperator_eq_smul_id_iff_toMatrix_mul_conjTranspose {m : Type*}
    [Fintype m] [DecidableEq m] (b : OrthonormalBasis m 𝕜 E) (v : ι → E) (c : 𝕜) :
    frameOperator 𝕜 v = c • LinearMap.id ↔
      b.toBasis.toMatrix v * (b.toBasis.toMatrix v)ᴴ = c • 1 := by
  rw [← (LinearMap.toMatrix b.toBasis b.toBasis).injective.eq_iff, map_smul,
    LinearMap.toMatrix_id, b.toMatrix_frameOperator]

open scoped Matrix in
/-- The frame operator of the columns of `A` is represented by `A * Aᴴ` in the standard
orthonormal basis. -/
theorem _root_.Matrix.toEuclideanLin_mul_conjTranspose_eq_frameOperator {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n 𝕜) :
    (A * Aᴴ).toEuclideanLin = frameOperator 𝕜 (fun j ↦ WithLp.toLp 2 (A.col j)) := by
  let b := EuclideanSpace.basisFun m 𝕜
  have hA : b.toBasis.toMatrix (fun j ↦ WithLp.toLp 2 (A.col j)) = A := by
    ext i j
    simp [b, Module.Basis.toMatrix_apply]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← Matrix.toLin_toMatrix b.toBasis b.toBasis (frameOperator 𝕜 _), b.toMatrix_frameOperator, hA]

open scoped ComplexConjugate in
/-- A finite family in `EuclideanSpace 𝕜 m` is a Parseval frame exactly when its coordinates
satisfy `∑ j, v j x * conj (v j y) = δ_{x y}`. -/
theorem frameOperator_eq_id_iff_sum_mul_conj {m : Type*} [Fintype m] [DecidableEq m]
    {v : ι → EuclideanSpace 𝕜 m} :
    frameOperator 𝕜 v = LinearMap.id ↔
      ∀ x y, ∑ j, v j x * conj (v j y) = if x = y then 1 else 0 := by
  have h := (EuclideanSpace.basisFun m 𝕜).frameOperator_eq_smul_id_iff_toMatrix_mul_conjTranspose
    v 1
  rw [one_smul, one_smul, ← Matrix.ext_iff] at h
  simpa [Matrix.mul_apply, Matrix.one_apply, Module.Basis.toMatrix_apply] using h

/-- The sesquilinear form of the frame operator is the inner product of analysis
coefficients. -/
theorem inner_frameOperator_left (v : ι → E) (x y : E) :
    ⟪frameOperator 𝕜 v x, y⟫_𝕜 = ⟪analysisMap 𝕜 v x, analysisMap 𝕜 v y⟫_𝕜 := by
  rw [frameOperator_def, LinearMap.comp_apply, inner_synthesisMap_left]

/-- The sesquilinear form of the Gram operator is the inner product of the synthesized
vectors. -/
theorem inner_gramOperator_right (v : ι → E) (a b : EuclideanSpace 𝕜 ι) :
    ⟪a, gramOperator 𝕜 v b⟫_𝕜 = ⟪synthesisMap 𝕜 v a, synthesisMap 𝕜 v b⟫_𝕜 :=
  (inner_synthesisMap_left v a _).symm

/-- The quadratic form of the frame operator is `x ↦ ∑ᵢ ‖⟪vᵢ, x⟫‖²`. -/
theorem re_inner_frameOperator_apply_self (v : ι → E) (x : E) :
    RCLike.re ⟪frameOperator 𝕜 v x, x⟫_𝕜 = ∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  rw [inner_frameOperator_left, inner_self_eq_norm_sq, norm_analysisMap_sq]

/-- The frame operator is symmetric. -/
theorem isSymmetric_frameOperator (v : ι → E) : (frameOperator 𝕜 v).IsSymmetric := fun x y ↦ by
  rw [inner_frameOperator_left, ← inner_conj_symm x, inner_frameOperator_left, inner_conj_symm]

/-- The frame operator is positive. -/
theorem isPositive_frameOperator (v : ι → E) : (frameOperator 𝕜 v).IsPositive :=
  ⟨isSymmetric_frameOperator v, fun x ↦ by
    rw [re_inner_frameOperator_apply_self]
    positivity⟩

/-- The Gram operator is positive. -/
theorem isPositive_gramOperator (v : ι → E) : (gramOperator 𝕜 v).IsPositive := by
  classical
  rw [gramOperator_eq_toEuclideanLin_gram, Matrix.isPositive_toEuclideanLin_iff]
  exact Matrix.posSemidef_gram 𝕜 v

/-- The Gram operator is symmetric. -/
theorem isSymmetric_gramOperator (v : ι → E) : (gramOperator 𝕜 v).IsSymmetric :=
  (isPositive_gramOperator v).isSymmetric

/-! ### The upper frame bound -/

omit [Fintype ι] in
/-- A finite sum of rank-one operators `x ↦ ∑ i ∈ s, ⟪u i, x⟫ w i` is bounded by
`∑ i ∈ s, ‖u i‖ ‖w i‖`: `‖∑ i ∈ s, ⟪u i, x⟫ w i‖ ≤ (∑ i ∈ s, ‖u i‖ ‖w i‖) ‖x‖`. -/
theorem norm_sum_inner_smul_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (s : Finset ι) (u : ι → E) (w : ι → F) (x : E) :
    ‖∑ i ∈ s, ⟪u i, x⟫_𝕜 • w i‖ ≤ (∑ i ∈ s, ‖u i‖ * ‖w i‖) * ‖x‖ := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul]
  calc ‖⟪u i, x⟫_𝕜‖ * ‖w i‖
      ≤ ‖u i‖ * ‖x‖ * ‖w i‖ := by gcongr; exact norm_inner_le_norm (u i) x
    _ = ‖u i‖ * ‖w i‖ * ‖x‖ := by ring

omit [Fintype ι] in
/-- If `‖uᵢ‖ ‖wᵢ‖ ≤ B` for every `i ∈ s`, then
`‖∑ i ∈ s, ⟪u i, x⟫ w i‖ ≤ s.card * B * ‖x‖`. -/
theorem norm_sum_inner_smul_le_of_forall_norm_mul_le {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Finset ι} {u : ι → E} {w : ι → F} {B : ℝ}
    (h : ∀ i ∈ s, ‖u i‖ * ‖w i‖ ≤ B) (x : E) :
    ‖∑ i ∈ s, ⟪u i, x⟫_𝕜 • w i‖ ≤ (s.card : ℝ) * B * ‖x‖ := by
  refine (norm_sum_inner_smul_le s u w x).trans ?_
  gcongr
  simpa using Finset.sum_le_card_nsmul s (fun i ↦ ‖u i‖ * ‖w i‖) B h

/-- The frame operator is bounded by the total squared norm of the family:
`‖∑ᵢ ⟪vᵢ, x⟫ vᵢ‖ ≤ (∑ᵢ ‖vᵢ‖²) ‖x‖`. So `∑ᵢ ‖vᵢ‖²` bounds its operator norm. -/
theorem norm_frameOperator_apply_le (v : ι → E) (x : E) :
    ‖frameOperator 𝕜 v x‖ ≤ (∑ i, ‖v i‖ ^ 2) * ‖x‖ := by
  simpa [frameOperator_apply, sq] using norm_sum_inner_smul_le Finset.univ v v x

/-- If the vectors of the family are uniformly bounded, `‖vᵢ‖² ≤ B`, the frame operator is bounded
by `(card ι) B`: `‖∑ᵢ ⟪vᵢ, x⟫ vᵢ‖ ≤ (card ι) B ‖x‖`. -/
theorem norm_frameOperator_apply_le_of_forall_norm_sq_le {v : ι → E} {B : ℝ}
    (hv : ∀ i, ‖v i‖ ^ 2 ≤ B) (x : E) :
    ‖frameOperator 𝕜 v x‖ ≤ (Fintype.card ι : ℝ) * B * ‖x‖ := by
  simpa [frameOperator_apply] using
    norm_sum_inner_smul_le_of_forall_norm_mul_le (s := Finset.univ) (u := v) (w := v)
      (fun i _ ↦ by simpa [sq] using hv i) x

/-! ### Transport of frame operators along maps -/

section Transport

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Applying a bounded map `G` between Hilbert spaces to the vectors of a family transports its
frame operator to `G S G†`. The family need not be tight or span the source.

This is the frame expansion in `New.Data.comparisonOp_eq_sum` in
`grh/src/New/OneLift/LiftVolumeHeight.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
`72fead102f663d5c7a407964a13dc0cf9d977207`. -/
theorem _root_.ContinuousLinearMap.frameOperator_comp [CompleteSpace E] [CompleteSpace F]
    (G : E →L[𝕜] F) (v : ι → E) :
    frameOperator 𝕜 (G ∘ v) =
      G.toLinearMap ∘ₗ frameOperator 𝕜 v ∘ₗ (ContinuousLinearMap.adjoint G).toLinearMap := by
  ext x
  simp [frameOperator_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Applying a linear map `G` between finite-dimensional spaces to the vectors of a family
transports its frame operator to `G S G†`. -/
theorem _root_.LinearMap.frameOperator_comp [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (G : E →ₗ[𝕜] F) (v : ι → E) :
    frameOperator 𝕜 (G ∘ v) = G ∘ₗ frameOperator 𝕜 v ∘ₗ G.adjoint := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  rw [LinearMap.adjoint_eq_toCLM_adjoint]
  simpa using G.toContinuousLinearMap.frameOperator_comp v

end Transport

/-! ### The overlap operator of two families -/

section Overlap

variable {κ : Type*} [Fintype κ]

variable (𝕜) in
omit [Fintype ι] in
/-- The overlap operator of finite families `u : ι → E` and `v : κ → E`: analysis by `u` after
synthesis by `v`, with matrix `(⟪uᵢ, vⱼ⟫)ᵢⱼ` (`TauCeti.overlapOperator_eq_toEuclideanLin`). On the
diagonal it is the Gram operator (`TauCeti.overlapOperator_self`). -/
noncomputable def overlapOperator (u : ι → E) (v : κ → E) :
    EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 ι :=
  analysisMap 𝕜 u ∘ₗ synthesisMap 𝕜 v

omit [Fintype ι] in
theorem overlapOperator_def (u : ι → E) (v : κ → E) :
    overlapOperator 𝕜 u v = analysisMap 𝕜 u ∘ₗ synthesisMap 𝕜 v :=
  (rfl)

omit [Fintype ι] in
/-- The `i`-th coordinate of the overlap operator applied to `a` is `∑ⱼ ⟪uᵢ, vⱼ⟫ aⱼ`, the
matrix `(⟪uᵢ, vⱼ⟫)ᵢⱼ` acting on the coefficients `a`. -/
@[simp]
theorem overlapOperator_apply (u : ι → E) (v : κ → E) (a : EuclideanSpace 𝕜 κ) (i : ι) :
    overlapOperator 𝕜 u v a i = ∑ j, ⟪u i, v j⟫_𝕜 * a j := by
  simp [overlapOperator_def, mul_comm]

omit [Fintype ι] in
/-- The overlap operator sends the `j`-th coordinate vector, scaled by `c`, to `c` times the
coefficients `(⟪uᵢ, vⱼ⟫)ᵢ` of `vⱼ`. -/
@[simp]
theorem overlapOperator_single [DecidableEq κ] (u : ι → E) (v : κ → E) (j : κ) (c : 𝕜) :
    overlapOperator 𝕜 u v (EuclideanSpace.single j c) = c • analysisMap 𝕜 u (v j) := by
  rw [overlapOperator_def, LinearMap.comp_apply, synthesisMap_single, map_smul]

omit [Fintype ι] in
/-- The overlap operator is the matrix `(⟪uᵢ, vⱼ⟫)ᵢⱼ` acting on coefficient space. -/
theorem overlapOperator_eq_toEuclideanLin [DecidableEq κ] (u : ι → E) (v : κ → E) :
    overlapOperator 𝕜 u v = Matrix.toEuclideanLin (Matrix.of fun i j ↦ ⟪u i, v j⟫_𝕜) := by
  ext a i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The overlap operator of a family with itself is its Gram operator. -/
@[simp]
theorem overlapOperator_self (v : ι → E) : overlapOperator 𝕜 v v = gramOperator 𝕜 v := by
  rw [overlapOperator_def, gramOperator_def]

/-- The overlap operators in the two orders are adjoint to each other:
`⟪O_{v,u} b, a⟫ = ⟪b, O_{u,v} a⟫`. -/
theorem inner_overlapOperator_left (u : ι → E) (v : κ → E) (b : EuclideanSpace 𝕜 ι)
    (a : EuclideanSpace 𝕜 κ) :
    ⟪overlapOperator 𝕜 v u b, a⟫_𝕜 = ⟪b, overlapOperator 𝕜 u v a⟫_𝕜 := by
  rw [overlapOperator_def, overlapOperator_def, LinearMap.comp_apply, LinearMap.comp_apply,
    ← inner_synthesisMap_left u b, ← inner_conj_symm (synthesisMap 𝕜 u b),
    inner_synthesisMap_left v a, inner_conj_symm]

/-- Swapping the two families gives the adjoint overlap operator. -/
@[simp]
theorem adjoint_overlapOperator (u : ι → E) (v : κ → E) :
    LinearMap.adjoint (overlapOperator 𝕜 u v) = overlapOperator 𝕜 v u :=
  ((LinearMap.eq_adjoint_iff _ _).mpr (inner_overlapOperator_left u v)).symm

end Overlap

/-! ### Frame operators that are multiples of the identity -/

/-- The frame operator of the zero family is zero. -/
@[to_fun (attr := simp) frameOperator_fun_zero]
theorem frameOperator_zero : frameOperator 𝕜 (0 : ι → E) = 0 := by
  ext
  simp

/-- The frame operator of a family is zero exactly when all its vectors are. -/
@[simp]
theorem frameOperator_eq_zero_iff {v : ι → E} : frameOperator 𝕜 v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h, frameOperator_zero]⟩
  have hi := (re_inner_frameOperator_apply_self (𝕜 := 𝕜) v (v i)).symm
  rw [h, LinearMap.zero_apply, inner_zero_left, map_zero, Finset.sum_sq_eq_zero_iff] at hi
  simpa using hi i (Finset.mem_univ i)

/-- If the frame operator of a family is `c` times the identity, then its Gram matrix `G`
satisfies `G * G = c • G`. -/
theorem gram_mul_gram_of_frameOperator_eq_smul_id {v : ι → E} {c : 𝕜}
    (h : frameOperator 𝕜 v = c • LinearMap.id) :
    Matrix.gram 𝕜 v * Matrix.gram 𝕜 v = c • Matrix.gram 𝕜 v := by
  ext i k
  have hk : ∑ j, ⟪v j, v k⟫_𝕜 • v j = c • v k := by
    simpa [frameOperator_apply] using congr($h (v k))
  rw [Matrix.smul_apply, Matrix.gram_apply, smul_eq_mul, ← inner_smul_right, ← hk, inner_sum]
  simp only [Matrix.mul_apply, Matrix.gram_apply, inner_smul_right, mul_comm]

/-- If the frame operator of a family is a nonzero multiple of the identity, then the family
spans the space. -/
theorem span_range_eq_top_of_frameOperator_eq_smul_id {v : ι → E} {c : 𝕜} (hc : c ≠ 0)
    (h : frameOperator 𝕜 v = c • LinearMap.id) : Submodule.span 𝕜 (Set.range v) = ⊤ := by
  have hle := LinearMap.range_comp_le_range (analysisMap 𝕜 v) (synthesisMap 𝕜 v)
  rw [← frameOperator_def, h, LinearMap.range_smul _ _ hc, LinearMap.range_id,
    range_synthesisMap] at hle
  exact top_unique hle

/-- In finite dimension, the trace of the frame operator of a family is the sum of the squared
norms. -/
@[simp]
theorem trace_frameOperator [FiniteDimensional 𝕜 E] (v : ι → E) :
    LinearMap.trace 𝕜 E (frameOperator 𝕜 v) = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp [frameOperator_eq_sum_smulRight, LinearMap.trace_smulRight, inner_self_eq_norm_sq_to_K]

/-- If the frame operator of a family is `c` times the identity, then `c * finrank 𝕜 E` is the sum
of the squared norms, where `finrank 𝕜 E` is `0` for an infinite-dimensional space. So in positive
finite dimension the norms determine `c`. -/
theorem mul_finrank_eq_sum_norm_sq_of_frameOperator_eq_smul_id {v : ι → E} {c : 𝕜}
    (h : frameOperator 𝕜 v = c • LinearMap.id) :
    c * finrank 𝕜 E = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, frameOperator_eq_zero_iff] at h
    simp [h]
  have : FiniteDimensional 𝕜 E := Module.finite_def.2 <|
    span_range_eq_top_of_frameOperator_eq_smul_id hc h ▸ Submodule.fg_span (Set.finite_range v)
  rw [← trace_frameOperator, h, map_smul, LinearMap.trace_id, smul_eq_mul]

/-! ### Parseval frames -/

/-- A finite Parseval frame of unit vectors is an orthonormal basis with the same vectors. -/
theorem exists_orthonormalBasis_of_frameOperator_eq_id {v : ι → E} (hv : ∀ i, ‖v i‖ = 1)
    (hframe : frameOperator 𝕜 v = LinearMap.id) : ∃ b : OrthonormalBasis ι 𝕜 E, ⇑b = v := by
  classical
  have hon : Orthonormal 𝕜 v := by
    refine ⟨hv, fun i j hij ↦ ?_⟩
    -- The diagonal term accounts for the whole Parseval sum at `v j`.
    have hsq := (re_inner_frameOperator_apply_self (𝕜 := 𝕜) v (v j)).symm
    rw [hframe, LinearMap.id_apply, inner_self_eq_norm_sq, hv j, one_pow] at hsq
    have hdiag : ‖⟪v j, v j⟫_𝕜‖ ^ 2 = 1 := by
      rw [inner_self_eq_one_of_norm_eq_one (hv j), norm_one, one_pow]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hdiag, add_eq_right] at hsq
    exact norm_eq_zero.mp ((Finset.sum_sq_eq_zero_iff _ _).mp hsq i
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
  have hspan := span_range_eq_top_of_frameOperator_eq_smul_id one_ne_zero <|
    hframe.trans (one_smul 𝕜 _).symm
  exact ⟨OrthonormalBasis.mk hon hspan.ge, OrthonormalBasis.coe_mk _ _⟩

/-- A family whose frame operator is the identity, a *Parseval frame*, has an isometric analysis
map: `‖(⟪vᵢ, x⟫)ᵢ‖ = ‖x‖`. -/
theorem norm_analysisMap_of_frameOperator_eq_id {v : ι → E}
    (hv : frameOperator 𝕜 v = LinearMap.id) (x : E) : ‖analysisMap 𝕜 v x‖ = ‖x‖ := by
  have h := re_inner_frameOperator_apply_self (𝕜 := 𝕜) v x
  rw [hv, LinearMap.id_apply, inner_self_eq_norm_sq, ← norm_analysisMap_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h.symm

/-- The synthesis map of a Parseval frame is a contraction: `‖∑ᵢ aᵢ vᵢ‖ ≤ ‖a‖`. -/
theorem norm_synthesisMap_le_of_frameOperator_eq_id {v : ι → E}
    (hv : frameOperator 𝕜 v = LinearMap.id) (a : EuclideanSpace 𝕜 ι) :
    ‖synthesisMap 𝕜 v a‖ ≤ ‖a‖ := by
  set y := synthesisMap 𝕜 v a
  have h : ‖y‖ ^ 2 ≤ ‖a‖ * ‖y‖ :=
    calc ‖y‖ ^ 2 = RCLike.re ⟪y, y⟫_𝕜 := (inner_self_eq_norm_sq y).symm
      _ = RCLike.re ⟪a, analysisMap 𝕜 v y⟫_𝕜 := by rw [inner_synthesisMap_left]
      _ ≤ ‖a‖ * ‖analysisMap 𝕜 v y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ = ‖a‖ * ‖y‖ := by rw [norm_analysisMap_of_frameOperator_eq_id hv]
  nlinarith [norm_nonneg y, norm_nonneg a]

/-- A decomposition `∑ᵢ cᵢ ⟪uᵢ, x⟫ uᵢ = x` of every vector, with nonnegative weights `cᵢ`, makes
the rescaled family `√cᵢ • uᵢ` a Parseval frame. -/
theorem frameOperator_sqrt_smul_eq_id {u : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ x, ∑ i, (c i : 𝕜) • ⟪u i, x⟫_𝕜 • u i = x) :
    frameOperator 𝕜 (fun i ↦ (√(c i) : 𝕜) • u i) = LinearMap.id := by
  ext x
  rw [frameOperator_apply, LinearMap.id_apply]
  conv_rhs => rw [← h x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_ofReal, smul_smul, smul_smul, mul_right_comm,
    ← RCLike.ofReal_mul, Real.mul_self_sqrt (hc i)]

/-- **Synthesis bound for a weighted Parseval decomposition.** If `∑ᵢ cᵢ ⟪uᵢ, x⟫ uᵢ = x` for every
`x`, with nonnegative weights `cᵢ`, then `‖∑ᵢ cᵢ bᵢ uᵢ‖ ≤ (∑ᵢ cᵢ ‖bᵢ‖²)^(1/2)` for all
coefficients `bᵢ`. -/
theorem norm_sum_mul_smul_le_sqrt {u : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ x, ∑ i, (c i : 𝕜) • ⟪u i, x⟫_𝕜 • u i = x) (b : ι → 𝕜) :
    ‖∑ i, ((c i : 𝕜) * b i) • u i‖ ≤ √(∑ i, c i * ‖b i‖ ^ 2) := by
  have hS := norm_synthesisMap_le_of_frameOperator_eq_id (frameOperator_sqrt_smul_eq_id hc h)
    (WithLp.toLp 2 fun i ↦ (√(c i) : 𝕜) * b i)
  convert hS using 2
  · rw [synthesisMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.toLp_apply, smul_smul, mul_right_comm, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt (hc i)]
  · rw [EuclideanSpace.norm_eq]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [PiLp.toLp_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hc i)]

/-- If `∑ᵢ cᵢ ⟪uᵢ, x⟫ uᵢ = x` for every `x`, with nonnegative weights `cᵢ`, then combinations
with coefficients of norm at most `B` satisfy `‖∑ᵢ cᵢ bᵢ uᵢ‖ ≤ √(∑ᵢ cᵢ) B`. -/
theorem norm_sum_mul_smul_le_sqrt_mul {u : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ x, ∑ i, (c i : 𝕜) • ⟪u i, x⟫_𝕜 • u i = x) {b : ι → 𝕜} {B : ℝ}
    (hb : ∀ i, ‖b i‖ ≤ B) : ‖∑ i, ((c i : 𝕜) * b i) • u i‖ ≤ √(∑ i, c i) * B := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb i₀)
  refine (norm_sum_mul_smul_le_sqrt hc h b).trans ?_
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ hc i), Finset.sum_mul]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2) (hc i))

/-- **Pairing a weighted decomposition of the identity.** If `∑ᵢ cᵢ ⟪vᵢ, x⟫ vᵢ = x` for every
`x`, then `⟪x, y⟫ = ∑ᵢ cᵢ ⟪x, vᵢ⟫ ⟪vᵢ, y⟫` for all `x` and `y`. -/
theorem inner_eq_sum_mul_inner_mul_inner {v : ι → E} {c : ι → ℝ}
    (hdec : ∀ x, ∑ i, (c i : 𝕜) • ⟪v i, x⟫_𝕜 • v i = x) (x y : E) :
    ⟪x, y⟫_𝕜 = ∑ i, (c i : 𝕜) * ⟪x, v i⟫_𝕜 * ⟪v i, y⟫_𝕜 := by
  conv_lhs => rw [← hdec x]
  simp only [sum_inner, inner_smul_left, RCLike.conj_ofReal, inner_conj_symm, mul_assoc]

/-- **The weighted squared norms of a decomposition of the identity add up to the dimension.**
If `∑ᵢ cᵢ ⟪vᵢ, x⟫ vᵢ = x` for every `x`, then `∑ᵢ cᵢ ‖vᵢ‖² = finrank 𝕜 E`: this is the trace of
the identity. For unit vectors `vᵢ` it says `∑ᵢ cᵢ = finrank 𝕜 E`. The decomposition forces `E`
to be finite-dimensional. -/
theorem sum_mul_norm_sq_eq_finrank {v : ι → E} {c : ι → ℝ}
    (hdec : ∀ x, ∑ i, (c i : 𝕜) • ⟪v i, x⟫_𝕜 • v i = x) :
    ∑ i, c i * ‖v i‖ ^ 2 = finrank 𝕜 E := by
  -- `E` is finite-dimensional, being spanned by the finitely many `v i`.
  have : FiniteDimensional 𝕜 E := Module.Finite.of_surjective (Fintype.linearCombination 𝕜 v)
    fun x ↦ ⟨fun i ↦ (c i : 𝕜) * ⟪v i, x⟫_𝕜, by
      simpa only [Fintype.linearCombination_apply, smul_smul] using hdec x⟩
  let b := stdOrthonormalBasis 𝕜 E
  -- Expand `‖v i‖²` in `b`, then pair the decomposition of each `b k` with itself.
  have key : ((∑ i, c i * ‖v i‖ ^ 2 : ℝ) : 𝕜) = finrank 𝕜 E :=
    calc ((∑ i, c i * ‖v i‖ ^ 2 : ℝ) : 𝕜)
        = ∑ i, (c i : 𝕜) * ∑ k, ⟪v i, b k⟫_𝕜 * ⟪b k, v i⟫_𝕜 := by
          push_cast
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [b.sum_inner_mul_inner, inner_self_eq_norm_sq_to_K]
      _ = ∑ k, ⟪b k, b k⟫_𝕜 := by
          simp only [Finset.mul_sum, inner_eq_sum_mul_inner_mul_inner hdec (b _) (b _)]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = finrank 𝕜 E := by simp [b.orthonormal.1, inner_self_eq_norm_sq_to_K]
  exact_mod_cast key

/-! ### Adjoints in finite dimension -/

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

/-- The adjoint of the analysis map is the synthesis map. -/
@[simp]
theorem adjoint_analysisMap (v : ι → E) :
    LinearMap.adjoint (analysisMap 𝕜 v) = synthesisMap 𝕜 v :=
  ((LinearMap.eq_adjoint_iff _ _).mpr (inner_synthesisMap_left v)).symm

/-- The adjoint of the synthesis map is the analysis map. -/
@[simp]
theorem adjoint_synthesisMap (v : ι → E) :
    LinearMap.adjoint (synthesisMap 𝕜 v) = analysisMap 𝕜 v := by
  rw [← adjoint_analysisMap, LinearMap.adjoint_adjoint]

/-- The frame operator is the source Gram operator `A† A` of the analysis map `A`. -/
theorem frameOperator_eq_adjoint_comp_self (v : ι → E) :
    frameOperator 𝕜 v = LinearMap.adjoint (analysisMap 𝕜 v) ∘ₗ analysisMap 𝕜 v := by
  rw [adjoint_analysisMap, frameOperator_def]

/-- The Gram operator is the target Gram operator `A A†` of the analysis map `A`. -/
theorem gramOperator_eq_self_comp_adjoint (v : ι → E) :
    gramOperator 𝕜 v = analysisMap 𝕜 v ∘ₗ LinearMap.adjoint (analysisMap 𝕜 v) := by
  rw [adjoint_analysisMap, gramOperator_def]

/-- In a finite-dimensional space the overlap operator is `S_u† S_v` for the synthesis maps `S_u`
and `S_v`; for orthonormal families these are the coordinate isometries
`Orthonormal.synthesisMapIsometry`. -/
theorem adjoint_synthesisMap_comp_synthesisMap {κ : Type*} [Fintype κ] (u : ι → E) (v : κ → E) :
    LinearMap.adjoint (synthesisMap 𝕜 u) ∘ₗ synthesisMap 𝕜 v = overlapOperator 𝕜 u v := by
  rw [adjoint_synthesisMap, overlapOperator_def]

/-! ### Frame bounds and the Gram spectrum -/

/-- The sorted eigenvalues of the frame operator and of the Gram operator agree at every index
below both `finrank 𝕜 E` and the size of the family. -/
theorem eigenvalues_frameOperator_eq_eigenvalues_gramOperator (v : ι → E) {d m : ℕ}
    (hd : finrank 𝕜 E = d) (hm : finrank 𝕜 (EuclideanSpace 𝕜 ι) = m) {i : ℕ} (hid : i < d)
    (him : i < m) :
    (isSymmetric_frameOperator v).eigenvalues hd ⟨i, hid⟩ =
      (isSymmetric_gramOperator v).eigenvalues hm ⟨i, him⟩ := by
  rw [LinearMap.IsSymmetric.eigenvalues_congr (frameOperator_eq_adjoint_comp_self v) _
      (analysisMap 𝕜 v).isSymmetric_adjoint_comp_self hd,
    LinearMap.IsSymmetric.eigenvalues_congr (gramOperator_eq_self_comp_adjoint v) _
      (analysisMap 𝕜 v).isSymmetric_self_comp_adjoint hm]
  exact (analysisMap 𝕜 v).eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint hd hm
    hid him

/-- **Gram spectrum from a lower frame bound.** If `a ‖x‖² ≤ ∑ᵢ ‖⟪vᵢ, x⟫‖²` for every `x`, then
every sorted eigenvalue of the Gram operator whose index is below `finrank 𝕜 E` is at least
`a`. -/
theorem le_eigenvalues_gramOperator (v : ι → E) {a : ℝ}
    (h : ∀ x, a * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2) {m : ℕ}
    (hm : finrank 𝕜 (EuclideanSpace 𝕜 ι) = m) (i : Fin m) (hi : (i : ℕ) < finrank 𝕜 E) :
    a ≤ (isSymmetric_gramOperator v).eigenvalues hm i := by
  have hS := isSymmetric_frameOperator (𝕜 := 𝕜) v
  rw [← eigenvalues_frameOperator_eq_eigenvalues_gramOperator v rfl hm hi i.isLt]
  -- Evaluate the frame form at the unit eigenvector belonging to the `i`-th eigenvalue.
  set e := hS.eigenvectorBasis rfl ⟨i, hi⟩
  have he : RCLike.re ⟪frameOperator 𝕜 v e, e⟫_𝕜 = hS.eigenvalues rfl ⟨i, hi⟩ := by
    rw [hS.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, (hS.eigenvectorBasis rfl).orthonormal.1]
    simp
  have hfe := h e
  rwa [(hS.eigenvectorBasis rfl).orthonormal.1 ⟨i, hi⟩, one_pow, mul_one,
    ← re_inner_frameOperator_apply_self, he] at hfe

/-- **Lower frame bound from the Gram spectrum.** If the family has at least `finrank 𝕜 E`
members and the sorted Gram eigenvalues below index `finrank 𝕜 E` are at least `a`, then
`a ‖x‖² ≤ ∑ᵢ ‖⟪vᵢ, x⟫‖²` for every `x`. -/
theorem mul_norm_sq_le_sum_norm_inner_sq_of_le_eigenvalues_gramOperator (v : ι → E) {a : ℝ} {m : ℕ}
    (hm : finrank 𝕜 (EuclideanSpace 𝕜 ι) = m) (hdm : finrank 𝕜 E ≤ m)
    (h : ∀ i : Fin m, (i : ℕ) < finrank 𝕜 E → a ≤ (isSymmetric_gramOperator v).eigenvalues hm i)
    (x : E) :
    a * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  have hS := isSymmetric_frameOperator (𝕜 := 𝕜) v
  rw [← re_inner_frameOperator_apply_self]
  refine hS.le_re_inner_apply_self_of_mem_spanIndices rfl (s := Set.univ) (fun k _ ↦ ?_)
    ((hS.eigenvectorBasis rfl).mem_spanIndices_iff.mpr fun i hi ↦ (hi (Set.mem_univ i)).elim)
  rw [eigenvalues_frameOperator_eq_eigenvalues_gramOperator v rfl hm k.isLt
    (k.isLt.trans_le hdm)]
  exact h ⟨k, k.isLt.trans_le hdm⟩ k.isLt

end FiniteDimensional

end TauCeti

/-! ### Orthonormal bases -/

namespace OrthonormalBasis

open TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- The analysis map of an orthonormal basis is its coordinate map `b.repr`. -/
@[simp]
theorem analysisMap_eq_repr (b : OrthonormalBasis ι 𝕜 E) :
    analysisMap 𝕜 b = b.repr.toLinearMap := by
  ext x i
  simp [OrthonormalBasis.repr_apply_apply]

/-- The synthesis map of an orthonormal basis is the inverse `b.repr.symm` of its coordinate
map. -/
@[simp]
theorem synthesisMap_eq_repr_symm (b : OrthonormalBasis ι 𝕜 E) :
    synthesisMap 𝕜 b = b.repr.symm.toLinearMap := by
  ext a
  simp [← b.sum_repr_symm]

/-- The frame operator of an orthonormal basis is the identity. -/
@[simp]
theorem frameOperator_eq_id (b : OrthonormalBasis ι 𝕜 E) :
    frameOperator 𝕜 b = LinearMap.id := by
  ext x
  simpa using b.sum_repr' x

end OrthonormalBasis
