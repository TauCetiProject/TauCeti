/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Complex.Realification.Index
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

/-!
# Orthonormal coordinates

This module describes coordinates in an orthonormal basis of an inner product space over
`𝕜 = ℝ` or `ℂ`: coordinates adapted to a given vector, rotated real coordinates in a complex
inner product space, and complex coordinates in an orthonormal frame of an even-dimensional real
inner product space.

For an orthonormal basis `b`, the `i`-th coordinate functional of the underlying basis is the
inner product with `b i`.

In a finite-dimensional inner product space, an orthonormal coordinate system can be chosen so
that the inner product with a given vector is its norm times any prescribed coordinate.

For an orthonormal basis `b` of a complex inner product space `E`, indexed by a finite type `ι`,
and complex scalars `ω j` of modulus one, the real and imaginary parts of the rotated
coordinates `conj (ω j) ⟪b j, v⟫` are real coordinates on `E`: they form a real linear
equivalence `E ≃ₗ[ℝ] (ι ⊕ ι → ℝ)`.
Rotating each coordinate so that `c j ω j²` is real diagonalizes the real quadratic form
`Re (∑ⱼ c j ⟪b j, v⟫²)` in these real coordinates.

An orthonormal basis of `S` turns an array of vectors in `S`, over any index type, into one scalar
array for each basis vector. The inner product and the squared norm of arrays split as sums over
the basis vectors, so that estimates on arrays of vectors reduce to estimates on scalar arrays.

## Main definitions

* `OrthonormalBasis.scalarComponent`: the array of the `k`-th coordinates of an array of vectors.
* `OrthonormalBasis.rotatedRealCoords`: the real and imaginary parts of the rotated coordinates
  `conj (ω j) ⟪b j, v⟫`, as a real linear equivalence `E ≃ₗ[ℝ] (ι ⊕ ι → ℝ)`.
* `OrthonormalBasis.complexCoords`: for an orthonormal basis `b` of a real inner product space of
  dimension `2 * n`, the complex coordinates `⟪b (2 * j), v⟫ + ⟪b (2 * j + 1), v⟫ i`, as a real
  linear equivalence `V ≃ₗ[ℝ] ℂⁿ`. In dimension four these are
  `(⟪b₀, v⟫ + ⟪b₁, v⟫ i, ⟪b₂, v⟫ + ⟪b₃, v⟫ i)` (`OrthonormalBasis.complexCoords_two_apply`).
  They preserve norms (`OrthonormalBasis.norm_toLp_complexCoords`) and are natural under linear
  isometries (`OrthonormalBasis.complexCoords_map_apply`).

## Main statements

* `OrthonormalBasis.toBasis_coord`: the coordinate functional `b.toBasis.coord i` is
  `innerₛₗ 𝕜 (b i)`.
* `OrthonormalBasis.toContinuousLinearMap_toBasis_coord`: as a continuous linear map on a
  finite-dimensional space, `b.toBasis.coord i` is `innerSL 𝕜 (b i)`.
* `OrthonormalBasis.toLinearMapₛₗ₂_one_eq_innerₛₗ`: the sesquilinear form making `b.toBasis`
  orthonormal is `innerₛₗ 𝕜`.
* `OrthonormalBasis.exists_clm_norm_le_one_and_repr_eq`: each coordinate of a real orthonormal
  basis is a complex-valued continuous real-linear form of norm at most one.
* `OrthonormalBasis.subsingleton_of_isEmpty`: a space with an orthonormal basis indexed by an
  empty type is trivial.
* `OrthonormalBasis.tendsto_iff_forall_repr_tendsto`: a family of vectors converges exactly when
  each of its coordinates in an orthonormal basis converges.
* `OrthonormalBasis.norm_sq_eq_sum_sq_norm_repr`: the squared norm of a vector is the sum of the
  squared norms of its coordinates in an orthonormal basis.
* `OrthonormalBasis.repr_apply_of_eigenbasis`: in an orthonormal eigenbasis of a linear map `S`,
  the coordinates of `S x` are those of `x` scaled by the eigenvalues.
* `OrthonormalBasis.linearMap_eq_of_forall_inner_ne_zero_imp_eigenvalues_eq`: linear maps
  agree if pairs from a chosen orthonormal eigenbasis of the first map and a chosen
  eigenbasis of the second with nonzero inner product have equal eigenvalues.
* `OrthonormalBasis.eq_of_repr_ne_zero_of_apply_eq_smul`: a nonzero coordinate of an
  eigenvector in an orthonormal eigenbasis identifies its eigenvalue.
* `OrthonormalBasis.norm_sq_smul_eq_inner_smul`: if the coordinates of `x` and `y` satisfy
  `xᵢ yⱼ = xⱼ yᵢ`, then `‖x‖² y = ⟪x, y⟫ x`.
* `OrthonormalBasis.toBasis_equiv_refl`: for two finite orthonormal bases over the same index type,
  `Basis.equiv` along `Equiv.refl` agrees with `d₀.repr.trans c.repr.symm`.
* `OrthonormalBasis.inner_eq_sum_inner_scalarComponent`,
  `OrthonormalBasis.norm_sq_eq_sum_norm_sq_scalarComponent`: the inner product and the squared norm
  of arrays of vectors as sums, over the basis vectors, of those of the scalar components.
* `LinearMap.toMatrix_orthonormalBasis_apply`: the entries of the matrix of a linear map in
  orthonormal bases `(bⱼ)` and `(cᵢ)` are `⟪cᵢ, T bⱼ⟫`.
* `TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval`: for a vector `v` and a prescribed
  coordinate `i`, there is a linear isometry equivalence `f` with
  `⟪v, x⟫ = ‖v‖ * f x i` for all `x`.
* `LinearIsometryEquiv.symm_apply_eq_sum_inner`: the coordinates of `φ⁻¹ w` in an orthonormal
  basis `(oᵢ)`, for a linear isometric equivalence `φ`, are the inner products `⟪φ oᵢ, w⟫`.

## Attribution

`OrthonormalBasis.scalarComponent` and its lemmas are adapted from
https://github.com/TauCetiProject/TauCeti/pull/51071 by @AprilCrystal, generalized to arrays over any
index type.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- Choose orthonormal coordinates in which the inner product with `v` is its norm times the
prescribed coordinate `i`. This also holds for `v = 0`. For `v ≠ 0`, coordinate `i` is
therefore the inner product with the unit vector `‖v‖⁻¹ • v`. -/
theorem exists_linearIsometryEquiv_inner_eq_norm_mul_eval {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (v : E) (i : Fin (Module.finrank 𝕜 E)) :
    ∃ f : E ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)),
      ∀ x, ⟪v, x⟫_𝕜 = ‖v‖ * f x i := by
  -- In infinite dimension `finrank = 0`, so there is no coordinate `i`.
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (Fin.pos i)
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨(stdOrthonormalBasis 𝕜 E).repr, by simp⟩
  -- Extend the unit vector `‖v‖⁻¹ • v` to an orthonormal basis whose `i`-th vector it is, by
  -- Mathlib's `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`.
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Fintype.card_fin _).symm (v := fun _ ↦ (‖v‖⁻¹ : 𝕜) • v) (s := {i})
    (orthonormal_subsingleton_iff.mpr fun _ ↦ norm_smul_inv_norm (𝕜 := 𝕜) hv)
  refine ⟨b.repr, fun x ↦ ?_⟩
  rw [b.repr_apply_apply, hb i (Set.mem_singleton i), inner_smul_left, ← mul_assoc]
  simp [hv]

end TauCeti

namespace OrthonormalBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- The `i`-th coordinate functional of an orthonormal basis is the inner product with its
`i`-th vector. -/
@[simp]
theorem toBasis_coord (b : OrthonormalBasis ι 𝕜 E) (i : ι) :
    b.toBasis.coord i = innerₛₗ 𝕜 (b i) :=
  LinearMap.ext fun v ↦ (b.coe_toBasis_repr_apply v i).trans (b.repr_apply_apply v i)

/-- The coordinate functional of a real orthonormal basis, expressed using the real bilinear
inner product. -/
theorem toBasis_coord_real {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis ι ℝ F) (i : ι) :
    b.toBasis.coord i = innerₗ F (b i) := by
  ext v
  simp only [toBasis_coord, innerₛₗ_apply_apply, innerₗ_apply_apply]

/-- As a continuous linear map on a finite-dimensional inner product space, the `i`-th coordinate
functional of an orthonormal basis `b` is `innerSL 𝕜 (b i)`. -/
theorem toContinuousLinearMap_toBasis_coord [FiniteDimensional 𝕜 E]
    (b : OrthonormalBasis ι 𝕜 E) (i : ι) :
    LinearMap.toContinuousLinearMap (b.toBasis.coord i) = innerSL 𝕜 (b i) := by
  ext v; simp

/-- The sesquilinear form making the underlying basis of an orthonormal basis orthonormal is the
inner product `innerₛₗ 𝕜`. -/
@[simp]
theorem toLinearMapₛₗ₂_one_eq_innerₛₗ [DecidableEq ι] (b : OrthonormalBasis ι 𝕜 E) :
    Matrix.toLinearMapₛₗ₂ (starRingEnd 𝕜) b.toBasis b.toBasis (1 : Matrix ι ι 𝕜) =
      innerₛₗ 𝕜 := by
  refine LinearMap.ext_basis b.toBasis b.toBasis fun i j ↦ ?_
  rw [Matrix.toLinearMapₛₗ₂_apply_basis, Matrix.one_apply, innerₛₗ_apply_apply, b.coe_toBasis,
    orthonormal_iff_ite.mp b.orthonormal i j]

/-- The `i`-th coordinate `y ↦ bᵢ(y)` of a real orthonormal basis, as a complex-valued continuous
real-linear form of norm at most one. -/
theorem exists_clm_norm_le_one_and_repr_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : OrthonormalBasis ι ℝ F) (i : ι) :
    ∃ A : F →L[ℝ] ℂ, ‖A‖ ≤ 1 ∧ ∀ y, ((b.toBasis.repr y i : ℝ) : ℂ) = A y := by
  refine ⟨Complex.ofRealCLM.comp (innerSL ℝ (b i)), ?_, fun y ↦ by simp [b.repr_apply_apply]⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  simpa [b.orthonormal.1 i] using norm_inner_le_norm (𝕜 := ℝ) (b i) y

/-- The space carrying an orthonormal basis indexed by an empty type is trivial. -/
theorem subsingleton_of_isEmpty [IsEmpty ι] (b : OrthonormalBasis ι 𝕜 E) : Subsingleton E :=
  b.repr.toEquiv.subsingleton

open Filter Topology in
/-- A family of vectors converges exactly when each of its coordinates in an orthonormal basis
converges. -/
theorem tendsto_iff_forall_repr_tendsto {α : Type*} {l : Filter α} (b : OrthonormalBasis ι 𝕜 E)
    {u : α → E} {v : E} :
    Tendsto u l (𝓝 v) ↔ ∀ i, Tendsto (fun n ↦ b.repr (u n) i) l (𝓝 (b.repr v i)) := by
  rw [b.repr.toHomeomorph.isInducing.tendsto_nhds_iff,
    (PiLp.homeomorph 2 fun _ : ι ↦ 𝕜).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  simp only [Function.comp_apply, LinearIsometryEquiv.coe_toHomeomorph]
  simp only [← Homeomorph.coe_toEquiv, PiLp.toEquiv_homeomorph, WithLp.equiv_apply]

/-- The squared norm of a vector is the sum of the squared norms of its coordinates in an
orthonormal basis. -/
theorem norm_sq_eq_sum_sq_norm_repr (b : OrthonormalBasis ι 𝕜 E) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := by
  rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]

/-- The coordinates of `S x` in an orthonormal eigenbasis of `S` are the coordinates of `x`
scaled by the eigenvalues. -/
theorem repr_apply_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E) (S : E →ₗ[𝕜] E) {μ : ι → 𝕜}
    (hb : ∀ i, S (b i) = μ i • b i) (x : E) (i : ι) :
    b.repr (S x) i = μ i * b.repr x i := by
  classical
  conv_lhs => rw [← b.sum_repr x]
  simp [map_sum, hb, smul_smul, mul_comm, Pi.single_apply]

/-- Two linear maps are equal if pairs from a chosen orthonormal eigenbasis of the first
and a chosen eigenbasis of the second with nonzero inner product have equal eigenvalues.
The second basis need not be orthonormal. -/
theorem linearMap_eq_of_forall_inner_ne_zero_imp_eigenvalues_eq
    (u : OrthonormalBasis ι 𝕜 E) {κ : Type*} (v : Module.Basis κ 𝕜 E)
    {T S : E →ₗ[𝕜] E} {α : ι → 𝕜} {β : κ → 𝕜}
    (hu : ∀ i, T (u i) = α i • u i) (hv : ∀ j, S (v j) = β j • v j)
    (h : ∀ i j, ⟪u i, v j⟫_𝕜 ≠ 0 → α i = β j) : T = S := by
  refine v.ext fun j ↦ ?_
  rw [hv]
  refine u.repr.injective (PiLp.ext fun i ↦ ?_)
  rw [u.repr_apply_of_eigenbasis T hu]
  simp only [OrthonormalBasis.repr_apply_apply, inner_smul_right]
  by_cases hij : ⟪u i, v j⟫_𝕜 = 0
  · simp [hij]
  · rw [h i j hij]

/-- In an orthonormal eigenbasis of `S`, a nonzero `i`-th coordinate of a vector
satisfying `S x = c • x` forces the `i`-th basis eigenvalue to equal `c`. -/
theorem eq_of_repr_ne_zero_of_apply_eq_smul (b : OrthonormalBasis ι 𝕜 E) {S : E →ₗ[𝕜] E}
    {μ : ι → 𝕜} (hb : ∀ i, S (b i) = μ i • b i) {x : E} {c : 𝕜}
    (hx : S x = c • x) {i : ι} (hi : b.repr x i ≠ 0) : μ i = c := by
  apply mul_right_cancel₀ hi
  rw [← b.repr_apply_of_eigenbasis S hb x i, hx]
  simp only [OrthonormalBasis.repr_apply_apply, inner_smul_right]

/-- If the coordinates of `x` and `y` in an orthonormal basis satisfy `xᵢ yⱼ = xⱼ yᵢ`, then
`‖x‖² y = ⟪x, y⟫ x`. -/
theorem norm_sq_smul_eq_inner_smul (b : OrthonormalBasis ι 𝕜 E) {x y : E}
    (h : ∀ i j, ⟪b i, x⟫_𝕜 * ⟪b j, y⟫_𝕜 = ⟪b j, x⟫_𝕜 * ⟪b i, y⟫_𝕜) :
    ((‖x‖ : 𝕜) ^ 2) • y = ⟪x, y⟫_𝕜 • x := by
  refine b.repr.injective ?_
  ext j
  simp only [OrthonormalBasis.repr_apply_apply, inner_smul_right]
  rw [← inner_self_eq_norm_sq_to_K, ← b.sum_inner_mul_inner x x, ← b.sum_inner_mul_inner x y]
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h, mul_comm ⟪b j, x⟫_𝕜]

/-- For two orthonormal bases indexed by the same finite type, the algebraic `Basis.equiv` along
`Equiv.refl ι` coincides with `d₀.repr.trans c.repr.symm`. -/
theorem toBasis_equiv_refl {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (d₀ : OrthonormalBasis ι 𝕜 E) (c : OrthonormalBasis ι 𝕜 F) :
    d₀.toBasis.equiv c.toBasis (Equiv.refl ι) = (d₀.repr.trans c.repr.symm).toLinearEquiv := by
  classical
  refine LinearEquiv.toLinearMap_injective (d₀.toBasis.ext fun i ↦ ?_)
  rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
  simp

end OrthonormalBasis

namespace OrthonormalBasis

variable {𝕜 ι κ S : Type*} [RCLike 𝕜] [NormedAddCommGroup S] [InnerProductSpace 𝕜 S] [Fintype κ]

/-- The scalar array of the `k`-th coordinates, in the orthonormal basis `b` of `S`, of an array of
vectors in `S`. -/
noncomputable def scalarComponent (b : OrthonormalBasis κ 𝕜 S) (k : κ) :
    PiLp 2 (fun _ : ι ↦ S) →ₗ[𝕜] EuclideanSpace 𝕜 ι :=
  (((EuclideanSpace.proj k : EuclideanSpace 𝕜 κ →L[𝕜] 𝕜).toLinearMap ∘ₗ
    b.repr.toLinearMap).compLeft ι).withLpMap 2

/-- The entry at `p` of the `k`-th scalar component is the `k`-th coordinate of the entry at `p`. -/
@[simp]
theorem scalarComponent_apply (b : OrthonormalBasis κ 𝕜 S) (k : κ)
    (z : PiLp 2 (fun _ : ι ↦ S)) (p : ι) :
    b.scalarComponent k z p = b.repr (z p) k := (rfl)

variable [Fintype ι]

/-- The inner product of two arrays of vectors is the sum, over the basis vectors, of the inner
products of their scalar components. -/
theorem inner_eq_sum_inner_scalarComponent (b : OrthonormalBasis κ 𝕜 S)
    (z v : PiLp 2 (fun _ : ι ↦ S)) :
    ⟪z, v⟫_𝕜 = ∑ k, ⟪b.scalarComponent k z, b.scalarComponent k v⟫_𝕜 := by
  simp only [PiLp.inner_apply, scalarComponent_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← PiLp.inner_apply, b.repr.inner_map_map]

/-- The squared norm of an array of vectors is the sum, over the basis vectors, of the squared
norms of its scalar components. -/
theorem norm_sq_eq_sum_norm_sq_scalarComponent (b : OrthonormalBasis κ 𝕜 S)
    (z : PiLp 2 (fun _ : ι ↦ S)) :
    ‖z‖ ^ 2 = ∑ k, ‖b.scalarComponent k z‖ ^ 2 := by
  simp_rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  rw [inner_eq_sum_inner_scalarComponent b z z, map_sum]

end OrthonormalBasis

open Complex ComplexConjugate

namespace OrthonormalBasis

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

/-- The real and imaginary parts of the coordinates `conj (ω j) ⟪b j, v⟫` in an orthonormal
basis `b`, rotated by complex scalars `ω j` of modulus one, as a real linear equivalence. -/
noncomputable def rotatedRealCoords (b : OrthonormalBasis ι ℂ E) (ω : ι → ℂ)
    (hω : ∀ j, ω j * conj (ω j) = 1) : E ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun v := Sum.elim (fun j ↦ (conj (ω j) * ⟪b j, v⟫_ℂ).re) (fun j ↦ (conj (ω j) * ⟪b j, v⟫_ℂ).im)
  invFun u := ∑ j, (ω j * ⟨u (Sum.inl j), u (Sum.inr j)⟩) • b j
  map_add' v w := by ext (j | j) <;> simp [inner_add_right, mul_add]
  map_smul' r v := by
    ext (j | j) <;> simp [← coe_smul, inner_smul_right, mul_left_comm _ (r : ℂ)]
  left_inv v := by
    conv_rhs => rw [← b.sum_repr' v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Complex.eta, ← mul_assoc, hω, one_mul]
  right_inv u := by
    have hk (k : ι) : conj (ω k) * ⟪b k, ∑ j, (ω j * ⟨u (Sum.inl j), u (Sum.inr j)⟩) • b j⟫_ℂ =
        ⟨u (Sum.inl k), u (Sum.inr k)⟩ := by
      rw [b.orthonormal.inner_right_fintype, ← mul_assoc, mul_comm (conj _), hω, one_mul]
    ext (j | j) <;> simp only [hk, Sum.elim_inl, Sum.elim_inr]

/-- The `Sum.inl j` coordinate of `rotatedRealCoords` is the real part of
`conj (ω j) ⟪b j, v⟫`. -/
@[simp]
theorem rotatedRealCoords_apply_inl (b : OrthonormalBasis ι ℂ E) (ω : ι → ℂ)
    (hω : ∀ j, ω j * conj (ω j) = 1) (v : E) (j : ι) :
    b.rotatedRealCoords ω hω v (Sum.inl j) = (conj (ω j) * ⟪b j, v⟫_ℂ).re := by
  rfl

/-- The `Sum.inr j` coordinate of `rotatedRealCoords` is the imaginary part of
`conj (ω j) ⟪b j, v⟫`. -/
@[simp]
theorem rotatedRealCoords_apply_inr (b : OrthonormalBasis ι ℂ E) (ω : ι → ℂ)
    (hω : ∀ j, ω j * conj (ω j) = 1) (v : E) (j : ι) :
    b.rotatedRealCoords ω hω v (Sum.inr j) = (conj (ω j) * ⟪b j, v⟫_ℂ).im := by
  rfl

/-- The inverse of `rotatedRealCoords` sends real coordinates `u` to the vector whose rotated
coordinate `conj (ω j) ⟪b j, v⟫` is `u (Sum.inl j) + u (Sum.inr j) i`. -/
@[simp]
theorem rotatedRealCoords_symm_apply (b : OrthonormalBasis ι ℂ E) (ω : ι → ℂ)
    (hω : ∀ j, ω j * conj (ω j) = 1) (u : ι ⊕ ι → ℝ) :
    (b.rotatedRealCoords ω hω).symm u = ∑ j, (ω j * ⟨u (Sum.inl j), u (Sum.inr j)⟩) • b j := by
  rfl

end OrthonormalBasis

namespace OrthonormalBasis

open TauCeti (complexRealIndexEquiv)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Complex coordinates in a frame.** For an orthonormal basis `b` of a real inner product space
of dimension `2 * n`, the complex coordinates `⟪b (2 * j), v⟫ + ⟪b (2 * j + 1), v⟫ i` of a vector
`v`. They identify `V` with `ℂⁿ`, turning the complex structure `b (2 * j) ↦ b (2 * j + 1)` into
multiplication by `i`. They are the frame coordinates `b.repr` read through the inverse of the
interleaved real coordinates `TauCeti.complexEuclideanRealLinearIsometryEquiv n` of `ℂⁿ`. -/
noncomputable def complexCoords (n : ℕ) (b : OrthonormalBasis (Fin (2 * n)) ℝ V) :
    V ≃ₗ[ℝ] (Fin n → ℂ) :=
  (b.repr.trans (TauCeti.complexEuclideanRealLinearIsometryEquiv n).symm).toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (Fin n → ℂ))

/-- The `j`-th complex coordinate of `v` is `⟪b (2 * j), v⟫ + ⟪b (2 * j + 1), v⟫ i`. -/
@[simp]
theorem complexCoords_apply {n : ℕ} (b : OrthonormalBasis (Fin (2 * n)) ℝ V) (v : V)
    (j : Fin n) :
    b.complexCoords n v j =
      inner ℝ (b (complexRealIndexEquiv n (j, 0))) v +
        inner ℝ (b (complexRealIndexEquiv n (j, 1))) v * Complex.I := by
  simp only [complexCoords, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.trans_apply, WithLp.coe_linearEquiv]
  rw [TauCeti.complexEuclideanRealLinearIsometryEquiv_symm_apply, b.repr_apply_apply,
    b.repr_apply_apply]

/-- The inverse of `complexCoords` sends `z` to `∑ⱼ (re zⱼ) b (2 * j) + (im zⱼ) b (2 * j + 1)`. -/
theorem complexCoords_symm_apply {n : ℕ} (b : OrthonormalBasis (Fin (2 * n)) ℝ V)
    (z : Fin n → ℂ) :
    (b.complexCoords n).symm z =
      ∑ j, ((z j).re • b (complexRealIndexEquiv n (j, 0)) +
        (z j).im • b (complexRealIndexEquiv n (j, 1))) := by
  rw [LinearEquiv.symm_apply_eq]
  ext j : 1
  rw [complexCoords_apply]
  apply Complex.ext <;>
    simp [inner_sum, inner_add_right, real_inner_smul_right, b.inner_eq_ite,
      (complexRealIndexEquiv n).injective.eq_iff]

/-- In dimension four, the complex coordinates are `(⟪b₀, v⟫ + ⟪b₁, v⟫ i, ⟪b₂, v⟫ + ⟪b₃, v⟫ i)`. -/
@[simp]
theorem complexCoords_two_apply (b : OrthonormalBasis (Fin 4) ℝ V) (v : V) :
    b.complexCoords 2 v =
      ![inner ℝ (b 0) v + inner ℝ (b 1) v * Complex.I,
        inner ℝ (b 2) v + inner ℝ (b 3) v * Complex.I] := by
  ext i : 1
  rw [complexCoords_apply]
  -- After rewriting the indices, `rfl` computes the pairs (0, 1) and (2, 3) in `Fin 4`.
  fin_cases i <;> rw [TauCeti.complexRealIndexEquiv_apply_zero,
    TauCeti.complexRealIndexEquiv_apply_one] <;> rfl

/-- The complex coordinates preserve norms: `v ↦ toLp (b.complexCoords n v)` is a real isometry
from `V` onto `EuclideanSpace ℂ (Fin n)`. -/
@[simp]
theorem norm_toLp_complexCoords {n : ℕ} (b : OrthonormalBasis (Fin (2 * n)) ℝ V) (v : V) :
    ‖WithLp.toLp 2 (b.complexCoords n v)‖ = ‖v‖ :=
  (b.repr.trans (TauCeti.complexEuclideanRealLinearIsometryEquiv n).symm).norm_map v

/-- In dimension four, the inverse of the complex coordinates sends `z` to
`(re z₀) b₀ + (im z₀) b₁ + (re z₁) b₂ + (im z₁) b₃`. -/
@[simp]
theorem complexCoords_two_symm_apply (b : OrthonormalBasis (Fin 4) ℝ V) (z : Fin 2 → ℂ) :
    (b.complexCoords 2).symm z =
      (z 0).re • b 0 + (z 0).im • b 1 + (z 1).re • b 2 + (z 1).im • b 3 := by
  rw [complexCoords_symm_apply, Fin.sum_univ_two, ← add_assoc]
  simp only [TauCeti.complexRealIndexEquiv_apply_zero, TauCeti.complexRealIndexEquiv_apply_one]
  -- At j = 0 and j = 1, `2 * j` and `2 * j + 1` reduce to the four `Fin 4` numerals.
  rfl

/-- The complex coordinates are natural under linear isometries: those of `f v` in the frame
`b.map f` are those of `v` in the frame `b`. -/
@[simp]
theorem complexCoords_map_apply {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    {n : ℕ} (b : OrthonormalBasis (Fin (2 * n)) ℝ V) (f : V ≃ₗᵢ[ℝ] V') (v : V) :
    (b.map f).complexCoords n (f v) = b.complexCoords n v := by
  ext j
  simp [OrthonormalBasis.map_apply, LinearIsometryEquiv.inner_map_map]

end OrthonormalBasis

namespace LinearMap

/-- The `(i, j)` entry of the matrix of `T : V → W` with respect to orthonormal bases `(bⱼ)` of
`V` and `(cᵢ)` of `W` is `⟪cᵢ, T bⱼ⟫`. -/
theorem toMatrix_orthonormalBasis_apply {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (b : OrthonormalBasis ι 𝕜 V)
    (c : OrthonormalBasis κ 𝕜 W) (T : V →ₗ[𝕜] W) (i : κ) (j : ι) :
    toMatrix b.toBasis c.toBasis T i j = ⟪c i, T (b j)⟫_𝕜 := by
  simp [toMatrix_apply, OrthonormalBasis.repr_apply_apply]

end LinearMap

namespace LinearIsometryEquiv

/-- A vector read back through a linear isometric equivalence `φ : V ≃ₗᵢ W`: the coordinates of
`φ⁻¹ w` in an orthonormal basis `(oᵢ)` of `V` are the inner products `⟪φ oᵢ, w⟫`. -/
theorem symm_apply_eq_sum_inner {𝕜 V W ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [Fintype ι]
    (φ : V ≃ₗᵢ[𝕜] W) (o : OrthonormalBasis ι 𝕜 V) (w : W) :
    φ.symm w = ∑ i, ⟪φ (o i), w⟫_𝕜 • o i := by
  conv_lhs => rw [← o.sum_repr' (φ.symm w)]
  simp only [inner_map_eq_flip]

end LinearIsometryEquiv
