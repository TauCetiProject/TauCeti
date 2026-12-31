/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Sum
public import TauCeti.LinearAlgebra.Matrix.OfReal
public import TauCeti.LinearAlgebra.TotallyReal.Complex
import TauCeti.Analysis.Matrix.Cayley

/-!
# The real subspace of `ℂⁿ` and its images under matrices

The real subspace `ℝⁿ ⊆ ℂⁿ` of vectors with real coordinates (`TauCeti.realSubspace`) is maximal
totally real. Its image `M ℝⁿ` under a complex matrix (`Matrix.realImage`) is the real span of the
columns of `M`. It is again maximal totally real exactly when `M` is invertible, and it only
depends on `M` up to right multiplication by an invertible real matrix: two invertible matrices
with the same image of `ℝⁿ` differ by such a matrix, which is orthogonal when both have columns
orthonormal for the real inner product `Re ⟪·, ·⟫`. For unitary `M` it is moreover isotropic for
the standard symplectic form `Im ⟪·, ·⟫` of `ℂⁿ`, hence Lagrangian.

For a real matrix `S`, the image of `ℝⁿ` under `S + i` is the subspace `{S y + i y | y ∈ ℝⁿ}`. It
meets `ℝⁿ` only in `0` and determines `S`, and for symmetric `S` it is Lagrangian. Every
Lagrangian subspace transverse to `ℝⁿ` arises in this way, as the graph of a symmetric matrix over
`i ℝⁿ` (McDuff–Salamon, Section 2.3), although that surjectivity is not needed and not proved here.

## Main declarations

* `TauCeti.realSubspace`: the real subspace `ℝⁿ ⊆ ℂⁿ`, which is maximal totally real
  (`TauCeti.isMaximalTotallyReal_realSubspace`). It is the orthogonal complement of `i ℝⁿ` for
  the real inner product `Re ⟪·, ·⟫`
  (`TauCeti.forall_re_inner_I_smul_eq_zero_iff_mem_realSubspace`).
* `Matrix.realImage`: the image `M ℝⁿ` of `ℝⁿ` under a complex matrix `M`, maximal totally real
  exactly for invertible `M` (`Matrix.isMaximalTotallyReal_realImage_iff`).
* `Matrix.realImage_mul_map_ofReal`, `Matrix.exists_eq_mul_map_ofReal`: `M ℝⁿ` determines an
  invertible `M` up to right multiplication by an invertible real matrix; in particular a nonzero
  real scalar does not change it (`Matrix.realImage_smul`).
* `Matrix.exists_mem_orthogonalGroup_eq_mul_map_ofReal`: for frames orthonormal for `Re ⟪·, ·⟫`,
  that real matrix is orthogonal.
* `Matrix.realImage_map_star`, `Matrix.realImage_map_star_eq_of_realImage_eq`: conjugating the
  entries of `M` conjugates `M ℝⁿ`, so the image of `ℝⁿ` under `M.map star` depends only on
  `M ℝⁿ`.
* `Matrix.finrank_realImage_mul_inf_realImage`: an invertible `A` preserves the dimension of
  intersections, so `A M ℝⁿ ∩ A ℝⁿ` and `M ℝⁿ ∩ ℝⁿ` have the same dimension.
* `Matrix.realImage_symplecticSum_congr`: the image of the real points under a symplectic direct
  sum of invertible matrices only depends on their images under the blocks.
* `Matrix.realImage_submatrix`: reindexing `M` along an equivalence of the index types permutes the
  coordinates of `M ℝⁿ`.
* `Matrix.GeneralLinearGroup.realImage_ofEuclideanCLE`: the image of `ℝⁿ` under the matrix of a
  continuous linear automorphism of `ℂⁿ` is its image under the automorphism.
* `TauCeti.im_inner_eq_zero_of_mem_realImage`: the subspace `U ℝⁿ` is isotropic for
  `Im ⟪·, ·⟫` when `U` is unitary; in matrix form, the columns of a unitary `U` are orthonormal
  for `Re ⟪·, ·⟫` and orthogonal for `Im ⟪·, ·⟫`
  (`Matrix.map_re_conjTranspose_mul_self_of_mem_unitaryGroup`,
  `Matrix.map_im_conjTranspose_mul_self_of_mem_unitaryGroup`).
* `Matrix.det_ne_zero_of_map_im_conjTranspose_mul_self_eq_zero`: a frame whose columns are
  real-linearly independent and orthogonal for `Im ⟪·, ·⟫` is invertible.
* `Matrix.lagrangianChartFrame`: the complex matrix `S + i` of a real matrix `S`, invertible for
  symmetric `S` (`Matrix.det_lagrangianChartFrame_ne_zero`).
* `Matrix.lagrangianChart`: the subspace `{S y + i y | y ∈ ℝⁿ}`, with its membership criterion
  (`Matrix.mem_lagrangianChart`). It meets `ℝⁿ` only in `0`
  (`Matrix.lagrangianChart_inf_realSubspace`) and determines `S` (`Matrix.lagrangianChart_inj`).
  For symmetric `S` it is maximal totally real (`Matrix.isMaximalTotallyReal_lagrangianChart`) and
  isotropic for `Im ⟪·, ·⟫` (`Matrix.im_inner_eq_zero_of_mem_lagrangianChart`), hence Lagrangian.
* `Matrix.lagrangianChartCLE`: for symmetric `S`, the automorphism `S + i` of `ℂⁿ`, mapping `ℝⁿ`
  onto the chart subspace (`Matrix.map_lagrangianChartCLE`) and continuous in `S`
  (`Matrix.continuous_lagrangianChartCLE`).
* `Matrix.lagrangianChart_smul_one`: the chart subspace of a scalar matrix `s` is the rotation
  `e^{iα} ℝⁿ` of `ℝⁿ` by the angle `α = π / 2 - arctan s` of `s + i`.
* `Matrix.lagrangianChart_mul_mul_inv`: an invertible real matrix `P` maps the chart subspace of
  `S` onto that of `P S P⁻¹`; for orthogonal `O` this is the chart of `O S Oᵀ`
  (`Matrix.lagrangianChart_mul_mul_transpose`).
* `Matrix.realImage_one_add_I_smul_eq_lagrangianChart_inv`: the graph `{x + i A x}` of an
  invertible real matrix `A` is the chart subspace of `A⁻¹`.
* `Matrix.realImage_fromBlocks_diagonal`: the image of the real points under a block-diagonal
  matrix is the direct sum of their images under the blocks.
* `Matrix.lagrangianChart_fromBlocks_diagonal`: the chart subspace of a block-diagonal matrix is the
  direct sum of the chart subspaces of its blocks, as its matrix `S + i` is block diagonal
  (`Matrix.lagrangianChartFrame_fromBlocks_diagonal`).
* `Matrix.complexFrame`: the real linear map `x ↦ X x + i Y x` from `ℝⁿ` to `ℂⁿ` of two real
  matrices, on which `Im ⟪·, ·⟫` reads `⟨X u, Y' u'⟩ - ⟨Y u, X' u'⟩`
  (`Matrix.im_inner_complexFrame`). The frame `x ↦ X x + i Y x` sends exactly the kernel of `Y`
  into `ℝⁿ` (`Matrix.comap_complexFrame_realSubspace`), and on real vectors it is multiplication by
  the complex matrix `X + i Y` (`Matrix.toLp_mulVec_eq_complexFrame`).
* `Matrix.exists_isUnit_and_map_ofReal_add_I_smul_eq_mul`: an injective frame `x ↦ X x + i Y x`
  with values in `U ℝⁿ` is `U g` for an invertible real matrix `g`.
* `Matrix.realImage_one_add_I_smul_eq_range_complexFrame`: the graph `{x + i A x}` of a real
  matrix `A` is the range of the frame `x ↦ x + i A x`.
* `Matrix.realImage_one_add_I_smul_inf_realImage_one_add_I_smul`,
  `Matrix.finrank_realImage_one_add_I_smul_inf_realImage_one_add_I_smul`: the graphs of `A` and `B`
  meet in the image of the kernel of `A - B`, of the same dimension.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Section 2.3 (the open cell of Lagrangians transverse to a fixed one as symmetric
  matrices).
-/

public section

noncomputable section

namespace TauCeti

variable (n : Type*)

/-- The real subspace `ℝⁿ ⊆ ℂⁿ` of vectors with real coordinates. -/
def realSubspace : Submodule ℝ (EuclideanSpace ℂ n) where
  carrier := {v | ∀ i, (v i).im = 0}
  add_mem' {v w} hv hw i := by simp [hv i, hw i]
  zero_mem' _ := by simp
  smul_mem' c v hv i := by simp [hv i]

variable {n}

/-- A vector lies in `ℝⁿ` exactly when all its coordinates are real. -/
@[simp]
theorem mem_realSubspace {v : EuclideanSpace ℂ n} : v ∈ realSubspace n ↔ ∀ i, (v i).im = 0 :=
  Iff.rfl

/-- The real subspace `ℝⁿ` is maximal totally real in `ℂⁿ`: every vector is uniquely the sum of
a real vector and `i` times a real vector. -/
theorem isMaximalTotallyReal_realSubspace :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (EuclideanSpace ℂ n) Complex.I).restrictScalars ℝ)
      (realSubspace n) := by
  rw [isMaximalTotallyReal_iff]
  constructor
  · rw [Submodule.disjoint_def]
    rintro v hv ⟨w, hw, rfl⟩
    ext i
    have h1 := hv i
    have h2 := hw i
    simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, PiLp.smul_apply,
      smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_add] at h1 ⊢
    apply Complex.ext <;> simp [h1, h2]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let re : EuclideanSpace ℂ n := WithLp.toLp 2 fun i ↦ ((v i).re : ℂ)
    let im : EuclideanSpace ℂ n := WithLp.toLp 2 fun i ↦ ((v i).im : ℂ)
    refine Submodule.mem_sup.2 ⟨re, fun _ ↦ by simp [re], _, ⟨im, fun _ ↦ by simp [im], rfl⟩, ?_⟩
    ext i
    apply Complex.ext <;> simp [re, im]

open scoped InnerProductSpace in
/-- For the real subspace `ℝⁿ ⊆ ℂⁿ`, a vector `w` satisfies `Re ⟪i v, w⟫ = 0` for all `v ∈ ℝⁿ`
exactly when `w ∈ ℝⁿ`: the orthogonal complement of `i ℝⁿ` for `Re ⟪·, ·⟫` is `ℝⁿ`. -/
theorem forall_re_inner_I_smul_eq_zero_iff_mem_realSubspace [Fintype n]
    {w : EuclideanSpace ℂ n} :
    (∀ v ∈ realSubspace n, (⟪Complex.I • v, w⟫_ℂ).re = 0) ↔ w ∈ realSubspace n := by
  classical
  refine ⟨fun h ↦ mem_realSubspace.2 fun i ↦ ?_, fun hw v hv ↦ ?_⟩
  · have := h (EuclideanSpace.single i 1) <| mem_realSubspace.2 fun j ↦ by
      by_cases hj : j = i <;> simp [hj]
    simpa [inner_smul_left, EuclideanSpace.inner_single_left] using this
  · simp [inner_smul_left, PiLp.inner_apply, Complex.im_sum, Complex.mul_im,
      mem_realSubspace.1 hv _, mem_realSubspace.1 hw _]

end TauCeti

namespace Matrix

open TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The image `M ℝⁿ` of the real subspace `ℝⁿ ⊆ ℂⁿ` under a complex matrix `M`, the real span of
the columns of `M`. -/
def realImage (M : Matrix n n ℂ) : Submodule ℝ (EuclideanSpace ℂ n) :=
  (realSubspace n).map
    (((toEuclideanCLM (𝕜 := ℂ) M : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
      EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n).restrictScalars ℝ)

/-- The vectors of `M ℝⁿ` are the images under `M` of the real vectors. -/
theorem mem_realImage {M : Matrix n n ℂ} {v : EuclideanSpace ℂ n} :
    v ∈ M.realImage ↔ ∃ x ∈ realSubspace n, toEuclideanCLM (𝕜 := ℂ) M x = v := by
  simp [realImage]

/-- The vectors of `M ℝⁿ` are the vectors `M x` for `x` with real coordinates. -/
theorem mem_realImage_iff_exists_mulVec {M : Matrix n n ℂ} {v : EuclideanSpace ℂ n} :
    v ∈ M.realImage ↔ ∃ x : n → ℝ, WithLp.toLp 2 (M *ᵥ fun k ↦ (x k : ℂ)) = v := by
  rw [mem_realImage]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : (fun k ↦ ((w k).re : ℂ)) = WithLp.ofLp w :=
      funext fun k ↦ Complex.ext (by simp) (by simp [(mem_realSubspace.1 hw) k])
    exact ⟨fun k ↦ (w k).re, by simp [hw', toEuclideanCLM_apply, toLpLin_apply]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨WithLp.toLp 2 fun k ↦ (x k : ℂ), mem_realSubspace.2 fun _ ↦ by simp,
      by simp [toEuclideanCLM_apply, toLpLin_apply]⟩

/-- The image of `ℝⁿ` under an invertible matrix is its image under the continuous linear
equivalence of the matrix. -/
theorem realImage_eq_map_toEuclideanCLE {M : Matrix n n ℂ} (hM : M.det ≠ 0) :
    M.realImage = (realSubspace n).map
      (((M.toEuclideanCLE hM).toLinearEquiv :
        EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n).restrictScalars ℝ) := by
  rw [realImage]
  congr 1
  ext v
  simp

/-- The image of `ℝⁿ` under an invertible matrix is maximal totally real. -/
theorem isMaximalTotallyReal_realImage {M : Matrix n n ℂ} (hM : M.det ≠ 0) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (EuclideanSpace ℂ n) Complex.I).restrictScalars ℝ)
      M.realImage := by
  rw [realImage_eq_map_toEuclideanCLE hM]
  exact isMaximalTotallyReal_realSubspace.map_linearEquiv _

/-- The image of `ℝⁿ` under a matrix is maximal totally real exactly when the matrix is
invertible. -/
theorem isMaximalTotallyReal_realImage_iff {M : Matrix n n ℂ} :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (EuclideanSpace ℂ n) Complex.I).restrictScalars ℝ)
      M.realImage ↔ M.det ≠ 0 := by
  refine ⟨fun h ↦ ?_, isMaximalTotallyReal_realImage⟩
  -- `M ℝⁿ` and `i M ℝⁿ` lie in the complex range of `M`, which is therefore everything.
  have hle : M.realImage ⊔ M.realImage.map
      ((LinearMap.lsmul ℂ (EuclideanSpace ℂ n) Complex.I).restrictScalars ℝ) ≤
      (LinearMap.range ((toEuclideanCLM (𝕜 := ℂ) M :
        EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
          EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n)).restrictScalars ℝ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
    · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact ⟨Complex.I • x, by simp⟩
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
  intro w
  obtain ⟨x, hx⟩ := hle (h.sup_eq_top ▸ Submodule.mem_top : WithLp.toLp 2 w ∈ _)
  exact ⟨x.ofLp, by simpa using congrArg WithLp.ofLp hx⟩

/-- **A Lagrangian frame is invertible.** If the columns of `M` are pairwise orthogonal for the
symplectic form `Im ⟪·, ·⟫`, so that `M ℝⁿ` is isotropic, and linearly independent over `ℝ`, then
`M` is invertible: `M ℝⁿ` is then Lagrangian, hence totally real. -/
theorem det_ne_zero_of_map_im_conjTranspose_mul_self_eq_zero {M : Matrix n n ℂ}
    (hM : (Mᴴ * M).map Complex.im = 0)
    (hinj : ∀ x : n → ℝ, M *ᵥ (fun k ↦ (x k : ℂ)) = 0 → x = 0) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  -- Write `v = x + i y` with `x`, `y` real, and `a = M x`, `b = M y`, so that `a = -i b`.
  set x : n → ℝ := fun k ↦ (v k).re
  set y : n → ℝ := fun k ↦ (v k).im
  set a := M *ᵥ fun k ↦ (x k : ℂ)
  set b := M *ᵥ fun k ↦ (y k : ℂ)
  have hab : a = -(Complex.I • b) := by
    have hv' : v = (fun k ↦ (x k : ℂ)) + Complex.I • fun k ↦ (y k : ℂ) := by
      ext k; apply Complex.ext <;> simp [x, y]
    rw [hv', mulVec_add, mulVec_smul] at hv
    exact eq_neg_of_add_eq_zero_left hv
  -- `⟪a, b⟫ = xᵀ (Mᴴ M) y` is real, since `x`, `y` and `Mᴴ M` are; but it is `i ‖b‖²`, so `b = 0`.
  have him : (star a ⬝ᵥ b).im = 0 := by
    have hM' (i j : n) : ((Mᴴ * M) i j).im = 0 := by simpa using congrFun (congrFun hM i) j
    have : star a ⬝ᵥ b = (fun k ↦ (x k : ℂ)) ⬝ᵥ (Mᴴ * M) *ᵥ fun k ↦ (y k : ℂ) := by
      simp only [a, b, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
      congr 1
      ext k
      simp
    rw [this]
    simp [dotProduct, mulVec, Complex.im_sum, hM']
  have hb : b = 0 := by
    open scoped ComplexOrder in
    refine dotProduct_star_self_eq_zero.1 (Complex.ext ?_ ?_)
    · simpa [hab, smul_dotProduct] using him
    · exact (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg b)).2.symm
  have hx := hinj x (by simp [a, hab, hb])
  have hy := hinj y hb
  exact hv0 (by
    ext k
    apply Complex.ext
    · simpa [x] using congrFun hx k
    · simpa [y] using congrFun hy k)

/-- The columns of a unitary matrix are orthonormal for `Re ⟪·, ·⟫`. -/
theorem map_re_conjTranspose_mul_self_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) : (Uᴴ * U).map Complex.re = 1 := by
  rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU,
    Matrix.map_one _ Complex.zero_re Complex.one_re]

/-- The columns of a unitary matrix are orthogonal for the symplectic form `Im ⟪·, ·⟫`. -/
theorem map_im_conjTranspose_mul_self_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) : (Uᴴ * U).map Complex.im = 0 := by
  rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU]
  ext i j
  by_cases h : i = j <;> simp [h]

/-- A real matrix maps `ℝⁿ` into itself. -/
theorem realImage_map_ofReal_le (N : Matrix n n ℝ) :
    (N.map ((↑) : ℝ → ℂ)).realImage ≤ realSubspace n := by
  rintro _ ⟨v, hv, rfl⟩ i
  simp only [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe,
    toEuclideanCLM_apply_apply, map_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  simp [(mem_realSubspace.1 hv)]

/-- The image of `ℝⁿ` under a product is the image under the left factor of its image under the
right factor. -/
theorem realImage_mul (M N : Matrix n n ℂ) :
    (M * N).realImage = N.realImage.map
      (((toEuclideanCLM (𝕜 := ℂ) M : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
        EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n).restrictScalars ℝ) := by
  rw [realImage, realImage, ← Submodule.map_comp]
  congr 1
  ext v
  simp [map_mul]

/-- An invertible matrix `A` carries `M ℝⁿ ∩ ℝⁿ` onto `A M ℝⁿ ∩ A ℝⁿ`, so the two intersections
have the same dimension. -/
theorem finrank_realImage_mul_inf_realImage {A : Matrix n n ℂ} (hA : A.det ≠ 0)
    (M : Matrix n n ℂ) :
    Module.finrank ℝ ((A * M).realImage ⊓ A.realImage : Submodule ℝ (EuclideanSpace ℂ n)) =
      Module.finrank ℝ (M.realImage ⊓ realSubspace n : Submodule ℝ (EuclideanSpace ℂ n)) := by
  set e : EuclideanSpace ℂ n ≃ₗ[ℝ] EuclideanSpace ℂ n :=
    (A.toEuclideanCLE hA).toLinearEquiv.restrictScalars ℝ
  have hAM : (A * M).realImage = M.realImage.map (e : EuclideanSpace ℂ n →ₗ[ℝ] _) := by
    rw [realImage_mul]
    congr 1
    ext v
    simp [e]
  have hA' : A.realImage = (realSubspace n).map (e : EuclideanSpace ℂ n →ₗ[ℝ] _) := by
    rw [realImage_eq_map_toEuclideanCLE hA]
    exact congrArg (fun f ↦ (realSubspace n).map f) (LinearMap.ext fun v ↦ by simp [e])
  rw [hAM, hA', ← Submodule.map_inf _ e.injective, LinearEquiv.finrank_map_eq]

/-- An invertible real matrix maps `ℝⁿ` onto itself. -/
@[simp]
theorem realImage_map_ofReal {N : Matrix n n ℝ} (hN : IsUnit N) :
    (N.map ((↑) : ℝ → ℂ)).realImage = realSubspace n := by
  refine le_antisymm (realImage_map_ofReal_le N) fun v hv ↦ ?_
  have hmul : N.map ((↑) : ℝ → ℂ) * N⁻¹.map ((↑) : ℝ → ℂ) = 1 :=
    (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans
      ((congrArg _ (mul_nonsing_inv N ((isUnit_iff_isUnit_det _).1 hN))).trans (map_one _))
  have h := congrArg (fun M : Matrix n n ℂ ↦ toEuclideanCLM (𝕜 := ℂ) M v) hmul
  simp only [map_mul, map_one, mul_apply_eq_comp, one_apply_eq_self] at h
  refine ⟨_, realImage_map_ofReal_le N⁻¹ ⟨v, hv, rfl⟩, ?_⟩
  simpa using h

/-- Multiplying on the right by an invertible real matrix does not change `M ℝⁿ`. -/
@[simp]
theorem realImage_mul_map_ofReal (M : Matrix n n ℂ) {N : Matrix n n ℝ} (hN : IsUnit N) :
    (M * N.map ((↑) : ℝ → ℂ)).realImage = M.realImage := by
  rw [realImage_mul, realImage_map_ofReal hN, realImage]

/-- **Reindexing permutes the image of `ℝⁿ`.** Reindexing a matrix `M` along an equivalence
`e : m ≃ n` of the index types reindexes the coordinates of `M ℝⁿ` along `e`. -/
theorem realImage_submatrix {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix n n ℂ)
    (e : m ≃ n) :
    (M.submatrix e e).realImage = M.realImage.map
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).toLinearEquiv.toLinearMap.restrictScalars
        ℝ) := by
  ext v
  simp only [Submodule.mem_map, mem_realImage_iff_exists_mulVec]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨x ∘ e.symm, rfl⟩, ?_⟩
    ext i
    simp [submatrix_mulVec_equiv, Function.comp_def]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨x ∘ e, ?_⟩
    ext i
    simp [submatrix_mulVec_equiv, Function.comp_def]

/-- **Conjugating the entries conjugates the image of `ℝⁿ`.** On a real vector `x`, the matrix
`M.map star` takes the value `conj (M x)`, so `(M.map star) ℝⁿ` is the image of `M ℝⁿ` under the
coordinatewise complex conjugation of `ℂⁿ`. -/
theorem realImage_map_star (M : Matrix n n ℂ) :
    (M.map star).realImage = M.realImage.map
      ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : n ↦ Complex.conjLIE).toLinearEquiv :
        EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n) := by
  ext v
  simp only [Submodule.mem_map, mem_realImage_iff_exists_mulVec]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, by ext i; simp [mulVec, dotProduct, map_sum]⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, by ext i; simp [mulVec, dotProduct, map_sum]⟩

/-- **Conjugating the entries preserves equality of the images of `ℝⁿ`.** The image
`(M.map star) ℝⁿ` is the conjugate of `M ℝⁿ` (`Matrix.realImage_map_star`), so it depends only on
`M ℝⁿ`. -/
theorem realImage_map_star_eq_of_realImage_eq {M N : Matrix n n ℂ}
    (h : M.realImage = N.realImage) : (M.map star).realImage = (N.map star).realImage := by
  rw [realImage_map_star, realImage_map_star, h]

/-- Multiplying by a nonzero real scalar does not change `M ℝⁿ`. -/
@[simp]
theorem realImage_smul (M : Matrix n n ℂ) {r : ℝ} (hr : r ≠ 0) :
    (r • M).realImage = M.realImage := by
  have h : r • M = M * (r • (1 : Matrix n n ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [Matrix.map_smul _ _ (by simp), Matrix.map_one _ (by simp) (by simp), mul_smul_comm, mul_one]
  rw [h, realImage_mul_map_ofReal _ ((isUnit_iff_isUnit_det _).2 (by simp [hr]))]

/-- Two invertible complex matrices with the same image of `ℝⁿ` differ by a real matrix on the
right. -/
theorem exists_eq_mul_map_ofReal {M M' : GL n ℂ}
    (h : (M : Matrix n n ℂ).realImage = (M' : Matrix n n ℂ).realImage) :
    ∃ O : Matrix n n ℝ, (M' : Matrix n n ℂ) = M * O.map ((↑) : ℝ → ℂ) := by
  set X : Matrix n n ℂ := ((M⁻¹ : GL n ℂ) : Matrix n n ℂ) * M'
  have hX : ∀ i j, (X i j).im = 0 := by
    intro i j
    let e : EuclideanSpace ℂ n := EuclideanSpace.single j 1
    have he : e ∈ realSubspace n := fun k ↦ by
      by_cases hk : k = j <;> simp [e, PiLp.single_apply, hk]
    have hmem : toEuclideanCLM (𝕜 := ℂ) (M' : Matrix n n ℂ) e ∈ (M : Matrix n n ℂ).realImage :=
      h ▸ mem_realImage.2 ⟨e, he, rfl⟩
    obtain ⟨w, hw, hwe⟩ := mem_realImage.1 hmem
    have hXe : toEuclideanCLM (𝕜 := ℂ) X e = w := by
      rw [map_mul, mul_apply_eq_comp, ← hwe, ← mul_apply_eq_comp, ← map_mul, Units.inv_mul,
        map_one, one_apply_eq_self]
    have := congrArg (fun u : EuclideanSpace ℂ n ↦ u i) hXe
    simp only [toEuclideanCLM_apply_apply, e, PiLp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    rw [this]
    exact hw i
  refine ⟨X.map Complex.re, ?_⟩
  have hX' : (X.map Complex.re).map ((↑) : ℝ → ℂ) = X := by
    ext i j
    apply Complex.ext <;> simp [hX i j]
  rw [hX', ← mul_assoc, Units.mul_inv, one_mul]

/-- Two invertible complex matrices with the same image of `ℝⁿ`, whose columns are orthonormal for
the real inner product `Re ⟪·, ·⟫`, differ by a real orthogonal matrix on the right. -/
theorem exists_mem_orthogonalGroup_eq_mul_map_ofReal {M M' : GL n ℂ}
    (h : (M : Matrix n n ℂ).realImage = (M' : Matrix n n ℂ).realImage)
    (hM : ((M : Matrix n n ℂ)ᴴ * M).map Complex.re = 1)
    (hM' : ((M' : Matrix n n ℂ)ᴴ * M').map Complex.re = 1) :
    ∃ O ∈ orthogonalGroup n ℝ, (M' : Matrix n n ℂ) = M * O.map ((↑) : ℝ → ℂ) := by
  obtain ⟨O, hO⟩ := exists_eq_mul_map_ofReal h
  refine ⟨O, (mem_orthogonalGroup_iff' n ℝ).2 ?_, hO⟩
  have := map_re_conjTranspose_mul_self_mul_map_ofReal (M : Matrix n n ℂ) O
  rwa [← hO, hM', hM, mul_one, eq_comm] at this

/-- The image of `ℝ^{(n ⊕ m) ⊕ (n ⊕ m)}` under a symplectic direct sum of invertible matrices only
depends on the images of the real points under the two blocks. -/
theorem realImage_symplecticSum_congr {m : Type*} [Fintype m] [DecidableEq m]
    {M M' : GL (n ⊕ n) ℂ} {N N' : GL (m ⊕ m) ℂ}
    (hM : (M : Matrix (n ⊕ n) (n ⊕ n) ℂ).realImage =
      (M' : Matrix (n ⊕ n) (n ⊕ n) ℂ).realImage)
    (hN : (N : Matrix (m ⊕ m) (m ⊕ m) ℂ).realImage =
      (N' : Matrix (m ⊕ m) (m ⊕ m) ℂ).realImage) :
    (symplecticSum (M : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        (N : Matrix (m ⊕ m) (m ⊕ m) ℂ)).realImage =
      (symplecticSum (M' : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        (N' : Matrix (m ⊕ m) (m ⊕ m) ℂ)).realImage := by
  -- The primed frames are the unprimed ones times a real matrix, which maps `ℝⁿ` into itself;
  -- this gives one inclusion, and the other follows by symmetry.
  have key {M M' : GL (n ⊕ n) ℂ} {N N' : GL (m ⊕ m) ℂ}
      (hM : (M : Matrix (n ⊕ n) (n ⊕ n) ℂ).realImage =
        (M' : Matrix (n ⊕ n) (n ⊕ n) ℂ).realImage)
      (hN : (N : Matrix (m ⊕ m) (m ⊕ m) ℂ).realImage =
        (N' : Matrix (m ⊕ m) (m ⊕ m) ℂ).realImage) :
      (symplecticSum (M' : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        (N' : Matrix (m ⊕ m) (m ⊕ m) ℂ)).realImage ≤
        (symplecticSum (M : Matrix (n ⊕ n) (n ⊕ n) ℂ)
        (N : Matrix (m ⊕ m) (m ⊕ m) ℂ)).realImage := by
    obtain ⟨O, hO⟩ := exists_eq_mul_map_ofReal hM
    obtain ⟨O', hO'⟩ := exists_eq_mul_map_ofReal hN
    rw [hO, hO', symplecticSum_mul, ← symplecticSum_map _ Complex.ofReal_zero, realImage_mul]
    exact Submodule.map_mono (realImage_map_ofReal_le _)
  exact le_antisymm (key hM.symm hN.symm) (key hM hN)

/-- The image of `ℝⁿ` under the matrix of a continuous linear automorphism of `ℂⁿ` is its image
under the automorphism. -/
theorem GeneralLinearGroup.realImage_ofEuclideanCLE
    (D : EuclideanSpace ℂ n ≃L[ℂ] EuclideanSpace ℂ n) :
    (GeneralLinearGroup.ofEuclideanCLE D : Matrix n n ℂ).realImage =
      (realSubspace n).map ((D.toLinearEquiv : EuclideanSpace ℂ n →ₗ[ℂ] _).restrictScalars ℝ) := by
  rw [realImage_eq_map_toEuclideanCLE (GeneralLinearGroup.ofEuclideanCLE D).det_ne_zero,
    GeneralLinearGroup.toEuclideanCLE_ofEuclideanCLE]

end Matrix

namespace TauCeti

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The image of `ℝⁿ` under a unitary matrix is isotropic for the standard symplectic form
`Im ⟪·, ·⟫` of `ℂⁿ`; being maximal totally real, it is a Lagrangian subspace. -/
theorem im_inner_eq_zero_of_mem_realImage {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    {v w : EuclideanSpace ℂ n} (hv : v ∈ U.realImage) (hw : w ∈ U.realImage) :
    (inner ℂ v w).im = 0 := by
  obtain ⟨x, hx, rfl⟩ := mem_realImage.1 hv
  obtain ⟨y, hy, rfl⟩ := mem_realImage.1 hw
  simp only [mem_unitaryGroup_iff_inner_toEuclideanCLM.1 hU x y, PiLp.inner_apply,
    Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [Complex.mul_im, (mem_realSubspace.1 hx) i, (mem_realSubspace.1 hy) i]

end TauCeti

namespace Matrix

open TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex matrix `S + i` of a real matrix `S`. It maps `ℝⁿ` onto the subspace
`{S y + i y | y ∈ ℝⁿ}`, and it is invertible when `S` is symmetric. -/
def lagrangianChartFrame (S : Matrix n n ℝ) : Matrix n n ℂ :=
  S.map ((↑) : ℝ → ℂ) + Complex.I • 1

omit [Fintype n] in
/-- The complex matrix `S + i` is `S` cast to `ℂ` plus `i` times the identity. -/
theorem lagrangianChartFrame_def (S : Matrix n n ℝ) :
    S.lagrangianChartFrame = S.map ((↑) : ℝ → ℂ) + Complex.I • 1 :=
  (rfl)

omit [Fintype n] in
/-- The entries of `S + i`. -/
theorem lagrangianChartFrame_apply (S : Matrix n n ℝ) (i j : n) :
    S.lagrangianChartFrame i j = S i j + Complex.I * (1 : Matrix n n ℂ) i j := by
  simp [lagrangianChartFrame]

/-- `(S + i) (S - i) = S² + 1`. -/
theorem lagrangianChartFrame_mul (S : Matrix n n ℝ) :
    S.lagrangianChartFrame * (S.map ((↑) : ℝ → ℂ) - Complex.I • 1) =
      (S * S + 1).map ((↑) : ℝ → ℂ) := by
  rw [lagrangianChartFrame, Matrix.map_add _ Complex.ofReal_add, map_ofReal_mul, map_ofReal_one]
  simp [add_mul, mul_sub, smul_smul]
  abel

/-- For a symmetric real matrix `S`, the matrix `S + i = i (1 - i S)` is invertible, as `1 - i S`
is for the Hermitian matrix `S`. -/
theorem det_lagrangianChartFrame_ne_zero {S : Matrix n n ℝ} (hS : S.IsSymm) :
    S.lagrangianChartFrame.det ≠ 0 := by
  have h : S.lagrangianChartFrame = Complex.I • (1 - Complex.I • S.map ((↑) : ℝ → ℂ)) := by
    rw [lagrangianChartFrame, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
      add_comm]
  rw [h, det_smul]
  exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (isHermitian_iff_isSymm.2 hS).map_ofReal.isUnit_det_one_sub_I_smul.ne_zero

/-- The subspace `{S y + i y | y ∈ ℝⁿ}` of `ℂⁿ`, the image of `ℝⁿ` under `S + i`. For symmetric
`S` it is a Lagrangian subspace transverse to `ℝⁿ`. -/
def lagrangianChart (S : Matrix n n ℝ) : Submodule ℝ (EuclideanSpace ℂ n) :=
  S.lagrangianChartFrame.realImage

/-- The subspace `{S y + i y | y ∈ ℝⁿ}` is the image of `ℝⁿ` under `S + i`. -/
theorem lagrangianChart_def (S : Matrix n n ℝ) :
    S.lagrangianChart = S.lagrangianChartFrame.realImage :=
  (rfl)

/-- The coordinates of `(S + i) x`. -/
private theorem lagrangianChartFrame_mulVec_apply (S : Matrix n n ℝ) (x : n → ℂ) (i : n) :
    (S.lagrangianChartFrame *ᵥ x) i = ∑ j, (S i j : ℂ) * x j + Complex.I * x i := by
  simp [lagrangianChartFrame, mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply]

/-- A vector lies in `{S y + i y | y ∈ ℝⁿ}` exactly when its real part is `S` applied to its
imaginary part. -/
theorem mem_lagrangianChart {S : Matrix n n ℝ} {v : EuclideanSpace ℂ n} :
    v ∈ S.lagrangianChart ↔ ∀ i, (v i).re = ∑ j, S i j * (v j).im := by
  rw [lagrangianChart, mem_realImage]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    simp [lagrangianChartFrame_mulVec_apply, Complex.re_sum, Complex.im_sum,
      mem_realSubspace.1 hx]
  · intro hv
    let y : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ ((v j).im : ℂ)
    refine ⟨y, mem_realSubspace.2 fun _ ↦ by simp [y], ?_⟩
    ext i
    apply Complex.ext
    · simp [lagrangianChartFrame_mulVec_apply, y, hv i, Complex.re_sum]
    · simp [lagrangianChartFrame_mulVec_apply, y, Complex.im_sum]

/-- The subspace `{S y + i y | y ∈ ℝⁿ}` meets `ℝⁿ` only in `0`. -/
theorem lagrangianChart_inf_realSubspace (S : Matrix n n ℝ) :
    S.lagrangianChart ⊓ realSubspace n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v ⟨hv, hv'⟩ ↦ ?_
  have him := mem_realSubspace.1 hv'
  ext i
  apply Complex.ext
  · simp [mem_lagrangianChart.1 hv i, him]
  · simp [him i]

/-- The subspace `{S y + i y | y ∈ ℝⁿ}` determines `S`. -/
theorem lagrangianChart_injective :
    Function.Injective (lagrangianChart : Matrix n n ℝ → Submodule ℝ (EuclideanSpace ℂ n)) := by
  intro S T h
  ext i j
  -- Test both subspaces on the vector `S eⱼ + i eⱼ`.
  let v : EuclideanSpace ℂ n :=
    WithLp.toLp 2 fun k ↦ (S k j : ℂ) + Complex.I * (if k = j then 1 else 0)
  have hv : v ∈ S.lagrangianChart := mem_lagrangianChart.2 fun k ↦ by
    simp [v, apply_ite]
  have := (mem_lagrangianChart.1 (h ▸ hv)) i
  simpa [v, apply_ite] using this

/-- Two chart subspaces `{S y + i y | y ∈ ℝⁿ}` agree exactly when the matrices agree. -/
@[simp]
theorem lagrangianChart_inj {S T : Matrix n n ℝ} : S.lagrangianChart = T.lagrangianChart ↔ S = T :=
  lagrangianChart_injective.eq_iff

/-- For symmetric `S`, the subspace `{S y + i y | y ∈ ℝⁿ}` is isotropic for the standard symplectic
form `Im ⟪·, ·⟫` of `ℂⁿ`; being maximal totally real, it is Lagrangian. -/
theorem im_inner_eq_zero_of_mem_lagrangianChart {S : Matrix n n ℝ} (hS : S.IsSymm)
    {v w : EuclideanSpace ℂ n} (hv : v ∈ S.lagrangianChart) (hw : w ∈ S.lagrangianChart) :
    (inner ℂ v w).im = 0 := by
  have hv' := mem_lagrangianChart.1 hv
  have hw' := mem_lagrangianChart.1 hw
  simp only [PiLp.inner_apply, Complex.im_sum, RCLike.inner_apply, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, hv', hw', Finset.sum_mul, Finset.mul_sum]
  -- The two double sums agree by the symmetry of `S`.
  have key : ∑ x, ∑ i, (w x).im * (S x i * (v i).im) =
      ∑ x, ∑ i, S x i * (w i).im * (v x).im := by
    have := hS.dotProduct_mulVec_comm (x := fun i ↦ (w i).im) (y := fun i ↦ (v i).im)
    simp only [dotProduct, mulVec, Finset.mul_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [Finset.sum_add_distrib, key, mul_neg, Finset.sum_neg_distrib, neg_add_cancel]

/-- For symmetric `S`, the subspace `{S y + i y | y ∈ ℝⁿ}` is maximal totally real. -/
theorem isMaximalTotallyReal_lagrangianChart {S : Matrix n n ℝ} (hS : S.IsSymm) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (EuclideanSpace ℂ n) Complex.I).restrictScalars ℝ)
      S.lagrangianChart :=
  isMaximalTotallyReal_realImage (det_lagrangianChartFrame_ne_zero hS)

/-- For symmetric `S`, the continuous linear automorphism `S + i` of `ℂⁿ`. It maps `ℝⁿ` onto
`{S y + i y | y ∈ ℝⁿ}` (`Matrix.map_lagrangianChartCLE`). -/
def lagrangianChartCLE {S : Matrix n n ℝ} (hS : S.IsSymm) :
    EuclideanSpace ℂ n ≃L[ℂ] EuclideanSpace ℂ n :=
  S.lagrangianChartFrame.toEuclideanCLE (det_lagrangianChartFrame_ne_zero hS)

/-- The automorphism `S + i` maps `ℝⁿ` onto `{S y + i y | y ∈ ℝⁿ}`. -/
@[simp]
theorem map_lagrangianChartCLE {S : Matrix n n ℝ} (hS : S.IsSymm) :
    (realSubspace n).map (((lagrangianChartCLE hS).toLinearEquiv :
      EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n).restrictScalars ℝ) = S.lagrangianChart :=
  (realImage_eq_map_toEuclideanCLE _).symm

/-- The automorphism `S + i` acts as the matrix `S + i`. -/
@[simp]
theorem lagrangianChartCLE_apply {S : Matrix n n ℝ} (hS : S.IsSymm) (x : EuclideanSpace ℂ n) :
    lagrangianChartCLE hS x = S.lagrangianChartFrame.toEuclideanLin x :=
  toEuclideanCLE_apply _ _ x

/-- The automorphism `S + i`, as a continuous linear map, is the continuous linear map of the
matrix `S + i`. -/
@[simp]
theorem coe_lagrangianChartCLE {S : Matrix n n ℝ} (hS : S.IsSymm) :
    (lagrangianChartCLE hS : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) =
      toEuclideanCLM (𝕜 := ℂ) S.lagrangianChartFrame :=
  coe_toEuclideanCLE _ _

/-- The automorphisms `S x + i` of `ℂⁿ` depend continuously on a continuous family `S x` of
symmetric real matrices. -/
theorem continuous_lagrangianChartCLE {X : Type*} [TopologicalSpace X] {S : X → Matrix n n ℝ}
    (hS : Continuous S) (hS' : ∀ x, (S x).IsSymm) :
    Continuous fun x ↦
      (lagrangianChartCLE (hS' x) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
  simp only [coe_lagrangianChartCLE, lagrangianChartFrame_def]
  exact continuous_toEuclideanCLM.comp
    ((hS.matrix_map Complex.continuous_ofReal).add continuous_const)

omit [Fintype n] in
/-- The complex matrix `S + i` of a scalar matrix `s` is the scalar `s + i`. -/
theorem lagrangianChartFrame_smul_one (s : ℝ) :
    (s • (1 : Matrix n n ℝ)).lagrangianChartFrame = ((s : ℂ) + Complex.I) • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [lagrangianChartFrame, hij]

/-- For a nonzero scalar `z`, the rotated subspace `z ℝⁿ` is maximal totally real. -/
theorem isMaximalTotallyReal_realImage_smul_one {z : ℂ} (hz : z ≠ 0) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (EuclideanSpace ℂ n) Complex.I).restrictScalars ℝ)
      (z • (1 : Matrix n n ℂ)).realImage :=
  isMaximalTotallyReal_realImage (by simp [hz])

open Real in
/-- The chart subspace `{s y + i y | y ∈ ℝⁿ}` of a scalar matrix is the rotation `e^{iα} ℝⁿ` of
`ℝⁿ` by the angle `α = π / 2 - arctan s ∈ (0, π)` of `s + i`. -/
theorem lagrangianChart_smul_one (s : ℝ) :
    (s • (1 : Matrix n n ℝ)).lagrangianChart =
      (Complex.exp ((π / 2 - arctan s : ℝ) * Complex.I) • (1 : Matrix n n ℂ)).realImage := by
  have hpolar : (s : ℂ) + Complex.I =
      (√(1 + s ^ 2) : ℂ) * Complex.exp ((π / 2 - arctan s : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi_div_two_sub,
      sin_pi_div_two_sub, sin_arctan, cos_arctan]
    have h : √(1 + s ^ 2) ≠ 0 := by positivity
    apply Complex.ext <;> simp <;> field_simp
  rw [lagrangianChart_def, lagrangianChartFrame_smul_one, hpolar,
    ← smul_smul, Complex.coe_smul, realImage_smul _ (by positivity)]

open Real in
/-- The chart subspace of `1` is `e^{iπ/4} ℝⁿ`. -/
theorem lagrangianChart_one :
    (1 : Matrix n n ℝ).lagrangianChart =
      (Complex.exp ((π / 4 : ℝ) * Complex.I) • (1 : Matrix n n ℂ)).realImage := by
  rw [← one_smul ℝ (1 : Matrix n n ℝ), lagrangianChart_smul_one, arctan_one,
    show π / 2 - π / 4 = π / 4 by ring]

open Real in
/-- The chart subspace of `-1` is `e^{-iπ/4} ℝⁿ`. -/
theorem lagrangianChart_neg_one :
    (-1 : Matrix n n ℝ).lagrangianChart =
      (Complex.exp ((-(π / 4) : ℝ) * Complex.I) • (1 : Matrix n n ℂ)).realImage := by
  -- The angle of `-1 + i` is `3π/4`, and `e^{3πi/4} = -e^{-πi/4}`.
  have h : Complex.exp ((π / 2 - -(π / 4) : ℝ) * Complex.I) =
      ((-1 : ℝ) : ℂ) * Complex.exp ((-(π / 4) : ℝ) * Complex.I) := by
    rw [show π / 2 - -(π / 4) = -(π / 4) + π by ring, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I]
    push_cast
    ring
  rw [← neg_one_smul ℝ (1 : Matrix n n ℝ), lagrangianChart_smul_one, arctan_neg, arctan_one, h,
    ← smul_smul, Complex.coe_smul, realImage_smul _ (by norm_num)]

/-- **A real change of coordinates conjugates the chart.** For an invertible real matrix `P`, the
complex matrix of `P`, which preserves `ℝⁿ`, maps `{S y + i y | y ∈ ℝⁿ}` onto
`{P S P⁻¹ y + i y | y ∈ ℝⁿ}`. -/
theorem lagrangianChart_mul_mul_inv {P : Matrix n n ℝ} (hP : IsUnit P) (S : Matrix n n ℝ) :
    (P * S * P⁻¹).lagrangianChart = S.lagrangianChart.map
      (((toEuclideanCLM (𝕜 := ℂ) (P.map ((↑) : ℝ → ℂ)) :
        EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
          EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n).restrictScalars ℝ) := by
  have hP' : P⁻¹ * P = 1 := nonsing_inv_mul P ((isUnit_iff_isUnit_det P).1 hP)
  -- `(P S P⁻¹ + i) P = P (S + i)`, and right multiplication by `P` does not change the image.
  have hmap : (P * S * P⁻¹).map ((↑) : ℝ → ℂ) * P.map (↑) = P.map (↑) * S.map (↑) :=
    calc (P * S * P⁻¹).map ((↑) : ℝ → ℂ) * P.map (↑) = (P * S * P⁻¹ * P).map (↑) :=
          (Matrix.map_mul (f := Complex.ofRealHom)).symm
      _ = (P * S).map (↑) := by rw [Matrix.mul_assoc (P * S), hP', Matrix.mul_one]
      _ = P.map (↑) * S.map (↑) := Matrix.map_mul (f := Complex.ofRealHom)
  have hframe : (P * S * P⁻¹).lagrangianChartFrame * P.map ((↑) : ℝ → ℂ) =
      P.map (↑) * S.lagrangianChartFrame := by
    simp only [lagrangianChartFrame, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc,
      mul_smul_comm, Matrix.one_mul, Matrix.mul_one, hmap]
  rw [lagrangianChart_def, ← realImage_mul_map_ofReal _ hP, hframe, realImage_mul,
    lagrangianChart_def]

/-- **A real orthogonal change of coordinates conjugates the chart.** For a real orthogonal
matrix `O`, the complex matrix of `O` maps `{S y + i y | y ∈ ℝⁿ}` onto
`{O S Oᵀ y + i y | y ∈ ℝⁿ}`: this is `Matrix.lagrangianChart_mul_mul_inv` with `O⁻¹ = Oᵀ`. -/
theorem lagrangianChart_mul_mul_transpose {O : Matrix n n ℝ} (hO : O ∈ orthogonalGroup n ℝ)
    (S : Matrix n n ℝ) :
    (O * S * Oᵀ).lagrangianChart = S.lagrangianChart.map
      (((toEuclideanCLM (𝕜 := ℂ) (O.map ((↑) : ℝ → ℂ)) :
        EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
          EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n).restrictScalars ℝ) := by
  have hO' : Oᵀ * O = 1 := (mem_orthogonalGroup_iff' n ℝ).1 hO
  rw [← inv_eq_left_inv hO']
  exact lagrangianChart_mul_mul_inv ((isUnit_iff_isUnit_det O).2 (isUnit_det_of_left_inverse hO')) S

/-- **The graph of an invertible matrix is a chart subspace.** For an invertible real matrix `A`,
the graph `{x + i A x | x ∈ ℝⁿ}`, the image of `ℝⁿ` under `1 + i A`, is the subspace
`{A⁻¹ y + i y | y ∈ ℝⁿ}`, since `1 + i A = (A⁻¹ + i) A` and `A` maps `ℝⁿ` onto itself. -/
theorem realImage_one_add_I_smul_eq_lagrangianChart_inv {A : Matrix n n ℝ} (hA : IsUnit A) :
    (1 + Complex.I • A.map ((↑) : ℝ → ℂ)).realImage = A⁻¹.lagrangianChart := by
  have h : (1 : Matrix n n ℂ) + Complex.I • A.map (↑) =
      A⁻¹.lagrangianChartFrame * A.map (↑) := by
    rw [lagrangianChartFrame_def, Matrix.add_mul, ← map_ofReal_mul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hA), map_ofReal_one, Matrix.smul_mul,
      Matrix.one_mul, add_comm]
  rw [h, realImage_mul_map_ofReal _ hA, lagrangianChart_def]

section Sum

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The real image of a block-diagonal matrix is the product of the real images.** Under the
splitting `ℂ^{n ⊕ m} ≃ ℂⁿ × ℂᵐ`, the image of `ℝ^{n ⊕ m}` under the block-diagonal matrix with
blocks `A` and `B` is the product of the images of `ℝⁿ` under `A` and of `ℝᵐ` under `B`. -/
theorem realImage_fromBlocks_diagonal (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    (fromBlocks A 0 0 B).realImage =
      (A.realImage.prod B.realImage).map
        (((EuclideanSpace.sumEquivProd (𝕜 := ℂ) (ι := n) (κ := m)).symm.toLinearEquiv :
          (EuclideanSpace ℂ n × EuclideanSpace ℂ m) →ₗ[ℂ] EuclideanSpace ℂ (n ⊕ m)).restrictScalars
            ℝ) := by
  ext v
  simp only [Submodule.mem_map, Submodule.mem_prod, mem_realImage_iff_exists_mulVec]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨EuclideanSpace.sumEquivProd (WithLp.toLp 2 (fromBlocks A 0 0 B *ᵥ fun k ↦ (x k : ℂ))),
      ⟨⟨fun i ↦ x (.inl i), ?_⟩, ⟨fun i ↦ x (.inr i), ?_⟩⟩,
      EuclideanSpace.sumEquivProd.symm_apply_apply _⟩
    · ext i
      simp [fromBlocks_mulVec, Function.comp_def]
    · ext i
      simp [fromBlocks_mulVec, Function.comp_def]
  · rintro ⟨w, ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩, rfl⟩
    refine ⟨Sum.elim x₁ x₂, ?_⟩
    ext (i | i)
    · simp [fromBlocks_mulVec, Function.comp_def, ← hx₁]
    · simp [fromBlocks_mulVec, Function.comp_def, ← hx₂]

omit [Fintype n] [Fintype m] in
/-- The matrix `S + i` of a block-diagonal real matrix is block diagonal, with blocks the
matrices `S + i` and `T + i` of its blocks. -/
theorem lagrangianChartFrame_fromBlocks_diagonal (S : Matrix n n ℝ) (T : Matrix m m ℝ) :
    (fromBlocks S 0 0 T).lagrangianChartFrame =
      fromBlocks S.lagrangianChartFrame 0 0 T.lagrangianChartFrame := by
  simp [lagrangianChartFrame_def, fromBlocks_map, ← fromBlocks_one, fromBlocks_smul,
    fromBlocks_add]

/-- **The chart of a block-diagonal matrix is the direct sum of the charts.** Under the splitting
`ℂ^{n ⊕ m} ≃ ℂⁿ × ℂᵐ`, the subspace `{S y + i y}` of the block-diagonal matrix with blocks `S`
and `T` is the product of the subspaces of `S` and of `T`. -/
theorem lagrangianChart_fromBlocks_diagonal (S : Matrix n n ℝ) (T : Matrix m m ℝ) :
    (fromBlocks S 0 0 T).lagrangianChart =
      (S.lagrangianChart.prod T.lagrangianChart).map
        (((EuclideanSpace.sumEquivProd (𝕜 := ℂ) (ι := n) (κ := m)).symm.toLinearEquiv :
          (EuclideanSpace ℂ n × EuclideanSpace ℂ m) →ₗ[ℂ] EuclideanSpace ℂ (n ⊕ m)).restrictScalars
            ℝ) := by
  rw [lagrangianChart_def, lagrangianChartFrame_fromBlocks_diagonal, realImage_fromBlocks_diagonal,
    lagrangianChart_def, lagrangianChart_def]

end Sum

end Matrix

/-! ### Frames `X + i Y` in `ℂⁿ` -/

namespace Matrix

open TauCeti

variable {n : Type*} [Fintype n]

/-- The real linear map `x ↦ X x + i Y x` from `ℝⁿ` to `ℂⁿ` given by two real matrices: a frame
of the real subspace it spans, read in real and imaginary parts. -/
def complexFrame (X Y : Matrix n n ℝ) : (n → ℝ) →ₗ[ℝ] EuclideanSpace ℂ n where
  toFun x := WithLp.toLp 2 fun i ↦ ⟨(X *ᵥ x) i, (Y *ᵥ x) i⟩
  map_add' x y := PiLp.ext fun i ↦ Complex.ext (by simp [mulVec_add]) (by simp [mulVec_add])
  map_smul' c x := PiLp.ext fun i ↦ Complex.ext (by simp [mulVec_smul]) (by simp [mulVec_smul])

/-- The coordinates of `X x + i Y x`. -/
@[simp]
theorem complexFrame_apply (X Y : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    complexFrame X Y x i = ⟨(X *ᵥ x) i, (Y *ᵥ x) i⟩ :=
  (rfl)

/-- Scaling both matrices of a frame scales the frame. -/
theorem complexFrame_smul (c : ℝ) (X Y : Matrix n n ℝ) :
    complexFrame (c • X) (c • Y) = c • complexFrame X Y := by
  ext x i
  apply Complex.ext <;> simp [smul_mulVec]

/-- **The symplectic form `Im ⟪·, ·⟫` in frames.**
`Im ⟪X u + i Y u, X' u' + i Y' u'⟫ = ⟨X u, Y' u'⟩ - ⟨Y u, X' u'⟩`. -/
theorem im_inner_complexFrame (X Y X' Y' : Matrix n n ℝ) (u u' : n → ℝ) :
    (inner ℂ (complexFrame X Y u) (complexFrame X' Y' u')).im =
      X *ᵥ u ⬝ᵥ Y' *ᵥ u' - Y *ᵥ u ⬝ᵥ X' *ᵥ u' := by
  simp only [PiLp.inner_apply, Complex.im_sum, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.mul_im]
  ring

/-- The frame `x ↦ X x + i Y x` sends exactly the kernel of `Y` into the real subspace `ℝⁿ`. For
the frame `x ↦ x + i A x` of the graph of `A` this is the kernel of `A`. -/
theorem comap_complexFrame_realSubspace (X Y : Matrix n n ℝ) :
    (realSubspace n).comap (complexFrame X Y) = LinearMap.ker Y.mulVecLin := by
  ext x
  simp [mem_realSubspace, funext_iff]

/-- On real vectors, the frame `x ↦ X x + i Y x` is multiplication by the complex matrix
`X + i Y`. -/
theorem toLp_mulVec_eq_complexFrame (X Y : Matrix n n ℝ) (x : n → ℝ) :
    WithLp.toLp 2 ((X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map (↑)) *ᵥ fun k ↦ (x k : ℂ)) =
      complexFrame X Y x := by
  refine PiLp.ext fun i ↦ Complex.ext ?_ ?_ <;> simp [add_mulVec, smul_mulVec]

/-! ### Intersections of graphs -/

variable [DecidableEq n]

/-- The frames `x ↦ x + i A x` and `y ↦ y + i B y` of two graphs agree at `x` and `y` exactly when
`x = y` and `A x = B y`. -/
@[simp]
theorem complexFrame_one_apply_eq_complexFrame_one_apply_iff {A B : Matrix n n ℝ}
    {x y : n → ℝ} : complexFrame 1 A x = complexFrame 1 B y ↔ x = y ∧ A *ᵥ x = B *ᵥ y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' (i : n) := congrArg (fun v : EuclideanSpace ℂ n ↦ v i) h
    simp only [complexFrame_apply, one_mulVec, Complex.mk.injEq] at h'
    exact ⟨funext fun i ↦ (h' i).1, funext fun i ↦ (h' i).2⟩
  · rintro ⟨rfl, h⟩
    exact PiLp.ext fun i ↦ by simp [h]

/-- The frame `x ↦ x + i A x` of the graph of `A` is injective. -/
theorem complexFrame_one_injective (A : Matrix n n ℝ) : Function.Injective (complexFrame 1 A) :=
  fun _ _ h ↦ (complexFrame_one_apply_eq_complexFrame_one_apply_iff.1 h).1

/-- The graph `{x + i A x}` of a real matrix `A`, the image of `ℝⁿ` under `1 + i A`, is the range
of the frame `x ↦ x + i A x`. -/
theorem realImage_one_add_I_smul_eq_range_complexFrame (A : Matrix n n ℝ) :
    (1 + Complex.I • A.map ((↑) : ℝ → ℂ)).realImage = LinearMap.range (complexFrame 1 A) := by
  ext v
  rw [mem_realImage_iff_exists_mulVec, LinearMap.mem_range]
  refine exists_congr fun x ↦ ?_
  rw [← map_ofReal_one, toLp_mulVec_eq_complexFrame]

/-- **The intersection of two graphs.** The graphs `{x + i A x}` and `{x + i B x}` of real
matrices meet in the image of the kernel of `A - B` under the frame `x ↦ x + i A x`. -/
theorem realImage_one_add_I_smul_inf_realImage_one_add_I_smul (A B : Matrix n n ℝ) :
    (1 + Complex.I • A.map ((↑) : ℝ → ℂ)).realImage ⊓
        (1 + Complex.I • B.map ((↑) : ℝ → ℂ)).realImage =
      (LinearMap.ker (A - B).mulVecLin).map (complexFrame 1 A) := by
  ext v
  simp only [realImage_one_add_I_smul_eq_range_complexFrame, Submodule.mem_inf,
    LinearMap.mem_range, Submodule.mem_map, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec,
    sub_eq_zero]
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨rfl, h⟩ := complexFrame_one_apply_eq_complexFrame_one_apply_iff.1 hy
    exact ⟨y, h.symm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, x, complexFrame_one_apply_eq_complexFrame_one_apply_iff.2 ⟨rfl, hx.symm⟩⟩

/-- The graphs `{x + i A x}` and `{x + i B x}` of real matrices meet in a subspace of the
dimension of the kernel of `A - B`. -/
theorem finrank_realImage_one_add_I_smul_inf_realImage_one_add_I_smul (A B : Matrix n n ℝ) :
    Module.finrank ℝ ((1 + Complex.I • A.map ((↑) : ℝ → ℂ)).realImage ⊓
        (1 + Complex.I • B.map ((↑) : ℝ → ℂ)).realImage : Submodule ℝ (EuclideanSpace ℂ n)) =
      Module.finrank ℝ (LinearMap.ker (A - B).mulVecLin) := by
  rw [realImage_one_add_I_smul_inf_realImage_one_add_I_smul]
  exact (Submodule.equivMapOfInjective _ (complexFrame_one_injective A) _).finrank_eq.symm

/-- **Frames of the same subspace differ by an invertible real matrix.** If the frame
`x ↦ X x + i Y x` is injective and takes values in the image `U ℝⁿ` of `ℝⁿ` under a complex matrix
`U`, then `X + i Y = U g` for an invertible real matrix `g`. Unlike
`Matrix.exists_eq_mul_map_ofReal`, neither `U` nor `X + i Y` is assumed to be invertible. -/
theorem exists_isUnit_and_map_ofReal_add_I_smul_eq_mul {U : Matrix n n ℂ} {X Y : Matrix n n ℝ}
    (hinj : Function.Injective (complexFrame X Y))
    (h : LinearMap.range (complexFrame X Y) ≤ U.realImage) :
    ∃ g : Matrix n n ℝ, IsUnit g ∧
      X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map (↑) = U * g.map (↑) := by
  -- The `j`-th column of `X + i Y` is `U (y j)` for a real vector `y j`.
  choose y hy using fun j : n ↦
    mem_realImage_iff_exists_mulVec.1 (h (LinearMap.mem_range_self _ (Pi.single j 1)))
  have hg : X.map ((↑) : ℝ → ℂ) + Complex.I • Y.map (↑) =
      U * (Matrix.of fun i j ↦ y j i).map (↑) := by
    ext i j
    have hij := congrArg (fun v : EuclideanSpace ℂ n ↦ v i)
      ((hy j).trans (toLp_mulVec_eq_complexFrame X Y _).symm)
    simpa [Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, apply_ite] using hij.symm
  refine ⟨_, mulVec_injective_iff_isUnit.1 fun x x' hxx' ↦ hinj ?_, hg⟩
  -- `g x = g x'` gives `X x + i Y x = U (g x) = U (g x') = X x' + i Y x'`.
  rw [← toLp_mulVec_eq_complexFrame, ← toLp_mulVec_eq_complexFrame, hg, ← mulVec_mulVec,
    ← mulVec_mulVec, map_ofReal_mulVec, map_ofReal_mulVec, hxx']

end Matrix
