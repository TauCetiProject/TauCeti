/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Index
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.RealImage
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The graph of a loop of symplectic matrices and its Maslov index

Identify `ℝ^{n ⊕ n}` with `ℂⁿ` by `φ (x, y) = x + i y`, the convention of `Matrix.realify`, so that
the standard symplectic form and complex structure of `ℝ^{n ⊕ n}` are those of `ℂⁿ`. The graph of
a symplectic matrix `A` is a Lagrangian subspace of `ℝ^{n ⊕ n} × ℝ^{n ⊕ n}` with the symplectic
form `(-ω) ⊕ ω`. Its first factor carries the complex structure `-J`, which `conj ∘ φ` turns into
multiplication by `i`. So in `ℂⁿ × ℂⁿ = ℂ^{n ⊕ n}` the graph is the real subspace

`Γ(A) = {(conj (φ x), φ (A x)) | x ∈ ℝ^{n ⊕ n}}`

(`Matrix.graphSubspace`, characterized by `Matrix.mem_graphSubspace_iff`). It is the image
`Matrix.realImage` of the real points `TauCeti.realSubspace` of `ℂ^{n ⊕ n}` under the complex
matrix `Matrix.graphFrame A`, whose columns are the images of the real basis vectors. That matrix
is invertible when `A` is symplectic (`Matrix.isUnit_det_graphFrame`). Its Gram matrix is
`(1 + Aᵀ A) + i (J - Aᵀ J A)` (`Matrix.conjTranspose_graphFrame_mul_graphFrame`), so the graph of a
symplectic matrix is Lagrangian for the symplectic form `Im ⟪·, ·⟫`
(`Matrix.map_im_conjTranspose_graphFrame_mul_graphFrame`). The graphs
of a loop `γ` of symplectic matrices form a loop of maximal totally real subspaces with a continuous
frame (`TauCeti.GLSymplectic.graphLoop`). The graph of the inverse of `A` is the image of the graph
of `A` under the involution `(u, v) ↦ (conj v, conj u)` of `ℂⁿ × ℂⁿ`, which exchanges the two
factors (`Matrix.graphFrame_mul_map_ofReal_of_mul_eq_one`).

The main result is that **the Maslov index of the graph loop is twice the Maslov index of the
loop**, `μ(Γ ∘ γ) = 2 μ(γ)` (`TauCeti.GLSymplectic.maslovIndex_graphLoop`). Here `μ(γ)` is the
degree of `t ↦ ρ(γ t)` (`TauCeti.GLSymplectic.maslovIndex`) and `μ(Γ ∘ γ)` is the native Maslov
index of loops of totally real subspaces (`TauCeti.TotallyRealLoop.maslovIndex`), the degree of the
determinant phase `det / conj det` of a frame. This fixes the factor two between the Maslov index of
a loop of symplectic matrices, which measures the winding of a symplectic trivialization along a
loop, and the Maslov index of its graph. Graphs relative to the diagonal are also how the
Conley–Zehnder index of symplectic paths is expressed as a Robbin–Salamon index: the graph of `A`
meets the diagonal, the graph of `1`, in the image of the fixed vectors of `A`
(`Matrix.realImage_graphFrame_inf_realImage_graphFrame_one`).

## Proof

The determinant of the frame is `det ((A₁₂ - A₂₁) + i (A₁₁ + A₂₂))` by a Schur complement
(`Matrix.det_graphFrame`), and its phase is the Maslov phase of the graph
(`TauCeti.GLSymplectic.coe_graphPhase_eq_maslovPhase`). The realification of
`(A₁₂ - A₂₁) + i (A₁₁ + A₂₂)` is `A J + J A`, which is invertible when `A` is symplectic
(`SymplecticGroup.isUnit_det_mul_J_add_J_mul`), so the frame is invertible. For a realified
unitary matrix `A = U_ℝ` the complex matrix is `2 i U`, so the graph phase is
`(-1)ⁿ (det U)² = (-1)ⁿ ρ(A)²`
(`TauCeti.GLSymplectic.coe_graphPhase_inclusion`). A general loop is deformed to its loop of
orthogonal polar factors through symplectic matrices, which changes no degree
(`TauCeti.GLSymplectic.degree_map_inclusion_polarUnitary`).

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford Graduate
  Texts in Mathematics 27, Oxford University Press, 2017, Section 2.3 (the Maslov index of loops
  of Lagrangian subspaces and of loops of symplectic matrices).
* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), 827–844,
  Section 4 (graphs of symplectic paths and the Conley–Zehnder index).
-/

public section

open Matrix Matrix.GeneralLinearGroup Complex
open scoped unitInterval ComplexConjugate

namespace Matrix

open TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The graph frame -/

/-- The **graph frame** of a real matrix `A` on `ℝ^{n ⊕ n}`: the complex matrix sending the real
point `x` of `ℂ^{n ⊕ n}` to `(conj (φ x), φ (A x))`, where `φ (x, y) = x + i y`. Its columns are the
images of the real basis vectors, so it frames the graph `Matrix.graphSubspace A`. -/
noncomputable def graphFrame (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 1 (-(Complex.I • 1))
    (A.toBlocks₁₁.map (↑) + Complex.I • A.toBlocks₂₁.map (↑))
    (A.toBlocks₁₂.map (↑) + Complex.I • A.toBlocks₂₂.map (↑))

omit [Fintype n] in
/-- The defining block form of the graph frame. -/
theorem graphFrame_def (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    graphFrame A = fromBlocks 1 (-(Complex.I • 1))
      (A.toBlocks₁₁.map (↑) + Complex.I • A.toBlocks₂₁.map (↑))
      (A.toBlocks₁₂.map (↑) + Complex.I • A.toBlocks₂₂.map (↑)) :=
  (rfl)

omit [Fintype n] in
/-- The graph frame of a symplectic direct sum is the symplectic direct sum of the graph frames:
the graph of `A ⊕ B` is the product of the graphs of `A` and `B`, in regrouped coordinates. -/
theorem graphFrame_symplecticSum {m : Type*} [DecidableEq m]
    (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) (B : Matrix (m ⊕ m) (m ⊕ m) ℝ) :
    graphFrame (symplecticSum A B) = symplecticSum (graphFrame A) (graphFrame B) := by
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [graphFrame, symplecticSum_def, Equiv.sumSumSumComm, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁,
      toBlocks₂₂, ← fromBlocks_one]

omit [Fintype n] in
/-- The graph frame of a matrix reindexed along an equivalence `e`, acting on both summands of the
coordinates `n ⊕ n`, is the reindexed graph frame. -/
theorem graphFrame_submatrix {m : Type*} [DecidableEq m] (A : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (e : m ≃ n) :
    graphFrame (A.submatrix (e.sumCongr e) (e.sumCongr e)) =
      (graphFrame A).submatrix (e.sumCongr e) (e.sumCongr e) := by
  ext (i | i) (j | j) <;>
    simp [graphFrame, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.one_apply,
      e.injective.eq_iff]

/-- The graph frame sends the real point `x` to `(conj (φ x), φ (A x))`, where `φ (x, y) = x + i y`.
-/
theorem graphFrame_mulVec (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) (x : n ⊕ n → ℝ) :
    graphFrame A *ᵥ (fun k => (x k : ℂ)) =
      Sum.elim (fun i => conj ((x (.inl i) : ℂ) + x (.inr i) * Complex.I))
        (fun i => ((A *ᵥ x) (.inl i) : ℂ) + (A *ᵥ x) (.inr i) * Complex.I) := by
  ext (i | i)
  · simp [graphFrame, fromBlocks_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      mul_comm]
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, graphFrame, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, toBlocks₁₁,
      toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.of_apply, Sum.elim_inr, smul_eq_mul, ofReal_add,
      ofReal_sum, ofReal_mul]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring

/-- **The graph of the inverse.** If `B A = 1`, the graph of `B` is the image of the graph of `A`
under the anti-symplectic involution `(u, v) ↦ (conj v, conj u)` of `ℂⁿ × ℂⁿ`, which exchanges the
two factors: `graphFrame B * A` is the complex conjugate of `graphFrame A` with its two row blocks
exchanged, since both send the real point `x` to `(conj (φ (A x)), φ x)`. -/
theorem graphFrame_mul_map_ofReal_of_mul_eq_one {A B : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (h : B * A = 1) :
    graphFrame B * A.map ((↑) : ℝ → ℂ) = ((graphFrame A).map star).submatrix Sum.swap id := by
  refine ext_of_mulVec_single fun j ↦ ?_
  set x : n ⊕ n → ℝ := Pi.single j 1
  have hx : (Pi.single j 1 : n ⊕ n → ℂ) = fun k ↦ (x k : ℂ) := by
    ext k
    by_cases hk : k = j <;> simp [x, hk]
  have hAx : A.map ((↑) : ℝ → ℂ) *ᵥ (fun k ↦ (x k : ℂ)) = fun k ↦ ((A *ᵥ x) k : ℂ) :=
    funext fun k ↦ (RingHom.map_mulVec Complex.ofRealHom A x k).symm
  rw [hx, ← mulVec_mulVec, hAx, graphFrame_mulVec, mulVec_mulVec, h, one_mulVec]
  funext i
  -- Exchanging the row blocks of a matrix evaluates its values at `Sum.swap i`; this is the
  -- definition of `submatrix`, for which `Matrix.submatrix_mulVec_equiv` needs an equivalence on
  -- the columns rather than `id`.
  change _ = ((graphFrame A).map star *ᵥ fun k ↦ (x k : ℂ)) (Sum.swap i)
  -- Conjugating the entries of the frame conjugates its values on real points.
  have hxs : star (fun k ↦ (x k : ℂ)) = fun k ↦ (x k : ℂ) := funext fun k ↦ conj_ofReal (x k)
  rw [← conjTranspose_transpose, mulVec_transpose, vecMul_conjTranspose, hxs, Pi.star_apply,
    graphFrame_mulVec]
  rcases i with i | i <;> simp

/-- The complex `n × n` matrix `(A₁₂ - A₂₁) + i (A₁₁ + A₂₂)`, whose determinant is that of the
graph frame and whose realification is `A J + J A`. -/
private noncomputable def graphCore (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) : Matrix n n ℂ :=
  (A.toBlocks₁₂ - A.toBlocks₂₁).map ((↑) : ℝ → ℂ) +
    Complex.I • (A.toBlocks₁₁ + A.toBlocks₂₂).map ((↑) : ℝ → ℂ)

/-- The determinant of the graph frame is that of `(A₁₂ - A₂₁) + i (A₁₁ + A₂₂)`. -/
private theorem det_graphFrame_eq_det_graphCore (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (graphFrame A).det = (graphCore A).det := by
  rw [graphFrame, graphCore, det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.neg_apply, smul_eq_mul, ofReal_sub,
    ofReal_add]
  linear_combination (A.toBlocks₂₁ i j : ℂ) * I_sq

/-- The determinant of the graph frame is `det ((A₁₂ - A₂₁) + i (A₁₁ + A₂₂))`. -/
theorem det_graphFrame (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (graphFrame A).det =
      ((A.toBlocks₁₂ - A.toBlocks₂₁).map ((↑) : ℝ → ℂ) +
    Complex.I • (A.toBlocks₁₁ + A.toBlocks₂₂).map ((↑) : ℝ → ℂ)).det :=
  det_graphFrame_eq_det_graphCore A

/-- The realification of `(A₁₂ - A₂₁) + i (A₁₁ + A₂₂)` is `A J + J A`. -/
private theorem realify_graphCore (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (graphCore A).realify = A * J n ℝ + J n ℝ * A := by
  ext (i | i) (j | j) <;>
    simp [graphCore, J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toBlocks₁₁,
      toBlocks₁₂, toBlocks₂₁, toBlocks₂₂] <;> ring

omit [Fintype n] [DecidableEq n] in
/-- On a realified complex matrix `U`, the matrix `(A₁₂ - A₂₁) + i (A₁₁ + A₂₂)` is `2 i U`. -/
private theorem graphCore_realify (U : Matrix n n ℂ) :
    graphCore U.realify = (2 * Complex.I) • U := by
  ext i j
  apply Complex.ext <;>
    simp [graphCore, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, realify_apply_inl_inl,
      realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr] <;> ring

/-- The **Gram matrix of the graph frame**: for real vectors `x`, `y`,
`⟪F x, F y⟫ = ⟪x, y⟫ + ⟪A x, A y⟫ + i (ω(x, y) - ω(A x, A y))` with `ω(x, y) = xᵀ J y`, that is,
`Fᴴ F = (1 + Aᵀ A) + i (J - Aᵀ J A)`. -/
theorem conjTranspose_graphFrame_mul_graphFrame (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (graphFrame A)ᴴ * graphFrame A =
      (1 + Aᵀ * A).map ((↑) : ℝ → ℂ) +
        Complex.I • (J n ℝ - Aᵀ * J n ℝ * A).map ((↑) : ℝ → ℂ) := by
  ext (i | i) (j | j) <;> apply Complex.ext <;> obtain rfl | h := eq_or_ne i j <;>
  simp [graphFrame, Matrix.mul_apply, Fintype.sum_sum_type, J, Matrix.one_apply, toBlocks₁₁,
    toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Ne.symm, *] <;>
  ring

/-- **The graph of a symplectic matrix is Lagrangian**: the Gram matrix of its graph frame is real,
so the columns of the frame are pairwise orthogonal for the symplectic form `Im ⟪·, ·⟫`. -/
theorem map_im_conjTranspose_graphFrame_mul_graphFrame {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hA : A ∈ symplecticGroup n ℝ) :
    ((graphFrame A)ᴴ * graphFrame A).map Complex.im = 0 := by
  rw [conjTranspose_graphFrame_mul_graphFrame, SymplecticGroup.mem_iff'.1 hA, sub_self]
  ext i j
  simp

omit [Fintype n] in
/-- The graph frame of the realification of a complex matrix `W` is `[[1, -i], [W, i W]]`. -/
theorem graphFrame_realify (W : Matrix n n ℂ) :
    graphFrame W.realify = fromBlocks 1 (-(Complex.I • 1)) W (Complex.I • W) := by
  rw [graphFrame]
  congr 1 <;> ext i j <;> apply Complex.ext <;>
    simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, realify_apply_inl_inl,
      realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr]

/-- **The graph frame of a symplectic matrix is invertible.** -/
theorem isUnit_det_graphFrame {A : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hA : A ∈ symplecticGroup n ℝ) :
    IsUnit (graphFrame A).det := by
  have h := SymplecticGroup.isUnit_det_mul_J_add_J_mul hA
  rw [← realify_graphCore, det_realify] at h
  rw [det_graphFrame_eq_det_graphCore, isUnit_iff_ne_zero]
  intro h0
  apply (isUnit_iff_ne_zero.1 h)
  simp [h0]

omit [Fintype n] in
/-- The graph frame depends continuously on the matrix. -/
theorem continuous_graphFrame : Continuous (graphFrame : Matrix (n ⊕ n) (n ⊕ n) ℝ → _) := by
  refine Continuous.matrix_fromBlocks continuous_const continuous_const ?_ ?_ <;>
  refine continuous_matrix fun i j => ?_ <;>
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, toBlocks₁₁,
    toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.of_apply] <;>
  fun_prop

/-! ### The graph subspace -/

/-- The **graph** of a real matrix `A` on `ℝ^{n ⊕ n}`, as a real subspace of
`ℂ^{n ⊕ n} = ℂⁿ × ℂⁿ`: the image `Matrix.realImage` of the real points under the graph frame, that
is, the set of `(conj (φ x), φ (A x))` (`Matrix.mem_graphSubspace_iff`). -/
noncomputable def graphSubspace (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    Submodule ℝ (EuclideanSpace ℂ (n ⊕ n)) :=
  (graphFrame A).realImage

/-- A vector of `ℂⁿ × ℂⁿ = ℂ^{n ⊕ n}` lies on the graph of `A` exactly when it is
`(conj (φ x), φ (A x))` for a real vector `x`, where `φ (x, y) = x + i y`. -/
theorem mem_graphSubspace_iff {A : Matrix (n ⊕ n) (n ⊕ n) ℝ} {w : EuclideanSpace ℂ (n ⊕ n)} :
    w ∈ graphSubspace A ↔ ∃ x : n ⊕ n → ℝ,
      WithLp.toLp 2 (Sum.elim (fun i => conj ((x (.inl i) : ℂ) + x (.inr i) * Complex.I))
        (fun i => ((A *ᵥ x) (.inl i) : ℂ) + (A *ᵥ x) (.inr i) * Complex.I)) = w := by
  rw [graphSubspace, mem_realImage_iff_exists_mulVec]
  simp_rw [graphFrame_mulVec]

/-- The graph frame of `A`, as a real-linear map on the real vectors: `x ↦ (conj (φ x), φ (A x))`.
-/
noncomputable def graphFrameLin (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (n ⊕ n → ℝ) →ₗ[ℝ] EuclideanSpace ℂ (n ⊕ n) where
  toFun x := WithLp.toLp 2 (graphFrame A *ᵥ fun k ↦ (x k : ℂ))
  map_add' x y := by
    rw [← WithLp.toLp_add, ← mulVec_add]
    congr 2
    ext k
    simp
  map_smul' c x := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul, ← mulVec_smul]
    congr 2
    ext k
    simp

/-- The graph frame map applies the graph frame to `x` viewed as a complex vector. -/
@[simp]
theorem graphFrameLin_apply (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) (x : n ⊕ n → ℝ) :
    graphFrameLin A x = WithLp.toLp 2 (graphFrame A *ᵥ fun k ↦ (x k : ℂ)) :=
  (rfl)

/-- Graph frames agree on real vectors `x` and `y` exactly when `x = y` and `A x = B y`: the first
factor `conj (φ x)` recovers `x`, and the second is `φ (A x)`. -/
theorem graphFrame_mulVec_eq_iff (A B : Matrix (n ⊕ n) (n ⊕ n) ℝ) (x y : n ⊕ n → ℝ) :
    (graphFrame A *ᵥ fun k ↦ (x k : ℂ)) = (graphFrame B *ᵥ fun k ↦ (y k : ℂ)) ↔
      x = y ∧ A *ᵥ x = B *ᵥ y := by
  rw [graphFrame_mulVec, graphFrame_mulVec]
  constructor
  · intro h
    have h₁ (i : n) := congrFun h (.inl i)
    have h₂ (i : n) := congrFun h (.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr, Complex.ext_iff] at h₁ h₂
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩ <;> rcases k with i | i <;> simp_all
  · rintro ⟨rfl, h⟩
    rw [h]

/-- The graph frame of `A` is injective on real vectors. -/
theorem graphFrameLin_injective (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    Function.Injective (graphFrameLin A) := fun x y h ↦
  ((graphFrame_mulVec_eq_iff A A x y).1 (by simpa [graphFrameLin_apply] using h)).1

/-- The graph of `A` meets the diagonal, the graph of `1`, in the image of the fixed vectors of
`A`. -/
theorem realImage_graphFrame_inf_realImage_graphFrame_one (A : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    (graphFrame A).realImage ⊓ (graphFrame 1).realImage =
      (Module.End.eigenspace (toLin' A) 1).map (graphFrameLin A) := by
  ext v
  simp only [Submodule.mem_inf, mem_realImage_iff_exists_mulVec, Submodule.mem_map,
    Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply, one_smul, graphFrameLin_apply]
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨rfl, h⟩ := (graphFrame_mulVec_eq_iff _ _ _ _).1 (WithLp.toLp_injective 2 hy).symm
    exact ⟨x, by simpa using h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, x, congrArg (WithLp.toLp 2)
      ((graphFrame_mulVec_eq_iff _ _ _ _).2 ⟨rfl, by simpa using hx.symm⟩)⟩

/-- The graph of a symplectic matrix is maximal totally real. -/
theorem isMaximalTotallyReal_graphSubspace {A : Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hA : A ∈ symplecticGroup n ℝ) :
    IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ (EuclideanSpace ℂ (n ⊕ n)) Complex.I).restrictScalars ℝ)
      (graphSubspace A) :=
  isMaximalTotallyReal_realImage (isUnit_det_graphFrame hA).ne_zero

end Matrix

namespace TauCeti.GLSymplectic

open Matrix.UnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of the graph frame of a symplectic matrix does not vanish. -/
theorem det_graphFrame_ne_zero (A : GLSymplectic n ℝ) :
    (graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det ≠ 0 :=
  (isUnit_det_graphFrame (mem_iff_mem_symplecticGroup.1 A.property)).ne_zero

/-- The graph frame of a symplectic matrix, as a complex-linear automorphism of `ℂ^{n ⊕ n}`. -/
noncomputable def graphFrameEquiv (A : GLSymplectic n ℝ) :
    EuclideanSpace ℂ (n ⊕ n) ≃L[ℂ] EuclideanSpace ℂ (n ⊕ n) :=
  (graphFrame (A : GL (n ⊕ n) ℝ)).toEuclideanCLE (det_graphFrame_ne_zero A)

/-- The graph frame automorphism acts as its matrix. -/
@[simp]
theorem graphFrameEquiv_apply (A : GLSymplectic n ℝ) (v : EuclideanSpace ℂ (n ⊕ n)) :
    graphFrameEquiv A v = WithLp.toLp 2 (graphFrame (A : GL (n ⊕ n) ℝ) *ᵥ WithLp.ofLp v) := by
  rw [graphFrameEquiv, toEuclideanCLE_apply, toLpLin_apply]

/-- The graph of a symplectic matrix is the image of the real points under its graph frame
automorphism. -/
theorem graphSubspace_eq_map (A : GLSymplectic n ℝ) :
    graphSubspace (A : GL (n ⊕ n) ℝ) =
      (realSubspace (n ⊕ n)).map
        (((graphFrameEquiv A).toLinearEquiv :
          EuclideanSpace ℂ (n ⊕ n) →ₗ[ℂ] EuclideanSpace ℂ (n ⊕ n)).restrictScalars ℝ) :=
  realImage_eq_map_toEuclideanCLE (det_graphFrame_ne_zero A)

/-- The graph frame automorphism depends continuously on the symplectic matrix. -/
theorem continuous_graphFrameEquiv :
    Continuous fun A : GLSymplectic n ℝ =>
      (graphFrameEquiv A : EuclideanSpace ℂ (n ⊕ n) →L[ℂ] EuclideanSpace ℂ (n ⊕ n)) := by
  simp only [graphFrameEquiv, coe_toEuclideanCLE]
  exact continuous_toEuclideanCLM.comp
    (continuous_graphFrame.comp (Units.continuous_val.comp continuous_subtypeVal))

/-! ### The graph phase -/

/-- The **graph phase** of a symplectic matrix `A`: the determinant phase `det F / conj (det F)` of
its graph frame `F`, which is the Maslov phase of the graph of `A` relative to the real points. -/
noncomputable def graphPhase (A : GLSymplectic n ℝ) : Circle :=
  Circle.ofConjDivSelf (conj (graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det)
    ((map_ne_zero _).2 (det_graphFrame_ne_zero A))

/-- The graph phase is `det F / conj (det F)` for the graph frame `F`. -/
theorem coe_graphPhase (A : GLSymplectic n ℝ) :
    (graphPhase A : ℂ) =
      (graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det /
        conj (graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det := by
  simp [graphPhase]

/-- **The graph phase is the Maslov phase of the graph** relative to the real points of
`ℂ^{n ⊕ n}`. -/
theorem coe_graphPhase_eq_maslovPhase (A : GLSymplectic n ℝ) :
    (graphPhase A : ℂ) = isMaximalTotallyReal_realSubspace.maslovPhase
      (isMaximalTotallyReal_graphSubspace (mem_iff_mem_symplecticGroup.1 A.property)) := by
  -- `graphSubspace A` is by definition the image `(graphFrame A).realImage` of the real points.
  rw [coe_graphPhase]
  exact (maslovPhase_eq_det_div_conj_det _ _ rfl).symm

/-- The graph phase depends continuously on the symplectic matrix. -/
theorem continuous_graphPhase : Continuous (graphPhase : GLSymplectic n ℝ → Circle) := by
  have hd : Continuous fun A : GLSymplectic n ℝ =>
      (graphFrame ((A : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det :=
    (continuous_graphFrame.comp (Units.continuous_val.comp continuous_subtypeVal)).matrix_det
  refine Continuous.subtype_mk ?_ _
  refine (hd.div (continuous_conj.comp hd) fun A => ?_).congr fun A => (coe_graphPhase A).symm
  exact (map_ne_zero _).2 (det_graphFrame_ne_zero A)

/-- On an orthogonal symplectic matrix, the realification of a unitary matrix `U`, the graph phase
is `(-1)ⁿ (det U)² = (-1)ⁿ ρ²`: the graph frame has determinant `det (2 i U) = (2 i)ⁿ det U`. -/
theorem coe_graphPhase_inclusion (U : ↥(GLSymplectic n ℝ ⊓ unitarySubgroup (GL (n ⊕ n) ℝ))) :
    (graphPhase (Subgroup.inclusion inf_le_left U) : ℂ) =
      (-1) ^ Fintype.card n * (maslovPhase (Subgroup.inclusion inf_le_left U) : ℂ) ^ 2 := by
  set V := unitaryGroupEquivSymplecticInfOrthogonal.symm U
  have hV : (((Subgroup.inclusion inf_le_left U : GLSymplectic n ℝ) : GL (n ⊕ n) ℝ) :
      Matrix (n ⊕ n) (n ⊕ n) ℝ) = (V : Matrix n n ℂ).realify := by
    rw [Subgroup.coe_inclusion,
      ← realify_toUnits_unitaryGroupEquivSymplecticInfOrthogonal_symm_apply,
      GeneralLinearGroup.coe_realify, Unitary.val_toUnits_apply]
  have hdet : (graphFrame (((Subgroup.inclusion inf_le_left U : GLSymplectic n ℝ) :
      GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)).det =
      (2 * Complex.I) ^ Fintype.card n * (V : Matrix n n ℂ).det := by
    rw [det_graphFrame_eq_det_graphCore, hV, graphCore_realify, det_smul]
  have hρ : (maslovPhase (Subgroup.inclusion inf_le_left U) : ℂ) = (V : Matrix n n ℂ).det := by
    rw [maslovPhase_inclusion, coe_detCircle]
  have hconj : conj (V : Matrix n n ℂ).det = ((V : Matrix n n ℂ).det)⁻¹ := by
    rw [← coe_detCircle, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hne : (V : Matrix n n ℂ).det ≠ 0 := by
    rw [← coe_detCircle]
    exact Circle.coe_ne_zero _
  have h2I : (2 * Complex.I) ^ Fintype.card n ≠ 0 := pow_ne_zero _ (by simp)
  have hs : (-1 : ℂ) ^ Fintype.card n * (-1) ^ Fintype.card n = 1 := by
    rw [← mul_pow]
    norm_num
  -- The scalar identity `c d / (s c d⁻¹) = s d²` for a sign `s` with `s² = 1`.
  have key (s c d : ℂ) (hs : s * s = 1) (hd : d ≠ 0) (hc : c ≠ 0) :
      c * d / (s * c * d⁻¹) = s * d ^ 2 := by
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one hs) hc) (inv_ne_zero hd))]
    linear_combination (-(c * d)) * mul_inv_cancel₀ hd - c * d * d * d⁻¹ * hs
  rw [coe_graphPhase, hdet, hρ, map_mul, map_pow, hconj, map_mul, map_ofNat, conj_I,
    show 2 * -Complex.I = (-1) * (2 * Complex.I) by ring, mul_pow (-1 : ℂ)]
  exact key _ _ _ hs hne h2I

/-! ### The Maslov index of the graph loop -/

/-- The **graph loop** of a loop `γ` of symplectic matrices: the loop `t ↦ Γ(γ t)` of graphs, as a
loop of maximal totally real subspaces of `ℂⁿ × ℂⁿ = ℂ^{n ⊕ n}`, framed by the graph frames. -/
noncomputable def graphLoop {A : GLSymplectic n ℝ} (γ : Path A A) :
    TotallyRealLoop (EuclideanSpace ℂ (n ⊕ n)) where
  toFun t := graphSubspace (γ t : GL (n ⊕ n) ℝ)
  exists_frame := ⟨_, isMaximalTotallyReal_realSubspace, fun t => graphFrameEquiv (γ t),
    continuous_graphFrameEquiv.comp γ.continuous, fun t => graphSubspace_eq_map (γ t)⟩
  toFun_zero_eq_toFun_one := by simp

/-- The graph loop at time `t` is the graph of `γ t`. -/
@[simp]
theorem graphLoop_apply {A : GLSymplectic n ℝ} (γ : Path A A) (t : I) :
    graphLoop γ t = graphSubspace (γ t : GL (n ⊕ n) ℝ) :=
  (rfl)

/-- **The Maslov index of the graph loop is twice the Maslov index of the loop.** For a loop `γ`
of symplectic matrices, the loop of graphs `t ↦ Γ(γ t)` in `ℂⁿ × ℂⁿ` has native Maslov index
`2 μ(γ)`. -/
theorem maslovIndex_graphLoop {A : GLSymplectic n ℝ} (γ : Path A A) :
    (graphLoop γ).maslovIndex = 2 * maslovIndex γ := by
  have hL₀ := isMaximalTotallyReal_realSubspace (n := n ⊕ n)
  -- The Maslov phase of the graph relative to the real points is the graph phase.
  have hphase (t : I) : ((γ.map continuous_graphPhase) t : ℂ) =
      hL₀.maslovPhase ((graphLoop γ).isMaximalTotallyReal t) :=
    coe_graphPhase_eq_maslovPhase (γ t)
  -- On the orthogonal polar factors the graph phase is `(-1)ⁿ ρ²`.
  let c : Circle := ⟨(-1) ^ Fintype.card n, mem_sphere_zero_iff_norm.2 (by simp)⟩
  have hunit : Circle.degree ((γ.map continuous_inclusion_polarUnitary).map continuous_graphPhase) =
      Circle.degree ((Path.refl c).mul ((γ.map continuous_maslovPhase).map (continuous_pow 2))) :=
    Circle.degree_congr _ _ fun t => by
      rw [Path.mul_apply, Path.refl_apply]
      refine Circle.ext ?_
      simp only [Path.map_coe, Function.comp_apply, Circle.coe_mul]
      rw [coe_graphPhase_inclusion, maslovPhase_inclusion_polarUnitary]
      simp [c]
  rw [(graphLoop γ).maslovIndex_eq_degree hL₀ _ hphase, ← degree_map_inclusion_polarUnitary,
    hunit, Circle.degree_mul, Circle.degree_refl, Circle.degree_map_pow, maslovIndex_def]
  push_cast
  ring

end TauCeti.GLSymplectic
