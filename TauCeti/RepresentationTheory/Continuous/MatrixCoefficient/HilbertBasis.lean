/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Matrix elements of a representation in a Hilbert basis

For a continuous representation `U` of a monoid `G` on an inner product space `H` with a Hilbert
basis `e`, this file defines the matrix element `D_{mn}(g) = ⟪e m, U g (e n)⟫`
(`ContRepresentation.matrixElement`), Edmonds's `⟨m|D(g)|n⟩`, and proves the identities that make
these functions of `g` behave like the entries of an infinite matrix:

* the **addition theorem** `D_{mn}(gh) = ∑ₖ D_{mk}(g) D_{kn}(h)`, with absolute convergence
  (`hasSum_matrixElement_mul`, `summable_norm_matrixElement_mul`);
* `D_{mn}(1) = δ_{mn}` (`matrixElement_one`), for the trivial representation
  `D_{mn}(g) = δ_{mn}` (`matrixElement_trivial`), and, for unitary `U`,
  `D_{mn}(g⁻¹) = conj D_{nm}(g)` (`IsUnitary.matrixElement_inv`);
* the column sums `∑ₖ conj D_{km}(g) D_{kn}(g) = ⟪U g (e m), U g (e n)⟫`
  (`hasSum_conj_matrixElement_mul_matrixElement`), and the **unitarity relations**: `U` is
  unitary exactly when the columns of its matrix are orthonormal,
  `∑ₖ conj D_{km}(g) D_{kn}(g) = δ_{mn}` (`isUnitary_iff_hasSum_matrixElement`), each column
  then has `∑ₘ ‖D_{mn}(g)‖² = 1` (`IsUnitary.hasSum_norm_sq_matrixElement`), and the rows are
  orthonormal too (`IsUnitary.hasSum_matrixElement_mul_conj_matrixElement`); unitarity can be
  tested on the basis vectors (`isUnitary_iff_inner_map_map_hilbertBasis`), so in particular
  a representation permuting a Hilbert basis is unitary (`isUnitary_of_permuted_hilbertBasis`);
* the action on coordinates and the **change of basis**: `⟪w, U g v⟫` is the iterated sum
  `∑ⱼ ⟪w, e j⟫ ∑ₖ D_{jk}(g) ⟪e k, v⟫`, each sum absolutely convergent
  (`hasSum_inner_mul_tsum_matrixElement_mul_inner`). For `v = e' m` and `w = e' m'` in a second
  Hilbert basis `e'` this computes the matrix elements in `e'` from those in `e`.

Nothing here asks the representation to be continuous in operator norm: the left regular
representation of a nondiscrete group is not, and its matrix elements are the motivating example.
When `U` is norm continuous, `D_{mn}` is the conjugate of the matrix coefficient
`ContRepresentation.matrixCoeff U hU (e n) (e m)` (`matrixElement_eq_conj_matrixCoeff`), and it is
continuous as soon as the orbit `g ↦ U g (e n)` is (`continuous_matrixElement`). A Hilbert basis
forces `H` to be complete (`HilbertBasis.completeSpace`), so the statements carry no
`CompleteSpace` assumption.

The matrix elements are the functions whose identities, for the models of `SU(1, 1)` and other
noncompact groups on spaces of functions, become identities between special functions.

The theorems `matrixElement_trivial` and `IsUnitary.hasSum_norm_sq_matrixElement` are adapted
from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>), file
`SFVKMathlib/RepresentationTheory/Continuous/MatrixElement.lean`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  §2.1.2, pp. 71–72.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, §2.6, pp. 124–128.
* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, (4.1.10), p. 55.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace ContRepresentation

variable {𝕜 G H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Monoid

variable [Monoid G]

/-- The matrix element `D_{mn}(g) = ⟪e m, U g (e n)⟫` of a representation `U` in a Hilbert basis
`e`, Edmonds's `⟨m|D(g)|n⟩`. -/
noncomputable def matrixElement (U : ContRepresentation 𝕜 G H) (e : HilbertBasis ι 𝕜 H)
    (m n : ι) (g : G) : 𝕜 :=
  ⟪e m, U g (e n)⟫_𝕜

/-- Unfold a matrix element to its defining inner product. -/
theorem matrixElement_def (U : ContRepresentation 𝕜 G H) (e : HilbertBasis ι 𝕜 H) (m n : ι)
    (g : G) : matrixElement U e m n g = ⟪e m, U g (e n)⟫_𝕜 :=
  (rfl)

/-- A representation preserves the span of a finite family of Hilbert basis vectors at `g`
if the corresponding columns of its matrix vanish outside the family's index set. -/
theorem apply_mem_span_image_of_matrixElement_eq_zero (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) {s : Set ι} (hs : s.Finite) {g : G}
    (h : ∀ n ∈ s, ∀ m ∉ s, matrixElement U e m n g = 0)
    {v : H} (hv : v ∈ Submodule.span 𝕜 (e '' s)) :
    U g v ∈ Submodule.span 𝕜 (e '' s) := by
  have hle : Submodule.span 𝕜 (e '' s) ≤
      (Submodule.span 𝕜 (e '' s)).comap (U g).toLinearMap :=
    Submodule.span_le.mpr <| Set.image_subset_iff.mpr fun n hn ↦
      (e.mem_span_image_iff hs).mpr (h n hn)
  exact hle hv

/-- For a representation continuous in operator norm, the matrix element `D_{mn}` is the
conjugate of the matrix coefficient `g ↦ ⟪U g (e n), e m⟫`. -/
theorem matrixElement_eq_conj_matrixCoeff [TopologicalSpace G] (U : ContRepresentation 𝕜 G H)
    (hU : Continuous U) (e : HilbertBasis ι 𝕜 H) (m n : ι) (g : G) :
    matrixElement U e m n g = conj (U.matrixCoeff hU (e n) (e m) g) := by
  rw [matrixElement_def, matrixCoeff_apply, inner_conj_symm]

/-- A matrix element `D_{mn}` is continuous when the orbit `g ↦ U g (e n)` of the basis vector is
continuous. -/
theorem continuous_matrixElement [TopologicalSpace G] (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (m n : ι) (h : Continuous fun g ↦ U g (e n)) :
    Continuous (matrixElement U e m n) :=
  continuous_const.inner h

/-- At the identity the matrix of a representation is the identity matrix:
`D_{mn}(1) = δ_{mn}`. -/
@[simp]
theorem matrixElement_one [DecidableEq ι] (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (m n : ι) :
    matrixElement U e m n 1 = if m = n then 1 else 0 := by
  rw [matrixElement_def, map_one, one_apply_eq_self]
  exact orthonormal_iff_ite.mp e.orthonormal m n

/-- For the trivial representation every matrix is the identity matrix: `D_{mn}(g) = δ_{mn}`. -/
@[simp]
theorem matrixElement_trivial [DecidableEq ι] (e : HilbertBasis ι 𝕜 H) (m n : ι) (g : G) :
    matrixElement (trivial 𝕜 G H) e m n g = if m = n then 1 else 0 := by
  simpa only [matrixElement_def, trivial_apply] using orthonormal_iff_ite.mp e.orthonormal m n

/-- A row `k ↦ D_{mk}(g)` of the matrix of `U g` is the coordinate sequence `k ↦ ⟪x, e k⟫` of a
vector `x`, namely the image of `e m` under the adjoint of `U g`. -/
private theorem exists_matrixElement_eq_inner (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (m : ι) (g : G) :
    ∃ x : H, ∀ k, matrixElement U e m k g = ⟪x, e k⟫_𝕜 := by
  have := e.completeSpace
  exact ⟨ContinuousLinearMap.adjoint (U g) (e m), fun k ↦
    (ContinuousLinearMap.adjoint_inner_left (U g) (e k) (e m)).symm⟩

/-- **The matrix acts on coordinates.** The `j`-th coordinate of `U g v` is
`⟪e j, U g v⟫ = ∑ₖ D_{jk}(g) ⟪e k, v⟫`. -/
theorem hasSum_matrixElement_mul_inner (U : ContRepresentation 𝕜 G H) (e : HilbertBasis ι 𝕜 H)
    (j : ι) (g : G) (v : H) :
    HasSum (fun k ↦ matrixElement U e j k g * ⟪e k, v⟫_𝕜) ⟪e j, U g v⟫_𝕜 := by
  simpa only [matrixElement_def, mul_comm] using e.hasSum_inner_mul_inner_apply (U g) (e j) v

/-- The series `∑ₖ D_{jk}(g) ⟪e k, v⟫` of `hasSum_matrixElement_mul_inner` converges absolutely. -/
theorem summable_norm_matrixElement_mul_inner (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (j : ι) (g : G) (v : H) :
    Summable fun k ↦ ‖matrixElement U e j k g * ⟪e k, v⟫_𝕜‖ := by
  obtain ⟨x, hx⟩ := exists_matrixElement_eq_inner U e j g
  simpa only [hx] using e.summable_norm_inner_mul_inner x v

/-- **Addition theorem for matrix elements.** `D_{mn}(gh) = ∑ₖ D_{mk}(g) D_{kn}(h)`. -/
theorem hasSum_matrixElement_mul (U : ContRepresentation 𝕜 G H) (e : HilbertBasis ι 𝕜 H)
    (m n : ι) (g h : G) :
    HasSum (fun k ↦ matrixElement U e m k g * matrixElement U e k n h)
      (matrixElement U e m n (g * h)) := by
  rw [matrixElement_def U e m n, map_mul, mul_apply_eq_comp]
  simpa only [← matrixElement_def] using hasSum_matrixElement_mul_inner U e m g (U h (e n))

/-- The series of the addition theorem `hasSum_matrixElement_mul` converges absolutely. -/
theorem summable_norm_matrixElement_mul (U : ContRepresentation 𝕜 G H) (e : HilbertBasis ι 𝕜 H)
    (m n : ι) (g h : G) :
    Summable fun k ↦ ‖matrixElement U e m k g * matrixElement U e k n h‖ :=
  summable_norm_matrixElement_mul_inner U e m g (U h (e n))

/-- **Matrix elements in coordinates.** For vectors `v`, `w`, the inner product `⟪w, U g v⟫` is
the iterated sum `∑ⱼ ⟪w, e j⟫ ∑ₖ D_{jk}(g) ⟪e k, v⟫`, whose inner sums converge absolutely by
`summable_norm_matrixElement_mul_inner` and whose outer sum converges absolutely by
`summable_norm_inner_mul_tsum_matrixElement_mul_inner`.

For a second Hilbert basis `e'`, with `v = e' m` and `w = e' m'` this is the **change of basis**
`D'_{m'm}(g) = ∑ⱼ conj c_{jm'} ∑ₖ D_{jk}(g) c_{km}` for the coefficients `c_{jm} = ⟪e j, e' m⟫`
of `e' m = ∑ⱼ c_{jm} e j`. The double series over pairs `(j, k)` need not converge absolutely,
which is why the statement is an iterated sum. -/
theorem hasSum_inner_mul_tsum_matrixElement_mul_inner (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (g : G) (v w : H) :
    HasSum (fun j ↦ ⟪w, e j⟫_𝕜 * ∑' k, matrixElement U e j k g * ⟪e k, v⟫_𝕜)
      ⟪w, U g v⟫_𝕜 := by
  simpa only [(hasSum_matrixElement_mul_inner U e _ g v).tsum_eq] using
    e.hasSum_inner_mul_inner w (U g v)

/-- The outer series of `hasSum_inner_mul_tsum_matrixElement_mul_inner` converges absolutely. -/
theorem summable_norm_inner_mul_tsum_matrixElement_mul_inner (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (g : G) (v w : H) :
    Summable fun j ↦ ‖⟪w, e j⟫_𝕜 * ∑' k, matrixElement U e j k g * ⟪e k, v⟫_𝕜‖ := by
  simpa only [(hasSum_matrixElement_mul_inner U e _ g v).tsum_eq] using
    e.summable_norm_inner_mul_inner w (U g v)

/-- The column sums `∑ₖ conj D_{km}(g) D_{kn}(g)` are the inner products `⟪U g (e m), U g (e n)⟫`
of the images of the basis vectors (Parseval's identity). -/
theorem hasSum_conj_matrixElement_mul_matrixElement (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (g : G) (m n : ι) :
    HasSum (fun k ↦ conj (matrixElement U e k m g) * matrixElement U e k n g)
      ⟪U g (e m), U g (e n)⟫_𝕜 := by
  simpa only [matrixElement_def, inner_conj_symm] using
    e.hasSum_inner_mul_inner (U g (e m)) (U g (e n))

/-- **Unitarity relations for the columns.** The columns of the matrix of a unitary
representation are orthonormal: `∑ₖ conj D_{km}(g) D_{kn}(g) = δ_{mn}`. -/
theorem IsUnitary.hasSum_conj_matrixElement_mul_matrixElement [DecidableEq ι]
    {U : ContRepresentation 𝕜 G H} (hU : U.IsUnitary) (e : HilbertBasis ι 𝕜 H) (g : G)
    (m n : ι) :
    HasSum (fun k ↦ conj (matrixElement U e k m g) * matrixElement U e k n g)
      (if m = n then 1 else 0) := by
  simpa only [hU.inner_map_map, orthonormal_iff_ite.mp e.orthonormal m n] using
    ContRepresentation.hasSum_conj_matrixElement_mul_matrixElement U e g m n

/-- For a unitary representation every column of the matrix of `U g` is a unit vector:
`∑ₘ ‖D_{mn}(g)‖² = 1`. -/
theorem IsUnitary.hasSum_norm_sq_matrixElement {U : ContRepresentation 𝕜 G H}
    (hU : U.IsUnitary) (e : HilbertBasis ι 𝕜 H) (n : ι) (g : G) :
    HasSum (fun m ↦ ‖matrixElement U e m n g‖ ^ 2) 1 := by
  simpa only [matrixElement_def, hU.norm_map, e.orthonormal.norm_eq_one, one_pow] using
    e.hasSum_norm_inner_sq (U g (e n))

/-- A representation is unitary exactly when it preserves the inner products of the vectors of a
Hilbert basis. -/
theorem isUnitary_iff_inner_map_map_hilbertBasis (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) :
    U.IsUnitary ↔ ∀ g m n, ⟪U g (e m), U g (e n)⟫_𝕜 = ⟪e m, e n⟫_𝕜 := by
  refine ⟨fun hU g m n ↦ hU.inner_map_map g (e m) (e n), fun h ↦ ?_⟩
  exact (isUnitary_iff_norm_map U).mpr fun g ↦
    (LinearMap.norm_map_iff_inner_map_map (U g)).mpr (e.inner_map_map_of_inner_map_map (U g) (h g))

/-- A representation permuting a Hilbert basis is unitary. For a monoid it suffices that each
index map is injective, as is automatic for group actions. -/
theorem isUnitary_of_permuted_hilbertBasis [SMul G ι] [IsLeftCancelSMul G ι]
    (U : ContRepresentation 𝕜 G H) (e : HilbertBasis ι 𝕜 H)
    (hperm : ∀ (g : G) i, U g (e i) = e (g • i)) : U.IsUnitary := by
  classical
  refine (isUnitary_iff_inner_map_map_hilbertBasis U e).mpr fun g i j ↦ ?_
  have hinj : Function.Injective (fun i : ι ↦ g • i) := fun _ _ ↦ IsLeftCancelSMul.left_cancel g _ _
  simp only [hperm, orthonormal_iff_ite.mp e.orthonormal, hinj.eq_iff]

/-- **Unitarity relations.** A representation is unitary exactly when the columns of its matrix in
a Hilbert basis are orthonormal: `∑ₖ conj D_{km}(g) D_{kn}(g) = δ_{mn}` for all `g`, `m`, `n`. -/
theorem isUnitary_iff_hasSum_matrixElement [DecidableEq ι] (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) :
    U.IsUnitary ↔ ∀ g m n, HasSum (fun k ↦ conj (matrixElement U e k m g) *
      matrixElement U e k n g) (if m = n then 1 else 0) := by
  refine ⟨fun hU g m n ↦ hU.hasSum_conj_matrixElement_mul_matrixElement e g m n, fun h ↦ ?_⟩
  refine (isUnitary_iff_inner_map_map_hilbertBasis U e).mpr fun g m n ↦ ?_
  rw [orthonormal_iff_ite.mp e.orthonormal m n]
  exact (hasSum_conj_matrixElement_mul_matrixElement U e g m n).unique (h g m n)

end Monoid

section Group

variable [Group G]

/-- For a unitary representation the matrix of `U g⁻¹` is the conjugate transpose of the matrix
of `U g`: `D_{mn}(g⁻¹) = conj D_{nm}(g)`. -/
theorem IsUnitary.matrixElement_inv {U : ContRepresentation 𝕜 G H} (hU : U.IsUnitary)
    (e : HilbertBasis ι 𝕜 H) (m n : ι) (g : G) :
    matrixElement U e m n g⁻¹ = conj (matrixElement U e n m g) := by
  rw [matrixElement_def, hU.inner_map_right, inv_inv, matrixElement_def, inner_conj_symm]

/-- **Unitarity relations for the rows.** The rows of the matrix of a unitary representation are
orthonormal: `∑ₖ D_{mk}(g) conj D_{nk}(g) = δ_{mn}`. -/
theorem IsUnitary.hasSum_matrixElement_mul_conj_matrixElement [DecidableEq ι]
    {U : ContRepresentation 𝕜 G H} (hU : U.IsUnitary) (e : HilbertBasis ι 𝕜 H) (g : G)
    (m n : ι) :
    HasSum (fun k ↦ matrixElement U e m k g * conj (matrixElement U e n k g))
      (if m = n then 1 else 0) := by
  simpa only [hU.matrixElement_inv, RCLike.conj_conj] using
    hU.hasSum_conj_matrixElement_mul_matrixElement e g⁻¹ m n

end Group

end ContRepresentation
