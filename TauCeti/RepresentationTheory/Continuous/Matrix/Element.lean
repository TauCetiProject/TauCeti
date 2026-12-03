/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.RepresentationTheory.Continuous.Matrix.Coefficient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Matrix elements of a representation in a Hilbert basis

Let `U` be a continuous representation of a monoid `G` on an inner product space `H` over `𝕜`
(`ℝ` or `ℂ`) with Hilbert basis `e`. The matrix element `U.matrixElement e m n g` is
`D_{mn}(g) = ⟪e m, U g (e n)⟫`, conjugate-linear in the row vector, Edmonds's `⟨m|D(g)|n⟩`
[Edmonds, (4.1.10)]; Vilenkin–Klimyk [VK, §2.1.2].

Tau Ceti's matrix coefficient `ContRepresentation.matrixCoeff` uses the opposite order of the
inner product and assumes continuity in the operator norm; the bridge
`ContRepresentation.matrixElement_eq_conj_matrixCoeff` relates the two.

## Main definitions

* `ContRepresentation.matrixElement`: the matrix element `D_{mn}(g) = ⟪e m, U g (e n)⟫`.

## Main results

* `ContRepresentation.hasSum_matrixElement_mul`,
  `ContRepresentation.summable_norm_matrixElement_mul`: the **addition theorem**
  `D_{mn}(gh) = Σₖ D_{mk}(g) D_{kn}(h)`, with absolute convergence.
* `ContRepresentation.matrixElement_one`: `D_{mn}(1) = δ_{mn}`.
* `ContRepresentation.matrixElement_trivial`: the trivial representation has `D_{mn}(g) = δ_{mn}`.
* `ContRepresentation.matrixElement_inv`: for a unitary representation of a group,
  `D_{mn}(g⁻¹) = conj D_{nm}(g)`.
* `ContRepresentation.isUnitary_iff_hasSum_matrixElement`: the **unitarity relations**: `U` is
  unitary exactly when the columns of its matrices are orthonormal,
  `Σₖ conj D_{km}(g) D_{kn}(g) = δ_{mn}`; for a group the rows are then orthonormal as well
  (`ContRepresentation.IsUnitary.hasSum_matrixElement_mul_conj`).
* `ContRepresentation.hasSum_matrixElement_basis_change`: the matrix elements in a second Hilbert
  basis `e'` as the iterated sum `D'_{m'm} = Σⱼ conj c_{jm'} (Σₖ D_{jk} c_{km})`,
  `c_{jm} = ⟪e j, e' m⟫`.

## Implementation notes

The addition theorem is the expansion `HilbertBasis.hasSum_inner_mul_inner_apply` of
`⟪e_m, U(g) U(h) e_n⟫` in the coordinates of `U(h) e_n`; its absolute convergence is automatic,
since a summable family in the finite-dimensional space `𝕜` is absolutely summable. Unitarity is
tested on the basis vectors (`ContRepresentation.isUnitary_iff_inner_map_map_hilbertBasis`), since
two continuous linear functionals that agree on a Hilbert basis are equal
(`HilbertBasis.ext_continuousLinearMap`).

The definition and the first results follow the prior formalization lean-SFVK of B. J. Braams
(<https://github.com/bjbraams/lean-SFVK>, Apache-2.0), file
`SFVKMathlib/RepresentationTheory/Continuous/MatrixElement.lean`.

## References

* [Edmonds] A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press,
  1957, (4.1.10).
* [VK] N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §2.1.2.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §2.6.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace ContRepresentation

variable {𝕜 G H ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Monoid

variable [Monoid G]

/-- The matrix element `D_{mn}(g) = ⟪e m, U g (e n)⟫` of the representation `U` in the Hilbert
basis `e`, conjugate-linear in the row vector `e m`; Edmonds's `⟨m|D(g)|n⟩`. -/
noncomputable def matrixElement (U : ContRepresentation 𝕜 G H) (e : HilbertBasis ι 𝕜 H)
    (m n : ι) (g : G) : 𝕜 :=
  ⟪e m, U g (e n)⟫_𝕜

/-- Unfolds `ContRepresentation.matrixElement`. -/
theorem matrixElement_def (U : ContRepresentation 𝕜 G H) (e : HilbertBasis ι 𝕜 H) (m n : ι)
    (g : G) : U.matrixElement e m n g = ⟪e m, U g (e n)⟫_𝕜 :=
  (rfl)

/-- For a representation that is continuous in the operator norm, the matrix element is the
conjugate of the matrix coefficient with the column vector first:
`D_{mn}(g) = conj ⟪U g (e n), e m⟫`. -/
theorem matrixElement_eq_conj_matrixCoeff [TopologicalSpace G] (U : ContRepresentation 𝕜 G H)
    (hU : Continuous U) (e : HilbertBasis ι 𝕜 H) (m n : ι) (g : G) :
    U.matrixElement e m n g = conj (U.matrixCoeff hU (e n) (e m) g) := by
  rw [matrixElement_def, matrixCoeff_apply, inner_conj_symm]

/-- If the orbit map `g ↦ U g (e n)` is continuous, then so is the matrix element
`g ↦ D_{mn}(g)`. -/
theorem continuous_matrixElement [TopologicalSpace G] (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (m n : ι) (h : Continuous fun g => U g (e n)) :
    Continuous (U.matrixElement e m n) :=
  continuous_const.inner h

/-- At the identity, `D_{mn}(1) = δ_{mn}`. -/
@[simp]
theorem matrixElement_one [DecidableEq ι] (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (m n : ι) :
    U.matrixElement e m n 1 = if m = n then 1 else 0 := by
  simpa only [matrixElement_def, map_one, one_apply_eq_self] using
    orthonormal_iff_ite.mp e.orthonormal m n

/-- For the trivial representation, `D_{mn}(g) = δ_{mn}` for every `g`. -/
@[simp]
theorem matrixElement_trivial [DecidableEq ι] (e : HilbertBasis ι 𝕜 H) (m n : ι) (g : G) :
    (trivial 𝕜 G H).matrixElement e m n g = if m = n then 1 else 0 := by
  simpa only [matrixElement_def, trivial_apply] using
    orthonormal_iff_ite.mp e.orthonormal m n

/-- **Addition theorem.** `D_{mn}(gh) = Σₖ D_{mk}(g) D_{kn}(h)`. -/
theorem hasSum_matrixElement_mul (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (m n : ι) (g h : G) :
    HasSum (fun k => U.matrixElement e m k g * U.matrixElement e k n h)
      (U.matrixElement e m n (g * h)) := by
  simpa only [matrixElement_def, map_mul, mul_apply_eq_comp, Function.comp_apply,
    mul_comm (⟪e m, _⟫_𝕜)] using e.hasSum_inner_mul_inner_apply (U g) (e m) (U h (e n))

/-- The series of the addition theorem converges absolutely. -/
theorem summable_norm_matrixElement_mul (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (m n : ι) (g h : G) :
    Summable (fun k => ‖U.matrixElement e m k g * U.matrixElement e k n h‖) :=
  (U.hasSum_matrixElement_mul e m n g h).summable.norm

/-- The matrix of `U g` acts on coordinates: `⟪e j, U g v⟫ = Σₖ D_{jk}(g) ⟪e k, v⟫`. -/
theorem hasSum_matrixElement_mul_inner (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (j : ι) (g : G) (v : H) :
    HasSum (fun k => U.matrixElement e j k g * ⟪e k, v⟫_𝕜) ⟪e j, U g v⟫_𝕜 := by
  simpa only [matrixElement_def, mul_comm (⟪e j, _⟫_𝕜)] using
    e.hasSum_inner_mul_inner_apply (U g) (e j) v

/-- **Change of basis.** For a second Hilbert basis `e'` with `c_{jm} = ⟪e j, e' m⟫`, the matrix
elements in `e'` are the iterated sums `D'_{m'm}(g) = Σⱼ conj c_{jm'} (Σₖ D_{jk}(g) c_{km})`;
the inner sums are `hasSum_matrixElement_mul_inner`. -/
theorem hasSum_matrixElement_basis_change (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) (e' : HilbertBasis ι' 𝕜 H) (m' m : ι') (g : G) :
    HasSum (fun j => conj ⟪e j, e' m'⟫_𝕜 *
        ∑' k, U.matrixElement e j k g * ⟪e k, e' m⟫_𝕜) (U.matrixElement e' m' m g) := by
  rw [matrixElement_def]
  convert e.hasSum_inner_mul_inner (e' m') (U g (e' m)) using 2 with j
  rw [(U.hasSum_matrixElement_mul_inner e j g _).tsum_eq, inner_conj_symm]

/-- A representation is unitary as soon as it preserves the inner products of the vectors of a
Hilbert basis. -/
theorem isUnitary_iff_inner_map_map_hilbertBasis (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) :
    U.IsUnitary ↔ ∀ g m n, ⟪U g (e m), U g (e n)⟫_𝕜 = ⟪e m, e n⟫_𝕜 := by
  refine ⟨fun hU g m n => hU.inner_map_map g _ _, fun h => (isUnitary_iff_norm_map U).2 fun g =>
    (LinearMap.norm_map_iff_inner_map_map (U g)).2 ?_⟩
  -- First the inner products with a basis vector in the first slot, then all of them.
  have h₁ (m : ι) (w : H) : ⟪U g (e m), U g w⟫_𝕜 = ⟪e m, w⟫_𝕜 := by
    have := e.ext_continuousLinearMap (A := (innerSL 𝕜 (U g (e m))).comp (U g))
      (B := innerSL 𝕜 (e m)) fun n => by simpa using h g m n
    simpa using DFunLike.congr_fun this w
  intro v w
  have := e.ext_continuousLinearMap (A := (innerSL 𝕜 (U g v)).comp (U g))
    (B := innerSL 𝕜 v) fun m => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [← inner_conj_symm, h₁, inner_conj_symm]
  simpa using DFunLike.congr_fun this w

/-- **Unitarity relations.** A representation is unitary exactly when the columns of its matrices
in a Hilbert basis are orthonormal: `Σₖ conj D_{km}(g) D_{kn}(g) = δ_{mn}` for all `g`, `m`,
`n`. -/
theorem isUnitary_iff_hasSum_matrixElement [DecidableEq ι] (U : ContRepresentation 𝕜 G H)
    (e : HilbertBasis ι 𝕜 H) :
    U.IsUnitary ↔ ∀ g m n, HasSum (fun k => conj (U.matrixElement e k m g) *
      U.matrixElement e k n g) (if m = n then 1 else 0) := by
  have hsum (g : G) (m n : ι) : HasSum (fun k => conj (U.matrixElement e k m g) *
      U.matrixElement e k n g) ⟪U g (e m), U g (e n)⟫_𝕜 := by
    simpa only [matrixElement_def, inner_conj_symm] using
      e.hasSum_inner_mul_inner (U g (e m)) (U g (e n))
  rw [isUnitary_iff_inner_map_map_hilbertBasis U e]
  refine forall₃_congr fun g m n => ?_
  rw [← orthonormal_iff_ite.mp e.orthonormal m n]
  exact ⟨fun h => h ▸ hsum g m n, fun h => (hsum g m n).unique h⟩

/-- For a unitary representation, every column of its matrices in a Hilbert basis is a unit
vector: `Σₘ ‖D_{mn}(g)‖² = 1`. -/
theorem IsUnitary.hasSum_norm_sq_matrixElement {U : ContRepresentation 𝕜 G H}
    (hU : U.IsUnitary) (e : HilbertBasis ι 𝕜 H) (n : ι) (g : G) :
    HasSum (fun m => ‖U.matrixElement e m n g‖ ^ 2) 1 := by
  simpa only [matrixElement_def, hU.norm_map, e.orthonormal.norm_eq_one, one_pow] using
    e.hasSum_norm_inner_sq (U g (e n))

end Monoid

section Group

variable [Group G]

/-- **Inverse.** For a unitary representation, `D_{mn}(g⁻¹) = conj D_{nm}(g)`. -/
theorem matrixElement_inv (U : ContRepresentation 𝕜 G H) (hU : U.IsUnitary)
    (e : HilbertBasis ι 𝕜 H) (m n : ι) (g : G) :
    U.matrixElement e m n g⁻¹ = conj (U.matrixElement e n m g) := by
  rw [matrixElement_def, matrixElement_def, ← hU.inner_map_left, inner_conj_symm]

/-- **Unitarity relations, rows.** For a unitary representation of a group, the rows of its
matrices in a Hilbert basis are orthonormal: `Σₖ D_{mk}(g) conj D_{nk}(g) = δ_{mn}`. -/
theorem IsUnitary.hasSum_matrixElement_mul_conj [DecidableEq ι]
    {U : ContRepresentation 𝕜 G H} (hU : U.IsUnitary) (e : HilbertBasis ι 𝕜 H) (g : G)
    (m n : ι) :
    HasSum (fun k => U.matrixElement e m k g * conj (U.matrixElement e n k g))
      (if m = n then 1 else 0) := by
  convert (U.isUnitary_iff_hasSum_matrixElement e).1 hU g⁻¹ m n using 2 with k
  rw [U.matrixElement_inv hU, U.matrixElement_inv hU, RCLike.conj_conj]

end Group

end ContRepresentation
