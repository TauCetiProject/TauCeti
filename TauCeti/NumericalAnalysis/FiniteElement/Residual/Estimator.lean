/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Analysis.MvPolynomial.Divergence

/-!
# The residual error indicator

Let `u_h` be a function on the domain of a simplicial mesh in `ℝᵈ` that is a polynomial `q_K` on
each cell `K`, and `D_K` a constant coefficient matrix on each cell. As an approximation of a
solution of `-div (D ∇u) = f` it leaves the residual `f + div (D_K ∇q_K)` in the cells, and on an
interior facet `F` the jump `J_{K,F}` of the normal component of the flux `D ∇u_h`. The *residual
error indicator*

`η_K² = |K|^(2/d) ∫_K (f + div (D_K ∇q_K))² + |K|^(1/d) ∑_F ∫_F J_{K,F}²`

is computable from `f` and `u_h` and measures the error locally. The scaling uses the volume rather
than the diameter of the cell, so that every bisection of a cell reduces it. The bounds of the
indicator by the error involve the *data oscillation*, the squared `L²(K)`-distance of `f` to
polynomials.

## Main definitions

* `TauCeti.dataOsc`: the squared distance in `L²(K)` to the polynomials of degree at most `l`;
* `TauCeti.SimplicialMesh.normalFluxJump`: the jump of the normal flux over a facet, a polynomial;
* `TauCeti.SimplicialMesh.residualIndicatorSq`: the squared indicator `η_K²`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Chapter 34.
* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, Chapter 1.
-/

public section

open MeasureTheory MvPolynomial
open scoped Gradient Matrix RealInnerProductSpace

namespace TauCeti

/-- The **data oscillation** of `f` on a cell `K`: the squared distance in `L²(K)` of `f` to the
polynomials of degree at most `l`, `inf_p ∫_K (f - p)²`. -/
noncomputable def dataOsc {d : ℕ} (l : ℕ) (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ⨅ p : polynomialsDegLE (Fin d) l,
    ∫ x in K.closedInterior, (f x - (p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2

section DataOsc

variable {d l : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
  (f : EuclideanSpace ℝ (Fin d) → ℝ)

theorem _root_.Affine.Simplex.dataOsc_def : dataOsc l K f = ⨅ p : polynomialsDegLE (Fin d) l,
    ∫ x in K.closedInterior, (f x - (p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 :=
  (rfl)

/-- The data oscillation is nonnegative. -/
theorem _root_.Affine.Simplex.dataOsc_nonneg : 0 ≤ dataOsc l K f :=
  Real.iInf_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

variable {f} in
/-- The data oscillation is at most the squared distance to any admissible polynomial. -/
theorem _root_.Affine.Simplex.dataOsc_le {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ polynomialsDegLE (Fin d) l) :
    dataOsc l K f ≤ ∫ x in K.closedInterior, (f x - p x) ^ 2 :=
  ciInf_le (f := fun p : polynomialsDegLE (Fin d) l ↦
      ∫ x in K.closedInterior, (f x - (p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2)
    ⟨0, by rintro _ ⟨_, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩ ⟨p, hp⟩

variable {f} in
/-- The data oscillation is the greatest lower bound of the squared distances to the admissible
polynomials. -/
theorem _root_.Affine.Simplex.le_dataOsc_iff {c : ℝ} :
    c ≤ dataOsc l K f ↔
      ∀ p ∈ polynomialsDegLE (Fin d) l, c ≤ ∫ x in K.closedInterior, (f x - p x) ^ 2 :=
  ⟨fun h _ hp ↦ h.trans (K.dataOsc_le hp), fun h ↦ le_ciInf fun p ↦ h p p.property⟩

variable {f} in
/-- The oscillation of a polynomial of the comparison degree vanishes. -/
@[simp]
theorem _root_.Affine.Simplex.dataOsc_eq_zero_of_mem_polynomialsDegLE
    (hf : f ∈ polynomialsDegLE (Fin d) l) : dataOsc l K f = 0 :=
  le_antisymm ((K.dataOsc_le hf).trans_eq (by simp)) (K.dataOsc_nonneg f)

end DataOsc

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)
  (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ)

/-- The jump of the normal flux over the facet of the cell `i` opposite its vertex `a`, for the
piecewise polynomial `q` and the piecewise constant coefficient `D`: the polynomial
`(D i ∇(q i) - D j ∇(q j)) · n` if the cell `j` lies across the facet, where `n` is the unit normal
pointing out of the cell `i`, and `0` on a boundary facet. -/
noncomputable def normalFluxJump (i : Fin M.numCells) (a : Fin (d + 1)) :
    MvPolynomial (Fin d) ℝ :=
  (M.neighbor i a).elim 0 fun j ↦
    ∑ l, C ((M.cell i).facetNormal a l) *
      (((D i).map C *ᵥ polyGradient (q i)) l - ((D j).map C *ᵥ polyGradient (q j)) l)

theorem normalFluxJump_def (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.normalFluxJump D q i a = (M.neighbor i a).elim 0 fun j ↦
      ∑ l, C ((M.cell i).facetNormal a l) *
        (((D i).map C *ᵥ polyGradient (q i)) l - ((D j).map C *ᵥ polyGradient (q j)) l) :=
  (rfl)

variable {M} in
/-- The flux jump over an interior facet, with the cell `j` across, is the polynomial
`(D i ∇(q i) - D j ∇(q j)) · n`. -/
theorem normalFluxJump_eq_of_neighbor_eq_some {i j : Fin M.numCells} {a : Fin (d + 1)}
    (h : M.neighbor i a = some j) :
    M.normalFluxJump D q i a = ∑ l, C ((M.cell i).facetNormal a l) *
      (((D i).map C *ᵥ polyGradient (q i)) l - ((D j).map C *ᵥ polyGradient (q j)) l) := by
  rw [normalFluxJump_def, h, Option.elim_some]

variable {M} in
/-- The normal flux does not jump over a boundary facet. -/
@[simp]
theorem normalFluxJump_of_isBoundaryFacet {i : Fin M.numCells} {a : Fin (d + 1)}
    (h : M.IsBoundaryFacet i a) : M.normalFluxJump D q i a = 0 := by
  rw [normalFluxJump, M.neighbor_eq_none_iff.2 h, Option.elim_none]

/-- The flux jump evaluates to `⟪D i ∇(q i) - D j ∇(q j), n⟫` if the cell `j` lies across the
facet, with `n` the unit normal pointing out of the cell `i`, and to `0` on a boundary facet. -/
theorem polynomialEvalₗ_normalFluxJump (i : Fin M.numCells) (a : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x = (M.neighbor i a).elim 0 fun j ↦
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin d) (q i)) x) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin d) (q j)) x),
        (M.cell i).facetNormal a⟫ := by
  rw [normalFluxJump]
  cases M.neighbor i a with
  | none => simp
  | some j =>
    simp only [Option.elim_some, congrFun (toEuclideanCLM_gradient_polynomialEvalₗ _ _) x,
      polynomialEvalₗ_apply, map_sum, map_mul, eval_C, map_sub, PiLp.inner_apply, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial]

variable {M} in
/-- The jump over an interior facet is the same seen from either of its two cells: both the
difference of the fluxes and the normal change sign. -/
theorem normalFluxJump_eq_of_neighborFacet_eq_some {i j : Fin M.numCells} {a b : Fin (d + 1)}
    (h : M.neighborFacet i a = some (j, b)) :
    M.normalFluxJump D q j b = M.normalFluxJump D q i a := by
  rw [normalFluxJump_eq_of_neighbor_eq_some D q (M.neighbor_eq_some_of_neighborFacet_eq_some h),
    normalFluxJump_eq_of_neighbor_eq_some D q
      (M.neighbor_eq_some_of_neighborFacet_eq_some (M.neighborFacet_eq_some_symm h)),
    M.facetNormal_eq_neg_of_neighborFacet_eq_some h]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PiLp.neg_apply, C_neg]
  ring

/-- The zero piecewise polynomial has zero flux jump. -/
@[simp]
theorem normalFluxJump_zero (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.normalFluxJump D 0 i a = 0 := by
  rw [normalFluxJump_def]
  cases M.neighbor i a <;> simp

/-- The flux jump is additive in the piecewise polynomial. -/
@[simp]
theorem normalFluxJump_add (w : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells)
    (a : Fin (d + 1)) :
    M.normalFluxJump D (q + w) i a = M.normalFluxJump D q i a + M.normalFluxJump D w i a := by
  simp only [normalFluxJump_def]
  cases M.neighbor i a with
  | none => simp
  | some j =>
    simp only [Option.elim_some, Pi.add_apply, map_add, Matrix.mulVec_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The flux jump changes sign with the piecewise polynomial. -/
@[simp]
theorem normalFluxJump_neg (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.normalFluxJump D (-q) i a = -M.normalFluxJump D q i a := by
  rw [eq_neg_iff_add_eq_zero, ← normalFluxJump_add, neg_add_cancel, normalFluxJump_zero]

/-- The flux jumps of a piecewise polynomial of degree at most `k + 1` have degree at most `k`. -/
theorem totalDegree_normalFluxJump_le {k : ℕ} (hq : ∀ i, (q i).totalDegree ≤ k + 1)
    (i : Fin M.numCells) (a : Fin (d + 1)) : (M.normalFluxJump D q i a).totalDegree ≤ k := by
  have hflux (j l) : (((D j).map C *ᵥ polyGradient (q j)) l).totalDegree ≤ k :=
    mem_polyFieldsTotalDegreeLE.1
      ((D j).mulVec_polyGradient_mem_polyFieldsTotalDegreeLE (hq j)) l
  rw [normalFluxJump]
  cases M.neighbor i a with
  | none => simp
  | some j =>
    refine totalDegree_finsetSum_le fun l _ ↦ (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (max_le (hflux i l) (hflux j l))

/-- The squared **residual error indicator** of the cell `K = Kᵢ`, for the load `f`, the piecewise
constant coefficient `D` and the piecewise polynomial `q`:
`|K|^(2/d) ∫_K (f + div (D i ∇(q i)))² + |K|^(1/d) ∑ₐ ∫_{Fₐ} J_{i,a}²`, with `J_{i,a}` the jump of
the normal flux over the facet `Fₐ`. -/
noncomputable def residualIndicatorSq (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin M.numCells) : ℝ :=
  (M.cell i).cellSize ^ 2 * (∫ x in (M.cell i).closedInterior,
      (f x + polynomialEvalₗ (Fin d) (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) ^ 2) +
    (M.cell i).cellSize * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x ^ 2 ∂μHE[d - 1]

theorem residualIndicatorSq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin M.numCells) :
    M.residualIndicatorSq D q f i =
      (M.cell i).cellSize ^ 2 * (∫ x in (M.cell i).closedInterior,
          (f x + polynomialEvalₗ (Fin d)
            (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) ^ 2) +
        (M.cell i).cellSize * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x ^ 2 ∂μHE[d - 1] :=
  (rfl)

/-- The squared indicator does not change if both the load and the piecewise polynomial change
sign. -/
@[simp]
theorem residualIndicatorSq_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin M.numCells) :
    M.residualIndicatorSq D (-q) (-f) i = M.residualIndicatorSq D q f i := by
  simp only [residualIndicatorSq_def, normalFluxJump_neg, Pi.neg_apply, map_neg, Matrix.mulVec_neg,
    ← neg_add, neg_sq]

/-- The squared indicator is nonnegative. -/
theorem residualIndicatorSq_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin M.numCells) :
    0 ≤ M.residualIndicatorSq D q f i :=
  add_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (M.cell i).cellSize_nonneg
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

end SimplicialMesh

end TauCeti
