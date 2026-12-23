/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.MvPolynomial.RaviartThomasTrace
public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
import Mathlib.Algebra.MvPolynomial.CommRing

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
* `TauCeti.SimplicialMesh.facetPatch`: a cell together with its neighbours across facets;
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
open scoped Gradient

namespace TauCeti

section Flux

variable {ι : Type*} [Fintype ι]

/-- The flux `D ∇q` of a polynomial evaluates to the matrix `D` applied to its gradient. -/
theorem polynomialEvalₗ_polyFlux (D : Matrix ι ι ℝ) (q : MvPolynomial ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    (fun i ↦ polynomialEvalₗ ι (polyFlux D q i) x) =
      D.mulVec (∇ (polynomialEvalₗ ι q) x : EuclideanSpace ℝ ι) := by
  classical
  ext i
  rw [q.gradient_polynomialEvalₗ]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]

end Flux

/-- The **data oscillation** of `f` on a cell `K`: the squared distance in `L²(K)` of `f` to the
polynomials of degree at most `l`, `inf_p ∫_K (f - p)²`. -/
noncomputable def dataOsc {d : ℕ} (l : ℕ) (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ⨅ p : polynomialsDegLE (Fin d) l,
    ∫ x in K.closedInterior, (f x - (p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2

section DataOsc

variable {d l : ℕ} (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
  (f : EuclideanSpace ℝ (Fin d) → ℝ)

theorem dataOsc_def : dataOsc l K f = ⨅ p : polynomialsDegLE (Fin d) l,
    ∫ x in K.closedInterior, (f x - (p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 :=
  (rfl)

/-- The data oscillation is nonnegative. -/
theorem dataOsc_nonneg : 0 ≤ dataOsc l K f :=
  Real.iInf_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

variable {f} in
/-- The data oscillation is at most the squared distance to any admissible polynomial. -/
theorem dataOsc_le {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ polynomialsDegLE (Fin d) l) :
    dataOsc l K f ≤ ∫ x in K.closedInterior, (f x - p x) ^ 2 :=
  ciInf_le (f := fun p : polynomialsDegLE (Fin d) l ↦
      ∫ x in K.closedInterior, (f x - (p : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2)
    ⟨0, by rintro _ ⟨_, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩ ⟨p, hp⟩

/-- Some admissible polynomial attains the data oscillation up to any positive error. -/
theorem exists_setIntegral_sub_sq_lt_dataOsc_add {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ polynomialsDegLE (Fin d) l,
      ∫ x in K.closedInterior, (f x - p x) ^ 2 < dataOsc l K f + ε := by
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (dataOsc l K f) hε)
  exact ⟨p, p.property, hp⟩

variable {f} in
/-- The oscillation of a polynomial of the comparison degree vanishes. -/
theorem dataOsc_eq_zero_of_mem_polynomialsDegLE (hf : f ∈ polynomialsDegLE (Fin d) l) :
    dataOsc l K f = 0 :=
  le_antisymm ((dataOsc_le K hf).trans_eq (by simp)) (dataOsc_nonneg K f)

end DataOsc

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)
  (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ)

open Classical in
/-- The facet patch of a cell: the cell itself and its neighbours across facets. -/
noncomputable def facetPatch (i : Fin M.numCells) : Finset (Fin M.numCells) :=
  insert i (Finset.univ.filter fun j ↦ ∃ a, M.neighbor i a = some j)

@[simp]
theorem mem_facetPatch {i j : Fin M.numCells} :
    j ∈ M.facetPatch i ↔ j = i ∨ ∃ a, M.neighbor i a = some j := by
  simp [facetPatch]

/-- A cell belongs to its facet patch. -/
theorem self_mem_facetPatch (i : Fin M.numCells) : i ∈ M.facetPatch i :=
  M.mem_facetPatch.2 (Or.inl rfl)

/-- The jump of the normal flux over the facet of the cell `i` opposite its vertex `a`, for the
piecewise polynomial `q` and the piecewise constant coefficient `D`: the polynomial
`(D i ∇(q i) - D j ∇(q j)) · n` if the cell `j` lies across the facet, where `n` is the unit normal
pointing out of the cell `i`, and `0` on a boundary facet. -/
noncomputable def normalFluxJump (i : Fin M.numCells) (a : Fin (d + 1)) :
    MvPolynomial (Fin d) ℝ :=
  (M.neighbor i a).elim 0 fun j ↦
    ∑ l, C ((M.cell i).facetNormal a l) * (polyFlux (D i) (q i) l - polyFlux (D j) (q j) l)

variable {M} in
/-- The normal flux does not jump over a boundary facet. -/
theorem normalFluxJump_eq_zero {i : Fin M.numCells} {a : Fin (d + 1)}
    (h : M.IsBoundaryFacet i a) : M.normalFluxJump D q i a = 0 := by
  rw [normalFluxJump, M.neighbor_eq_none_iff.2 h, Option.elim_none]

variable {M} in
/-- Over an interior facet the jump is the difference of the normal components of the two fluxes. -/
theorem polynomialEvalₗ_normalFluxJump {i j : Fin M.numCells} {a : Fin (d + 1)}
    (h : M.neighbor i a = some j) (x : EuclideanSpace ℝ (Fin d)) :
    polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x =
      normalComp (polyFlux (D i) (q i)) ((M.cell i).facetNormal a) x -
        normalComp (polyFlux (D j) (q j)) ((M.cell i).facetNormal a) x := by
  rw [normalFluxJump, h, Option.elim_some, normalComp_def, normalComp_def, ← Finset.sum_sub_distrib]
  simp only [polynomialEvalₗ_apply, map_sum, map_mul, eval_C, map_sub, mul_sub]

/-- The flux jumps have at most the degree of the piecewise polynomial. -/
theorem totalDegree_normalFluxJump_le {k : ℕ} (hq : ∀ i, (q i).totalDegree ≤ k)
    (i : Fin M.numCells) (a : Fin (d + 1)) : (M.normalFluxJump D q i a).totalDegree ≤ k := by
  have hflux (j l) : (polyFlux (D j) (q j) l).totalDegree ≤ k :=
    mem_polyFieldsTotalDegreeLE.1 (map_polyFlux_restrictTotalDegree (D j) k
      ⟨q j, (mem_restrictTotalDegree _ _ _).2 ((hq j).trans k.le_succ), rfl⟩) l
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
      (f x + polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x) ^ 2) +
    (M.cell i).cellSize * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x ^ 2 ∂μHE[d - 1]

theorem residualIndicatorSq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin M.numCells) :
    M.residualIndicatorSq D q f i =
      (M.cell i).cellSize ^ 2 * (∫ x in (M.cell i).closedInterior,
          (f x + polynomialEvalₗ (Fin d) (polyDivergence (polyFlux (D i) (q i))) x) ^ 2) +
        (M.cell i).cellSize * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x ^ 2 ∂μHE[d - 1] :=
  (rfl)

/-- The squared indicator is nonnegative. -/
theorem residualIndicatorSq_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin M.numCells) :
    0 ≤ M.residualIndicatorSq D q f i :=
  add_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (M.cell i).cellSize_nonneg
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

end SimplicialMesh

end TauCeti
