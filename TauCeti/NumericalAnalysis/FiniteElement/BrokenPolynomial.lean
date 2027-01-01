/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# Broken polynomials on a simplicial mesh

Each cell carries its own polynomial, so adjacent cells may have different traces on a
shared facet. The degree bound gives a finite-dimensional space, and the broken gradient
form pairs the gradients cell by cell without any continuity assumption. On each
oriented facet we pair jumps, average normal derivatives and bound the one-sided
normal derivative by the gradient trace inequality (Ern–Guermond, *Finite Elements II*,
(38.10), p. 203).
-/

public section

noncomputable section

open MvPolynomial MeasureTheory
open scoped Gradient InnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- Scalar polynomial data indexed by the cells, without any matching condition. -/
abbrev CellPolynomials := Fin M.numCells → MvPolynomial (Fin d) ℝ

/-- The sum of the gradient pairings over the cells. -/
def brokenGradientForm : LinearMap.BilinForm ℝ M.CellPolynomials :=
  LinearMap.BilinForm.pi fun i ↦ (M.cell i).polynomialGradientForm

theorem brokenGradientForm_apply (u v : M.CellPolynomials) :
    M.brokenGradientForm u v = ∑ i, (M.cell i).polynomialGradientForm (u i) (v i) := by
  rw [brokenGradientForm, LinearMap.BilinForm.pi_apply]

theorem brokenGradientForm_comm (u v : M.CellPolynomials) :
    M.brokenGradientForm u v = M.brokenGradientForm v u := by
  simp only [brokenGradientForm_apply, Affine.Simplex.polynomialGradientForm_apply,
    Affine.Simplex.polynomialL2_comm]

theorem brokenGradientForm_self_nonneg (v : M.CellPolynomials) : 0 ≤ M.brokenGradientForm v v := by
  rw [brokenGradientForm_apply]
  exact Finset.sum_nonneg fun i _ ↦ (M.cell i).polynomialGradientForm_self_nonneg _

variable [NeZero d]

private def exteriorPoly (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.CellPolynomials →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  (M.neighbor i a).elim 0 fun j ↦ LinearMap.proj j

/-- Jump from cell `i` across the facet opposite `a`, with zero exterior value. -/
def jumpPoly (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.CellPolynomials →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  LinearMap.proj i - M.exteriorPoly i a

theorem jumpPoly_apply (i : Fin M.numCells) (a : Fin (d + 1)) (v : M.CellPolynomials) :
    M.jumpPoly i a v = v i - (M.neighbor i a).elim 0 v := by
  rw [jumpPoly, exteriorPoly]
  cases M.neighbor i a <;> simp

/-- On a boundary facet the jump is the trace from the cell. -/
@[simp]
theorem jumpPoly_of_isBoundaryFacet (u : M.CellPolynomials)
    {i : Fin M.numCells} {a : Fin (d + 1)} (h : M.IsBoundaryFacet i a) :
    M.jumpPoly i a u = u i := by
  rw [jumpPoly_apply, (M.neighbor_eq_none_iff).2 h, Option.elim_none, sub_zero]

/-- On an interior facet the jump is the difference of the polynomials of the two cells. -/
theorem jumpPoly_of_neighbor_eq_some (u : M.CellPolynomials)
    {i j : Fin M.numCells} {a : Fin (d + 1)} (h : M.neighbor i a = some j) :
    M.jumpPoly i a u = u i - u j := by
  rw [jumpPoly_apply, h, Option.elim_some]

/-- A global polynomial has zero jump on every facet exactly when it vanishes on
the mesh boundary. The interior jumps vanish identically. -/
theorem eqOn_jumpPoly_zero_iff {p : MvPolynomial (Fin d) ℝ} :
    (∀ i a, Set.EqOn (polynomialEvalₗ (Fin d) (M.jumpPoly i a (fun _ ↦ p))) 0
      ((M.cell i).faceOpposite a).closedInterior) ↔
    Set.EqOn (polynomialEvalₗ (Fin d) p) 0 (frontier M.domain) := by
  rw [M.eqOn_frontier_domain_iff]
  constructor
  · intro h i a ha
    simpa only [M.jumpPoly_of_isBoundaryFacet _ ha] using h i a
  · intro h i a
    cases hn : M.neighbor i a with
    | none =>
      have ha := M.neighbor_eq_none_iff.mp hn
      rw [M.jumpPoly_of_isBoundaryFacet _ ha]
      exact h i a ha
    | some j =>
      rw [M.jumpPoly_of_neighbor_eq_some _ hn, sub_self, map_zero]
      exact Set.eqOn_refl _ _

/-- Average normal derivative across a facet in the outward direction of cell `i`.
On the boundary this is the full interior normal derivative. -/
def avgNormalDeriv (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.CellPolynomials →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  M.faceWeight i a • ((M.cell i).normalDerivPoly a).comp
    (LinearMap.proj i + M.exteriorPoly i a)

theorem avgNormalDeriv_apply (i : Fin M.numCells) (a : Fin (d + 1)) (v : M.CellPolynomials) :
    M.avgNormalDeriv i a v = M.faceWeight i a •
      (M.cell i).normalDerivPoly a (v i + (M.neighbor i a).elim 0 v) := by
  rw [avgNormalDeriv, exteriorPoly]
  cases M.neighbor i a <;> simp

/-- The average on a boundary facet is the one-sided normal derivative. -/
@[simp]
theorem avgNormalDeriv_of_isBoundaryFacet (u : M.CellPolynomials)
    {i : Fin M.numCells} {a : Fin (d + 1)} (h : M.IsBoundaryFacet i a) :
    M.avgNormalDeriv i a u = (M.cell i).normalDerivPoly a (u i) := by
  rw [avgNormalDeriv_apply, M.faceWeight_of_isBoundaryFacet h, (M.neighbor_eq_none_iff).2 h,
    Option.elim_none, add_zero, one_smul]

/-- On an interior facet both derivatives use the outward normal of the first cell. -/
theorem avgNormalDeriv_of_neighbor_eq_some (u : M.CellPolynomials)
    {i j : Fin M.numCells} {a : Fin (d + 1)} (h : M.neighbor i a = some j) :
    M.avgNormalDeriv i a u = (1 / 2 : ℝ) • (M.cell i).normalDerivPoly a (u i + u j) := by
  rw [avgNormalDeriv_apply, M.faceWeight_of_neighbor_eq_some h, h, Option.elim_some]

/-- The jump pairing weighted by the inverse facet diameter, counting each facet once. -/
def jumpForm : LinearMap.BilinForm ℝ M.CellPolynomials :=
  ∑ i, ∑ a, (M.faceWeight i a / ((M.cell i).faceOpposite a).cellDiam) •
    ((M.cell i).faceOpposite a).polynomialL2.compl₁₂ (M.jumpPoly i a) (M.jumpPoly i a)

theorem jumpForm_apply (u v : M.CellPolynomials) :
    M.jumpForm u v = ∑ i, ∑ a, M.faceWeight i a / ((M.cell i).faceOpposite a).cellDiam *
      ((M.cell i).faceOpposite a).polynomialL2 (M.jumpPoly i a u) (M.jumpPoly i a v) := by
  simp only [jumpForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.compl₁₂_apply]

theorem jumpForm_comm (u v : M.CellPolynomials) : M.jumpForm u v = M.jumpForm v u := by
  simp only [jumpForm_apply, Affine.Simplex.polynomialL2_comm]

theorem jumpForm_self_nonneg (v : M.CellPolynomials) : 0 ≤ M.jumpForm v v := by
  rw [jumpForm_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg
    (div_nonneg (M.faceWeight_pos i a).le ((M.cell i).faceOpposite a).cellDiam_nonneg)
    (Affine.Simplex.polynomialL2_self_nonneg _ _)

/-- Discrete trace inequality for gradients. On each facet, its diameter times the
squared surface norm of the normal derivative is bounded by `c²` times the cell energy. -/
def HasGradTrace (k : ℕ) (c : ℝ) : Prop :=
  ∀ i a, ∀ p ∈ restrictTotalDegree (Fin d) ℝ k,
    ((M.cell i).faceOpposite a).cellDiam *
      ((M.cell i).faceOpposite a).polynomialL2
        ((M.cell i).normalDerivPoly a p) ((M.cell i).normalDerivPoly a p) ≤
      c ^ 2 * (M.cell i).polynomialGradientForm p p

/-- The gradient trace condition in terms of the facet and cell pairings. -/
theorem hasGradTrace_def {k : ℕ} {c : ℝ} :
    M.HasGradTrace k c ↔ ∀ i a, ∀ p ∈ restrictTotalDegree (Fin d) ℝ k,
      ((M.cell i).faceOpposite a).cellDiam *
        ((M.cell i).faceOpposite a).polynomialL2
          ((M.cell i).normalDerivPoly a p) ((M.cell i).normalDerivPoly a p) ≤
        c ^ 2 * (M.cell i).polynomialGradientForm p p := (Iff.rfl)

/-- Integral formulation of the gradient trace condition, with Euclidean surface
measure on the facet and volume on the full-dimensional cell. -/
theorem hasGradTrace_iff {k : ℕ} {c : ℝ} :
    M.HasGradTrace k c ↔ ∀ i a, ∀ p ∈ restrictTotalDegree (Fin d) ℝ k,
      ((M.cell i).faceOpposite a).cellDiam *
        (∫ x in ((M.cell i).faceOpposite a).closedInterior,
          normalComp (polyGradient p) ((M.cell i).facetNormal a) x ^ 2 ∂μHE[d - 1]) ≤
        c ^ 2 * ∫ x in (M.cell i).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) p) x‖ ^ 2 := by
  simp only [hasGradTrace_def, Affine.Simplex.polynomialGradientForm_eq_setIntegral,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, real_inner_self_eq_norm_sq,
    Affine.Simplex.polynomialL2_apply, Affine.Simplex.polynomialEvalₗ_normalDerivPoly,
    ← sq]

/-- Reversing the orientation of an interior facet reverses the jump. -/
theorem jumpPoly_eq_neg_of_neighborFacet_eq_some {i j : Fin M.numCells} {a b : Fin (d + 1)}
    (h : M.neighborFacet i a = some (j, b)) (v : M.CellPolynomials) :
    M.jumpPoly j b v = -M.jumpPoly i a v := by
  simp [jumpPoly_apply, neighbor_def, h, M.neighborFacet_eq_some_symm h]

/-- Reversing the orientation of an interior facet reverses the normal derivative. -/
theorem normalDerivPoly_eq_neg_of_neighborFacet_eq_some {i j : Fin M.numCells}
    {a b : Fin (d + 1)} (h : M.neighborFacet i a = some (j, b)) (p : MvPolynomial (Fin d) ℝ) :
    (M.cell j).normalDerivPoly b p = -(M.cell i).normalDerivPoly a p := by
  simp [Affine.Simplex.normalDerivPoly_apply, M.facetNormal_eq_neg_of_neighborFacet_eq_some h,
    Finset.sum_neg_distrib]

/-- Seen from the other cell of an interior facet, the average changes sign. -/
theorem avgNormalDeriv_eq_neg_of_neighborFacet_eq_some {i j : Fin M.numCells}
    {a b : Fin (d + 1)} (h : M.neighborFacet i a = some (j, b)) (u : M.CellPolynomials) :
    M.avgNormalDeriv j b u = -M.avgNormalDeriv i a u := by
  have hij := M.neighbor_eq_some_of_neighborFacet_eq_some h
  have hji := M.neighbor_eq_some_of_neighborFacet_eq_some (M.neighborFacet_eq_some_symm h)
  rw [M.avgNormalDeriv_of_neighbor_eq_some u hij, M.avgNormalDeriv_of_neighbor_eq_some u hji,
    M.normalDerivPoly_eq_neg_of_neighborFacet_eq_some h, add_comm (u j), smul_neg]

/-- The two orientations give the same pairing of a normal derivative with a jump. -/
theorem normalDerivPoly_jumpPoly_pairing_eq {i j : Fin M.numCells}
    {a b : Fin (d + 1)} (h : M.neighborFacet i a = some (j, b))
    (p : MvPolynomial (Fin d) ℝ) (v : M.CellPolynomials) :
    ((M.cell j).faceOpposite b).polynomialL2 ((M.cell j).normalDerivPoly b p) (M.jumpPoly j b v) =
      ((M.cell i).faceOpposite a).polynomialL2
        ((M.cell i).normalDerivPoly a p) (M.jumpPoly i a v) := by
  simp only [M.jumpPoly_eq_neg_of_neighborFacet_eq_some h,
    M.normalDerivPoly_eq_neg_of_neighborFacet_eq_some h, map_neg, LinearMap.neg_apply,
    neg_neg, Affine.Simplex.polynomialL2_apply,
    M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h]

variable {M} {k : ℕ} {c : ℝ}

/-- A one-sided normal derivative paired with an arbitrary facet polynomial is controlled
by the cell energy and the inverse-diameter weighted facet energy. -/
theorem HasGradTrace.facet_bound (htr : M.HasGradTrace k c) (hd : 2 ≤ d)
    (i : Fin M.numCells) (a : Fin (d + 1)) {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ restrictTotalDegree (Fin d) ℝ k) (q : MvPolynomial (Fin d) ℝ) (t : ℝ) :
    2 * t * (M.faceWeight i a * ((M.cell i).faceOpposite a).polynomialL2
      ((M.cell i).normalDerivPoly a p) q) ≤
    c ^ 2 * (M.cell i).polynomialGradientForm p p +
      t ^ 2 * (M.faceWeight i a / ((M.cell i).faceOpposite a).cellDiam *
        ((M.cell i).faceOpposite a).polynomialL2 q q) := by
  set F := (M.cell i).faceOpposite a
  let n := (M.cell i).normalDerivPoly a p
  have : NeZero (d - 1) := ⟨by omega⟩
  have hF := F.cellDiam_pos
  -- Complete the square on the facet before invoking the cell trace bound.
  have hs := F.polynomialL2_self_nonneg (F.cellDiam • n - t • q)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    F.polynomialL2_comm q n] at hs
  have hw := M.faceWeight_pos i a
  have hb : M.faceWeight i a * (F.cellDiam * F.polynomialL2 n n) ≤
      c ^ 2 * (M.cell i).polynomialGradientForm p p :=
    (mul_le_of_le_one_left (mul_nonneg hF.le (F.polynomialL2_self_nonneg n))
      (M.faceWeight_le_one i a)).trans (htr i a p hp)
  refine le_trans ?_ (add_le_add_left hb _)
  apply le_of_mul_le_mul_left _ hF
  field_simp
  linear_combination hs

end TauCeti.SimplicialMesh
