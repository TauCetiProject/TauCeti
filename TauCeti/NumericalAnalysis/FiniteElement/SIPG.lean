/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.RaviartThomasTrace
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm

/-!
# The symmetric interior penalty method

The symmetric interior penalty form for the Dirichlet Laplacian acts on one polynomial
per mesh cell. Its consistency terms pair the average normal derivative with the jump.
On a boundary facet both are one-sided, imposing homogeneous Dirichlet data weakly.
The method assumes dimension at least two, since point facets have diameter zero.

We sum over oriented facets, with weight one half on each orientation of an interior
facet. Exchanging the orientations gives a one-sided formula for the total flux term.
This lets us use the gradient trace inequality on each cell separately, with exactly
`d + 1` contributions per cell.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, (38.4), (38.7), (38.10) and Lemma 38.6, pp. 201–203.
-/

public section

noncomputable section

open MvPolynomial TauCeti MeasureTheory
open scoped Gradient InnerProductSpace

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {d : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ ι) d)

variable [NeZero d]

/-- The derivative in the direction of the outward unit normal opposite vertex `a`,
as an ambient polynomial. -/
def normalDerivPoly (a : Fin (d + 1)) : Module.End ℝ (MvPolynomial ι ℝ) :=
  ∑ l, K.facetNormal a l • (pderiv l).toLinearMap

theorem normalDerivPoly_apply (a : Fin (d + 1)) (p : MvPolynomial ι ℝ) :
    K.normalDerivPoly a p = ∑ l, K.facetNormal a l • pderiv l p := by
  simp only [normalDerivPoly, LinearMap.sum_apply, LinearMap.smul_apply, Derivation.coeFn_coe]

@[simp]
theorem polynomialEvalₗ_normalDerivPoly (a : Fin (d + 1)) (p : MvPolynomial ι ℝ) :
    polynomialEvalₗ ι (K.normalDerivPoly a p) =
      normalComp (polyGradient p) (K.facetNormal a) := by
  ext x
  simp only [normalDerivPoly_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, normalComp_def, polyGradient_apply]

end Affine.Simplex

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- Scalar polynomial data indexed by the cells, without any matching condition. -/
abbrev CellPolynomials := Fin M.numCells → MvPolynomial (Fin d) ℝ

/-- Broken polynomials of total degree at most `k` on each cell. -/
def brokenPoly (k : ℕ) : Submodule ℝ M.CellPolynomials :=
  Submodule.pi Set.univ fun _ ↦ restrictTotalDegree (Fin d) ℝ k

@[simp]
theorem mem_brokenPoly {k : ℕ} {v : M.CellPolynomials} :
    v ∈ M.brokenPoly k ↔ ∀ i, (v i).totalDegree ≤ k := by
  simp [brokenPoly, Submodule.mem_pi, mem_restrictTotalDegree]

/-- The sum of the gradient pairings over the cells. -/
def brokenGradientForm : LinearMap.BilinForm ℝ M.CellPolynomials :=
  ∑ i, (M.cell i).polynomialGradientForm.compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

theorem brokenGradientForm_apply (u v : M.CellPolynomials) :
    M.brokenGradientForm u v = ∑ i, (M.cell i).polynomialGradientForm (u i) (v i) := by
  simp only [brokenGradientForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply]

theorem brokenGradientForm_self_nonneg (v : M.CellPolynomials) : 0 ≤ M.brokenGradientForm v v := by
  rw [brokenGradientForm_apply]
  exact Finset.sum_nonneg fun i _ ↦ (M.cell i).polynomialGradientForm_self_nonneg _

variable [NeZero d]

/-- Weight of an oriented facet, one half for interior facets and one for boundary facets. -/
def faceWeight (i : Fin M.numCells) (a : Fin (d + 1)) : ℝ :=
  if (M.neighbor i a).isSome then 1 / 2 else 1

theorem faceWeight_def (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.faceWeight i a = if (M.neighbor i a).isSome then 1 / 2 else 1 := (rfl)

theorem faceWeight_pos (i : Fin M.numCells) (a : Fin (d + 1)) : 0 < M.faceWeight i a := by
  rw [faceWeight_def]
  split <;> norm_num

theorem faceWeight_le_one (i : Fin M.numCells) (a : Fin (d + 1)) : M.faceWeight i a ≤ 1 := by
  rw [faceWeight_def]
  split <;> norm_num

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

/-- The consistency term pairing the average normal derivative of the first argument
with the jump of the second. -/
def sipgFlux : LinearMap.BilinForm ℝ M.CellPolynomials :=
  ∑ i, ∑ a, M.faceWeight i a •
    ((M.cell i).faceOpposite a).polynomialL2.compl₁₂ (M.avgNormalDeriv i a) (M.jumpPoly i a)

theorem sipgFlux_apply (u v : M.CellPolynomials) :
    M.sipgFlux u v = ∑ i, ∑ a, M.faceWeight i a *
      ((M.cell i).faceOpposite a).polynomialL2 (M.avgNormalDeriv i a u) (M.jumpPoly i a v) := by
  simp only [sipgFlux, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.compl₁₂_apply]

/-- The jump pairing weighted by the inverse facet diameter, counting each facet once. -/
def jumpForm : LinearMap.BilinForm ℝ M.CellPolynomials :=
  ∑ i, ∑ a, (M.faceWeight i a / ((M.cell i).faceOpposite a).cellDiam) •
    ((M.cell i).faceOpposite a).polynomialL2.compl₁₂ (M.jumpPoly i a) (M.jumpPoly i a)

theorem jumpForm_apply (u v : M.CellPolynomials) :
    M.jumpForm u v = ∑ i, ∑ a, M.faceWeight i a / ((M.cell i).faceOpposite a).cellDiam *
      ((M.cell i).faceOpposite a).polynomialL2 (M.jumpPoly i a u) (M.jumpPoly i a v) := by
  simp only [jumpForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.compl₁₂_apply]

theorem jumpForm_self_nonneg (v : M.CellPolynomials) : 0 ≤ M.jumpForm v v := by
  rw [jumpForm_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg
    (div_nonneg (M.faceWeight_pos i a).le ((M.cell i).faceOpposite a).cellDiam_nonneg)
    (Affine.Simplex.polynomialL2_self_nonneg _ _)

/-- Symmetric interior penalty form with penalty parameter `η`. -/
def sipgForm (η : ℝ) : LinearMap.BilinForm ℝ M.CellPolynomials :=
  M.brokenGradientForm - M.sipgFlux - LinearMap.flip M.sipgFlux + η • M.jumpForm

theorem sipgForm_apply (η : ℝ) (u v : M.CellPolynomials) :
    M.sipgForm η u v =
      M.brokenGradientForm u v - M.sipgFlux u v - M.sipgFlux v u + η * M.jumpForm u v := by
  simp only [sipgForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.smul_apply, smul_eq_mul]

theorem sipgForm_comm (η : ℝ) (u v : M.CellPolynomials) :
    M.sipgForm η u v = M.sipgForm η v u := by
  have hg : M.brokenGradientForm u v = M.brokenGradientForm v u := by
    simp only [brokenGradientForm_apply, Affine.Simplex.polynomialGradientForm_apply,
      Affine.Simplex.polynomialL2_comm]
  have hj : M.jumpForm u v = M.jumpForm v u := by
    simp only [jumpForm_apply, Affine.Simplex.polynomialL2_comm]
  rw [sipgForm_apply, sipgForm_apply, hg, hj, sub_right_comm]

/-- Squared discrete energy norm, the broken gradient energy plus the jump penalty
at unit strength. -/
def sipgNormSq (v : M.CellPolynomials) : ℝ := M.brokenGradientForm v v + M.jumpForm v v

theorem sipgNormSq_def (v : M.CellPolynomials) :
    M.sipgNormSq v = M.brokenGradientForm v v + M.jumpForm v v := (rfl)

theorem sipgNormSq_nonneg (v : M.CellPolynomials) : 0 ≤ M.sipgNormSq v := by
  rw [sipgNormSq_def]
  exact add_nonneg (M.brokenGradientForm_self_nonneg v) (M.jumpForm_self_nonneg v)

/-- Discrete trace inequality for gradients. On each facet, its diameter times the
squared surface norm of the normal derivative is bounded by `c²` times the cell energy. -/
def HasGradTrace (k : ℕ) (c : ℝ) : Prop :=
  ∀ i a, ∀ p ∈ restrictTotalDegree (Fin d) ℝ k,
    ((M.cell i).faceOpposite a).cellDiam *
      ((M.cell i).faceOpposite a).polynomialL2
        ((M.cell i).normalDerivPoly a p) ((M.cell i).normalDerivPoly a p) ≤
      c ^ 2 * (M.cell i).polynomialGradientForm p p

/-- Integral formulation of the gradient trace condition, with Euclidean surface
measure on the facet and volume on the full-dimensional cell. -/
theorem hasGradTrace_iff {k : ℕ} {c : ℝ} :
    M.HasGradTrace k c ↔ ∀ i a, ∀ p ∈ restrictTotalDegree (Fin d) ℝ k,
      ((M.cell i).faceOpposite a).cellDiam *
        (∫ x in ((M.cell i).faceOpposite a).closedInterior,
          normalComp (polyGradient p) ((M.cell i).facetNormal a) x ^ 2 ∂μHE[d - 1]) ≤
        c ^ 2 * ∫ x in (M.cell i).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) p) x‖ ^ 2 := by
  simp only [HasGradTrace, Affine.Simplex.polynomialGradientForm_eq_setIntegral,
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

/-- The two orientations give the same pairing of a normal derivative with a jump. -/
private theorem normalDerivPoly_jumpPoly_pairing_eq {i j : Fin M.numCells}
    {a b : Fin (d + 1)} (h : M.neighborFacet i a = some (j, b))
    (p : MvPolynomial (Fin d) ℝ) (v : M.CellPolynomials) :
    ((M.cell j).faceOpposite b).polynomialL2 ((M.cell j).normalDerivPoly b p) (M.jumpPoly j b v) =
      ((M.cell i).faceOpposite a).polynomialL2
        ((M.cell i).normalDerivPoly a p) (M.jumpPoly i a v) := by
  simp only [M.jumpPoly_eq_neg_of_neighborFacet_eq_some h,
    M.normalDerivPoly_eq_neg_of_neighborFacet_eq_some h, map_neg, LinearMap.neg_apply,
    neg_neg, Affine.Simplex.polynomialL2_apply,
    M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h]

/-- In the sum over both orientations the average can be replaced by the derivative
from the current cell, retaining the same facet weights. -/
theorem sipgFlux_eq_sum_normalDerivPoly (u v : M.CellPolynomials) :
    M.sipgFlux u v = ∑ i, ∑ a, M.faceWeight i a *
      ((M.cell i).faceOpposite a).polynomialL2
        ((M.cell i).normalDerivPoly a (u i)) (M.jumpPoly i a v) := by
  -- On interior facets the correction is a quarter of the difference of the two pairings.
  let f := fun (p : Fin M.numCells × Fin (d + 1)) ↦
    ((M.cell p.1).faceOpposite p.2).polynomialL2
      ((M.cell p.1).normalDerivPoly p.2 (u p.1)) (M.jumpPoly p.1 p.2 v) / 4
  have h := M.sum_elim_neighborFacet_comm (fun _ q ↦ f q)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [sipgFlux_apply, ← sub_eq_zero, ← sub_eq_zero.mpr h]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [avgNormalDeriv_apply, faceWeight_def, neighbor_def]
  cases hn : M.neighborFacet i a with
  | none => simp
  | some q =>
    obtain ⟨j, b⟩ := q
    simp only [Option.map_some, Option.isSome_some, ↓reduceIte, Option.elim_some, f,
      M.normalDerivPoly_jumpPoly_pairing_eq hn, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring

variable {M} {k : ℕ} {c η : ℝ}

private theorem HasGradTrace.facet_bound (htr : M.HasGradTrace k c) (hd : 2 ≤ d)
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

/-- The consistency term is controlled by the broken gradient of the first argument and
the jump of the second. The free parameter `t` can have either sign. -/
theorem HasGradTrace.two_mul_sipgFlux_le (htr : M.HasGradTrace k c) (hd : 2 ≤ d)
    {u : M.CellPolynomials} (hu : u ∈ M.brokenPoly k) (v : M.CellPolynomials) (t : ℝ) :
    2 * t * M.sipgFlux u v ≤ (d + 1) * c ^ 2 * M.brokenGradientForm u u +
      t ^ 2 * M.jumpForm v v := by
  have h (i : Fin M.numCells) (a : Fin (d + 1)) :=
    htr.facet_bound hd i a ((mem_restrictTotalDegree _ _ _).2 ((M.mem_brokenPoly.mp hu) i))
      (M.jumpPoly i a v) t
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ h i a
  rw [sipgFlux_eq_sum_normalDerivPoly, brokenGradientForm_apply, jumpForm_apply]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, mul_assoc] using hs

/-- **Coercivity of the symmetric interior penalty form** (Ern–Guermond, Lemma 38.6).
For a penalty above `(d + 1) c²` the lower bound is a positive multiple of the squared
discrete energy norm, independent of the mesh size. -/
theorem sipgForm_coercive (hd : 2 ≤ d) (htr : M.HasGradTrace k c)
    (hη : (d + 1) * c ^ 2 < η) {v : M.CellPolynomials} (hv : v ∈ M.brokenPoly k) :
    (η - (d + 1) * c ^ 2) / (1 + η) * M.sipgNormSq v ≤ M.sipgForm η v v := by
  let α := (η - (d + 1) * c ^ 2) / (1 + η)
  have hb : 0 ≤ (d + 1 : ℝ) * c ^ 2 := by positivity
  have hpos := hb.trans_lt hη
  have hα : α * (1 + η) = η - (d + 1) * c ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  have ht : 0 < η - α := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : 0 < 1 + η)).mpr
    nlinarith [sq_pos_of_pos hpos]
  have hc : (d + 1) * c ^ 2 ≤ (1 - α) * (η - α) := by
    linear_combination sq_nonneg α + hα
  have hg := mul_le_mul_of_nonneg_right hc (M.brokenGradientForm_self_nonneg v)
  have hf := htr.two_mul_sipgFlux_le hd hv v (η - α)
  rw [sipgNormSq_def, sipgForm_apply]
  apply le_of_mul_le_mul_left _ ht
  linear_combination hf + hg

end TauCeti.SimplicialMesh
