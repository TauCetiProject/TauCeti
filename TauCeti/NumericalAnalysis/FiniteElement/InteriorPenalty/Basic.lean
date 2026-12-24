/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial

/-!
# The symmetric interior penalty method and its coercivity

The symmetric interior penalty (SIPG) discontinuous Galerkin method approximates the Dirichlet
problem for `-Δu = f` by *broken polynomials* (`TauCeti.SimplicialMesh.brokenPoly`): families of
polynomials of total degree at most `k`, one per cell of a simplicial mesh, with no continuity
imposed across facets. Continuity and the boundary condition are enforced weakly, by penalising
jumps across facets.

A facet is the facet of a cell `i` opposite one of its vertices `a`, as in
`TauCeti.SimplicialMesh.neighbor`. An interior facet is therefore seen once from each of its two
cells, and carries the weight `1 / 2` from each (`TauCeti.SimplicialMesh.faceWeight`), while a
boundary facet carries weight `1`. On a facet with outward unit normal `n` of the cell `i`:

* `TauCeti.SimplicialMesh.jumpPoly` is the jump `[u] = uᵢ - uⱼ` across the facet, with `j` the cell
  on the other side, and the trace `uᵢ` on a boundary facet;
* `TauCeti.SimplicialMesh.avgNormalDeriv` is the average `{∇u · n}` of the normal derivatives,
  and the one-sided normal derivative on a boundary facet.

Both change sign when the facet is seen from the other cell, so the facet terms below do not
depend on the orientation. With `h_F` the diameter of the facet and facet integrals against the
`(d - 1)`-dimensional Euclidean Hausdorff measure, the SIPG form with penalty parameter `η₀` is
(`TauCeti.SimplicialMesh.sipgForm`)

`a(u, v) = ∑_K ∫_K ∇u·∇v - ∑_F ∫_F ({∇u·n}[v] + {∇v·n}[u]) + ∑_F (η₀ / h_F) ∫_F [u][v]`,

and for `2 ≤ d` the squared discrete energy norm is `‖v‖² = ∑_K ‖∇v‖²_K + ∑_F h_F⁻¹ ‖[v]‖²_F`
(`TauCeti.SimplicialMesh.sipgNormSq`). The jumps and averages are linear maps. The form is
bilinear by construction and symmetric by `TauCeti.SimplicialMesh.sipgForm_comm`.

## Main results

* `TauCeti.SimplicialMesh.HasGradTrace.two_mul_sipgFlux_le` bounds the consistency term
  by the gradient energy of the first argument and the jump energy of the second.

* `TauCeti.SimplicialMesh.HasGradTrace.sum_avgNormalDeriv_sq_le` bounds the diameter-weighted
  squares of the average normal derivatives by the gradient energy.

* `TauCeti.SimplicialMesh.sipgForm_coercive`: if the gradients of polynomials of degree at most
  `k` satisfy the discrete trace inequality `h_F ‖∇q·n‖²_F ≤ c² ‖∇q‖²_K` on every facet
  (`TauCeti.SimplicialMesh.HasGradTrace`) and `η₀ > (d + 1) c²`, then
  `((η₀ - (d + 1) c²) / (1 + η₀)) ‖v‖² ≤ a(v, v)` for every broken polynomial `v` of degree at
  most `k`. This is the stability of the method that its well-posedness and error estimates rest
  on. The dimension is at least two: in one dimension a facet is a point, of diameter zero.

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

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

variable [NeZero d]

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
  rw [sipgForm_apply, sipgForm_apply, brokenGradientForm_comm, jumpForm_comm, sub_right_comm]

/-- The discrete energy quadratic form adds the broken gradient energy and the jump penalty
at unit strength. For `2 ≤ d` it is the squared discrete energy norm. For `d = 1` each facet
has diameter zero, so the jump penalty vanishes and every cellwise constant has zero energy. -/
def sipgNormSq : QuadraticForm ℝ M.CellPolynomials :=
  (M.brokenGradientForm + M.jumpForm).toQuadraticMap

theorem sipgNormSq_apply (v : M.CellPolynomials) :
    M.sipgNormSq v = M.brokenGradientForm v v + M.jumpForm v v := (rfl)

theorem sipgNormSq_nonneg (v : M.CellPolynomials) : 0 ≤ M.sipgNormSq v := by
  rw [sipgNormSq_apply]
  exact add_nonneg (M.brokenGradientForm_self_nonneg v) (M.jumpForm_self_nonneg v)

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
    simp only [Option.map_some, Option.elim_some, f,
      M.normalDerivPoly_jumpPoly_pairing_eq hn, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring

variable {M} {k : ℕ} {c η : ℝ}

/-- The consistency term is controlled by the broken gradient of the first argument and
the jump of the second. The free parameter `t` can have either sign. -/
theorem HasGradTrace.two_mul_sipgFlux_le (htr : M.HasGradTrace k c) (hd : 2 ≤ d)
    {u : M.CellPolynomials} (hu : u ∈ M.brokenPoly k) (v : M.CellPolynomials) (t : ℝ) :
    2 * t * M.sipgFlux u v ≤ (d + 1) * c ^ 2 * M.brokenGradientForm u u +
      t ^ 2 * M.jumpForm v v := by
  have h (i : Fin M.numCells) (a : Fin (d + 1)) :=
    htr.facet_bound hd i a
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (M.mem_brokenPoly.mp hu i))
      (M.jumpPoly i a v) t
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ h i a
  rw [sipgFlux_eq_sum_normalDerivPoly, brokenGradientForm_apply, jumpForm_apply]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, mul_assoc] using hs

/-- The discrete trace inequality bounds the weighted facet averages of the normal
derivatives by the broken gradient, with one trace contribution per facet of each cell. -/
theorem HasGradTrace.sum_avgNormalDeriv_sq_le (htr : M.HasGradTrace k c)
    {v : M.CellPolynomials} (hv : v ∈ M.brokenPoly k) :
    ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
      ((M.cell i).faceOpposite a).polynomialL2 (M.avgNormalDeriv i a v) (M.avgNormalDeriv i a v) ≤
      (d + 1) * c ^ 2 * M.brokenGradientForm v v := by
  let T (p : Fin M.numCells × Fin (d + 1)) : ℝ :=
    ((M.cell p.1).faceOpposite p.2).cellDiam * ((M.cell p.1).faceOpposite p.2).polynomialL2
      ((M.cell p.1).normalDerivPoly p.2 (v p.1)) ((M.cell p.1).normalDerivPoly p.2 (v p.1))
  have hT (p) : 0 ≤ T p :=
    mul_nonneg (Affine.Simplex.cellDiam_nonneg _) (Affine.Simplex.polynomialL2_self_nonneg _ _)
  have hsum := M.sum_elim_neighborFacet_le T hT
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  calc
    _ ≤ ∑ i, ∑ a, (M.neighborFacet i a).elim (T (i, a)) fun q ↦ (T (i, a) + T q) / 4 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
      cases hq : M.neighborFacet i a with
      | none =>
        have hb := M.neighborFacet_eq_none_iff.mp hq
        simp only [M.faceWeight_of_isBoundaryFacet hb, M.avgNormalDeriv_of_isBoundaryFacet v hb,
          one_mul, Option.elim_none, T, le_refl]
      | some q =>
        obtain ⟨j, b⟩ := q
        have hn := M.neighbor_eq_some_of_neighborFacet_eq_some hq
        set F := (M.cell i).faceOpposite a with hF
        set D := (M.cell i).normalDerivPoly a with hD
        have hTj : T (j, b) = F.cellDiam * F.polynomialL2 (D (v j)) (D (v j)) := by
          simp only [T, M.normalDerivPoly_eq_neg_of_neighborFacet_eq_some hq, map_neg,
            Pi.neg_apply, neg_mul_neg, Affine.Simplex.polynomialL2_apply,
            Affine.Simplex.cellDiam_def,
            M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hq, hF, hD]
        have hs := mul_nonneg F.cellDiam_nonneg (F.polynomialL2_self_nonneg (D (v i) - D (v j)))
        rw [Option.elim_some, hTj, M.faceWeight_of_neighbor_eq_some hn,
          M.avgNormalDeriv_of_neighbor_eq_some v hn]
        simp only [T, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, ← hF, ← hD] at hs ⊢
        linear_combination hs / 8
    _ ≤ ∑ i, ∑ a, T (i, a) := hsum
    _ ≤ ∑ i, ∑ _a : Fin (d + 1), c ^ 2 * (M.cell i).polynomialGradientForm (v i) (v i) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
        M.hasGradTrace_def.mp htr i a _ ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (M.mem_brokenPoly.mp hv i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, brokenGradientForm_apply, mul_assoc]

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
  rw [sipgNormSq_apply, sipgForm_apply]
  apply le_of_mul_le_mul_left _ ht
  linear_combination hf + hg

end TauCeti.SimplicialMesh
