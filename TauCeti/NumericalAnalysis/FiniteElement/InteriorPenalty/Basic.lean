/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.RaviartThomasTrace
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields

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

and the discrete energy norm is `‖v‖² = ∑_K ‖∇v‖²_K + ∑_F h_F⁻¹ ‖[v]‖²_F`
(`TauCeti.SimplicialMesh.sipgNormSq`). The jumps and averages are linear in the broken
polynomial, and the form is symmetric and bilinear
(`TauCeti.SimplicialMesh.sipgForm_add_left`, `TauCeti.SimplicialMesh.sipgForm_smul_left`).

## Main results

* `TauCeti.SimplicialMesh.sipgForm_coercive`: if the gradients of polynomials of degree at most
  `k` satisfy the discrete trace inequality `h_F ‖∇q·n‖²_F ≤ c² ‖∇q‖²_K` on every facet
  (`TauCeti.SimplicialMesh.HasGradTrace`) and `η₀ > (d + 1) c²`, then
  `((η₀ - (d + 1) c²) / (1 + η₀)) ‖v‖² ≤ a(v, v)` for every broken polynomial `v` of degree at
  most `k`. This is the stability of the method that its well-posedness and error estimates rest
  on. The dimension is at least two: in one dimension a facet is a point, of diameter zero.

The consistency terms are bounded by Young's inequality on each facet. The squares of the
averages are bounded by the one-sided normal derivatives, each interior facet contributing from
both of its cells, and these by the trace inequality, once for each of the `d + 1` facets of a
cell.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Section 38.1, (38.4), p. 201, (38.7), p. 202, (38.10), p. 203, and
  Lemma 38.6, p. 203.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- The broken polynomials of total degree at most `k` on a mesh: one polynomial per cell, with
no continuity imposed across facets. -/
def brokenPoly (k : ℕ) : Submodule ℝ (Fin M.numCells → MvPolynomial (Fin d) ℝ) :=
  Submodule.pi univ fun _ ↦ restrictTotalDegree (Fin d) ℝ k

/-- A family of polynomials is a broken polynomial of degree at most `k` iff each of its
polynomials has total degree at most `k`. -/
@[simp]
theorem mem_brokenPoly {k : ℕ} {v : Fin M.numCells → MvPolynomial (Fin d) ℝ} :
    v ∈ M.brokenPoly k ↔ ∀ i, (v i).totalDegree ≤ k := by
  simp [brokenPoly, Submodule.mem_pi, mem_restrictTotalDegree]

variable [NeZero d]

/-- The weight of the oriented facet `(i, a)`, the facet of the cell `i` opposite its vertex `a`:
`1 / 2` on an interior facet, which is seen once from each of its two cells, and `1` on a
boundary facet. -/
def faceWeight (i : Fin M.numCells) (a : Fin (d + 1)) : ℝ :=
  (M.neighbor i a).elim 1 fun _ ↦ 1 / 2

/-- A boundary facet has weight `1`. -/
theorem faceWeight_of_isBoundaryFacet {i : Fin M.numCells} {a : Fin (d + 1)}
    (h : M.IsBoundaryFacet i a) : M.faceWeight i a = 1 := by
  rw [faceWeight, (M.neighbor_eq_none_iff).2 h, Option.elim_none]

/-- An interior facet has weight `1 / 2` from each of its two cells. -/
theorem faceWeight_of_neighbor_eq_some {i j : Fin M.numCells} {a : Fin (d + 1)}
    (h : M.neighbor i a = some j) : M.faceWeight i a = 1 / 2 := by
  rw [faceWeight, h, Option.elim_some]

/-- Facet weights are positive. -/
theorem faceWeight_pos (i : Fin M.numCells) (a : Fin (d + 1)) : 0 < M.faceWeight i a := by
  rw [faceWeight]
  cases M.neighbor i a <;> norm_num

/-- The jump `[u] = uᵢ - uⱼ` of a broken polynomial across the facet of the cell `i` opposite
`a`, oriented by the outward normal of `i`, with `j` the cell across the facet; on a boundary
facet it is the one-sided value `uᵢ`. -/
def jumpPoly (u : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells)
    (a : Fin (d + 1)) : MvPolynomial (Fin d) ℝ :=
  u i - (M.neighbor i a).elim 0 u

/-- On a boundary facet the jump is the trace from the cell. -/
theorem jumpPoly_of_isBoundaryFacet (u : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    {i : Fin M.numCells} {a : Fin (d + 1)} (h : M.IsBoundaryFacet i a) :
    M.jumpPoly u i a = u i := by
  rw [jumpPoly, (M.neighbor_eq_none_iff).2 h, Option.elim_none, sub_zero]

/-- On an interior facet the jump is the difference of the polynomials of the two cells. -/
theorem jumpPoly_of_neighbor_eq_some (u : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    {i j : Fin M.numCells} {a : Fin (d + 1)} (h : M.neighbor i a = some j) :
    M.jumpPoly u i a = u i - u j := by
  rw [jumpPoly, h, Option.elim_some]

/-- The average `{∇u · n}` of the normal derivative of a broken polynomial on the facet of the
cell `i` opposite `a`, with `n` the outward unit normal of `i`; on a boundary facet it is the
one-sided normal derivative. -/
def avgNormalDeriv (u : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells)
    (a : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  M.faceWeight i a *
    normalComp (polyGradient (u i + (M.neighbor i a).elim 0 u)) ((M.cell i).facetNormal a) x

/-- On a boundary facet the average of the normal derivative is the one-sided value. -/
theorem avgNormalDeriv_of_isBoundaryFacet (u : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    {i : Fin M.numCells} {a : Fin (d + 1)} (h : M.IsBoundaryFacet i a)
    (x : EuclideanSpace ℝ (Fin d)) :
    M.avgNormalDeriv u i a x = normalComp (polyGradient (u i)) ((M.cell i).facetNormal a) x := by
  rw [avgNormalDeriv, M.faceWeight_of_isBoundaryFacet h, (M.neighbor_eq_none_iff).2 h,
    Option.elim_none, add_zero, one_mul]

/-- On an interior facet the average of the normal derivative is the mean of the normal
derivatives of the polynomials of the two cells, along the outward normal of the first. -/
theorem avgNormalDeriv_of_neighbor_eq_some (u : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    {i j : Fin M.numCells} {a : Fin (d + 1)} (h : M.neighbor i a = some j)
    (x : EuclideanSpace ℝ (Fin d)) :
    M.avgNormalDeriv u i a x = (normalComp (polyGradient (u i)) ((M.cell i).facetNormal a) x +
      normalComp (polyGradient (u j)) ((M.cell i).facetNormal a) x) / 2 := by
  rw [avgNormalDeriv, M.faceWeight_of_neighbor_eq_some h, h, Option.elim_some, map_add,
    normalComp_add]
  ring

/-- The average of the normal derivative is continuous. -/
theorem continuous_avgNormalDeriv (u : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    (i : Fin M.numCells) (a : Fin (d + 1)) : Continuous (M.avgNormalDeriv u i a) :=
  continuous_const.mul (continuous_normalComp _ _)

/-- The jump is additive in the broken polynomial. -/
theorem jumpPoly_add (u w : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells)
    (a : Fin (d + 1)) : M.jumpPoly (u + w) i a = M.jumpPoly u i a + M.jumpPoly w i a := by
  cases h : M.neighbor i a <;>
    simp only [jumpPoly, h, Option.elim_none, Option.elim_some, Pi.add_apply] <;> ring

/-- The jump commutes with scalar multiplication of the broken polynomial. -/
theorem jumpPoly_smul (r : ℝ) (u : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells)
    (a : Fin (d + 1)) : M.jumpPoly (r • u) i a = r • M.jumpPoly u i a := by
  cases h : M.neighbor i a <;>
    simp only [jumpPoly, h, Option.elim_none, Option.elim_some, Pi.smul_apply, sub_zero, smul_sub]

/-- The jump of a difference of broken polynomials is the difference of their jumps. -/
theorem jumpPoly_sub (u w : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells)
    (a : Fin (d + 1)) : M.jumpPoly (u - w) i a = M.jumpPoly u i a - M.jumpPoly w i a := by
  cases h : M.neighbor i a <;>
    simp only [jumpPoly, h, Option.elim_none, Option.elim_some, Pi.sub_apply] <;> ring

/-- The average of the normal derivative is additive in the broken polynomial. -/
theorem avgNormalDeriv_add (u w : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells)
    (a : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    M.avgNormalDeriv (u + w) i a x = M.avgNormalDeriv u i a x + M.avgNormalDeriv w i a x := by
  cases h : M.neighbor i a <;>
    simp only [avgNormalDeriv, h, Option.elim_none, Option.elim_some, Pi.add_apply, add_zero,
      map_add, normalComp_add] <;> ring

/-- The average of the normal derivative commutes with scalar multiplication of the broken
polynomial. -/
theorem avgNormalDeriv_smul (r : ℝ) (u : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    (i : Fin M.numCells) (a : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    M.avgNormalDeriv (r • u) i a x = r * M.avgNormalDeriv u i a x := by
  cases h : M.neighbor i a <;>
    simp only [avgNormalDeriv, h, Option.elim_none, Option.elim_some, Pi.smul_apply, add_zero,
      ← smul_add, map_smul, normalComp_smul] <;> ring

/-- Seen from the other cell of an interior facet, the jump changes sign. -/
theorem jumpPoly_eq_neg_of_neighborFacet_eq_some (u : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    {i j : Fin M.numCells} {a b : Fin (d + 1)} (h : M.neighborFacet i a = some (j, b)) :
    M.jumpPoly u j b = -M.jumpPoly u i a := by
  have hij := M.neighbor_eq_some_of_neighborFacet_eq_some h
  have hji := M.neighbor_eq_some_of_neighborFacet_eq_some (M.neighborFacet_eq_some_symm h)
  rw [M.jumpPoly_of_neighbor_eq_some u hij, M.jumpPoly_of_neighbor_eq_some u hji, neg_sub]

/-- Seen from the other cell of an interior facet, the average of the normal derivative changes
sign, since the outward normal does. So the products `{∇u·n}[v]` on a facet do not depend on the
cell it is seen from. -/
theorem avgNormalDeriv_eq_neg_of_neighborFacet_eq_some
    (u : Fin M.numCells → MvPolynomial (Fin d) ℝ) {i j : Fin M.numCells} {a b : Fin (d + 1)}
    (h : M.neighborFacet i a = some (j, b)) (x : EuclideanSpace ℝ (Fin d)) :
    M.avgNormalDeriv u j b x = -M.avgNormalDeriv u i a x := by
  have hij := M.neighbor_eq_some_of_neighborFacet_eq_some h
  have hji := M.neighbor_eq_some_of_neighborFacet_eq_some (M.neighborFacet_eq_some_symm h)
  rw [M.avgNormalDeriv_of_neighbor_eq_some u hij, M.avgNormalDeriv_of_neighbor_eq_some u hji,
    M.facetNormal_eq_neg_of_neighborFacet_eq_some h, normalComp_neg_dir, normalComp_neg_dir]
  ring

/-- The symmetric interior penalty form with penalty parameter `η₀`,
`∑_K ∫_K ∇u·∇v - ∑_F ∫_F ({∇u·n}[v] + {∇v·n}[u]) + ∑_F (η₀ / h_F) ∫_F [u][v]`. Each facet is
the facet of a cell opposite one of its vertices, weighted by `faceWeight` so that an interior
facet, seen from both of its cells, counts once; facet integrals are against the
`(d - 1)`-dimensional Euclidean Hausdorff measure and `h_F` is the diameter of the facet. -/
def sipgForm (η₀ : ℝ) (u v : Fin M.numCells → MvPolynomial (Fin d) ℝ) : ℝ :=
  (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
      polynomialEvalₗ (Fin d) (pderiv l (u i)) x * polynomialEvalₗ (Fin d) (pderiv l (v i)) x) +
    ∑ i, ∑ a, M.faceWeight i a * ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      (-(M.avgNormalDeriv u i a x * polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x) -
        M.avgNormalDeriv v i a x * polynomialEvalₗ (Fin d) (M.jumpPoly u i a) x +
        η₀ / ((M.cell i).faceOpposite a).cellDiam *
          polynomialEvalₗ (Fin d) (M.jumpPoly u i a) x *
            polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x) ∂μHE[d - 1]

/-- The square `∑_K ‖∇v‖²_K + ∑_F h_F⁻¹ ‖[v]‖²_F` of the discrete energy norm of a broken
polynomial, with the facets weighted as in `TauCeti.SimplicialMesh.sipgForm`. -/
def sipgNormSq (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) : ℝ :=
  (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
      polynomialEvalₗ (Fin d) (pderiv l (v i)) x ^ 2) +
    ∑ i, ∑ a, M.faceWeight i a * (((M.cell i).faceOpposite a).cellDiam)⁻¹ *
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ^ 2 ∂μHE[d - 1]

/-- The discrete trace inequality for gradients of polynomials of degree at most `k` on every
facet of every cell of the mesh, with constant `c`: `h_F ‖∇q · n‖²_F ≤ c² ‖∇q‖²_K`. -/
def HasGradTrace (k : ℕ) (c : ℝ) : Prop :=
  ∀ i a, ∀ q ∈ restrictTotalDegree (Fin d) ℝ k,
    ((M.cell i).faceOpposite a).cellDiam *
        ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          normalComp (polyGradient q) ((M.cell i).facetNormal a) x ^ 2 ∂μHE[d - 1] ≤
      c ^ 2 * ∫ x in (M.cell i).closedInterior, ∑ l, polynomialEvalₗ (Fin d) (pderiv l q) x ^ 2

/-- The interior penalty form, unfolded. -/
theorem sipgForm_def (η₀ : ℝ) (u v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    M.sipgForm η₀ u v =
      (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
        polynomialEvalₗ (Fin d) (pderiv l (u i)) x * polynomialEvalₗ (Fin d) (pderiv l (v i)) x) +
      ∑ i, ∑ a, M.faceWeight i a * ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        (-(M.avgNormalDeriv u i a x * polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x) -
          M.avgNormalDeriv v i a x * polynomialEvalₗ (Fin d) (M.jumpPoly u i a) x +
          η₀ / ((M.cell i).faceOpposite a).cellDiam *
            polynomialEvalₗ (Fin d) (M.jumpPoly u i a) x *
              polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x) ∂μHE[d - 1] :=
  (rfl)

/-- The square of the discrete energy norm, unfolded. -/
theorem sipgNormSq_def (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    M.sipgNormSq v =
      (∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
        polynomialEvalₗ (Fin d) (pderiv l (v i)) x ^ 2) +
      ∑ i, ∑ a, M.faceWeight i a * (((M.cell i).faceOpposite a).cellDiam)⁻¹ *
        ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ^ 2 ∂μHE[d - 1] :=
  (rfl)

/-- The discrete trace inequality, unfolded. -/
theorem hasGradTrace_iff {k : ℕ} {c : ℝ} :
    M.HasGradTrace k c ↔ ∀ i a, ∀ q ∈ restrictTotalDegree (Fin d) ℝ k,
      ((M.cell i).faceOpposite a).cellDiam *
          ∫ x in ((M.cell i).faceOpposite a).closedInterior,
            normalComp (polyGradient q) ((M.cell i).facetNormal a) x ^ 2 ∂μHE[d - 1] ≤
        c ^ 2 * ∫ x in (M.cell i).closedInterior, ∑ l,
          polynomialEvalₗ (Fin d) (pderiv l q) x ^ 2 :=
  Iff.rfl

/-- The interior penalty form is symmetric. -/
theorem sipgForm_comm (η₀ : ℝ) (u v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    M.sipgForm η₀ u v = M.sipgForm η₀ v u := by
  rw [sipgForm, sipgForm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1 with x
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 2 with x
    ring

/-- The interior penalty form is additive in its first argument. -/
theorem sipgForm_add_left (η₀ : ℝ) (u w v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    M.sipgForm η₀ (u + w) v = M.sipgForm η₀ u v + M.sipgForm η₀ w v := by
  have hc (p : MvPolynomial (Fin d) ℝ) : Continuous (polynomialEvalₗ (Fin d) p) :=
    (p.contDiff_polynomialEvalₗ (n := 0)).continuous
  rw [sipgForm, sipgForm, sipgForm, add_add_add_comm]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi (p : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
        IntegrableOn (fun x ↦ ∑ l, polynomialEvalₗ (Fin d) (pderiv l (p i)) x *
          polynomialEvalₗ (Fin d) (pderiv l (v i)) x) (M.cell i).closedInterior :=
      (continuous_finsetSum _ fun l _ ↦ (hc _).mul (hc _)).continuousOn.integrableOn_compact
        (M.cell i).isCompact_closedInterior
    rw [← integral_add (hi u) (hi w)]
    congr 1 with x
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  · simp only [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hi (p q : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
        IntegrableOn (fun x ↦ -(M.avgNormalDeriv p i a x *
          polynomialEvalₗ (Fin d) (M.jumpPoly q i a) x) -
            M.avgNormalDeriv q i a x * polynomialEvalₗ (Fin d) (M.jumpPoly p i a) x +
          η₀ / ((M.cell i).faceOpposite a).cellDiam *
            polynomialEvalₗ (Fin d) (M.jumpPoly p i a) x *
              polynomialEvalₗ (Fin d) (M.jumpPoly q i a) x)
          ((M.cell i).faceOpposite a).closedInterior μHE[d - 1] :=
      Affine.Simplex.integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior _
        ((((M.continuous_avgNormalDeriv p i a).mul (hc _)).neg.sub
          ((M.continuous_avgNormalDeriv q i a).mul (hc _))).add
            ((continuous_const.mul (hc _)).mul (hc _))).continuousOn
    rw [← integral_add (hi u v) (hi w v)]
    congr 2 with x
    simp only [avgNormalDeriv_add, jumpPoly_add, map_add, Pi.add_apply]
    ring

/-- The interior penalty form is additive in its second argument. -/
theorem sipgForm_add_right (η₀ : ℝ) (u v w : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    M.sipgForm η₀ u (v + w) = M.sipgForm η₀ u v + M.sipgForm η₀ u w := by
  rw [sipgForm_comm, sipgForm_add_left, sipgForm_comm, M.sipgForm_comm η₀ w]

/-- The interior penalty form is homogeneous in its first argument. -/
theorem sipgForm_smul_left (η₀ r : ℝ) (u v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    M.sipgForm η₀ (r • u) v = r * M.sipgForm η₀ u v := by
  rw [sipgForm, sipgForm, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_const_mul]
    congr 1 with x
    simp only [Pi.smul_apply, Derivation.map_smul, map_smul, smul_eq_mul, Finset.mul_sum,
      mul_assoc]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_left_comm, ← integral_const_mul r]
    congr 2 with x
    simp only [avgNormalDeriv_smul, jumpPoly_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- The interior penalty form is homogeneous in its second argument. -/
theorem sipgForm_smul_right (η₀ r : ℝ) (u v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    M.sipgForm η₀ u (r • v) = r * M.sipgForm η₀ u v := by
  rw [sipgForm_comm, sipgForm_smul_left, sipgForm_comm]

/-- The square of the discrete energy norm is nonnegative. -/
theorem sipgNormSq_nonneg (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    0 ≤ M.sipgNormSq v := by
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦
    Finset.sum_nonneg fun l _ ↦ sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (M.faceWeight_pos i a).le
        (inv_nonneg.2 (Affine.Simplex.cellDiam_nonneg _)))
        (integral_nonneg fun x ↦ sq_nonneg _))

/-! ### Coercivity -/

section Coercivity

variable {M}

private theorem continuous_jumpPoly (u : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    (i : Fin M.numCells) (a : Fin (d + 1)) :
    Continuous (polynomialEvalₗ (Fin d) (M.jumpPoly u i a)) :=
  ((M.jumpPoly u i a).contDiff_polynomialEvalₗ (n := 0)).continuous

/-- The scaled square of the one-sided normal derivative on an oriented facet, the left side of
the discrete trace inequality. -/
private def gradTraceTerm (v : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    (p : Fin M.numCells × Fin (d + 1)) : ℝ :=
  ((M.cell p.1).faceOpposite p.2).cellDiam *
    ∫ x in ((M.cell p.1).faceOpposite p.2).closedInterior,
      normalComp (polyGradient (v p.1)) ((M.cell p.1).facetNormal p.2) x ^ 2 ∂μHE[d - 1]

private theorem gradTraceTerm_nonneg (v : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    (p : Fin M.numCells × Fin (d + 1)) : 0 ≤ gradTraceTerm (M := M) v p :=
  mul_nonneg (Affine.Simplex.cellDiam_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

-- Young's inequality `2ab ≤ ε h a² + b² / (ε h)`, integrated over a facet.
private theorem le_mul_integral_of_young {α : Type*} [MeasurableSpace α] {η₀ ε h w : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hw : 0 ≤ w) {F : Set α} {μ : Measure α} {A B : α → ℝ}
    (hA : IntegrableOn (fun x ↦ A x ^ 2) F μ)
    (hB : IntegrableOn (fun x ↦ B x ^ 2) F μ)
    (hAB : IntegrableOn (fun x ↦ -(A x * B x) - A x * B x + η₀ / h * B x * B x) F μ) :
    -ε * (w * h * ∫ x in F, A x ^ 2 ∂μ) + (η₀ - ε⁻¹) * (w * h⁻¹ * ∫ x in F, B x ^ 2 ∂μ) ≤
      w * ∫ x in F, (-(A x * B x) - A x * B x + η₀ / h * B x * B x) ∂μ := by
  have hle : ∫ x in F, (-(ε * h) * A x ^ 2 + (η₀ - ε⁻¹) * h⁻¹ * B x ^ 2) ∂μ ≤
      ∫ x in F, (-(A x * B x) - A x * B x + η₀ / h * B x * B x) ∂μ := by
    refine integral_mono ((hA.const_mul _).add (hB.const_mul _)) hAB fun x ↦ ?_
    have key : 0 ≤ (ε * h * A x - B x) ^ 2 / (ε * h) := by positivity
    have he : -(A x * B x) - A x * B x + η₀ / h * B x * B x -
        (-(ε * h) * A x ^ 2 + (η₀ - ε⁻¹) * h⁻¹ * B x ^ 2) =
        (ε * h * A x - B x) ^ 2 / (ε * h) := by
      field_simp
      ring
    linarith
  rw [integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul,
    integral_const_mul] at hle
  calc _ = w * (-(ε * h) * (∫ x in F, A x ^ 2 ∂μ) +
        (η₀ - ε⁻¹) * h⁻¹ * ∫ x in F, B x ^ 2 ∂μ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hw

-- On an interior facet the average mixes the normal derivatives from both sides; their squares
-- are the trace terms of the two orientations of the facet.
private theorem faceWeight_mul_integral_avgNormalDeriv_sq_le
    (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
        ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          M.avgNormalDeriv v i a x ^ 2 ∂μHE[d - 1] ≤
      (M.neighborFacet i a).elim (gradTraceTerm v (i, a))
        fun q ↦ (gradTraceTerm v (i, a) + gradTraceTerm v q) / 4 := by
  cases hq : M.neighborFacet i a with
  | none =>
    have hb : M.IsBoundaryFacet i a := (M.neighborFacet_eq_none_iff).1 hq
    simp only [Option.elim_none, gradTraceTerm, M.faceWeight_of_isBoundaryFacet hb, one_mul,
      M.avgNormalDeriv_of_isBoundaryFacet v hb, le_refl]
  | some q =>
    obtain ⟨j, b⟩ := q
    have hn := M.neighbor_eq_some_of_neighborFacet_eq_some hq
    rw [Option.elim_some, M.faceWeight_of_neighbor_eq_some hn]
    set F := ((M.cell i).faceOpposite a).closedInterior
    set h := ((M.cell i).faceOpposite a).cellDiam
    set n := (M.cell i).facetNormal a
    have hh : 0 ≤ h := Affine.Simplex.cellDiam_nonneg _
    have hT : gradTraceTerm v (j, b) =
        h * ∫ x in F, normalComp (polyGradient (v j)) n x ^ 2 ∂μHE[d - 1] := by
      simp only [gradTraceTerm, Affine.Simplex.cellDiam_def,
        M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hq,
        M.facetNormal_eq_neg_of_neighborFacet_eq_some hq, normalComp_neg_dir, neg_sq, h, F, n]
    have hI {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) : IntegrableOn f F μHE[d - 1] :=
      Affine.Simplex.integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior _
        hf.continuousOn
    have hi (w : MvPolynomial (Fin d) ℝ) :
        IntegrableOn (fun x ↦ normalComp (polyGradient w) n x ^ 2) F μHE[d - 1] :=
      hI ((continuous_normalComp _ _).pow 2)
    have hle : ∫ x in F, M.avgNormalDeriv v i a x ^ 2 ∂μHE[d - 1] ≤
        ∫ x in F, (normalComp (polyGradient (v i)) n x ^ 2 +
          normalComp (polyGradient (v j)) n x ^ 2) / 2 ∂μHE[d - 1] := by
      refine integral_mono (hI ((M.continuous_avgNormalDeriv _ _ _).pow 2))
        (((hi _).add (hi _)).div_const 2) fun x ↦ ?_
      rw [M.avgNormalDeriv_of_neighbor_eq_some v hn]
      nlinarith [sq_nonneg (normalComp (polyGradient (v i)) n x -
        normalComp (polyGradient (v j)) n x)]
    rw [integral_div, integral_add (hi _) (hi _)] at hle
    rw [hT, gradTraceTerm]
    nlinarith [mul_le_mul_of_nonneg_left hle hh]

-- Every interior facet is seen from both of its cells, so the partner terms on the right sum to
-- the one-sided terms, each with weight `1 / 4`.
private theorem sum_elim_neighborFacet_le (T : Fin M.numCells × Fin (d + 1) → ℝ)
    (hT : ∀ p, 0 ≤ T p) :
    ∑ p, (M.neighborFacet p.1 p.2).elim (T p) (fun q ↦ (T p + T q) / 4) ≤ ∑ p, T p := by
  have hsplit (p : Fin M.numCells × Fin (d + 1)) :
      (M.neighborFacet p.1 p.2).elim (T p) (fun q ↦ (T p + T q) / 4) =
        (M.neighborFacet p.1 p.2).elim (T p) (fun _ ↦ T p / 4) +
          (M.neighborFacet p.1 p.2).elim 0 (fun q ↦ T q / 4) := by
    cases M.neighborFacet p.1 p.2 <;> simp [add_div]
  have hswap := M.sum_elim_neighborFacet_comm fun _ q ↦ T q / 4
  rw [Finset.sum_congr rfl fun p _ ↦ hsplit p, Finset.sum_add_distrib, hswap,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  cases M.neighborFacet p.1 p.2 with
  | none => simp only [Option.elim_none, add_zero, le_refl]
  | some q =>
    simp only [Option.elim_some]
    linarith [hT p]

-- The three parts `∑_K ‖∇v‖²_K`, `∑_F h_F⁻¹ ‖[v]‖²_F` and `∑_F h_F ‖{∇v·n}‖²_F` of the
-- coercivity argument, with the facets weighted as in the form.
private def gradSq (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ i, ∫ x in (M.cell i).closedInterior, ∑ l, polynomialEvalₗ (Fin d) (pderiv l (v i)) x ^ 2

private def jumpSq (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ a, M.faceWeight i a * (((M.cell i).faceOpposite a).cellDiam)⁻¹ *
    ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ^ 2 ∂μHE[d - 1]

private def avgSq (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
    ∫ x in ((M.cell i).faceOpposite a).closedInterior, M.avgNormalDeriv v i a x ^ 2 ∂μHE[d - 1]

private theorem sipgNormSq_eq_gradSq_add_jumpSq (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    M.sipgNormSq v = gradSq v + jumpSq v := by
  rw [sipgNormSq, gradSq, jumpSq]

omit [NeZero d] in
private theorem gradSq_nonneg (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    0 ≤ gradSq (M := M) v :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

-- Young's inequality on each facet bounds the consistency terms.
private theorem le_sipgForm_self (hd : 2 ≤ d) (η₀ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (v : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    gradSq v - ε * avgSq v + (η₀ - ε⁻¹) * jumpSq v ≤ M.sipgForm η₀ v v := by
  have : NeZero (d - 1) := ⟨by omega⟩
  calc gradSq v - ε * avgSq v + (η₀ - ε⁻¹) * jumpSq v =
      gradSq v + ∑ i, ∑ a,
        (-ε * (M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
          ∫ x in ((M.cell i).faceOpposite a).closedInterior,
            M.avgNormalDeriv v i a x ^ 2 ∂μHE[d - 1]) +
        (η₀ - ε⁻¹) * (M.faceWeight i a * (((M.cell i).faceOpposite a).cellDiam)⁻¹ *
          ∫ x in ((M.cell i).faceOpposite a).closedInterior,
            polynomialEvalₗ (Fin d) (M.jumpPoly v i a) x ^ 2 ∂μHE[d - 1])) := by
        simp only [avgSq, jumpSq, Finset.mul_sum, Finset.sum_add_distrib, neg_mul,
          Finset.sum_neg_distrib]
        ring
    _ ≤ M.sipgForm η₀ v v := by
        rw [sipgForm]
        gcongr with i _ a _
        · simp only [gradSq, sq, le_refl]
        have hI {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
            IntegrableOn f ((M.cell i).faceOpposite a).closedInterior μHE[d - 1] :=
          Affine.Simplex.integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior _
            hf.continuousOn
        have hc := (M.continuous_avgNormalDeriv v i a).mul (continuous_jumpPoly v i a)
        exact le_mul_integral_of_young hε (Affine.Simplex.cellDiam_pos _) (M.faceWeight_pos i a).le
          (hI ((M.continuous_avgNormalDeriv v i a).pow 2)) (hI ((continuous_jumpPoly v i a).pow 2))
          (hI ((hc.neg.sub hc).add
            ((continuous_const.mul (continuous_jumpPoly v i a)).mul (continuous_jumpPoly v i a))))

/-- The discrete trace inequality bounds the weighted facet averages of the normal
derivatives by the broken gradient, with one trace contribution per facet of each cell. -/
theorem HasGradTrace.sum_avgNormalDeriv_sq_le {k : ℕ} {c : ℝ} (htr : M.HasGradTrace k c)
    {v : Fin M.numCells → MvPolynomial (Fin d) ℝ} (hv : v ∈ M.brokenPoly k) :
    (∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        M.avgNormalDeriv v i a x ^ 2 ∂μHE[d - 1]) ≤
      (d + 1) * c ^ 2 * ∑ i, ∫ x in (M.cell i).closedInterior, ∑ l,
        polynomialEvalₗ (Fin d) (pderiv l (v i)) x ^ 2 := by
  have htrace (i : Fin M.numCells) (a : Fin (d + 1)) :
      gradTraceTerm v (i, a) ≤ c ^ 2 * ∫ x in (M.cell i).closedInterior, ∑ l,
        polynomialEvalₗ (Fin d) (pderiv l (v i)) x ^ 2 :=
    htr i a (v i) ((mem_restrictTotalDegree _ _ _).2 ((M.mem_brokenPoly).1 hv i))
  calc avgSq v ≤ ∑ i, ∑ a, (M.neighborFacet i a).elim (gradTraceTerm v (i, a))
        fun q ↦ (gradTraceTerm v (i, a) + gradTraceTerm v q) / 4 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
          faceWeight_mul_integral_avgNormalDeriv_sq_le v i a
    _ ≤ ∑ i, ∑ a, gradTraceTerm v (i, a) := by
        rw [← Fintype.sum_prod_type (f := fun p ↦ (M.neighborFacet p.1 p.2).elim
          (gradTraceTerm v p) fun q ↦ (gradTraceTerm v p + gradTraceTerm v q) / 4),
          ← Fintype.sum_prod_type (f := gradTraceTerm v)]
        exact sum_elim_neighborFacet_le _ (gradTraceTerm_nonneg v)
    _ ≤ ∑ i, ∑ _a : Fin (d + 1), c ^ 2 * ∫ x in (M.cell i).closedInterior, ∑ l,
        polynomialEvalₗ (Fin d) (pderiv l (v i)) x ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ htrace i a
    _ = (d + 1) * c ^ 2 * gradSq v := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gradSq,
          Finset.mul_sum]
        push_cast
        exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [NeZero d] in
-- The scalar step: with `ε = (1 + η₀) / (η₀² + β)` the two parts of the energy norm are
-- controlled with the same constant, because
-- `(1 + β) (η₀² + β) - β (1 + η₀)² = (η₀ - β)² ≥ 0`.
private theorem coercivity_const_le {β η₀ G J X : ℝ} (hβ : 0 ≤ β) (hη : β < η₀) (hG : 0 ≤ G)
    (hX : X ≤ β * G) :
    (η₀ - β) / (1 + η₀) * (G + J) ≤
      G - (1 + η₀) / (η₀ ^ 2 + β) * X + (η₀ - ((1 + η₀) / (η₀ ^ 2 + β))⁻¹) * J := by
  have hη0 : 0 < η₀ := hβ.trans_lt hη
  set ε := (1 + η₀) / (η₀ ^ 2 + β) with hεdef
  have hε : 0 < ε := by positivity
  have h1 : η₀ - ε⁻¹ = (η₀ - β) / (1 + η₀) := by
    rw [hεdef, inv_div]
    field_simp
    ring
  have h2 : 1 - ε * β - (η₀ - β) / (1 + η₀) = (η₀ - β) ^ 2 / ((η₀ ^ 2 + β) * (1 + η₀)) := by
    rw [hεdef]
    field_simp
    ring
  have h3 : 0 ≤ (η₀ - β) ^ 2 / ((η₀ ^ 2 + β) * (1 + η₀)) := by positivity
  have h4 : ε * X ≤ ε * (β * G) := mul_le_mul_of_nonneg_left hX hε.le
  have h5 : 0 ≤ (1 - ε * β - (η₀ - β) / (1 + η₀)) * G := mul_nonneg (h2 ▸ h3) hG
  rw [h1]
  nlinarith

/-- **Coercivity of the symmetric interior penalty form** (Ern–Guermond II, Lemma 38.6). If the
gradients of polynomials of degree at most `k` satisfy the discrete trace inequality with
constant `c` on every facet, and the penalty parameter exceeds `(d + 1) c²`, with `d + 1` the
number of facets of a cell, then on broken polynomials of degree at most `k` the form controls
the square of the discrete energy norm:
`((η₀ - (d + 1) c²) / (1 + η₀)) ‖v‖² ≤ a(v, v)`. The dimension is at least two, so that facets
have positive diameter. -/
theorem sipgForm_coercive (hd : 2 ≤ d) {k : ℕ} {c η₀ : ℝ} (htr : M.HasGradTrace k c)
    (hη : (d + 1) * c ^ 2 < η₀) {v : Fin M.numCells → MvPolynomial (Fin d) ℝ}
    (hv : v ∈ M.brokenPoly k) :
    (η₀ - (d + 1) * c ^ 2) / (1 + η₀) * M.sipgNormSq v ≤ M.sipgForm η₀ v v := by
  have hβ : 0 ≤ ((d : ℝ) + 1) * c ^ 2 := by positivity
  have hη0 : 0 < η₀ := hβ.trans_lt hη
  calc (η₀ - (d + 1) * c ^ 2) / (1 + η₀) * M.sipgNormSq v =
        (η₀ - (d + 1) * c ^ 2) / (1 + η₀) * (gradSq v + jumpSq v) := by
        rw [sipgNormSq_eq_gradSq_add_jumpSq]
    _ ≤ _ := coercivity_const_le hβ hη (gradSq_nonneg v) (htr.sum_avgNormalDeriv_sq_le hv)
    _ ≤ M.sipgForm η₀ v v := le_sipgForm_self hd η₀ (by positivity) v

end Coercivity

end SimplicialMesh

end TauCeti
