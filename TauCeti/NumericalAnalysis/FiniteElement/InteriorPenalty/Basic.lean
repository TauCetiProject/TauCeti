/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial
import TauCeti.LinearAlgebra.BilinearForm.Restrict
import TauCeti.NumericalAnalysis.FiniteElement.BrokenEnergy

/-!
# The symmetric interior penalty method: coercivity and well-posedness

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

* `TauCeti.SimplicialMesh.HasGradTrace.sum_avgNormalDeriv_sq_le` bounds the averaged normal
  derivatives, weighted by the facet diameters, by the gradient energy.

* `TauCeti.SimplicialMesh.sipgForm_coercive`: if the gradients of polynomials of degree at most
  `k` satisfy the discrete trace inequality `h_F ‖∇q·n‖²_F ≤ c² ‖∇q‖²_K` on every facet
  (`TauCeti.SimplicialMesh.HasGradTrace`) and `η₀ > (d + 1) c²`, then
  `((η₀ - (d + 1) c²) / (1 + η₀)) ‖v‖² ≤ a(v, v)` for every broken polynomial `v` of degree at
  most `k`. This is the stability of the method that its well-posedness and error estimates rest
  on. The dimension is at least two: in one dimension a facet is a point, of diameter zero.

* `TauCeti.SimplicialMesh.sipgNormSq_eq_zero_iff`: for `2 ≤ d` the discrete energy norm is
  definite on all cellwise polynomials, by the definiteness of the broken Dirichlet energy
  (`TauCeti.SimplicialMesh.sum_setIntegral_pderiv_sq_add_jumpPoly_sq_eq_zero_iff`). With
  coercivity this makes the form positive on nonzero broken polynomials
  (`TauCeti.SimplicialMesh.sipgForm_self_pos`).

* `TauCeti.SimplicialMesh.existsUnique_isSipgSolution`: under the same hypotheses, and for a load
  `f` integrable on every cell, the SIPG discretization (`TauCeti.SimplicialMesh.IsSipgSolution`)
  of `-Δu = f` with zero boundary values has exactly one solution. Integrability makes the load
  `v ↦ ∑_K ∫_K f v` linear in the test function.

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

open MeasureTheory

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

variable {M} in
/-- A broken trial function with zero jump, including zero boundary trace, contributes
neither the transposed flux nor the penalty term to the SIPG form. -/
theorem sipgForm_eq_of_jumpPoly_eq_zero {u : M.CellPolynomials}
    (hu : ∀ i a, Set.EqOn (polynomialEvalₗ (Fin d) (M.jumpPoly i a u)) 0
      ((M.cell i).faceOpposite a).closedInterior) (η : ℝ) (v : M.CellPolynomials) :
    M.sipgForm η u v = M.brokenGradientForm u v - M.sipgFlux u v := by
  have hz (i a) (p : MvPolynomial (Fin d) ℝ) :
      ((M.cell i).faceOpposite a).polynomialL2 p (M.jumpPoly i a u) = 0 := by
    rw [Affine.Simplex.polynomialL2_apply]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hu i a hx]
  rw [sipgForm_apply, jumpForm_comm]
  simp only [sipgFlux_apply, jumpForm_apply, hz, mul_zero, Finset.sum_const_zero, sub_zero,
    add_zero]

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

/-- For `2 ≤ d` the discrete energy vanishes only at zero, for cellwise polynomials of any
degree. -/
theorem sipgNormSq_eq_zero_iff (hd : 2 ≤ d) {v : M.CellPolynomials} :
    M.sipgNormSq v = 0 ↔ v = 0 := by
  -- Facets have positive diameter since `2 ≤ d`, so the jump weights `faceWeight / h_F` are
  -- positive and the definiteness of the broken Dirichlet energy applies.
  have : NeZero (d - 1) := ⟨by omega⟩
  rw [← M.sum_setIntegral_pderiv_sq_add_jumpPoly_sq_eq_zero_iff (fun i a ↦ div_pos
    (M.faceWeight_pos i a) ((M.cell i).faceOpposite a).cellDiam_pos) v, sipgNormSq_apply,
    brokenGradientForm_apply, jumpForm_apply]
  simp only [Affine.Simplex.polynomialGradientForm_apply, Affine.Simplex.polynomialL2_apply,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← sq]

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
    (∑ i, ∑ a, M.faceWeight i a * ((M.cell i).faceOpposite a).cellDiam *
      ((M.cell i).faceOpposite a).polynomialL2 (M.avgNormalDeriv i a v)
        (M.avgNormalDeriv i a v)) ≤
      (d + 1) * c ^ 2 * M.brokenGradientForm v v := by
  -- Compare each average with the one-sided trace terms from its two orientations.
  let T (p : Fin M.numCells × Fin (d + 1)) :=
    ((M.cell p.1).faceOpposite p.2).cellDiam * ((M.cell p.1).faceOpposite p.2).polynomialL2
      ((M.cell p.1).normalDerivPoly p.2 (v p.1)) ((M.cell p.1).normalDerivPoly p.2 (v p.1))
  have hT (p) : 0 ≤ T p :=
    mul_nonneg (Affine.Simplex.cellDiam_nonneg _) (Affine.Simplex.polynomialL2_self_nonneg _ _)
  have hsum := M.sum_elim_neighborFacet_le T hT
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  have htrace := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
      M.hasGradTrace_def.mp htr i a (v i)
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (M.mem_brokenPoly.mp hv i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← brokenGradientForm_apply, Nat.cast_add, Nat.cast_one,
    ← mul_assoc] at htrace
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ ?_).trans
    (hsum.trans htrace)
  cases hq : M.neighborFacet i a with
  | none =>
    have hb := M.neighborFacet_eq_none_iff.mp hq
    simp only [Option.elim_none, T, M.faceWeight_of_isBoundaryFacet hb, one_mul,
      M.avgNormalDeriv_of_isBoundaryFacet v hb, le_refl]
  | some q =>
    obtain ⟨j, b⟩ := q
    have hn := M.neighbor_eq_some_of_neighborFacet_eq_some hq
    set F := (M.cell i).faceOpposite a with hF
    let D := (M.cell i).normalDerivPoly a
    have hTq : T (j, b) = F.cellDiam * F.polynomialL2 (D (v j)) (D (v j)) := by
      simp only [T, D, hF, Affine.Simplex.cellDiam_def,
        M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hq,
        M.normalDerivPoly_eq_neg_of_neighborFacet_eq_some hq, map_neg, Pi.neg_apply,
        neg_mul_neg, Affine.Simplex.polynomialL2_apply]
    have hs := mul_nonneg F.cellDiam_nonneg (F.polynomialL2_self_nonneg (D (v i) - D (v j)))
    rw [Option.elim_some, hTq, M.faceWeight_of_neighbor_eq_some hn,
      M.avgNormalDeriv_of_neighbor_eq_some v hn]
    simp only [T, D, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul] at hs ⊢
    linear_combination hs / 8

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

/-- **Positivity of the symmetric interior penalty form.** For `2 ≤ d` and a penalty above
`(d + 1) c²`, the form is positive on every nonzero broken polynomial of degree at most `k`. -/
theorem sipgForm_self_pos (hd : 2 ≤ d) (htr : M.HasGradTrace k c)
    (hη : (d + 1) * c ^ 2 < η) {v : M.CellPolynomials} (hv : v ∈ M.brokenPoly k) (hv0 : v ≠ 0) :
    0 < M.sipgForm η v v := by
  have hb : 0 ≤ (d + 1 : ℝ) * c ^ 2 := by positivity
  have hα : 0 < (η - (d + 1) * c ^ 2) / (1 + η) := div_pos (sub_pos.2 hη) (by linarith)
  have hn : 0 < M.sipgNormSq v :=
    (M.sipgNormSq_nonneg v).lt_of_ne fun h ↦ hv0 ((M.sipgNormSq_eq_zero_iff hd).1 h.symm)
  exact (mul_pos hα hn).trans_le (M.sipgForm_coercive hd htr hη hv)

variable (M) in
/-- `u` is the symmetric interior penalty approximation of degree `k`, with penalty parameter `η`,
of the Dirichlet problem `-Δu = f` with zero boundary values: a broken polynomial of degree at
most `k` whose SIPG form against every broken polynomial `v` of degree at most `k` is the load
`∑_K ∫_K f v`. The boundary condition is imposed weakly, through the jumps on boundary facets. -/
structure IsSipgSolution (k : ℕ) (η : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : M.CellPolynomials) : Prop where
  /-- The discrete solution is a broken polynomial of degree at most `k`. -/
  mem : u ∈ M.brokenPoly k
  /-- The discrete equations, tested against every broken polynomial of degree at most `k`. -/
  sipgForm_eq : ∀ v ∈ M.brokenPoly k, M.sipgForm η u v =
    ∑ i, ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ (Fin d) (v i) x

/-- Being a symmetric interior penalty solution, written as the conjunction of its two
conditions. -/
theorem isSipgSolution_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {u : M.CellPolynomials} :
    M.IsSipgSolution k η f u ↔ u ∈ M.brokenPoly k ∧ ∀ v ∈ M.brokenPoly k, M.sipgForm η u v =
      ∑ i, ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ (Fin d) (v i) x :=
  ⟨fun h ↦ ⟨h.mem, h.sipgForm_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Well-posedness of the symmetric interior penalty method** (Ern–Guermond, Lemma 38.6).
For `2 ≤ d`, a penalty above `(d + 1) c²` and a load integrable on every cell, the discrete
problem has exactly one solution. -/
theorem existsUnique_isSipgSolution (hd : 2 ≤ d) (htr : M.HasGradTrace k c)
    (hη : (d + 1) * c ^ 2 < η) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, IntegrableOn f (M.cell i).closedInterior) :
    ∃! u, M.IsSipgSolution k η f u := by
  -- The load is linear in the test function, since `f` is integrable against polynomials.
  let ℓ : M.CellPolynomials →ₗ[ℝ] ℝ :=
    ∑ i, ((M.cell i).polynomialMoment (hf i)).comp (LinearMap.proj i)
  have hℓ (v : M.CellPolynomials) :
      ℓ v = ∑ i, ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ (Fin d) (v i) x := by
    simp only [ℓ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Affine.Simplex.polynomialMoment_apply]
  -- The form is positive on nonzero broken polynomials, so it separates them.
  refine (existsUnique_congr fun u ↦ ?_).1
    ((M.sipgForm η).existsUnique_mem_forall_apply_eq (M.brokenPoly k) (fun w hw h ↦ ?_) ℓ)
  · simp only [hℓ, isSipgSolution_iff]
  · by_contra h0
    exact (M.sipgForm_self_pos hd htr hη hw h0).ne' (h w hw)

end TauCeti.SimplicialMesh
