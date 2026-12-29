/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Space
public import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.NumericalAnalysis.FiniteElement.BrokenPolynomial.Lp
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.NumericalAnalysis.FiniteElement.Residual.Equilibration
import TauCeti.NumericalAnalysis.FiniteElement.Residual.Representation

/-!
# Local flux equilibration for finite element solutions

Let `u_h` be the Lagrange finite element solution of degree `k ≥ 1` of the Dirichlet problem
`-div(A ∇u) = f` on a simplicial mesh. Its flux `-A ∇u_h` is piecewise polynomial, but its normal
component jumps across the facets of the mesh. On a shape-regular mesh with connected stars this
file corrects it to a flux `τ` in the global Raviart–Thomas space of degree `l ≥ k - 1`, whose
divergence has the same moments of degree at most `l` as `f` on every cell. The correction is
controlled on every cell `K` by the residuals on the cells `K'` touching `K`:

`‖τ + A ∇u_h‖²_K ≤ C ∑_{K'} (h_{K'}² ‖f + div(A ∇u_h)‖²_{K'} + h_{K'} ‖[A ∇u_h · ν]‖²_{∂K'})`.

For the Poisson problem the flux `τ` can be used in the guaranteed error bound
`TauCeti.SimplicialMesh.norm_gradient_sub_le_of_cellMeans`. The right-hand side above is the local
residual error estimator, so that a lower bound for the error by the residuals shows that this
guaranteed bound is locally efficient.

The coefficient field `A` is constant on every cell. By the Galerkin equation the residuals of the
cells and the facets balance for continuous piecewise affine test functions. This is all that is
needed to apply `TauCeti.SimplicialMesh.exists_raviartThomas_normalComp_sub_eq`.

## Main results

* `TauCeti.SimplicialMesh.exists_mem_rtFamilies_setIntegral_add_sq_le`: the equilibrated flux for
  piecewise constant coefficients.
* `TauCeti.SimplicialMesh.exists_mem_rtFamilies_setIntegral_norm_add_gradient_sq_le`: the
  equilibrated flux for the Poisson problem.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Texts in Applied Mathematics 73, Springer, 2021, Theorem 52.6 and Lemma 52.9,
  pp. 400–401 (local flux equilibration), and Lemma 52.12, p. 402 (its local efficiency).
* D. Braess and J. Schöberl, *Equilibrated residual error estimator for edge elements*, Math.
  Comp. 77 (2008), 651–672.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Set
open scoped ENNReal Matrix RealInnerProductSpace Gradient

namespace TauCeti.SimplicialMesh

variable {n : ℕ}

variable {M : SimplicialMesh (n + 1)} {k : ℕ}
  {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {D : Fin M.numCells → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
  {uh : W1p0 volume M.domainOpens 2} {q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ}

/-- The polynomials representing a finite element function of degree `k` have degree at most `k`,
and their gradients represent its weak gradient. -/
private theorem totalDegree_le_and_gradient_ae_eq
    (hmem : uh ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2)
    (huh : ∀ i, W1p.value (uh : W1p volume M.domainOpens 2)
      =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin (n + 1)) (q i))
    (i : Fin M.numCells) : (q i).totalDegree ≤ k ∧
      W1p.gradient (uh : W1p volume M.domainOpens 2)
        =ᵐ[volume.restrict (M.cell i).closedInterior] ∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) := by
  obtain ⟨r, hr, hur, hgr⟩ := M.exists_cellPolynomial_ae_eq_value_gradient
    (M.mem_lagrangeSubmoduleW1p0_iff.1 hmem) i
  rw [← polynomialEvalₗ_mem_polynomialsDegLE_iff]
  have h := eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen (mu := volume)
    ((polynomialEvalₗ_mem_polynomialsDegLE_iff _ _ (q i)).2 le_rfl) hr (M.cell i).cellOpen.isOpen
    ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))
    (ae_restrict_of_ae_restrict_of_subset (M.cell i).cellOpen_subset_closedInterior
      ((huh i).symm.trans hur))
  rw [h]
  exact ⟨hr, hgr⟩

/-- The components of the flux `B ∇p` have degree at most `deg p - 1`. -/
private theorem totalDegree_mulVec_polyGradient_le (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) (m : Fin (n + 1)) :
    ((B.map C *ᵥ polyGradient p) m).totalDegree ≤ p.totalDegree - 1 := by
  refine totalDegree_finsetSum_le fun c _ ↦ (totalDegree_mul (C (B m c)) _).trans ?_
  rw [totalDegree_C, zero_add, polyGradient_apply]
  exact totalDegree_pderiv_le _ _

/-- The normal component of the difference of two gradient fluxes, for polynomials. -/
private theorem inner_sub_eq_normalComp_sub (B B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (p p' : MvPolynomial (Fin (n + 1)) ℝ) (ν x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin (n + 1)) p) x) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) B' (∇ (polynomialEvalₗ (Fin (n + 1)) p') x), ν⟫ =
      normalComp (B.map C *ᵥ polyGradient p) ν x -
        normalComp (B'.map C *ᵥ polyGradient p') ν x := by
  rw [inner_sub_left, normalComp_eq_inner, normalComp_eq_inner]
  have h := congrFun (p.toEuclideanCLM_gradient_polynomialEvalₗ B) x
  have h' := congrFun (p'.toEuclideanCLM_gradient_polynomialEvalₗ B') x
  rw [h, h']

/-- The facet terms of the Galerkin equation. The trace of a continuous test function is its
restriction. -/
private theorem setIntegral_jump_mul_facetTrace_eq {w : W1p0 volume M.domainOpens 2}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (i : Fin M.numCells) (a : Fin (n + 1 + 1))
    (hvc : ContinuousOn v (M.cell i).closedInterior)
    (hwi : W1p.value (w : W1p volume M.domainOpens 2)
      =ᵐ[volume.restrict (M.cell i).closedInterior] v) :
    ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        (M.neighbor i a).elim 0 (fun j ↦
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) x) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin (n + 1)) (q j)) x),
            (M.cell i).facetNormal a⟫) *
          (M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a
            (W1p.restrictL (M.cellOpen_le_domainOpens i) (w : W1p volume M.domainOpens 2)) x
          ∂μHE[n] =
      ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        (M.neighbor i a).elim 0 (fun j ↦
          normalComp ((D i).map C *ᵥ polyGradient (q i)) ((M.cell i).facetNormal a) x -
            normalComp ((D j).map C *ᵥ polyGradient (q j)) ((M.cell i).facetNormal a) x) * v x
          ∂μHE[n] := by
  refine integral_congr_ae ?_
  have ht := (M.cell i).facetTrace_ae_eq_of_continuousOn finrank_euclideanSpace_fin
    (ENNReal.ofNat_ne_top (n := 2)) a
    (u := W1p.restrictL (M.cellOpen_le_domainOpens i) (w : W1p volume M.domainOpens 2))
    (hvc.mono (closure_minimal (M.cell i).cellOpen_subset_closedInterior
      (M.cell i).isClosed_closedInterior))
    ((W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) _).trans
      (ae_restrict_of_ae_restrict_of_subset (M.cell i).cellOpen_subset_closedInterior hwi))
  filter_upwards [ht] with x hx
  rw [hx]
  cases M.neighbor i a with
  | none => rfl
  | some j =>
    simp only [Option.elim_some, inner_sub_eq_normalComp_sub]

/-- **The Galerkin equation for piecewise affine test functions**, after integration by parts on the
cells: the residuals of the cells and of the facets balance. -/
private theorem sum_setIntegral_residual_mul_eq (hk : 1 ≤ k)
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i)
    (hG : IsGalerkinSolution A 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) uh)
    (huh : ∀ i, W1p.value (uh : W1p volume M.domainOpens 2)
      =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin (n + 1)) (q i))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : v ∈ M.lagrangeSpace 1)
    (hv0 : EqOn v 0 (frontier M.domain)) :
    ∑ i, ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
        (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) * v x =
      1 / 2 * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        (M.neighbor i a).elim 0 (fun j ↦
          normalComp ((D i).map C *ᵥ polyGradient (q i)) ((M.cell i).facetNormal a) x -
            normalComp ((D j).map C *ᵥ polyGradient (q j)) ((M.cell i).facetNormal a) x) * v x
          ∂μHE[n] := by
  obtain ⟨w, hw, -⟩ := M.exists_W1p0_of_mem_lagrangeSpace (p := 2) (by norm_num) hv hv0
  have hwi (i) : W1p.value (w : W1p volume M.domainOpens 2)
      =ᵐ[volume.restrict (M.cell i).closedInterior] v := M.ae_restrict_domainOpens_iff.1 hw i
  have hgal := hG.energyFormH1_eq w (M.mem_lagrangeSubmoduleW1p0_iff.2
    (M.mem_lagrangeSubmoduleW1p_iff.2 ⟨v, M.lagrangeSpace_mono hk hv, hw⟩))
  rw [M.energyFormH1_zero_zero_eq_sub_of_ae_eq_polynomialEvalₗ hAD huh w.property,
    PDE.dirichletForcing_apply, M.inner_eq_sum_setIntegral_mul (fun _ ↦ .rfl) hwi] at hgal
  have hvc (i) : ContinuousOn v (M.cell i).closedInterior :=
    (M.continuousOn_of_mem_lagrangeSpace 1 hv).mono (M.closedInterior_subset_domain i)
  have hv₂ (i) : MemLp v 2 (volume.restrict (M.cell i).closedInterior) :=
    (hvc i).memLp_restrict_of_subset_isCompact (M.cell i).isCompact_closedInterior
      (M.cell i).isClosed_closedInterior.measurableSet subset_rfl _
  have hcell (i) : ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
        (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) * v x =
      (∫ x in (M.cell i).closedInterior, f x * v x) +
        ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin (n + 1))
          (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x *
            W1p.value (w : W1p volume M.domainOpens 2) x := by
    have hdiv : MemLp (polynomialEvalₗ (Fin (n + 1))
        (polyDivergence ((D i).map C *ᵥ polyGradient (q i)))) 2
        (volume.restrict (M.cell i).closedInterior) := by
      simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
        (M.cell i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ _ 2
    have hw' : ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin (n + 1))
          (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x *
            W1p.value (w : W1p volume M.domainOpens 2) x =
        ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin (n + 1))
          (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x * v x :=
      integral_congr_ae (Filter.EventuallyEq.rfl.mul (hwi i))
    simp_rw [hw', add_mul]
    exact integral_add (((Lp.memLp f).mono_measure
      (M.restrict_closedInterior_le i)).integrable_mul (hv₂ i)) (hdiv.integrable_mul (hv₂ i))
  simp only [hcell, Finset.sum_add_distrib,
    ← setIntegral_jump_mul_facetTrace_eq _ _ (hvc _) (hwi _)]
  linarith

variable (M) in
/-- The jump of the normal component of the piecewise polynomial field `F` across the facet of the
cell `i` opposite `a`, as a polynomial. It is zero on a boundary facet. -/
private def normalJumpPoly
    (F : Fin M.numCells → Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ) (i : Fin M.numCells)
    (a : Fin (n + 1 + 1)) : MvPolynomial (Fin (n + 1)) ℝ :=
  (M.neighbor i a).elim 0 fun j ↦ ∑ m, (M.cell i).facetNormal a m • (F i m - F j m)

private theorem polynomialEvalₗ_normalJumpPoly
    (F : Fin M.numCells → Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ)
    (i : Fin M.numCells) (a : Fin (n + 1 + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    polynomialEvalₗ (Fin (n + 1)) (M.normalJumpPoly F i a) x =
      (M.neighbor i a).elim 0 fun j ↦ normalComp (F i) ((M.cell i).facetNormal a) x -
        normalComp (F j) ((M.cell i).facetNormal a) x := by
  rw [normalJumpPoly]
  cases M.neighbor i a with
  | none => simp
  | some j =>
    simp only [Option.elim_some, map_sum, map_smul, map_sub, Finset.sum_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, normalComp_def]

private theorem totalDegree_normalJumpPoly_le
    {F : Fin M.numCells → Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ} {l : ℕ}
    (hF : ∀ i m, (F i m).totalDegree ≤ l) (i : Fin M.numCells) (a : Fin (n + 1 + 1)) :
    (M.normalJumpPoly F i a).totalDegree ≤ l := by
  rw [normalJumpPoly]
  cases M.neighbor i a with
  | none => simp
  | some j =>
    exact totalDegree_finsetSum_le fun m _ ↦ (totalDegree_smul_le _ _).trans
      ((totalDegree_sub _ _).trans (max_le (hF i m) (hF j m)))

/-- The jump is the same polynomial on the two sides of an interior facet: both the difference and
the normal change sign. -/
private theorem normalJumpPoly_eq_of_neighborFacet_eq_some
    (F : Fin M.numCells → Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ)
    {i j : Fin M.numCells} {a b : Fin (n + 1 + 1)} (h : M.neighborFacet i a = some (j, b)) :
    M.normalJumpPoly F j b = M.normalJumpPoly F i a := by
  rw [normalJumpPoly, normalJumpPoly, M.neighbor_eq_some_of_neighborFacet_eq_some h,
    M.neighbor_eq_some_of_neighborFacet_eq_some (M.neighborFacet_eq_some_symm h),
    M.facetNormal_eq_neg_of_neighborFacet_eq_some h]
  simp only [Option.elim_some, PiLp.neg_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [neg_smul, ← smul_neg, neg_sub]

open scoped Classical in
/-- **Local flux equilibration, in terms of the residuals.** Let `u_h` be the finite element
solution of degree `k ≥ 1` of `-div(A ∇u) = f` with zero boundary values, on a mesh with connected
stars whose cells satisfy `h_K ≤ σ ρ_K`, where `A` is equal to a constant matrix `D i` on each open
cell. Let `u_h` be the polynomial `q i` on the cell `i`, and let `k - 1 ≤ l`. Then there is a
Raviart–Thomas field `τ` of degree `l` on the mesh, conforming in `H(div)`, whose divergence has the
same moments of degree at most `l` as `f` on every cell, and with
`‖τ + A ∇u_h‖²_{K_i} ≤ C ∑_j (h_j² ‖f + div(A ∇u_h)‖²_{K_j} + h_j ‖[A ∇u_h · ν]‖²_{∂K_j})`,
where `j` runs over the cells touching `K_i` and the jump is zero on the boundary. The constant
depends on the dimension, `l` and `σ` only, and not on the coefficients. -/
theorem exists_mem_rtFamilies_setIntegral_add_sq_le {k l : ℕ} (hk : 1 ≤ k) (hkl : k - 1 ≤ l)
    (σ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {D : Fin M.numCells → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
        {uh : W1p0 volume M.domainOpens 2}
        {q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ},
      (∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i) →
      IsGalerkinSolution A 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) uh →
      (∀ i, W1p.value (uh : W1p volume M.domainOpens 2)
        =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin (n + 1)) (q i)) →
      ∃ τ ∈ M.rtFamilies l,
        (∀ i (r : MvPolynomial (Fin (n + 1)) ℝ), r.totalDegree ≤ l →
          ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin (n + 1)) (polyDivergence (τ i)) x *
              polynomialEvalₗ (Fin (n + 1)) r x =
            ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ (Fin (n + 1)) r x) ∧
        ∀ i, ∫ x in (M.cell i).closedInterior, ∑ m, polynomialEvalₗ (Fin (n + 1))
            ((τ i + (D i).map C *ᵥ polyGradient (q i)) m) x ^ 2 ≤
          K * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            ((M.cell j).cellDiam ^ 2 * (∫ x in (M.cell j).closedInterior,
                (f x + polynomialEvalₗ (Fin (n + 1))
                  (polyDivergence ((D j).map C *ᵥ polyGradient (q j))) x) ^ 2) +
              (M.cell j).cellDiam * ∑ a, ∫ x in ((M.cell j).faceOpposite a).closedInterior,
                (M.neighbor j a).elim 0 (fun j' ↦
                  normalComp ((D j).map C *ᵥ polyGradient (q j)) ((M.cell j).facetNormal a) x -
                    normalComp ((D j').map C *ᵥ polyGradient (q j'))
                      ((M.cell j).facetNormal a) x) ^ 2 ∂μHE[n]) := by
  obtain ⟨K, hK, hmain⟩ := exists_raviartThomas_normalComp_sub_eq (d := n + 1) l σ
  refine ⟨K, hK, fun M hσ hM A D f uh q hAD hG huh ↦ ?_⟩
  let F i : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ := (D i).map C *ᵥ polyGradient (q i)
  have hF i m : (F i m).totalDegree ≤ l := (totalDegree_mulVec_polyGradient_le _ _ m).trans
    ((Nat.sub_le_sub_right (totalDegree_le_and_gradient_ae_eq hG.mem huh i).1 1).trans hkl)
  let g := f + M.brokenPolyToLp 2 fun i ↦ polyDivergence (F i)
  have hg i : ⇑g =ᵐ[volume.restrict (M.cell i).closedInterior]
      fun x ↦ f x + polynomialEvalₗ (Fin (n + 1)) (polyDivergence (F i)) x := by
    filter_upwards [M.ae_restrict_domainOpens_iff.1 (Lp.coeFn_add f _) i,
      M.coeFn_brokenPolyToLp 2 (fun i ↦ polyDivergence (F i)) i] with x h₁ h₂
    rw [h₁, Pi.add_apply, h₂]
  have hf i := (Lp.memLp f).mono_measure (M.restrict_closedInterior_le i)
  have hpoly i (r : MvPolynomial (Fin (n + 1)) ℝ) : MemLp (polynomialEvalₗ (Fin (n + 1)) r) 2
      (volume.restrict (M.cell i).closedInterior) := by
    simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (M.cell i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ r 2
  obtain ⟨s, hs, hjump, hdiv, hle⟩ := hmain M hσ hM g (M.normalJumpPoly F)
    (totalDegree_normalJumpPoly_le hF)
    (fun i a j b h x _ ↦ by rw [normalJumpPoly_eq_of_neighborFacet_eq_some F h]) fun v hv hv0 ↦ by
      simp only [polynomialEvalₗ_normalJumpPoly]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        (sum_setIntegral_residual_mul_eq hk hAD hG huh hv hv0)
      exact integral_congr_ae ((hg i).mul .rfl)
  refine ⟨fun i ↦ s i - F i, M.mem_rtFamilies.2 ⟨fun i ↦ sub_mem (hs i)
    (polyFieldsTotalDegreeLE_le_raviartThomas l (mem_polyFieldsTotalDegreeLE.2 (hF i))),
    fun i a j hj x hx ↦ ?_⟩, fun i r hr ↦ ?_, fun i ↦ ?_⟩
  · have h := hjump i a j hj x hx
    rw [polynomialEvalₗ_normalJumpPoly, hj, Option.elim_some] at h
    linarith [normalComp_sub (s i) (F i) ((M.cell i).facetNormal a) x,
      normalComp_sub (s j) (F j) ((M.cell i).facetNormal a) x]
  · have hLp {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} 
        (hu : MemLp u 2 (volume.restrict (M.cell i).closedInterior)) :
        Integrable (fun x ↦ u x * polynomialEvalₗ (Fin (n + 1)) r x)
          (volume.restrict (M.cell i).closedInterior) := hu.integrable_mul (hpoly i r)
    have hmom := hdiv i r hr
    have hgr : ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin (n + 1)) r x =
        ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
          (polyDivergence (F i)) x) * polynomialEvalₗ (Fin (n + 1)) r x :=
      integral_congr_ae ((hg i).mul .rfl)
    simp only [hgr, add_mul] at hmom
    rw [integral_add (hLp (hf i)) (hLp (hpoly i _))] at hmom
    simp only [map_sub, Pi.sub_apply, sub_mul]
    rw [integral_sub (hLp (hpoly i _)) (hLp (hpoly i _)), hmom, add_sub_cancel_right]
  · change ∫ x in _, ∑ m, polynomialEvalₗ (Fin (n + 1)) ((s i - F i + F i) m) x ^ 2 ≤ _
    rw [sub_add_cancel]
    refine (hle i).trans_eq (congrArg (K * ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
    simp only [polynomialEvalₗ_normalJumpPoly]
    congr 2
    exact integral_congr_ae ((hg j).pow_const 2)

open scoped Classical in
/-- **Local flux equilibration for the Poisson problem.** Let `u_h` be the finite element solution
of degree `k ≥ 1` of `-Δu = f` with zero boundary values, on a mesh with connected stars whose cells
satisfy `h_K ≤ σ ρ_K`, let `u_h` be the polynomial `q i` on the cell `i`, and let `k - 1 ≤ l`. Then
there is a Raviart–Thomas field `τ` of degree `l` on the mesh, conforming in `H(div)`, whose
divergence has the same moments of degree at most `l` as `f` on every cell, and with
`‖τ + ∇u_h‖²_{K_i} ≤ C ∑_j (h_j² ‖f + Δu_h‖²_{K_j} + h_j ‖[∇u_h · ν]‖²_{∂K_j})`, where `j` runs over
the cells touching `K_i` and the jump is zero on the boundary. -/
theorem exists_mem_rtFamilies_setIntegral_norm_add_gradient_sq_le {k l : ℕ} (hk : 1 ≤ k)
    (hkl : k - 1 ≤ l) (σ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
        {uh : W1p0 volume M.domainOpens 2}
        {q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ},
      IsGalerkinSolution (fun _ ↦ 1) 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) uh →
      (∀ i, W1p.value (uh : W1p volume M.domainOpens 2)
        =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin (n + 1)) (q i)) →
      ∃ τ ∈ M.rtFamilies l,
        (∀ i (r : MvPolynomial (Fin (n + 1)) ℝ), r.totalDegree ≤ l →
          ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin (n + 1)) (polyDivergence (τ i)) x *
              polynomialEvalₗ (Fin (n + 1)) r x =
            ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ (Fin (n + 1)) r x) ∧
        ∀ i, ∫ x in (M.cell i).closedInterior,
            ‖WithLp.toLp 2 (fun m ↦ polynomialEvalₗ (Fin (n + 1)) (τ i m) x) +
              W1p.gradient (uh : W1p volume M.domainOpens 2) x‖ ^ 2 ≤
          K * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            ((M.cell j).cellDiam ^ 2 * (∫ x in (M.cell j).closedInterior,
                (f x + polynomialEvalₗ (Fin (n + 1))
                  (polyDivergence (polyGradient (q j))) x) ^ 2) +
              (M.cell j).cellDiam * ∑ a, ∫ x in ((M.cell j).faceOpposite a).closedInterior,
                (M.neighbor j a).elim 0 (fun j' ↦
                  normalComp (polyGradient (q j)) ((M.cell j).facetNormal a) x -
                    normalComp (polyGradient (q j')) ((M.cell j).facetNormal a) x) ^ 2
                  ∂μHE[n]) := by
  obtain ⟨K, hK, hmain⟩ := exists_mem_rtFamilies_setIntegral_add_sq_le (n := n) hk hkl σ
  refine ⟨K, hK, fun M hσ hM f uh q hG huh ↦ ?_⟩
  obtain ⟨τ, hτ, hdiv, hle⟩ := hmain M hσ hM (D := fun _ ↦ 1) (fun _ _ _ ↦ rfl) hG huh
  simp only [Matrix.map_one _ C.map_zero C.map_one, Matrix.one_mulVec] at hle
  refine ⟨τ, hτ, hdiv, fun i ↦ (hle i).trans_eq' (integral_congr_ae ?_)⟩
  filter_upwards [(totalDegree_le_and_gradient_ae_eq hG.mem huh i).2] with x hx
  rw [hx, (q i).gradient_polynomialEvalₗ, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [polyGradient_apply, Pi.single_apply]

end TauCeti.SimplicialMesh
