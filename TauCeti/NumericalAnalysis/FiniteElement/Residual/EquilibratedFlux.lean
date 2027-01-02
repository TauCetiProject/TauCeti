/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Space
public import TauCeti.NumericalAnalysis.FiniteElement.Residual.Estimator
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import Mathlib.Algebra.MvPolynomial.CommRing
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

`‖τ + A ∇u_h‖²_K ≤ C ∑_{K'} (s_{K'}² ‖f + div(A ∇u_h)‖²_{K'} + s_{K'} ‖[A ∇u_h · ν]‖²_{∂K'})`,

where `s_K = |K|^(1/d)` is the size of a cell. The summands are the squared residual indicators
`TauCeti.SimplicialMesh.residualIndicatorSq`.

For the Poisson problem the flux `τ` can be used in the guaranteed error bound
`TauCeti.SimplicialMesh.norm_gradient_sub_le_of_cellMeans`. The right-hand side above is a local sum
of residual indicators, so that their local efficiency
(`TauCeti.SimplicialMesh.exists_residual_efficiency`) makes this guaranteed bound locally efficient
in dimension at least two.

The coefficient field `A` is constant on every cell. By the Galerkin equation the residuals of the
cells and the facets balance for continuous piecewise affine test functions with zero boundary
values. This is all that is needed to apply
`TauCeti.SimplicialMesh.exists_raviartThomas_normalComp_sub_eq`.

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

variable {d : ℕ} [NeZero d] {M : SimplicialMesh d}
  {D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ} {q : Fin M.numCells → MvPolynomial (Fin d) ℝ}

/-- **The Galerkin equation for piecewise affine test functions** with zero boundary values, after
integration by parts on the cells: the residuals of the cells and of the facets balance. -/
private theorem sum_setIntegral_residual_mul_eq {k : ℕ} (hk : 1 ≤ k)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i)
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {uh : W1p0 volume M.domainOpens 2}
    (hG : IsGalerkinSolution A 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) uh)
    (huh : ∀ i, W1p.value (uh : W1p volume M.domainOpens 2)
      =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (q i))
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ M.lagrangeSpace 1)
    (hv0 : EqOn v 0 (frontier M.domain)) :
    ∑ i, ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin d)
        (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) * v x =
      1 / 2 * ∑ i, ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x * v x ∂μHE[d - 1] := by
  obtain ⟨w, hw, -⟩ := M.exists_W1p0_of_mem_lagrangeSpace (p := 2) (by norm_num) hv hv0
  have h := M.dirichletForcing_sub_energyFormH1_eq_sum_sub_of_continuousOn hAD (f := f) huh
    (M.continuousOn_of_mem_lagrangeSpace 1 hv) hw
  rw [hG.energyFormH1_eq w (M.mem_lagrangeSubmoduleW1p0_iff.2
    (M.mem_lagrangeSubmoduleW1p_iff.2 ⟨v, M.lagrangeSpace_mono hk hv, hw⟩)), sub_self] at h
  exact sub_eq_zero.1 h.symm

/-- The residuals of a cell, scaled with its diameter, are bounded by its residual indicator, which
is scaled with its size. -/
private theorem cellDiam_sq_mul_add_le_residualIndicatorSq {S : ℝ} (hS : 0 ≤ S)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {i : Fin M.numCells}
    (hi : (M.cell i).cellDiam ≤ S * (M.cell i).cellSize) :
    (M.cell i).cellDiam ^ 2 * (∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin d)
        (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) ^ 2) +
      (M.cell i).cellDiam * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x ^ 2 ∂μHE[d - 1] ≤
      (S ^ 2 + S) * M.residualIndicatorSq D q f i := by
  have hs := (M.cell i).cellSize_nonneg
  have hh := (M.cell i).cellDiam_nonneg
  rw [residualIndicatorSq_def]
  set X := ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin d)
    (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x) ^ 2
  set Y := ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
    polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x ^ 2 ∂μHE[d - 1]
  have _hX : 0 ≤ X := integral_nonneg fun _ ↦ sq_nonneg _
  have _hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  calc _ ≤ (S * (M.cell i).cellSize) ^ 2 * X + S * (M.cell i).cellSize * Y := by gcongr
    _ ≤ (S * (M.cell i).cellSize) ^ 2 * X + S * (M.cell i).cellSize * Y +
        (S * ((M.cell i).cellSize ^ 2 * X) + S ^ 2 * ((M.cell i).cellSize * Y)) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- If the normal components of fields `s i ∈ RT_l` jump like the flux `A ∇u_h` across the interior
facets, then `s - A ∇u_h` is conforming in `H(div)`. -/
private theorem sub_flux_mem_rtFamilies {l : ℕ} (hq : ∀ i, (q i).totalDegree ≤ l + 1)
    {s : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ}
    (hs : ∀ i, s i ∈ raviartThomas (Fin d) ℝ l)
    (hjump : ∀ i a j, M.neighbor i a = some j → ∀ x ∈ ((M.cell i).faceOpposite a).closedInterior,
      normalComp (s i) ((M.cell i).facetNormal a) x -
        normalComp (s j) ((M.cell i).facetNormal a) x =
          polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x) :
    (fun i ↦ s i - (D i).map C *ᵥ polyGradient (q i)) ∈ M.rtFamilies l := by
  refine M.mem_rtFamilies.2 ⟨fun i ↦ sub_mem (hs i) (polyFieldsTotalDegreeLE_le_raviartThomas l
    ((D i).mulVec_polyGradient_mem_polyFieldsTotalDegreeLE (hq i))), fun i a j hj x hx ↦ ?_⟩
  have h := hjump i a j hj x hx
  have hJ : polynomialEvalₗ (Fin d) (M.normalFluxJump D q i a) x =
      normalComp ((D i).map C *ᵥ polyGradient (q i)) ((M.cell i).facetNormal a) x -
        normalComp ((D j).map C *ᵥ polyGradient (q j)) ((M.cell i).facetNormal a) x := by
    rw [normalFluxJump_eq_of_neighbor_eq_some D q hj]
    simp [normalComp_def, polynomialEvalₗ_apply, mul_sub]
  rw [hJ] at h
  simp only [normalComp_sub]
  linarith

open scoped Classical in
/-- **Local flux equilibration, in terms of the residuals.** Let `u_h` be the finite element
solution of degree `k ≥ 1` of `-div(A ∇u) = f` with zero boundary values, on a mesh with connected
stars whose cells satisfy `h_K ≤ σ ρ_K`, where `A` is equal to a constant matrix `D i` on each open
cell. Let `u_h` be the polynomial `q i` on the cell `i`, and let `k - 1 ≤ l`. Then there is a
Raviart–Thomas field `τ` of degree `l` on the mesh, conforming in `H(div)`, whose divergence has the
same moments of degree at most `l` as `f` on every cell, and with
`‖τ + A ∇u_h‖²_{K_i} ≤ C ∑_j η_j²`, where `j` runs over the cells touching `K_i` and `η_j²` is the
squared residual indicator `TauCeti.SimplicialMesh.residualIndicatorSq`. The constant depends on the
dimension, `l` and `σ` only, and neither on `k` nor on the coefficients. -/
theorem exists_mem_rtFamilies_setIntegral_add_sq_le (l : ℕ) (σ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {k : ℕ}, 1 ≤ k → k - 1 ≤ l → ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ}
        {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
        {uh : W1p0 volume M.domainOpens 2}
        {q : Fin M.numCells → MvPolynomial (Fin d) ℝ},
      (∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i) →
      IsGalerkinSolution A 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) uh →
      (∀ i, W1p.value (uh : W1p volume M.domainOpens 2)
        =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (q i)) →
      ∃ τ ∈ M.rtFamilies l,
        (∀ i (r : MvPolynomial (Fin d) ℝ), r.totalDegree ≤ l →
          ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (polyDivergence (τ i)) x *
              polynomialEvalₗ (Fin d) r x =
            ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ (Fin d) r x) ∧
        ∀ i, ∫ x in (M.cell i).closedInterior, ∑ m, polynomialEvalₗ (Fin d)
            ((τ i + (D i).map C *ᵥ polyGradient (q i)) m) x ^ 2 ≤
          K * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            M.residualIndicatorSq D q f j := by
  obtain ⟨K, hK, hmain⟩ := exists_raviartThomas_normalComp_sub_eq (d := d) l σ
  obtain ⟨S, hS, hsize⟩ := Affine.Simplex.exists_cellSize_le_and_cellDiam_le d σ
  refine ⟨K * (S ^ 2 + S), by positivity, fun {k} hk hkl M hσ hM A D f uh q hAD hG huh ↦ ?_⟩
  let F i : Fin d → MvPolynomial (Fin d) ℝ := (D i).map C *ᵥ polyGradient (q i)
  have hq i : (q i).totalDegree ≤ l + 1 := (M.totalDegree_le_of_mem_lagrangeSubmoduleW1p
    (M.mem_lagrangeSubmoduleW1p0_iff.1 hG.mem) (huh i)).trans (by omega)
  let g := f + M.brokenPolyToLp 2 fun i ↦ polyDivergence (F i)
  have hg i : ⇑g =ᵐ[volume.restrict (M.cell i).closedInterior]
      fun x ↦ f x + polynomialEvalₗ (Fin d) (polyDivergence (F i)) x := by
    filter_upwards [M.ae_restrict_domainOpens_iff.1 (Lp.coeFn_add f _) i,
      M.coeFn_brokenPolyToLp 2 (fun i ↦ polyDivergence (F i)) i] with x h₁ h₂
    rw [h₁, Pi.add_apply, h₂]
  have hf i := (Lp.memLp f).mono_measure (M.restrict_closedInterior_le i)
  have hpoly i (r : MvPolynomial (Fin d) ℝ) : MemLp (polynomialEvalₗ (Fin d) r) 2
      (volume.restrict (M.cell i).closedInterior) := by
    simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (M.cell i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ r 2
  obtain ⟨s, hs, hjump, hdiv, hle⟩ := hmain M hσ hM g (M.normalFluxJump D q)
    (M.totalDegree_normalFluxJump_le D q hq)
    (fun i a j b h x _ ↦ by rw [normalFluxJump_eq_of_neighborFacet_eq_some D q h])
    fun v hv hv0 ↦ by
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
        (sum_setIntegral_residual_mul_eq hk hAD hG huh hv hv0)
      exact integral_congr_ae ((hg i).mul .rfl)
  refine ⟨fun i ↦ s i - F i, sub_flux_mem_rtFamilies hq hs hjump, fun i r hr ↦ ?_, fun i ↦ ?_⟩
  · have hLp {u : EuclideanSpace ℝ (Fin d) → ℝ}
        (hu : MemLp u 2 (volume.restrict (M.cell i).closedInterior)) :
        Integrable (fun x ↦ u x * polynomialEvalₗ (Fin d) r x)
          (volume.restrict (M.cell i).closedInterior) := hu.integrable_mul (hpoly i r)
    have hmom := hdiv i r hr
    have hgr : ∫ x in (M.cell i).closedInterior, g x * polynomialEvalₗ (Fin d) r x =
        ∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin d)
          (polyDivergence (F i)) x) * polynomialEvalₗ (Fin d) r x :=
      integral_congr_ae ((hg i).mul .rfl)
    simp only [hgr, add_mul] at hmom
    rw [integral_add (hLp (hf i)) (hLp (hpoly i _))] at hmom
    simp only [map_sub, Pi.sub_apply, sub_mul]
    rw [integral_sub (hLp (hpoly i _)) (hLp (hpoly i _)), hmom, add_sub_cancel_right]
  · simp only [F, sub_add_cancel]
    refine (hle i).trans ?_
    rw [mul_assoc, Finset.mul_sum _ _ (S ^ 2 + S)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hK
    have hsq : ∫ x in (M.cell j).closedInterior, g x ^ 2 = ∫ x in (M.cell j).closedInterior,
        (f x + polynomialEvalₗ (Fin d) (polyDivergence (F j)) x) ^ 2 :=
      integral_congr_ae ((hg j).fun_comp (· ^ 2))
    rw [hsq]
    exact cellDiam_sq_mul_add_le_residualIndicatorSq hS f ((hsize _).2 (hσ j))

open scoped Classical in
/-- **Local flux equilibration for the Poisson problem.** Let `u_h` be the finite element solution
of degree `k ≥ 1` of `-Δu = f` with zero boundary values, on a mesh with connected stars whose cells
satisfy `h_K ≤ σ ρ_K`, let `u_h` be the polynomial `q i` on the cell `i`, and let `k - 1 ≤ l`. Then
there is a Raviart–Thomas field `τ` of degree `l` on the mesh, conforming in `H(div)`, whose
divergence has the same moments of degree at most `l` as `f` on every cell, and with
`‖τ + ∇u_h‖²_{K_i} ≤ C ∑_j η_j²`, where `j` runs over the cells touching `K_i` and `η_j²` is the
squared residual indicator `TauCeti.SimplicialMesh.residualIndicatorSq` for the Laplacian. The
constant depends on the dimension, `l` and `σ` only, and not on `k`. -/
theorem exists_mem_rtFamilies_setIntegral_norm_add_gradient_sq_le (l : ℕ) (σ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {k : ℕ}, 1 ≤ k → k - 1 ≤ l → ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
        {uh : W1p0 volume M.domainOpens 2}
        {q : Fin M.numCells → MvPolynomial (Fin d) ℝ},
      IsGalerkinSolution (fun _ ↦ 1) 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) uh →
      (∀ i, W1p.value (uh : W1p volume M.domainOpens 2)
        =ᵐ[volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (q i)) →
      ∃ τ ∈ M.rtFamilies l,
        (∀ i (r : MvPolynomial (Fin d) ℝ), r.totalDegree ≤ l →
          ∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (polyDivergence (τ i)) x *
              polynomialEvalₗ (Fin d) r x =
            ∫ x in (M.cell i).closedInterior, f x * polynomialEvalₗ (Fin d) r x) ∧
        ∀ i, ∫ x in (M.cell i).closedInterior,
            ‖WithLp.toLp 2 (fun m ↦ polynomialEvalₗ (Fin d) (τ i m) x) +
              W1p.gradient (uh : W1p volume M.domainOpens 2) x‖ ^ 2 ≤
          K * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
            M.residualIndicatorSq (fun _ ↦ 1) q f j := by
  obtain ⟨K, hK, hmain⟩ := exists_mem_rtFamilies_setIntegral_add_sq_le (d := d) l σ
  refine ⟨K, hK, fun {k} hk hkl M hσ hM f uh q hG huh ↦ ?_⟩
  obtain ⟨τ, hτ, hdiv, hle⟩ := hmain hk hkl M hσ hM (D := fun _ ↦ 1) (fun _ _ _ ↦ rfl) hG huh
  simp only [Matrix.map_one _ C.map_zero C.map_one, Matrix.one_mulVec] at hle
  refine ⟨τ, hτ, hdiv, fun i ↦ (hle i).trans_eq' (integral_congr_ae ?_)⟩
  filter_upwards [M.gradient_ae_eq_of_value_ae_eq i
    (q i).contDiff_polynomialEvalₗ.contDiffOn (huh i)] with x hx
  rw [hx, (q i).gradient_polynomialEvalₗ, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [polyGradient_apply, Pi.single_apply]

end TauCeti.SimplicialMesh
