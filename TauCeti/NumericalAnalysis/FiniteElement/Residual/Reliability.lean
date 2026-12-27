/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Divergence
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.FacetTrace
import TauCeti.NumericalAnalysis.FiniteElement.Residual.Representation
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Reliability of the residual error estimator

Let `M` be a conforming simplicial mesh of `ℝⁿ⁺¹` with open mesh domain `Ω`, connected stars and
cells satisfying `h_K ≤ σ ρ_K`. Let `u ∈ H¹₀(Ω)` be the weak solution of `-div(A ∇u) = f` for a
coefficient matrix field `A` equal to the constant matrix `D_i` on the open cell `K_i`, and let
`u_h` be a function that is the polynomial `q_i` on each cell `K_i`. The residual error indicators
are

`η_i² = |K_i|^(2/d) ∫_{K_i} (f + div(D_i ∇q_i))² + |K_i|^(1/d) ∑_a ∫_{F_{i,a}} [D ∇q]_{i,a}²`,

`d = n + 1`, where `F_{i,a}` is the facet of `K_i` opposite its vertex `a` and `[D ∇q]_{i,a}` is
the jump of the normal flux across it, zero on a boundary facet. They are computable from `f`, `A`
and `u_h`. This file proves:

* `TauCeti.SimplicialMesh.exists_sq_energyFormH1_sub_le_mul_sum`: every `v ∈ H¹₀(Ω)` has an
  approximation `v_h` in the Lagrange space of degree `k ≥ 1` with zero boundary values such that
  `a(u - u_h, v - v_h)² ≤ C (∑_i η_i²) ‖∇v‖²`. Neither ellipticity nor a discrete equation for
  `u_h` is assumed;
* `TauCeti.SimplicialMesh.exists_norm_gradient_sub_sq_le_div_mul_sum`: **reliability**. If `A` is
  uniformly elliptic with lower constant `λ` and `u_h` is the Galerkin solution in the Lagrange
  space, then `‖∇(u - u_h)‖² ≤ C / λ² ∑_i η_i²`.

The constants depend only on the dimension, on `k` and on `σ`. In particular the estimator bounds
the error with no regularity assumption on `u` beyond `u ∈ H¹₀(Ω)`.

## Proof

The approximation `v_h` is the Scott–Zhang interpolant of `v`. In the residual representation of
`a(u - u_h, v - v_h)` the cell and facet residuals are paired with `v - v_h`, whose `L²` norms on a
cell and on its facets are at most `C h_K` and `C h_K^(1/2)` times the norms of `∇v` on the patch of
the cell. The Cauchy–Schwarz inequality and the bounded overlap of the patches give the estimate.
Reliability is the case `v = u - u_h`, in which Galerkin orthogonality removes `v_h`.

## References

* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, Theorem 1.5, pp. 15–16.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Theorem 34.12 and Corollary 34.14, pp. 146–148.
-/

public section

noncomputable section

open MeasureTheory Module Set MvPolynomial
open scoped ENNReal RealInnerProductSpace Gradient Matrix
open TauCeti.PDE

namespace TauCeti.SimplicialMesh

variable {n k : ℕ}

/-- The diameter of a shape-regular cell of dimension `d = n + 1` is at most a multiple of
`|K| ^ (1 / d)`. -/
private theorem exists_cellDiam_le_mul_rpow_volume (n : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (n + 1))) (n + 1),
      K.cellDiam ≤ σ * K.cellInball →
        K.cellDiam ≤ C * volume.real K.closedInterior ^ ((n + 1 : ℕ) : ℝ)⁻¹ := by
  obtain ⟨m, hm, hV⟩ : ∃ m : ℝ, 0 < m ∧ m = volume.real (fullSimplex (n + 1)) :=
    ⟨_, ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
      (nonempty_interior_fullSimplex (n + 1))).ne'
      (isCompact_fullSimplex (n + 1)).measure_lt_top.ne, rfl⟩
  set c := 4 * Metric.diam (fullSimplex (n + 1)) * σ
  refine ⟨max 1 ((c ^ (n + 1) / m) ^ ((n + 1 : ℕ) : ℝ)⁻¹), le_max_left _ _, fun K hK ↦ ?_⟩
  have hc : 0 < c := mul_pos (mul_pos four_pos (diam_fullSimplex_pos (n + 1)))
    (K.pos_of_cellDiam_le_mul_cellInball hK)
  have hvol := K.setIntegral_closedInterior_eq fun _ ↦ (1 : ℝ)
  simp only [setIntegral_const, smul_eq_mul, mul_one, ← hV] at hvol
  have hpow : K.cellDiam ^ (n + 1) ≤ c ^ (n + 1) / m * volume.real K.closedInterior := by
    rw [hvol, div_mul_eq_mul_div, mul_comm _ m, mul_left_comm, mul_div_cancel_left₀ _ hm.ne']
    exact K.cellDiam_pow_le_mul_abs_det_cellJacobian hK
  calc K.cellDiam = (K.cellDiam ^ (n + 1)) ^ ((n + 1 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast K.cellDiam_nonneg n.succ_ne_zero).symm
    _ ≤ (c ^ (n + 1) / m * volume.real K.closedInterior) ^ ((n + 1 : ℕ) : ℝ)⁻¹ := by
        gcongr
        exact pow_nonneg K.cellDiam_nonneg (n + 1)
    _ = (c ^ (n + 1) / m) ^ ((n + 1 : ℕ) : ℝ)⁻¹ *
          volume.real K.closedInterior ^ ((n + 1 : ℕ) : ℝ)⁻¹ :=
        Real.mul_rpow (by positivity) measureReal_nonneg
    _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The Cauchy–Schwarz inequality for the contribution of one cell to the residual: if `v` and the
`t a` have squared `L²` norms at most `B s² G` and `B s G`, the pairing of `(r, -j / 2)` with
`(v, t)` is controlled by the weighted norm of `(r, j)`. -/
private theorem sq_integral_sub_half_sum_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}
    {ν : Fin m → Measure X} {r v : X → ℝ} {j t : Fin m → X → ℝ} {s B G : ℝ}
    (hr : MemLp r 2 μ) (hv : MemLp v 2 μ) (hj : ∀ a, MemLp (j a) 2 (ν a))
    (ht : ∀ a, MemLp (t a) 2 (ν a)) (hvB : ∫ x, v x ^ 2 ∂μ ≤ B * s ^ 2 * G)
    (htB : ∀ a, ∫ x, t a x ^ 2 ∂(ν a) ≤ B * s * G) :
    (∫ x, r x * v x ∂μ - 1 / 2 * ∑ a, ∫ x, j a x * t a x ∂(ν a)) ^ 2 ≤
      (s ^ 2 * ∫ x, r x ^ 2 ∂μ + s * ∑ a, ∫ x, j a x ^ 2 ∂(ν a)) * ((m + 2) * B * G) := by
  set P := ∫ x, r x * v x ∂μ
  set Q := fun a ↦ ∫ x, j a x * t a x ∂(ν a)
  have hP : P ^ 2 ≤ (∫ x, r x ^ 2 ∂μ) * (B * s ^ 2 * G) :=
    (sq_integral_mul_le_integral_sq_mul_integral_sq hr hv).trans
      (mul_le_mul_of_nonneg_left hvB (integral_nonneg fun _ ↦ sq_nonneg _))
  have hQ : ∑ a, Q a ^ 2 ≤ (∑ a, ∫ x, j a x ^ 2 ∂(ν a)) * (B * s * G) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ ↦
      (sq_integral_mul_le_integral_sq_mul_integral_sq (hj a) (ht a)).trans
        (mul_le_mul_of_nonneg_left (htB a) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hS : (∑ a, Q a) ^ 2 ≤ m * ∑ a, Q a ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := Q)
  have hQ₀ : 0 ≤ ∑ a, Q a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  calc (P - 1 / 2 * ∑ a, Q a) ^ 2 ≤ (m + 2) * (P ^ 2 + ∑ a, Q a ^ 2) := by
        nlinarith [sq_nonneg (P + 1 / 2 * ∑ a, Q a), mul_nonneg hm (sq_nonneg P),
          mul_nonneg hm hQ₀]
    _ ≤ (m + 2) * ((∫ x, r x ^ 2 ∂μ) * (B * s ^ 2 * G) +
          (∑ a, ∫ x, j a x ^ 2 ∂(ν a)) * (B * s * G)) := by gcongr
    _ = _ := by ring

/-- The integral of `w²` over a closed cell is the squared `L²` norm of the restriction of `w`. -/
private theorem setIntegral_value_sq_eq_norm_sq (M : SimplicialMesh (n + 1))
    (w : W1p volume M.domainOpens 2) (i : Fin M.numCells) :
    ∫ x in (M.cell i).closedInterior, W1p.value w x ^ 2 =
      ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) w)‖ ^ 2 := by
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← Affine.Simplex.coe_cellOpen, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) w] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

open scoped Classical in
/-- Every `v ∈ H¹₀` has a Lagrange approximation `v_h ∈ H¹₀` such that the squared `L²` norms of
`v - v_h` on a cell `K` and on its facets are at most `C |K| ^ (2 / d) G²` and `C |K| ^ (1 / d) G²`,
where `G` is the sum of the norms of `∇v` on the cells meeting `K`. -/
private theorem exists_mem_lagrangeSubmoduleW1p0_integral_sq_le (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ v : W1p0 volume M.domainOpens 2, ∃ vh ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        ∀ i : Fin M.numCells,
        let s := volume.real (M.cell i).closedInterior ^ ((n + 1 : ℕ) : ℝ)⁻¹
        let G := ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
          ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j)
            (v : W1p volume M.domainOpens 2))‖
        ∫ x in (M.cell i).closedInterior,
            W1p.value ((v - vh : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2) x ^ 2 ≤
              C * s ^ 2 * G ^ 2 ∧
          ∀ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
            (M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a
              (W1p.restrictL (M.cellOpen_le_domainOpens i)
                ((v - vh : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2)) x ^ 2
              ∂μHE[n] ≤ C * s * G ^ 2 := by
  obtain ⟨C, -, happrox⟩ := exists_norm_value_sub_le_and_norm_facetTrace_sub_le
    (n := n) (p := 2) ENNReal.ofNat_ne_top hk σ
  obtain ⟨c, hc, hsize⟩ := exists_cellDiam_le_mul_rpow_volume n σ
  refine ⟨C ^ 2 * c ^ 2, by positivity, fun M hσ hM v ↦ ?_⟩
  obtain ⟨I, L, hL, hIL, -, -, hzero⟩ :=
    M.exists_scottZhangProjection (p := 2) hk ENNReal.ofNat_ne_top
  refine ⟨⟨I v, (hzero v v.property).2⟩, M.mem_lagrangeSubmoduleW1p0_iff.2 (I v).property,
    fun i ↦ ?_⟩
  intro s G
  obtain ⟨hval, htr⟩ := happrox M hσ hM L hL v _ (hIL v) i
  simp only [LinearEquiv.apply_symm_apply] at hval htr
  set h := (M.cell i).cellDiam
  have hh : 0 < h := (M.cell i).cellDiam_pos
  have hs : h ≤ c * s := hsize (M.cell i) (hσ i)
  have hs₀ : 0 ≤ s := Real.rpow_nonneg measureReal_nonneg _
  rw [Submodule.coe_sub]
  constructor
  · rw [M.setIntegral_value_sq_eq_norm_sq]
    calc _ ≤ (C * h * G) ^ 2 := by gcongr
      _ = C ^ 2 * h ^ 2 * G ^ 2 := by ring
      _ ≤ C ^ 2 * (c * s) ^ 2 * G ^ 2 := by gcongr
      _ = _ := by ring
  · intro a
    have hnorm := Lp.integral_norm_sq_eq_norm_sq
      ((M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a
        (W1p.restrictL (M.cellOpen_le_domainOpens i)
          ((v : W1p volume M.domainOpens 2) - (I v : W1p volume M.domainOpens 2))))
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    have hhalf : (h ^ (1 - (1 / (2 : ℝ≥0∞)).toReal)) ^ 2 = h := by
      rw [← Real.rpow_mul_natCast hh.le]
      norm_num
    calc _ ≤ (C * h ^ (1 - (1 / (2 : ℝ≥0∞)).toReal) * G) ^ 2 :=
          hnorm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (htr a) 2)
      _ = C ^ 2 * h * G ^ 2 := by rw [mul_pow, mul_pow, hhalf]
      _ ≤ C ^ 2 * (c ^ 2 * s) * G ^ 2 := by
          gcongr
          exact hs.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hc two_ne_zero) hs₀)
      _ = _ := by ring

/-- The jump of the normal flux of a piecewise polynomial is square integrable on a facet. -/
private theorem memLp_elim_neighbor_inner (M : SimplicialMesh (n + 1))
    (D : Fin M.numCells → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ) (i : Fin M.numCells) (a : Fin (n + 2)) :
    MemLp (fun x ↦ (M.neighbor i a).elim 0 (fun j ↦
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) x) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin (n + 1)) (q j)) x),
        (M.cell i).facetNormal a⟫)) 2
      (μHE[n].restrict ((M.cell i).faceOpposite a).closedInterior) := by
  refine ((M.cell i).faceOpposite a).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
    (Continuous.continuousOn ?_) 2
  have hflux (j : Fin M.numCells) : Continuous fun x ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin (n + 1)) (q j)) x) := by
    rw [toEuclideanCLM_gradient_polynomialEvalₗ]
    exact (contDiff_piLp' 2 (n := 0) fun l ↦
      (((D j).map MvPolynomial.C *ᵥ polyGradient (q j)) l).contDiff_polynomialEvalₗ).continuous
  cases M.neighbor i a with
  | none => exact continuous_const
  | some j => exact ((hflux i).sub (hflux j)).inner continuous_const

/-- The residual paired with `w ∈ H¹₀`, when the squared `L²` norms of `w` on each cell `i` and on
its facets are at most `B s_i² g_i` and `B s_i g_i`. -/
private theorem sq_energyFormH1_sub_le_sum_mul_sum (M : SimplicialMesh (n + 1))
    {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D : Fin M.numCells → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hAD : ∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i)
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u : W1p0 volume M.domainOpens 2} {uh : W1p volume M.domainOpens 2}
    {q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ} (hu : IsWeakSolutionDirichlet A 0 0 f u)
    (huh : ∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin (n + 1)) (q i))
    (w : W1p0 volume M.domainOpens 2) {B : ℝ} (hB : 0 ≤ B) {s g : Fin M.numCells → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hg : ∀ i, 0 ≤ g i)
    (hw : ∀ i, ∫ x in (M.cell i).closedInterior,
      W1p.value (w : W1p volume M.domainOpens 2) x ^ 2 ≤ B * s i ^ 2 * g i)
    (hwF : ∀ i a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
      (M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top a
        (W1p.restrictL (M.cellOpen_le_domainOpens i) (w : W1p volume M.domainOpens 2)) x ^ 2
        ∂μHE[n] ≤ B * s i * g i) :
    energyFormH1 A 0 0 ((u : W1p volume M.domainOpens 2) - uh) w ^ 2 ≤
      (∑ i, (s i ^ 2 *
          (∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
            (polyDivergence ((D i).map MvPolynomial.C *ᵥ polyGradient (q i))) x) ^ 2) +
        s i * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          (M.neighbor i a).elim 0 (fun j ↦
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) x) -
              Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin (n + 1)) (q j)) x),
              (M.cell i).facetNormal a⟫) ^ 2 ∂μHE[n])) *
        ∑ i, (((n + 2 : ℕ) : ℝ) + 2) * B * g i := by
  have hcell (i : Fin M.numCells) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      (hg : MemLp g 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
      MemLp g 2 (volume.restrict (M.cell i).closedInterior) :=
    hg.mono_measure (Measure.restrict_mono
      (M.closedInterior_subset_domain i) le_rfl |>.trans_eq M.restrict_domainOpens.symm)
  have hdiv (i : Fin M.numCells) : MemLp (polynomialEvalₗ (Fin (n + 1))
      (polyDivergence ((D i).map MvPolynomial.C *ᵥ polyGradient (q i)))) 2
      (volume.restrict (M.cell i).closedInterior) :=
    ((polyDivergence ((D i).map MvPolynomial.C *ᵥ polyGradient (q i))).contDiff_polynomialEvalₗ
      (n := 0)).continuous.continuousOn.memLp_restrict_of_subset_isCompact
        (M.cell i).isCompact_closedInterior (M.cell i).isClosed_closedInterior.measurableSet
        subset_rfl _
  rw [M.energyFormH1_sub_eq_sum_sub_of_ae_eq_polynomialEvalₗ hAD hu huh w, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (fun i _ ↦ ?_)
    (fun i _ ↦ mul_nonneg (by positivity) (hg i)) fun i _ ↦
      sq_integral_sub_half_sum_le ((hcell i (Lp.memLp f)).add (hdiv i)) (hcell i (Lp.memLp _))
        (M.memLp_elim_neighbor_inner D q i) (fun a ↦ Lp.memLp _) (hw i) (hwF i)
  exact add_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (hs i) (Finset.sum_nonneg fun a _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

/-- **The residual bound.** Let `0 < k` and `σ` be given. There is `C ≥ 0` such that on every mesh
with open mesh domain `Ω`, connected stars and cells satisfying `h ≤ σ ρ` the following holds. Let
the coefficient field `A` be the constant matrix `D i` on each open cell `i`, let `u ∈ H¹₀(Ω)` be a
weak solution of `-div(A ∇u) = f`, and let `u_h ∈ H¹(Ω)` be the polynomial `q i` on each closed
cell. Then every `v ∈ H¹₀(Ω)` has an approximation `v_h ∈ H¹₀(Ω)` in the Lagrange space of degree
`k` with `a(u - u_h, v - v_h)² ≤ C (∑_i η_i²) ‖∇v‖²`, where, with `d = n + 1`,

`η_i² = |K_i|^(2/d) ∫_{K_i} (f + div(D_i ∇q_i))² + |K_i|^(1/d) ∑_a ∫_{F_{i,a}} [D ∇q]_{i,a}²`

and `[D ∇q]_{i,a} = ⟪D_i ∇q_i - D_j ∇q_j, ν_{i,a}⟫` is the jump of the normal flux across the facet
`F_{i,a}` of the cell `i` opposite `a`, with `j` the cell across, and is `0` on a boundary facet. -/
theorem exists_sq_energyFormH1_sub_le_mul_sum (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {D : Fin M.numCells → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      (∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i) →
      ∀ {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
        {u : W1p0 volume M.domainOpens 2} {uh : W1p volume M.domainOpens 2}
        {q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ},
      IsWeakSolutionDirichlet A 0 0 f u →
      (∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
        polynomialEvalₗ (Fin (n + 1)) (q i)) →
      ∀ v : W1p0 volume M.domainOpens 2, ∃ vh ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        energyFormH1 A 0 0 ((u : W1p volume M.domainOpens 2) - uh)
            ((v - vh : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2) ^ 2 ≤
          C * (∑ i, ((volume.real (M.cell i).closedInterior ^ ((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
              (∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
                (polyDivergence ((D i).map MvPolynomial.C *ᵥ polyGradient (q i))) x) ^ 2) +
            volume.real (M.cell i).closedInterior ^ ((n + 1 : ℕ) : ℝ)⁻¹ *
              ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
                (M.neighbor i a).elim 0 (fun j ↦
                  ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)
                      (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) x) -
                    Matrix.toEuclideanCLM (𝕜 := ℝ) (D j)
                      (∇ (polynomialEvalₗ (Fin (n + 1)) (q j)) x),
                    (M.cell i).facetNormal a⟫) ^ 2 ∂μHE[n])) *
            ‖W1p.gradient (v : W1p volume M.domainOpens 2)‖ ^ 2 := by
  classical
  obtain ⟨C, hC, happrox⟩ := exists_mem_lagrangeSubmoduleW1p0_integral_sq_le (n := n) hk σ
  set N : ℝ := (((n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊ : ℕ) : ℝ)
  refine ⟨(((n + 2 : ℕ) : ℝ) + 2) * C * (N * N), by positivity,
    fun M hσ hM A D hAD f u uh q hu huh v ↦ ?_⟩
  obtain ⟨vh, hvh, hloc⟩ := happrox M hσ hM v
  refine ⟨vh, hvh, ?_⟩
  set y := fun j ↦ ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j)
    (v : W1p volume M.domainOpens 2))‖
  set G := fun i ↦ ∑ j with
    ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty, y j
  -- The patches overlap boundedly.
  have hG : ∑ i, G i ^ 2 ≤ N * N * ‖W1p.gradient (v : W1p volume M.domainOpens 2)‖ ^ 2 := by
    have h := M.sum_rpow_le_of_le_sum_inter_nonempty hσ (C := 1) (x := G) (y := y) (r := 2)
      (fun i ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (fun j ↦ norm_nonneg _) one_le_two
      fun i ↦ (one_mul _).ge
    simp only [Real.rpow_two, one_pow, one_mul, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one] at h
    exact h.trans_eq (by rw [M.norm_gradient_sq_eq_sum])
  refine (M.sq_energyFormH1_sub_le_sum_mul_sum hAD hu huh (v - vh) hC
    (fun i ↦ Real.rpow_nonneg measureReal_nonneg _) (fun i ↦ sq_nonneg (G i))
    (fun i ↦ (hloc i).1) fun i ↦ (hloc i).2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (by positivity))
    (by positivity)).trans_eq ?_
  ring

/-- **Reliability of the residual error estimator.** Let `0 < k` and `σ` be given. There is `C ≥ 0`
such that on every mesh with open mesh domain `Ω`, connected stars and cells satisfying `h ≤ σ ρ`
the following holds. Let the coefficient field `A` be uniformly elliptic on `Ω` with lower constant
`λ` and equal to the constant matrix `D i` on each open cell `i`, let `u ∈ H¹₀(Ω)` be the weak
solution of `-div(A ∇u) = f`, and let `u_h` be its Galerkin approximation in the Lagrange space of
degree `k` with zero boundary values, equal to the polynomial `q i` on each closed cell. Then
`‖∇(u - u_h)‖² ≤ C / λ² ∑_i η_i²`, where, with `d = n + 1`,

`η_i² = |K_i|^(2/d) ∫_{K_i} (f + div(D_i ∇q_i))² + |K_i|^(1/d) ∑_a ∫_{F_{i,a}} [D ∇q]_{i,a}²`

and `[D ∇q]_{i,a} = ⟪D_i ∇q_i - D_j ∇q_j, ν_{i,a}⟫` is the jump of the normal flux across the facet
`F_{i,a}` of the cell `i` opposite `a`, with `j` the cell across, and is `0` on a boundary facet.
The constant `C` depends only on `n`, `k` and `σ`, not on the coefficients. -/
theorem exists_norm_gradient_sub_sq_le_div_mul_sum (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {D : Fin M.numCells → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ},
      UniformlyEllipticOn (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))) A lam Lam →
      (∀ i, ∀ x ∈ (M.cell i).cellOpen, A x = D i) →
      ∀ {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
        {u uh : W1p0 volume M.domainOpens 2} {q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ},
      IsWeakSolutionDirichlet A 0 0 f u →
      IsGalerkinSolution A 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) uh →
      (∀ i, W1p.value (uh : W1p volume M.domainOpens 2) =ᵐ[
        volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin (n + 1)) (q i)) →
      ‖W1p.gradient ((u : W1p volume M.domainOpens 2) - (uh : W1p volume M.domainOpens 2))‖ ^ 2 ≤
        C / lam ^ 2 *
          ∑ i, ((volume.real (M.cell i).closedInterior ^ ((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
              (∫ x in (M.cell i).closedInterior, (f x + polynomialEvalₗ (Fin (n + 1))
                (polyDivergence ((D i).map MvPolynomial.C *ᵥ polyGradient (q i))) x) ^ 2) +
            volume.real (M.cell i).closedInterior ^ ((n + 1 : ℕ) : ℝ)⁻¹ *
              ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
                (M.neighbor i a).elim 0 (fun j ↦
                  ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)
                      (∇ (polynomialEvalₗ (Fin (n + 1)) (q i)) x) -
                    Matrix.toEuclideanCLM (𝕜 := ℝ) (D j)
                      (∇ (polynomialEvalₗ (Fin (n + 1)) (q j)) x),
                    (M.cell i).facetNormal a⟫) ^ 2 ∂μHE[n]) := by
  obtain ⟨C, hC, hres⟩ := exists_sq_energyFormH1_sub_le_mul_sum (n := n) hk σ
  refine ⟨C, hC, fun M hσ hM A D lam Lam hA hAD f u uh q hu huh hq ↦ ?_⟩
  obtain ⟨vh, hvh, h⟩ := hres M hσ hM hAD hu hq (u - uh)
  have hAm := M.aestronglyMeasurable_of_forall_mem_cellOpen_eq hAD
  have hcoeff : MemLp (fun x ↦ energyIntegrand (A x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    hA.memLp_energyIntegrand_zero_zero hAm
  -- By Galerkin orthogonality the energy of the error is its residual at `u - u_h - v_h`.
  rw [Submodule.coe_sub, energyFormH1_sub_right hcoeff,
    huh.energyFormH1_sub_eq_zero hcoeff hu hvh, sub_zero, Submodule.coe_sub] at h
  have hell := hA.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) hAm
    aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    ((u : W1p volume M.domainOpens 2) - (uh : W1p volume M.domainOpens 2))
  set e := ‖W1p.gradient ((u : W1p volume M.domainOpens 2) - (uh : W1p volume M.domainOpens 2))‖
  have hlam := hA.pos
  obtain he | he := (sq_nonneg e).eq_or_lt'
  · rw [he]
    positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ he
  calc e ^ 2 * lam ^ 2 * e ^ 2 = (lam * e ^ 2) ^ 2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hell 2).trans h

end TauCeti.SimplicialMesh
