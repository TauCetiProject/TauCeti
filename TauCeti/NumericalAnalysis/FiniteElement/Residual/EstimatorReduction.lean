/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.Divergence
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Refinement
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Reduction of the residual error estimator under refinement

Let `u_h` be a piecewise polynomial on a conforming simplicial mesh `M`, given by a polynomial `q_i`
on every cell `K_i`, and let `D_i` be the constant value on `K_i` of a diffusion coefficient. The
residual a posteriori error estimator for the equation `-div(A ∇u) = f` sums the squared indicators

`η_i(q)² = |K_i|^(2/d) ‖f + div(D_i ∇q_i)‖²_{L²(K_i)}
  + |K_i|^(1/d) ∑_a ‖[D ∇q]_{i,a}‖²_{L²(F_{i,a})}`,

where `F_{i,a}` is the facet of `K_i` opposite its vertex `a` and
`[D ∇q]_{i,a} = ⟪D_i ∇q_i - D_j ∇q_j, ν_{i,a}⟫` is the jump of the normal flux to the cell `K_j`
across it, which is `0` on a boundary facet. An adaptive method marks cells that carry a fixed
fraction of the estimator, refines them, and computes a new discrete function `u_h'` on the refined
mesh `M'`. This file shows that the estimator then decreases by a fixed factor, up to the distance
of the two discrete functions:

* `TauCeti.SimplicialMesh.IsRefinement.sum_residualIndicator_le`: for a fixed discrete function the
  estimator decreases by a fixed fraction of the indicators of the marked cells, whose weights
  `|K_i|^(1/d)` have shrunk;
* `TauCeti.SimplicialMesh.exists_sum_residualIndicator_le_add`: on a fixed shape-regular mesh, the
  estimator is Lipschitz in the discrete function for the broken energy, by an inverse estimate for
  the cell residuals and a discrete trace inequality for the jumps;
* `TauCeti.SimplicialMesh.exists_estimator_reduction`: the two combine to the
  **estimator reduction**
  `∑_j η'_j(u_h')² ≤ ϱ ∑_i η_i(u_h)² + C ‖∇(u_h' - u_h)‖²` with `ϱ < 1`.

The estimator alone need not decrease, because `u_h'` differs from `u_h`. For Galerkin solutions in
nested spaces the energy error drops by exactly the energy of `u_h' - u_h`, so a weighted sum of
energy error and estimator contracts. This is why estimator reduction is a key step in the
convergence of adaptive finite element methods. No Galerkin property is needed here.

The assumption `d ≥ 2` enters the Lipschitz estimate. A jump is measured with the size of one cell
and the energy of its neighbour, and cells sharing a facet have comparable diameters by shape
regularity alone only if the facet has two different vertices.

## References

* J. M. Cascón, C. Kreuzer, R. H. Nochetto and K. G. Siebert, *Quasi-optimal convergence rate for an
  adaptive finite element method*, SIAM J. Numer. Anal. 46 (2008), 2524–2550; Corollary 4.4, p. 16
  of Preprint 009/2007, Institut für Mathematik, Universität Augsburg.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, §34.4.
-/

public section

noncomputable section

open MeasureTheory Set MvPolynomial Affine
open scoped ENNReal RealInnerProductSpace Gradient Matrix

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d]

/-! ### Scaling of the residuals of a polynomial -/

omit [NeZero d] in
/-- A component of the flux `B ∇r` of a polynomial of degree at most `k` is such a polynomial. -/
private theorem inner_flux_mem_polynomialsDegLE {k : ℕ} {r : MvPolynomial (Fin d) ℝ}
    (hr : r.totalDegree ≤ k) (B : Matrix (Fin d) (Fin d) ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x), e⟫) ∈
      polynomialsDegLE (Fin d) k := by
  have hmem := fderiv_apply_mem_polynomialsDegLE
    ((polynomialEvalₗ_mem_polynomialsDegLE_iff (Fin d) k r).2 hr)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).adjoint e)
  refine polynomialsDegLE_mono (ι := Fin d) (Nat.sub_le k 1) ?_
  convert hmem using 2 with x
  rw [← ContinuousLinearMap.adjoint_inner_right, inner_gradient_left]

/-- A component of the flux `B ∇r` of a polynomial is square integrable on every facet. -/
private theorem memLp_inner_flux (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (a : Fin (d + 1))
    (r : MvPolynomial (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) (e : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x), e⟫) 2
      (μHE[d - 1].restrict (K.faceOpposite a).closedInterior) :=
  (K.faceOpposite a).memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE
    (inner_flux_mem_polynomialsDegLE le_rfl B e) 2

omit [NeZero d] in
/-- The squared norm of the gradient of a polynomial is integrable on a cell. -/
private theorem integrableOn_norm_gradient_sq (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (r : MvPolynomial (Fin d) ℝ) :
    IntegrableOn (fun x ↦ ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2) K.closedInterior :=
  (((r.contDiff_polynomialEvalₗ (n := 1)).continuous_gradient one_ne_zero).norm.pow
    2).continuousOn.integrableOn_compact K.isCompact_closedInterior

omit [NeZero d] in
/-- The flux `B ∇r` with `‖B‖ ≤ Λ` is bounded by the gradient in `L²` of a cell. -/
private theorem setIntegral_norm_flux_sq_le (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {B : Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ} (hB : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ≤ Lam)
    (r : MvPolynomial (Fin d) ℝ) :
    ∫ x in K.closedInterior,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x)‖ ^ 2 ≤
      Lam ^ 2 * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2 := by
  refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) B).integral_norm_apply_sq_le
    (integrableOn_norm_gradient_sq K r)).trans ?_
  gcongr

/-- The size `|K|^(1/d)` of a cell is bounded by its diameter. -/
private theorem exists_rpow_volume_le_mul_cellDiam (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      volume.real K.closedInterior ^ (d : ℝ)⁻¹ ≤ C * K.cellDiam := by
  refine ⟨volume.real (fullSimplex d) ^ (d : ℝ)⁻¹ * d, by positivity, fun K ↦ ?_⟩
  have hvol := K.setIntegral_closedInterior_eq fun _ ↦ (1 : ℝ)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hvol
  have hd := K.cellDiam_nonneg
  calc volume.real K.closedInterior ^ (d : ℝ)⁻¹
      ≤ ((d * K.cellDiam) ^ d * volume.real (fullSimplex d)) ^ (d : ℝ)⁻¹ := by
        rw [hvol]
        gcongr
        exact K.abs_det_cellJacobian_le
    _ = _ := by
        rw [Real.mul_rpow (by positivity) measureReal_nonneg,
          Real.pow_rpow_inv_natCast (by positivity) (NeZero.ne d)]
        ring

omit [NeZero d] in
/-- The divergence of a polynomial field is bounded by the derivatives of the components. -/
private theorem sq_polynomialEvalₗ_polyDivergence_le (v : Fin d → MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    polynomialEvalₗ (Fin d) (polyDivergence v) x ^ 2 ≤
      d * ∑ l, ‖fderiv ℝ (polynomialEvalₗ (Fin d) (v l)) x‖ ^ 2 := by
  rw [polyDivergence_apply, map_sum, Finset.sum_apply]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (Nat.cast_nonneg d)
  rw [← MvPolynomial.fderiv_polynomialEvalₗ_single, sq_le_sq, abs_norm, ← Real.norm_eq_abs]
  refine ((fderiv ℝ (polynomialEvalₗ (Fin d) (v l)) x).le_opNorm
    (EuclideanSpace.single l 1)).trans_eq ?_
  simp

/-- The inverse estimate for the divergence of a polynomial flux with `‖B‖ ≤ Λ`,
`h_K² ‖div (B ∇r)‖²_{L²(K)} ≤ c ‖∇r‖²_{L²(K)}`. -/
private theorem exists_sq_cellDiam_mul_setIntegral_divergence_sq_le (d : ℕ) [NeZero d] (k : ℕ)
    (σ Lam : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (B : Matrix (Fin d) (Fin d) ℝ),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ≤ Lam →
        ∀ r : MvPolynomial (Fin d) ℝ, r.totalDegree ≤ k → K.cellDiam ^ 2 * (∫ x in K.closedInterior,
            polynomialEvalₗ (Fin d) (polyDivergence (B.map C *ᵥ polyGradient r)) x ^ 2) ≤
          c * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2 := by
  obtain ⟨c, _, hinv⟩ := exists_sq_cellDiam_mul_setIntegral_norm_fderiv_sq_le (d := d) k σ
  refine ⟨d * c ^ 2 * Lam ^ 2, by positivity, fun K hK B hB r hr ↦ ?_⟩
  set w : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun l ↦ polynomialEvalₗ (Fin d) ((B.map C *ᵥ polyGradient r) l)
  have hw (x : EuclideanSpace ℝ (Fin d)) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x) =
        WithLp.toLp 2 fun l ↦ w l x := congrFun (r.toEuclideanCLM_gradient_polynomialEvalₗ B) x
  have hwmem (l : Fin d) : w l ∈ polynomialsDegLE (Fin d) k := by
    convert inner_flux_mem_polynomialsDegLE hr B (EuclideanSpace.single l 1) using 2 with x
    rw [hw, EuclideanSpace.inner_single_right]
    simp
  have hint {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
      IntegrableOn g K.closedInterior :=
    hg.continuousOn.integrableOn_compact K.isCompact_closedInterior
  have hwi (l : Fin d) : IntegrableOn (fun x ↦ w l x ^ 2) K.closedInterior :=
    hint ((contDiff_polynomialEvalₗ (n := 0) _).continuous.pow 2)
  have hdi (l : Fin d) : IntegrableOn (fun x ↦ ‖fderiv ℝ (w l) x‖ ^ 2) K.closedInterior :=
    hint (((contDiff_polynomialEvalₗ (n := 1) _).continuous_fderiv one_ne_zero).norm.pow 2)
  have hflux : ∑ l, ∫ x in K.closedInterior, w l x ^ 2 ≤
      Lam ^ 2 * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun l _ ↦ hwi l]
    refine Eq.trans_le ?_ (setIntegral_norm_flux_sq_le K hB r)
    simp only [hw, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  calc _ ≤ K.cellDiam ^ 2 *
        ∫ x in K.closedInterior, d * ∑ l, ‖fderiv ℝ (w l) x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine setIntegral_mono (hint ((contDiff_polynomialEvalₗ (n := 0) _).continuous.pow 2))
          ((integrable_finsetSum _ fun l _ ↦ hdi l).const_mul _)
          (sq_polynomialEvalₗ_polyDivergence_le _)
    _ = d * ∑ l, K.cellDiam ^ 2 * ∫ x in K.closedInterior, ‖fderiv ℝ (w l) x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hdi l, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ ≤ d * ∑ l, c ^ 2 * ∫ x in K.closedInterior, w l x ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ hinv K hK _ (hwmem l))
          (Nat.cast_nonneg d)
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_assoc (d * c ^ 2)]
        gcongr

/-- The discrete trace inequality for a component of a polynomial flux with `‖B‖ ≤ Λ`,
`h_K ‖⟪B ∇r, ν⟫‖²_{L²(F)} ≤ c ‖∇r‖²_{L²(K)}` for a unit vector `ν` and a facet `F` of `K`. -/
private theorem exists_cellDiam_mul_setIntegral_inner_flux_sq_le (d : ℕ) [NeZero d] (k : ℕ)
    (σ Lam : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ (B : Matrix (Fin d) (Fin d) ℝ),
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ ≤ Lam →
        ∀ r : MvPolynomial (Fin d) ℝ, r.totalDegree ≤ k → ∀ (a : Fin (d + 1))
        (ν : EuclideanSpace ℝ (Fin d)), ‖ν‖ = 1 →
        K.cellDiam * (∫ x in (K.faceOpposite a).closedInterior,
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x), ν⟫ ^ 2
              ∂μHE[d - 1]) ≤
          c * ∫ x in K.closedInterior, ‖∇ (polynomialEvalₗ (Fin d) r) x‖ ^ 2 := by
  obtain ⟨c, _, htr⟩ := exists_cellDiam_mul_setIntegral_sq_le (d := d) k σ
  refine ⟨c ^ 2 * Lam ^ 2, by positivity, fun K hK B hB r hr a ν hν ↦ ?_⟩
  refine (htr K hK _ (inner_flux_mem_polynomialsDegLE hr B ν) a).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (integral_mono_of_nonneg
    (ae_of_all _ fun x ↦ sq_nonneg _) ?_ (ae_of_all _ fun x ↦ ?_))
      (setIntegral_norm_flux_sq_le K hB r)) (sq_nonneg c)
  · exact ((((Matrix.toEuclideanCLM (𝕜 := ℝ) B).continuous.comp
      ((r.contDiff_polynomialEvalₗ (n := 1)).continuous_gradient one_ne_zero)).norm.pow
        2).continuousOn.integrableOn_compact K.isCompact_closedInterior)
  · refine sq_le_sq.2 ?_
    simpa [hν] using abs_real_inner_le_norm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) B (∇ (polynomialEvalₗ (Fin d) r) x)) ν

/-! ### The indicator of a polynomial family -/

/-- The size `|K|^(1/d)` of a cell. -/
local notation "size(" K ")" => volume.real (Affine.Simplex.closedInterior K) ^ (d : ℝ)⁻¹

/-- The divergence of the polynomial flux `B ∇r`. -/
local notation "divFlux(" B ", " r ", " x ")" =>
  polynomialEvalₗ (Fin d) (polyDivergence (Matrix.map B C *ᵥ polyGradient r)) x

/-- The jump of the normal flux of the family `q` across the facet of the cell `i` opposite `a`. -/
local notation "jump(" M ", " D ", " q ", " i ", " a ", " x ")" =>
  Option.elim (SimplicialMesh.neighbor M i a) 0 fun j ↦
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D i) (∇ (polynomialEvalₗ (Fin d) (q i)) x) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (D j) (∇ (polynomialEvalₗ (Fin d) (q j)) x),
      Affine.Simplex.facetNormal (SimplicialMesh.cell M i) a⟫

/-- The scaled facet residual is bounded by the energies of the two adjacent cells. -/
private theorem exists_rpow_volume_mul_setIntegral_jump_sq_le (hd : 2 ≤ d) (k : ℕ) (σ Lam : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)‖ ≤ Lam) →
      ∀ r : Fin M.numCells → MvPolynomial (Fin d) ℝ, (∀ i, (r i).totalDegree ≤ k) →
      ∀ i a, size(M.cell i) * (∫ x in ((M.cell i).faceOpposite a).closedInterior,
          jump(M, D, r, i, a, x) ^ 2 ∂μHE[d - 1]) ≤
        (M.neighborFacet i a).elim 0 fun p ↦
          A * (∫ x in (M.cell i).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) (r i)) x‖ ^ 2) +
          A * (∫ x in (M.cell p.1).closedInterior,
            ‖∇ (polynomialEvalₗ (Fin d) (r p.1)) x‖ ^ 2) := by
  obtain ⟨c, hc, hsize⟩ := exists_rpow_volume_le_mul_cellDiam d
  obtain ⟨B, hB, htr⟩ := exists_cellDiam_mul_setIntegral_inner_flux_sq_le d k σ Lam
  refine ⟨2 * (c * ((1 + |σ|) * B)), by positivity, fun M hσ D hD r hr i a ↦ ?_⟩
  rw [M.neighbor_def]
  cases hn : M.neighborFacet i a with
  | none => simp
  | some p =>
    obtain ⟨j, b⟩ := p
    simp only [Option.map_some, Option.elim_some]
    set E : Fin M.numCells → ℝ := fun l ↦
      ∫ x in (M.cell l).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) (r l)) x‖ ^ 2
    set F := ((M.cell i).faceOpposite a).closedInterior with hF
    set g : Fin M.numCells → EuclideanSpace ℝ (Fin d) → ℝ := fun l x ↦
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (D l) (∇ (polynomialEvalₗ (Fin d) (r l)) x),
        (M.cell i).facetNormal a⟫
    have hσ0 := (M.cell i).pos_of_cellDiam_le_mul_cellInball (hσ i)
    have hgint (l : Fin M.numCells) : IntegrableOn (fun x ↦ g l x ^ 2) F μHE[d - 1] :=
      (memLp_inner_flux (M.cell i) a (r l) (D l) _).integrable_sq
    -- The trace inequality on each of the two cells, with the diameter of `i`.
    have hbound (l : Fin M.numCells) (e : Fin (d + 1))
        (hl : ((M.cell l).faceOpposite e).closedInterior = F)
        (hh : (M.cell i).cellDiam ≤ (1 + |σ|) * (M.cell l).cellDiam) :
        size(M.cell i) * (∫ x in F, g l x ^ 2 ∂μHE[d - 1]) ≤
          c * ((1 + |σ|) * B) * E l := by
      have ht := htr (M.cell l) (hσ l) (D l) (hD l) (r l) (hr l) e _ ((M.cell i).norm_facetNormal a)
      rw [hl] at ht
      calc _ ≤ c * ((1 + |σ|) * (M.cell l).cellDiam) * ∫ x in F, g l x ^ 2 ∂μHE[d - 1] := by
            gcongr
            exact (hsize _).trans (by gcongr)
        _ = c * (1 + |σ|) * ((M.cell l).cellDiam * ∫ x in F, g l x ^ 2 ∂μHE[d - 1]) := by ring
        _ ≤ _ := by rw [← mul_assoc c, mul_assoc _ B]; gcongr
    have hdi := (M.cell i).cellDiam_nonneg
    have hdj := (M.cell j).cellDiam_nonneg
    have hi := hbound i a hF.symm (by nlinarith [abs_nonneg σ])
    have hj := hbound j b (M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hn)
      ((((M.sharesFacet_iff_exists_neighborFacet_eq_some.2 ⟨a, b, hn⟩).cellDiam_le_mul_cellDiam hd
        (hσ i))).trans (by nlinarith [le_abs_self σ]))
    calc _ ≤ size(M.cell i) * ∫ x in F, (2 * g i x ^ 2 + 2 * g j x ^ 2) ∂μHE[d - 1] := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ sq_nonneg _)
            (((hgint i).const_mul 2).add ((hgint j).const_mul 2)) (ae_of_all _ fun x ↦ ?_)
          simp only [inner_sub_left]
          nlinarith [sq_nonneg (g i x + g j x)]
      _ = 2 * (size(M.cell i) * ∫ x in F, g i x ^ 2 ∂μHE[d - 1]) +
            2 * (size(M.cell i) * ∫ x in F, g j x ^ 2 ∂μHE[d - 1]) := by
          rw [integral_add ((hgint i).const_mul 2) ((hgint j).const_mul 2), integral_const_mul,
            integral_const_mul]
          ring
      _ ≤ _ := by linarith

/-- The squared residual indicator of the family `q` for the right-hand side `f` on the cell `i`. -/
local notation "indicator(" M ", " D ", " f ", " q ", " i ")" =>
  size(SimplicialMesh.cell M i) ^ 2 *
      (∫ x in Affine.Simplex.closedInterior (SimplicialMesh.cell M i),
        (f x + divFlux(D i, q i, x)) ^ 2) +
    size(SimplicialMesh.cell M i) *
      ∑ a, ∫ x in Affine.Simplex.closedInterior
        (Affine.Simplex.faceOpposite (SimplicialMesh.cell M i) a),
          jump(M, D, q, i, a, x) ^ 2 ∂μHE[d - 1]

/-- The squared residual indicator is nonnegative. -/
private theorem indicator_nonneg (M : SimplicialMesh d)
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells) :
    0 ≤ indicator(M, D, f, q, i) :=
  add_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))

/-- Summing over the two cells of every interior facet counts a cell at most `2 (d + 1)` times. -/
private theorem sum_elim_neighborFacet_add_le (M : SimplicialMesh d) {E : Fin M.numCells → ℝ}
    (hE : ∀ i, 0 ≤ E i) :
    ∑ i, ∑ a, (M.neighborFacet i a).elim 0 (fun p ↦ E i + E p.1) ≤ 2 * (d + 1) * ∑ i, E i := by
  have hle (p : Fin M.numCells × Fin (d + 1)) :
      (M.neighborFacet p.1 p.2).elim 0 (fun _ ↦ E p.1) ≤ E p.1 := by
    cases M.neighborFacet p.1 p.2 with
    | none => exact hE _
    | some _ => exact le_rfl
  calc _ = ∑ p : Fin M.numCells × Fin (d + 1),
        ((M.neighborFacet p.1 p.2).elim 0 (fun _ ↦ E p.1) +
          (M.neighborFacet p.1 p.2).elim 0 (fun q ↦ E q.1)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        cases M.neighborFacet i a <;> simp
    _ = 2 * ∑ p : Fin M.numCells × Fin (d + 1),
          (M.neighborFacet p.1 p.2).elim 0 (fun _ ↦ E p.1) := by
        -- Every interior facet is seen from both of its cells.
        rw [Finset.sum_add_distrib, two_mul, M.sum_elim_neighborFacet_comm fun p _ ↦ E p.1]
    _ ≤ 2 * ∑ p : Fin M.numCells × Fin (d + 1), E p.1 := by
        gcongr with p
        exact hle p
    _ = _ := by
        simp [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- The residual indicators of a family of polynomials without right-hand side are bounded by its
broken energy. -/
private theorem exists_sum_indicator_zero_le (hd : 2 ≤ d) (k : ℕ) (σ Lam : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)‖ ≤ Lam) →
      ∀ r : Fin M.numCells → MvPolynomial (Fin d) ℝ, (∀ i, (r i).totalDegree ≤ k) →
      ∑ i, (size(M.cell i) ^ 2 * (∫ x in (M.cell i).closedInterior, divFlux(D i, r i, x) ^ 2) +
        size(M.cell i) * ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          jump(M, D, r, i, a, x) ^ 2 ∂μHE[d - 1]) ≤
        A * ∑ i, ∫ x in (M.cell i).closedInterior,
          ‖∇ (polynomialEvalₗ (Fin d) (r i)) x‖ ^ 2 := by
  obtain ⟨c, _, hsize⟩ := exists_rpow_volume_le_mul_cellDiam d
  obtain ⟨B, hB, hdiv⟩ := exists_sq_cellDiam_mul_setIntegral_divergence_sq_le d k σ Lam
  obtain ⟨A, hA, hjump⟩ := exists_rpow_volume_mul_setIntegral_jump_sq_le hd k σ Lam
  refine ⟨c ^ 2 * B + 2 * ((d + 1) * A), by positivity, fun M hσ D hD r hr ↦ ?_⟩
  set E : Fin M.numCells → ℝ := fun l ↦
    ∫ x in (M.cell l).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) (r l)) x‖ ^ 2
  have hE (l : Fin M.numCells) : 0 ≤ E l := integral_nonneg fun _ ↦ sq_nonneg _
  have hcell (i : Fin M.numCells) :
      size(M.cell i) ^ 2 * (∫ x in (M.cell i).closedInterior, divFlux(D i, r i, x) ^ 2) ≤
        c ^ 2 * B * E i := by
    calc _ ≤ (c * (M.cell i).cellDiam) ^ 2 *
          ∫ x in (M.cell i).closedInterior, divFlux(D i, r i, x) ^ 2 := by
          gcongr
          exact hsize _
      _ = c ^ 2 * ((M.cell i).cellDiam ^ 2 *
          ∫ x in (M.cell i).closedInterior, divFlux(D i, r i, x) ^ 2) := by ring
      _ ≤ c ^ 2 * (B * E i) :=
          mul_le_mul_of_nonneg_left (hdiv _ (hσ i) _ (hD i) _ (hr i)) (sq_nonneg c)
      _ = _ := by ring
  have hfacet : ∑ i, ∑ a, size(M.cell i) * (∫ x in ((M.cell i).faceOpposite a).closedInterior,
      jump(M, D, r, i, a, x) ^ 2 ∂μHE[d - 1]) ≤ 2 * ((d + 1) * A) * ∑ i, E i := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
      hjump M hσ D hD r hr i a).trans ?_
    refine (M.sum_elim_neighborFacet_add_le fun i ↦ mul_nonneg hA (hE i)).trans_eq ?_
    rw [← Finset.mul_sum]
    ring
  simp only [Finset.mul_sum] at hfacet ⊢
  rw [Finset.sum_add_distrib]
  refine (add_le_add (Finset.sum_le_sum fun i _ ↦ hcell i) hfacet).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `‖u + v‖² ≤ (1 + δ) ‖u‖² + (1 + δ⁻¹) ‖v‖²` in `L²`. If `u` is not square integrable, both
integrals containing it are zero. -/
private theorem integral_add_sq_le {X : Type*} {_ : MeasurableSpace X} {μ : Measure X}
    {u v : X → ℝ} (hum : AEStronglyMeasurable u μ) (hv : MemLp v 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, (u x + v x) ^ 2 ∂μ ≤ (1 + δ) * (∫ x, u x ^ 2 ∂μ) + (1 + δ⁻¹) * ∫ x, v x ^ 2 ∂μ := by
  by_cases hu : MemLp u 2 μ
  swap
  · rw [integral_undef (f := fun x ↦ (u x + v x) ^ 2) fun h ↦ hu ?_]
    · positivity
    · simpa using ((memLp_two_iff_integrable_sq (hum.add hv.aestronglyMeasurable)).2 h).sub hv
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hu.integrable_sq.const_mul _) (hv.integrable_sq.const_mul _)]
  refine integral_mono (hu.add hv).integrable_sq
    ((hu.integrable_sq.const_mul _).add (hv.integrable_sq.const_mul _)) fun x ↦ ?_
  have h : 0 ≤ (δ * u x - v x) ^ 2 * δ⁻¹ := by positivity
  have h' : (δ * u x - v x) ^ 2 * δ⁻¹ = δ * u x ^ 2 - 2 * (u x * v x) + δ⁻¹ * v x ^ 2 := by
    field_simp
    ring
  linarith [add_sq (u x) (v x)]

omit [NeZero d] in
/-- The gradient of a polynomial is linear in the polynomial. -/
private theorem gradient_polynomialEvalₗ_sub (p q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (polynomialEvalₗ (Fin d) (p - q)) x =
      ∇ (polynomialEvalₗ (Fin d) p) x - ∇ (polynomialEvalₗ (Fin d) q) x := by
  rw [map_sub]
  exact gradient_sub ((p.contDiff_polynomialEvalₗ (n := 1)).differentiable one_ne_zero x)
    ((q.contDiff_polynomialEvalₗ (n := 1)).differentiable one_ne_zero x)

/-- The jump of the normal flux of a polynomial family is square integrable on the facet. -/
private theorem memLp_jump (M : SimplicialMesh d) (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ)
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) (i : Fin M.numCells) (a : Fin (d + 1)) :
    MemLp (fun x ↦ jump(M, D, q, i, a, x)) 2
      (μHE[d - 1].restrict ((M.cell i).faceOpposite a).closedInterior) := by
  cases M.neighbor i a with
  | none => simp
  | some j =>
    have h (l : Fin M.numCells) :=
      memLp_inner_flux (M.cell i) a (q l) (D l) ((M.cell i).facetNormal a)
    simpa only [Option.elim_some, inner_sub_left, Pi.sub_def] using (h i).sub (h j)

/-- **The residual indicators under a change of the discrete function.** For `d ≥ 2`, a degree bound
`k`, a shape bound `σ` and a coefficient bound `Λ` there is `C ≥ 0` such that, on every mesh with
`h_K ≤ σ ρ_K`, for cellwise constant coefficients `D_i` with `‖D_i‖ ≤ Λ`, for all families `q`, `q'`
of polynomials on the cells with `q'_i - q_i` of degree at most `k`, and for every `δ > 0`,
`∑_i η_i(q')² ≤ (1 + δ) ∑_i η_i(q)² + (1 + δ⁻¹) C ∑_i ‖∇(q'_i - q_i)‖²_{L²(K_i)}`. Here
`η_i(q)² = |K_i|^(2/d) ‖f + div(D_i ∇q_i)‖²_{L²(K_i)}
  + |K_i|^(1/d) ∑_a ‖[D ∇q]_{i,a}‖²_{L²(F_{i,a})}`
is the squared residual indicator, with the jump of the normal flux `[D ∇q]_{i,a}` across the facet
`F_{i,a}` of `K_i` opposite its vertex `a`, which is `0` on a boundary facet. -/
theorem exists_sum_residualIndicator_le_add (hd : 2 ≤ d) (k : ℕ) (σ Lam : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)‖ ≤ Lam) →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ i, AEStronglyMeasurable f (volume.restrict (M.cell i).closedInterior)) →
      ∀ q q' : Fin M.numCells → MvPolynomial (Fin d) ℝ, (∀ i, (q' i - q i).totalDegree ≤ k) →
      ∀ δ : ℝ, 0 < δ →
        ∑ i, indicator(M, D, f, q', i) ≤ (1 + δ) * ∑ i, indicator(M, D, f, q, i) +
          (1 + δ⁻¹) * (A * ∑ i, ∫ x in (M.cell i).closedInterior,
            ‖∇ (polynomialEvalₗ (Fin d) (q' i - q i)) x‖ ^ 2) := by
  obtain ⟨A, hA, hres⟩ := exists_sum_indicator_zero_le hd k σ Lam
  refine ⟨A, hA, fun M hσ D hD f hf q q' hq δ hδ ↦ ?_⟩
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hres M hσ D hD (fun i ↦ q' i - q i) hq) (by positivity)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcont (p : MvPolynomial (Fin d) ℝ) :
      MemLp (polynomialEvalₗ (Fin d) p) 2 (volume.restrict (M.cell i).closedInterior) :=
    (p.contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn.memLp_restrict_of_subset_isCompact
      (M.cell i).isCompact_closedInterior (M.cell i).isClosed_closedInterior.measurableSet
        subset_rfl _
  have hcell := integral_add_sq_le ((hf i).add (hcont (polyDivergence
    ((D i).map C *ᵥ polyGradient (q i)))).aestronglyMeasurable) (hcont (polyDivergence
      ((D i).map C *ᵥ polyGradient (q' i - q i)))) hδ
  have hfacet (a : Fin (d + 1)) := integral_add_sq_le (M.memLp_jump D q i a).aestronglyMeasurable
    (M.memLp_jump D (fun l ↦ q' l - q l) i a) hδ
  have hdiv (x : EuclideanSpace ℝ (Fin d)) : f x + divFlux(D i, q i, x) +
      divFlux(D i, q' i - q i, x) = f x + divFlux(D i, q' i, x) := by
    simp only [map_sub, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  have hjump (a : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) : jump(M, D, q, i, a, x) +
      jump(M, D, (fun l ↦ q' l - q l), i, a, x) = jump(M, D, q', i, a, x) := by
    cases M.neighbor i a with
    | none => simp
    | some j =>
      simp only [Option.elim_some, gradient_polynomialEvalₗ_sub]
      simp only [map_sub, ← inner_add_left]
      congr 1
      abel
  simp only [Pi.add_apply, hdiv] at hcell
  simp only [hjump] at hfacet
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hfacet a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  refine (add_le_add (mul_le_mul_of_nonneg_left hcell (by positivity))
    (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq ?_
  ring

/-! ### Refining the mesh for a fixed discrete function -/

variable {M M' : SimplicialMesh d}

/-- The facet residuals of the subcells of a cell are bounded by those of the cell, for the same
discrete function. The facets between two subcells contribute nothing. -/
private theorem IsRefinement.sum_setIntegral_jump_sq_le (h : M.IsRefinement M')
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ)
    (i : Fin M.numCells) :
    ∑ j with h.parent j = i, ∑ b, (∫ x in ((M'.cell j).faceOpposite b).closedInterior,
        jump(M', (D ∘ h.parent), (q ∘ h.parent), j, b, x) ^ 2 ∂μHE[d - 1]) ≤
      ∑ a, ∫ x in ((M.cell i).faceOpposite a).closedInterior,
        jump(M, D, q, i, a, x) ^ 2 ∂μHE[d - 1] := by
  classical
  let T : Fin M'.numCells × Fin (d + 1) → Fin (d + 1) → ℝ := fun p a ↦
    ∫ x in ((M'.cell p.1).faceOpposite p.2).closedInterior, jump(M, D, q, i, a, x) ^ 2 ∂μHE[d - 1]
  have hT (p a) : 0 ≤ T p a := integral_nonneg fun _ ↦ sq_nonneg _
  let P : Fin M'.numCells × Fin (d + 1) → Fin (d + 1) → Prop := fun p a ↦
    ((M'.cell p.1).faceOpposite p.2).closedInterior ⊆ ((M.cell i).faceOpposite a).closedInterior
  -- A facet of a subcell separates two subcells, or it has the jump of a facet of the cell.
  have hle (p : Fin M'.numCells × Fin (d + 1)) (hp : h.parent p.1 = i) :
      (∫ x in ((M'.cell p.1).faceOpposite p.2).closedInterior, jump(M', (D ∘ h.parent),
        (q ∘ h.parent), p.1, p.2, x) ^ 2 ∂μHE[d - 1]) ≤
          ∑ a, if P p a then T p a else 0 := by
    subst hp
    have h0 (a : Fin (d + 1)) : 0 ≤ if P p a then T p a else 0 := by
      split_ifs
      exacts [hT p a, le_rfl]
    rcases h.neighbor_eq_some_or_exists_subset_faceOpposite p.1 p.2 with
      ⟨j', hj', hpar⟩ | ⟨a, hF, hν, hn⟩
    · refine le_of_eq_of_le ?_ (Finset.sum_nonneg fun a _ ↦ h0 a)
      simp [hj', hpar]
    · refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun a _ ↦ h0 a) (Finset.mem_univ a))
      rw [ite_eq_left hF]
      simp only [T, ← hn, Option.elim_map, Function.comp_def, hν]
  have hprod : ∑ j with h.parent j = i, ∑ b, (∫ x in ((M'.cell j).faceOpposite b).closedInterior,
      jump(M', (D ∘ h.parent), (q ∘ h.parent), j, b, x) ^ 2 ∂μHE[d - 1]) =
      ∑ p : Fin M'.numCells × Fin (d + 1) with h.parent p.1 = i,
        ∫ x in ((M'.cell p.1).faceOpposite p.2).closedInterior, jump(M', (D ∘ h.parent),
          (q ∘ h.parent), p.1, p.2, x) ^ 2 ∂μHE[d - 1] := by
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hprod]
  refine (Finset.sum_le_sum fun p hp ↦ hle p (Finset.mem_filter.1 hp).2).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_filter]
  exact (h.sum_setIntegral_faceOpposite (M.memLp_jump D q i a).integrable_sq).le

/-- The indicators of the subcells of a cell `i` add up to at most `t` times the indicator of `i`,
if the sizes of the subcells are at most `t` times the size of `i`. -/
private theorem IsRefinement.sum_indicator_le_mul (h : M.IsRefinement M')
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) {i : Fin M.numCells}
    (hf : MemLp f 2 (volume.restrict (M.cell i).closedInterior)) {t : ℝ}
    (hsize : ∀ j, h.parent j = i → size(M'.cell j) ≤ t * size(M.cell i)) :
    ∑ j with h.parent j = i,
        indicator(M', (D ∘ h.parent), f, (q ∘ h.parent), j) ≤
      t * indicator(M, D, f, q, i) := by
  set s := size(M.cell i)
  have hs : 0 ≤ s := by positivity
  have hle (j : Fin M'.numCells) (hj : h.parent j = i) : size(M'.cell j) ≤ s :=
    Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (h.parent_eq_iff.1 hj)
      (M.cell i).isCompact_closedInterior.measure_lt_top.ne) (by positivity)
  have hts : 0 ≤ t * s := by
    obtain ⟨j, hj⟩ := h.parent_surjective i
    exact le_trans (by positivity) (hsize j hj)
  have hG : IntegrableOn (fun x ↦ (f x + divFlux(D i, q i, x)) ^ 2) (M.cell i).closedInterior :=
    (hf.add ((contDiff_polynomialEvalₗ (n := 0) _).continuous.continuousOn
      |>.memLp_restrict_of_subset_isCompact (M.cell i).isCompact_closedInterior
        (M.cell i).isClosed_closedInterior.measurableSet subset_rfl _)).integrable_sq
  have hcell := h.sum_setIntegral_closedInterior hG
  have hfacet := h.sum_setIntegral_jump_sq_le D q i
  rw [Finset.sum_add_distrib, mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ j with h.parent j = i, t * s ^ 2 *
          ∫ x in (M'.cell j).closedInterior, (f x + divFlux(D i, q i, x)) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain rfl := (Finset.mem_filter.1 hj).2
          refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
          rw [sq, sq, ← mul_assoc]
          exact mul_le_mul (hsize j rfl) (hle j rfl) (by positivity) hts
      _ = _ := by rw [← Finset.mul_sum, hcell]; ring
  · calc _ ≤ ∑ j with h.parent j = i, t * s * ∑ b,
          ∫ x in ((M'.cell j).faceOpposite b).closedInterior, jump(M', (D ∘ h.parent),
            (q ∘ h.parent), j, b, x) ^ 2 ∂μHE[d - 1] := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
            (hsize j (Finset.mem_filter.1 hj).2)
            (Finset.sum_nonneg fun b _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      _ ≤ _ := by
          rw [← Finset.mul_sum, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hfacet hts

/-- **Refinement reduces the residual indicators of a fixed function.** Let `M'` be a refinement of
`M`, let `S` be a set of marked cells of `M`, and let every cell of `M'` in a marked cell `K_i` have
volume at most `κ |K_i|`. For cellwise constant coefficients `D_i` and a piecewise polynomial `q` on
`M`, the residual indicators on the two meshes satisfy
`∑_j η'_j(q)² ≤ ∑_i η_i(q)² - (1 - κ^(1/d)) ∑_{i ∈ S} η_i(q)²`. Here the subcell `j` carries the
coefficient and the polynomial of its parent. The jumps of the normal flux vanish on the facets that
separate two subcells of the same cell, so no new facet residuals arise. -/
theorem IsRefinement.sum_residualIndicator_le (h : M.IsRefinement M')
    {S : Finset (Fin M.numCells)} {κ : ℝ}
    (hS : ∀ j, h.parent j ∈ S → volume.real (M'.cell j).closedInterior ≤
      κ * volume.real (M.cell (h.parent j)).closedInterior)
    (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, MemLp f 2 (volume.restrict (M.cell i).closedInterior))
    (q : Fin M.numCells → MvPolynomial (Fin d) ℝ) :
    ∑ j, indicator(M', (D ∘ h.parent), f, (q ∘ h.parent), j) ≤
      ∑ i, indicator(M, D, f, q, i) -
        (1 - κ ^ (d : ℝ)⁻¹) * ∑ i ∈ S, indicator(M, D, f, q, i) := by
  classical
  have hd : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  -- A marked cell has a subcell, so its volume ratio is nonnegative.
  have hκ {i : Fin M.numCells} (hi : i ∈ S) : 0 ≤ κ := by
    obtain ⟨j, rfl⟩ := h.parent_surjective i
    exact nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hS j hi))
      (ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _
        ((M.cell _).interior_closedInterior_nonempty finrank_euclideanSpace_fin)).ne'
          (M.cell _).isCompact_closedInterior.measure_lt_top.ne)
  have hstep (i : Fin M.numCells) := h.sum_indicator_le_mul D q (hf i)
    (t := if i ∈ S then κ ^ (d : ℝ)⁻¹ else 1) fun j hj ↦ by
      subst hj
      split_ifs with hi
      · rw [← Real.mul_rpow (hκ hi) measureReal_nonneg]
        exact Real.rpow_le_rpow measureReal_nonneg (hS j hi) hd
      · rw [one_mul]
        exact Real.rpow_le_rpow measureReal_nonneg (measureReal_mono
          (h.closedInterior_subset_parent j)
          (M.cell _).isCompact_closedInterior.measure_lt_top.ne) hd
  rw [← Finset.sum_fiberwise Finset.univ h.parent]
  have hite (g : Fin M.numCells → ℝ) : ∑ i ∈ S, g i = ∑ i, if i ∈ S then g i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hite, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ (hstep i).trans_eq ?_
  split_ifs <;> ring

/-! ### Estimator reduction -/

omit [NeZero d] in
/-- If `u ∈ H¹` of the open mesh domain is the polynomial `r j` on each closed cell, then the
squared `L²` norm of its weak gradient is the broken energy of the family `r`. -/
private theorem norm_gradient_sq_eq_sum_of_ae_eq_polynomialEvalₗ {u : W1p volume M.domainOpens 2}
    {r : Fin M.numCells → MvPolynomial (Fin d) ℝ}
    (hu : ∀ j, W1p.value u =ᵐ[volume.restrict (M.cell j).closedInterior]
      polynomialEvalₗ (Fin d) (r j)) :
    ‖W1p.gradient u‖ ^ 2 =
      ∑ j, ∫ x in (M.cell j).closedInterior, ‖∇ (polynomialEvalₗ (Fin d) (r j)) x‖ ^ 2 := by
  rw [M.norm_gradient_sq_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens j) u) =ᵐ[
      volume.restrict ((M.cell j).cellOpen : Set _)] polynomialEvalₗ (Fin d) (r j) := by
    refine (W1p.value_restrictL_ae (M.cellOpen_le_domainOpens j) u).trans ?_
    rw [Affine.Simplex.coe_cellOpen,
      ← (M.cell j).convex_closedInterior.restrict_eq_restrict_interior]
    exact hu j
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    (M.cell j).convex_closedInterior.restrict_eq_restrict_interior, ← Affine.Simplex.coe_cellOpen]
  exact integral_congr_ae ((W1p.gradient_ae_eq_of_contDiffOn _
    (r j).contDiff_polynomialEvalₗ.contDiffOn hval).fun_comp fun y ↦ ‖y‖ ^ 2)

/-- **Estimator reduction.** For `d ≥ 2`, a degree bound `k`, a shape bound `σ`, a coefficient bound
`Λ`, a marking parameter `θ ≠ 0` and a volume ratio `κ < 1` there are `ϱ ∈ [0, 1)` and `C ≥ 0` with
the following property. Let `M'` be a refinement of `M` whose cells satisfy `h_K ≤ σ ρ_K`, and let
`S` be a set of cells of `M` with the Dörfler property `θ² ∑_i η_i² ≤ ∑_{i ∈ S} η_i²`, such that
every cell of `M'` in a marked cell `K_i` has volume at most `κ |K_i|`. Let the coefficient be the
constant matrix `D_i` on each cell of `M`, with `‖D_i‖ ≤ Λ`, let `f` be square integrable on every
cell, and let `u_h`, `u_h' ∈ H¹(Ω)` be piecewise polynomials of degree at most `k` on `M` and `M'`,
given by families `q` and `q'`. Then
`∑_j η'_j(u_h')² ≤ ϱ ∑_i η_i(u_h)² + C ‖∇(u_h' - u_h)‖²_{L²(Ω)}`, where
`η_i(u_h)² = |K_i|^(2/d) ‖f + div(D_i ∇q_i)‖²_{L²(K_i)}
  + |K_i|^(1/d) ∑_a ‖[D ∇q]_{i,a}‖²_{L²(F_{i,a})}`
is the squared residual indicator, and `η'_j` is the indicator on `M'`. -/
theorem exists_estimator_reduction (hd : 2 ≤ d) (k : ℕ) (σ Lam : ℝ) {θ κ : ℝ} (hθ : θ ≠ 0)
    (hκ : κ < 1) :
    ∃ ϱ A : ℝ, 0 ≤ ϱ ∧ ϱ < 1 ∧ 0 ≤ A ∧ ∀ {M M' : SimplicialMesh d} (h : M.IsRefinement M'),
      (∀ j, (M'.cell j).cellDiam ≤ σ * (M'.cell j).cellInball) →
      ∀ D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D i)‖ ≤ Lam) →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ i, MemLp f 2 (volume.restrict (M.cell i).closedInterior)) →
      ∀ (q : Fin M.numCells → MvPolynomial (Fin d) ℝ)
        (q' : Fin M'.numCells → MvPolynomial (Fin d) ℝ),
        (∀ i, (q i).totalDegree ≤ k) → (∀ j, (q' j).totalDegree ≤ k) →
      ∀ uh uh' : W1p volume M'.domainOpens 2,
        (∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
          polynomialEvalₗ (Fin d) (q i)) →
        (∀ j, W1p.value uh' =ᵐ[volume.restrict (M'.cell j).closedInterior]
          polynomialEvalₗ (Fin d) (q' j)) →
      ∀ S : Finset (Fin M.numCells),
        (∀ j, h.parent j ∈ S → volume.real (M'.cell j).closedInterior ≤
          κ * volume.real (M.cell (h.parent j)).closedInterior) →
        θ ^ 2 * ∑ i, indicator(M, D, f, q, i) ≤ ∑ i ∈ S, indicator(M, D, f, q, i) →
        ∑ j, indicator(M', (D ∘ h.parent), f, q', j) ≤
          ϱ * ∑ i, indicator(M, D, f, q, i) + A * ‖W1p.gradient (uh' - uh)‖ ^ 2 := by
  obtain ⟨A, hA, hpert⟩ := exists_sum_residualIndicator_le_add hd k σ Lam
  -- Refinement gains the factor `1 - l`, and the perturbation with `δ = l` costs `1 + l`.
  set κ₀ := max κ 0
  set l := (1 - κ₀ ^ (d : ℝ)⁻¹) * min (θ ^ 2) 1
  have hκ0 : 0 ≤ κ₀ := le_max_right _ _
  have hκd : κ₀ ^ (d : ℝ)⁻¹ < 1 :=
    Real.rpow_lt_one hκ0 (max_lt hκ one_pos) (inv_pos.2 (by exact_mod_cast NeZero.pos d))
  have hκd0 : 0 ≤ κ₀ ^ (d : ℝ)⁻¹ := Real.rpow_nonneg hκ0 _
  have hm : 0 < min (θ ^ 2) 1 := lt_min (by positivity) one_pos
  have hl0 : 0 < l := mul_pos (sub_pos.2 hκd) hm
  have hl1 : l ≤ 1 :=
    (mul_le_mul (sub_le_self 1 hκd0) (min_le_right _ _) hm.le zero_le_one).trans_eq (one_mul 1)
  refine ⟨(1 + l) * (1 - l), (1 + l⁻¹) * A, by nlinarith, by nlinarith, by positivity, ?_⟩
  intro M M' h hσ D hD f hf q q' hq hq' uh uh' huh huh' S hS hmark
  set H := ∑ i, indicator(M, D, f, q, i)
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ ↦ indicator_nonneg M D f q i
  have hsub (j : Fin M'.numCells) := h.closedInterior_subset_parent j
  have hred := h.sum_residualIndicator_le (κ := κ₀) (fun j hj ↦ (hS j hj).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg)) D hf q
  have hdiff := hpert M' hσ (D ∘ h.parent) (fun j ↦ hD _) f
    (fun j ↦ (hf (h.parent j)).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (hsub j) le_rfl))
    (q ∘ h.parent) q'
    (fun j ↦ (MvPolynomial.totalDegree_sub _ _).trans (max_le (hq' j) (hq _))) l hl0
  have hval (j : Fin M'.numCells) :
      W1p.value (uh' - uh) =ᵐ[volume.restrict (M'.cell j).closedInterior]
        polynomialEvalₗ (Fin d) (q' j - (q ∘ h.parent) j) := by
    have hs := Lp.coeFn_sub (W1p.value uh') (W1p.value uh)
    rw [← map_sub] at hs
    have hle : volume.restrict (M'.cell j).closedInterior ≤
        volume.restrict (M'.domainOpens : Set (EuclideanSpace ℝ (Fin d))) :=
      (Measure.restrict_mono (M'.closedInterior_subset_domain j) le_rfl).trans_eq
        M'.restrict_domainOpens.symm
    filter_upwards [hs.filter_mono (ae_mono hle),
      huh' j, ae_restrict_of_ae_restrict_of_subset (hsub j) (huh _)] with x hx hx' hx''
    rw [hx, Pi.sub_apply, hx', hx'', map_sub, Pi.sub_apply, Function.comp_apply]
  rw [← norm_gradient_sq_eq_sum_of_ae_eq_polynomialEvalₗ hval] at hdiff
  have hmin : min (θ ^ 2) 1 * H ≤ ∑ i ∈ S, indicator(M, D, f, q, i) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hH).trans hmark
  have hmarked := mul_le_mul_of_nonneg_left hmin (sub_nonneg.2 hκd.le)
  rw [← mul_assoc] at hmarked
  calc _ ≤ _ := hdiff
    _ ≤ (1 + l) * (H - l * H) + (1 + l⁻¹) * (A * ‖W1p.gradient (uh' - uh)‖ ^ 2) := by
        gcongr
        exact hred.trans (sub_le_sub_left hmarked _)
    _ = _ := by ring

end TauCeti.SimplicialMesh
