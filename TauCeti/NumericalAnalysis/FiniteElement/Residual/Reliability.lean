/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.Residual.Estimator
public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.FacetTrace
import TauCeti.NumericalAnalysis.FiniteElement.Residual.Representation
import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Reliability of the residual error estimator

Let `M` be a simplicial mesh of dimension `d ≥ 1` with open mesh domain `Ω`, connected stars and
cells satisfying `h_K ≤ σ ρ_K`. Let `u` be a weak solution of `-div (a ∇u) = f` for a coefficient
`a` that is constant on each cell, and let `u_h` be a function in `H¹(Ω)` that is a polynomial on
each cell. The squared residual indicators `η_K²` of `u_h`
(`TauCeti.SimplicialMesh.residualIndicatorSq`) are computable from `f`, `a` and `u_h`. If `u_h` is
the Galerkin solution in the Lagrange space of degree `k ≥ 1`, their sum bounds the error:

`‖∇(u - u_h)‖² ≤ C / λ² ∑_K η_K²`,

where `λ` is the lower ellipticity constant of `a` and `C` depends only on `d`, `k` and `σ`. No
regularity of `u` beyond `u ∈ H¹₀(Ω)` is assumed. This is the counterpart of the local lower bound
`TauCeti.SimplicialMesh.exists_residual_efficiency`; unlike that bound it holds in dimension one and
has no oscillation term.

The proof tests the residual representation of the error with `v - v_h`, where `v_h` is the
Scott–Zhang interpolant of `v`. The `L²` norms of `v - v_h` on a cell and on its facets are at most
`C h_K` and `C h_K^(1/2)` times the norm of `∇v` on the patch of the cell, and the patches overlap
boundedly. For `v = u - u_h`, Galerkin orthogonality removes `v_h`.

## Main results

* `TauCeti.SimplicialMesh.exists_sq_energyFormH1_sub_le_mul_sum`: every `v ∈ H¹₀(Ω)` has a Lagrange
  approximation `v_h ∈ H¹₀(Ω)` with `a(u - u_h, v - v_h)² ≤ C (∑_K η_K²) ‖∇v‖²`, without
  ellipticity, boundary conditions on `u` and `u_h`, or a discrete equation for `u_h`;
* `TauCeti.SimplicialMesh.exists_residual_reliability`: reliability for the Dirichlet problem of a
  uniformly elliptic operator.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed PDEs*,
  Springer, 2021, Theorem 34.12 and Corollary 34.14.
* R. Verfürth, *A Posteriori Error Estimation Techniques for Finite Element Methods*, Oxford
  University Press, 2013, Theorem 1.5.
-/

public section

open MeasureTheory Module MvPolynomial Set TauCeti.PDE
open scoped ENNReal Matrix

namespace TauCeti.SimplicialMesh

variable {n k : ℕ}

open scoped Classical in
/-- Every `v ∈ H¹₀` has a Lagrange approximation `v_h ∈ H¹₀` such that the squared `L²` norms of
`v - v_h` on a cell `K` and on its facets are at most `C |K|^(2/d) G²` and `C |K|^(1/d) G²`, where
`G` is the sum of the norms of `∇v` on the cells meeting `K`. -/
private theorem exists_mem_lagrangeSubmoduleW1p0_integral_sq_le (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ v : W1p0 volume M.domainOpens 2, ∃ vh ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        ∀ i : Fin M.numCells,
        let G := ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
          ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens j)
            (v : W1p volume M.domainOpens 2))‖
        ∫ x in (M.cell i).closedInterior,
            W1p.value ((v - vh : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2) x ^ 2 ≤
              C * (M.cell i).cellSize ^ 2 * G ^ 2 ∧
          ∀ b, ∫ x in ((M.cell i).faceOpposite b).closedInterior,
            (M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top b
              (W1p.restrictL (M.cellOpen_le_domainOpens i)
                ((v - vh : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2)) x ^ 2
              ∂μHE[n] ≤ C * (M.cell i).cellSize * G ^ 2 := by
  obtain ⟨C, -, happrox⟩ := exists_norm_value_sub_le_and_norm_facetTrace_sub_le
    (n := n) (p := 2) ENNReal.ofNat_ne_top hk σ
  obtain ⟨c, hc₀, hsize⟩ := Affine.Simplex.exists_cellSize_le_and_cellDiam_le (n + 1) σ
  refine ⟨C ^ 2 * c ^ 2 + C ^ 2 * c, by positivity, fun M hσ hM v ↦ ?_⟩
  obtain ⟨I, L, hL, hIL, -, -, hzero⟩ :=
    M.exists_scottZhangProjection (p := 2) hk ENNReal.ofNat_ne_top
  refine ⟨⟨I v, (hzero v v.property).2⟩, M.mem_lagrangeSubmoduleW1p0_iff.2 (I v).property,
    fun i ↦ ?_⟩
  intro G
  obtain ⟨hval, htr⟩ := happrox M hσ hM L hL v _ (hIL v) i
  simp only [LinearEquiv.apply_symm_apply] at hval htr
  set h := (M.cell i).cellDiam
  set s := (M.cell i).cellSize
  have hh : 0 < h := (M.cell i).cellDiam_pos
  have hs₀ : 0 ≤ s := (M.cell i).cellSize_nonneg
  have hs : h ≤ c * s := (hsize (M.cell i)).2 (hσ i)
  rw [Submodule.coe_sub]
  constructor
  · rw [M.setIntegral_value_sq_eq_norm_sq]
    calc _ ≤ (C * h * G) ^ 2 := by gcongr
      _ = C ^ 2 * h ^ 2 * G ^ 2 := by ring
      _ ≤ C ^ 2 * (c * s) ^ 2 * G ^ 2 := by gcongr
      _ = C ^ 2 * c ^ 2 * s ^ 2 * G ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · intro b
    have hnorm := Lp.integral_norm_sq_eq_norm_sq
      ((M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top b
        (W1p.restrictL (M.cellOpen_le_domainOpens i)
          ((v : W1p volume M.domainOpens 2) - (I v : W1p volume M.domainOpens 2))))
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    have hhalf : (h ^ (1 - (1 / (2 : ℝ≥0∞)).toReal)) ^ 2 = h := by
      rw [← Real.rpow_mul_natCast hh.le]
      norm_num
    calc _ ≤ (C * h ^ (1 - (1 / (2 : ℝ≥0∞)).toReal) * G) ^ 2 :=
          hnorm.trans_le (pow_le_pow_left₀ (norm_nonneg _) (htr b) 2)
      _ = C ^ 2 * h * G ^ 2 := by rw [mul_pow, mul_pow, hhalf]
      _ ≤ C ^ 2 * (c * s) * G ^ 2 := by gcongr
      _ = C ^ 2 * c * s * G ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- The residual paired with `w ∈ H¹₀`, when the squared `L²` norms of `w` on each cell `K_i` and on
its facets are at most `B |K_i|^(2/d) g_i` and `B |K_i|^(1/d) g_i`. -/
private theorem sq_energyFormH1_sub_le_sum_mul_sum (M : SimplicialMesh (n + 1))
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D : Fin M.numCells → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha : ∀ i, ∀ x ∈ (M.cell i).cellOpen, a x = D i)
    {f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u uh : W1p volume M.domainOpens 2} {q : Fin M.numCells → MvPolynomial (Fin (n + 1)) ℝ}
    (hu : ∀ w : W1p0 volume M.domainOpens 2,
      energyFormH1 a 0 0 u (w : W1p volume M.domainOpens 2) = dirichletForcing f w)
    (huh : ∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
      polynomialEvalₗ (Fin (n + 1)) (q i))
    (w : W1p0 volume M.domainOpens 2) {B : ℝ} (hB : 0 ≤ B) {g : Fin M.numCells → ℝ}
    (hg : ∀ i, 0 ≤ g i)
    (hw : ∀ i, ∫ x in (M.cell i).closedInterior,
      W1p.value (w : W1p volume M.domainOpens 2) x ^ 2 ≤ B * (M.cell i).cellSize ^ 2 * g i)
    (hwF : ∀ i b, ∫ x in ((M.cell i).faceOpposite b).closedInterior,
      (M.cell i).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top b
        (W1p.restrictL (M.cellOpen_le_domainOpens i) (w : W1p volume M.domainOpens 2)) x ^ 2
        ∂μHE[n] ≤ B * (M.cell i).cellSize * g i) :
    energyFormH1 a 0 0 (u - uh) (w : W1p volume M.domainOpens 2) ^ 2 ≤
      (∑ i, M.residualIndicatorSq D q f i) * ∑ i, (((n + 2 : ℕ) : ℝ) + 1) * B * g i := by
  have hs (i : Fin M.numCells) : 0 ≤ (M.cell i).cellSize := (M.cell i).cellSize_nonneg
  have hcell (i : Fin M.numCells)
      (g : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
      MemLp g 2 (volume.restrict (M.cell i).closedInterior) :=
    (Lp.memLp g).mono_measure (M.restrict_closedInterior_le i)
  -- The Cauchy–Schwarz inequality over all cells `i` and all oriented facets `(i, b)`.
  have h := sq_sum_integral_mul_le_sum_mul_sum
    (Finset.univ : Finset (Fin M.numCells ⊕ Fin M.numCells × Fin (n + 2)))
    (X := fun _ ↦ EuclideanSpace ℝ (Fin (n + 1)))
    (μ := Sum.elim (fun i ↦ volume.restrict (M.cell i).closedInterior)
      fun p ↦ μHE[n].restrict ((M.cell p.1).faceOpposite p.2).closedInterior)
    (f := Sum.elim (fun i x ↦ f x + polynomialEvalₗ (Fin (n + 1))
        (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) x)
      fun p ↦ polynomialEvalₗ (Fin (n + 1)) (M.normalFluxJump D q p.1 p.2))
    (g := Sum.elim (fun _ ↦ W1p.value (w : W1p volume M.domainOpens 2)) fun p x ↦
      -(1 / 2) * (M.cell p.1).facetTrace finrank_euclideanSpace_fin ENNReal.ofNat_ne_top p.2
        (W1p.restrictL (M.cellOpen_le_domainOpens p.1) (w : W1p volume M.domainOpens 2)) x)
    (w := Sum.elim (fun i ↦ (M.cell i).cellSize ^ 2) fun p ↦ (M.cell p.1).cellSize)
    (b := Sum.elim (fun i ↦ B * g i) fun p ↦ B * g p.1)
    (by
      rintro (i | p) -
      · refine (hcell i f).add ?_
        simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
          (M.cell i).memLp_euclideanHausdorffMeasure_polynomialEvalₗ
            (polyDivergence ((D i).map C *ᵥ polyGradient (q i))) 2
      · exact ((M.cell p.1).faceOpposite p.2).memLp_euclideanHausdorffMeasure_polynomialEvalₗ _ 2)
    (by rintro (i | p) -; exacts [hcell i _, (Lp.memLp _).const_mul _])
    (by rintro (i | p) -; exacts [sq_nonneg _, hs _])
    (by rintro (i | p) - <;> exact mul_nonneg hB (hg _))
    (by
      rintro (i | p) -
      · exact (hw i).trans_eq (by simp only [Sum.elim_inl]; ring)
      · simp only [Sum.elim_inr, mul_pow, integral_const_mul]
        linarith [hwF p.1 p.2, mul_nonneg (mul_nonneg hB (hs p.1)) (hg p.1)])
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    mul_left_comm _ (-(1 / 2) : ℝ), integral_const_mul, ← Finset.mul_sum] at h
  rw [M.energyFormH1_sub_eq_sum_sub_of_ae_eq_polynomialEvalₗ ha hu huh w, sub_eq_add_neg,
    ← neg_mul]
  simp only [← polynomialEvalₗ_normalFluxJump, residualIndicatorSq_def]
  refine h.trans_eq ?_
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- **The residual bound.** For a dimension `d ≥ 1`, a degree `k ≥ 1` and a shape constant `σ` there
is `C ≥ 0` such that the following holds on every mesh of dimension `d` with connected stars and
`h_K ≤ σ ρ_K`. Let `a` equal on each open cell a constant matrix `D i`, let `u ∈ H¹(Ω)` satisfy
`∫_Ω (a ∇u) · ∇w = ∫_Ω f w` for all `w ∈ H¹₀(Ω)`, and let `u_h ∈ H¹(Ω)` equal a polynomial `q i` on
each cell. Then every `v ∈ H¹₀(Ω)` has an approximation `v_h ∈ H¹₀(Ω)` in the Lagrange space of
degree `k` with `a(u - u_h, v - v_h)² ≤ C (∑_K η_K²) ‖∇v‖²`, where `η_K²` are the squared residual
indicators of `u_h`. Neither boundary values nor ellipticity are used, the degrees of the `q i` are
arbitrary, and `u_h` need not be a Galerkin solution. -/
theorem exists_sq_energyFormH1_sub_le_mul_sum (d : ℕ) [NeZero d] (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, ∀ x ∈ (M.cell i).cellOpen, a x = D i) →
      ∀ (f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : W1p volume M.domainOpens 2) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ),
      (∀ w : W1p0 volume M.domainOpens 2,
        energyFormH1 a 0 0 u (w : W1p volume M.domainOpens 2) = dirichletForcing f w) →
      (∀ i, W1p.value uh =ᵐ[volume.restrict (M.cell i).closedInterior]
        polynomialEvalₗ (Fin d) (q i)) →
      ∀ v : W1p0 volume M.domainOpens 2, ∃ vh ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        energyFormH1 a 0 0 (u - uh)
            ((v - vh : W1p0 volume M.domainOpens 2) : W1p volume M.domainOpens 2) ^ 2 ≤
          C * (∑ i, M.residualIndicatorSq D q f i) *
            ‖W1p.gradient (v : W1p volume M.domainOpens 2)‖ ^ 2 := by
  classical
  obtain _ | n := d
  · exact absurd rfl (NeZero.ne 0)
  obtain ⟨C, hC, happrox⟩ := exists_mem_lagrangeSubmoduleW1p0_integral_sq_le (n := n) hk σ
  set N : ℝ := (((n + 1 + 1) * ⌊(1 + 2 * σ) ^ (n + 1)⌋₊ : ℕ) : ℝ)
  refine ⟨(((n + 2 : ℕ) : ℝ) + 1) * C * (N * N), by positivity,
    fun M hσ hM a D ha f u uh q hu huh v ↦ ?_⟩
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
  refine (M.sq_energyFormH1_sub_le_sum_mul_sum ha hu huh (v - vh) hC
    (fun i ↦ sq_nonneg (G i)) (fun i ↦ (hloc i).1) fun i ↦ (hloc i).2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (by positivity))
    (Finset.sum_nonneg fun i _ ↦ M.residualIndicatorSq_nonneg D q f i)).trans_eq ?_
  ring

/-- **Reliability of the residual error estimator.** For a dimension `d ≥ 1`, a degree `k ≥ 1` and
a shape constant `σ` there is `C ≥ 0` such that the following holds on every mesh of dimension `d`
with connected stars and `h_K ≤ σ ρ_K`. Let `u ∈ H¹₀(Ω)` be the weak solution of `-div (a ∇u) = f`
with a uniformly elliptic coefficient `a` that is constant on each cell, and let `u_h` be its
Galerkin approximation in the Lagrange space of degree `k` with zero boundary values, equal to the
polynomial `q i` on each cell. Then `‖∇(u - u_h)‖² ≤ C / lam² ∑_K η_K²`, where `η_K²` are the
squared residual indicators of `u_h` and `lam` is the lower ellipticity constant of `a`. The
constant `C` depends only on `d`, `k` and `σ`, not on the coefficient. -/
theorem exists_residual_reliability (d : ℕ) [NeZero d] (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ (lam Lam : ℝ) (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (D : Fin M.numCells → Matrix (Fin d) (Fin d) ℝ),
      UniformlyEllipticOn (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) a lam Lam →
      (∀ i, ∀ x ∈ (M.cell i).cellOpen, a x = D i) →
      ∀ (f : Lp ℝ 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : W1p0 volume M.domainOpens 2) (q : Fin M.numCells → MvPolynomial (Fin d) ℝ),
      IsWeakSolutionDirichlet a 0 0 f u →
      IsGalerkinSolution a 0 0 f (M.lagrangeSubmoduleW1p0 k M.domainOpens 2) uh →
      (∀ i, W1p.value (uh : W1p volume M.domainOpens 2) =ᵐ[
        volume.restrict (M.cell i).closedInterior] polynomialEvalₗ (Fin d) (q i)) →
      ‖W1p.gradient ((u : W1p volume M.domainOpens 2) - (uh : W1p volume M.domainOpens 2))‖ ^ 2 ≤
        C / lam ^ 2 * ∑ i, M.residualIndicatorSq D q f i := by
  obtain ⟨C, hC, hres⟩ := exists_sq_energyFormH1_sub_le_mul_sum d hk σ
  refine ⟨C, hC, fun M hσ hM lam Lam a D hell ha f u uh q hu huh hq ↦ ?_⟩
  obtain ⟨vh, hvh, h⟩ :=
    hres M hσ hM a D ha f u uh q hu.energyFormH1_eq_dirichletForcing hq (u - uh)
  have ham := M.aestronglyMeasurable_of_forall_mem_cellOpen_eq ha
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) :=
    hell.memLp_energyIntegrand_zero_zero ham
  -- By Galerkin orthogonality the energy of the error is its residual at `u - u_h - v_h`.
  rw [Submodule.coe_sub, energyFormH1_sub_right hcoeff,
    huh.energyFormH1_sub_eq_zero hcoeff hu hvh, sub_zero, Submodule.coe_sub] at h
  have hcoer := hell.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) ham
    aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
    ((u : W1p volume M.domainOpens 2) - (uh : W1p volume M.domainOpens 2))
  set e := ‖W1p.gradient ((u : W1p volume M.domainOpens 2) - (uh : W1p volume M.domainOpens 2))‖
  have hlam := hell.pos
  have hη : 0 ≤ ∑ i, M.residualIndicatorSq D q f i :=
    Finset.sum_nonneg fun i _ ↦ M.residualIndicatorSq_nonneg D q f i
  rw [div_mul_eq_mul_div]
  refine le_div_of_mul_sq_le_mul (by positivity) (by positivity) (sq_nonneg e) ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hcoer 2).trans h

end TauCeti.SimplicialMesh
