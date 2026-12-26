/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.MixedPoisson
import TauCeti.Analysis.PDE.EnergyForm.Measurability
import TauCeti.MeasureTheory.Function.L2Space.Integral
import TauCeti.MeasureTheory.Function.Lp.BilinearMap
import TauCeti.NumericalAnalysis.FiniteElement.HDivConformity
import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import TauCeti.NumericalAnalysis.Galerkin.QuasiOptimality

/-!
# Flux and pressure comparison for the mixed Poisson method

The discrete flux has prescribed divergence, the broken L² projection of the load.
Differences of admissible fluxes are therefore divergence-free. On this subspace the
pressure term drops out of Galerkin orthogonality, so the symmetric Céa estimate gives
a flux comparison constant of `√(Λ / λ)` independent of the pressure space's stability.

For the pressure, the part of the error orthogonal to the discrete space is exactly
the projection error. Testing with a lift of the remaining part bounds it in terms of
the flux error. Both comparisons use the discrete divergence graph in the ambient L²
spaces, so they apply to weak solutions without pointwise traces.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemma 50.2, p. 365, and Theorem 51.16, pp. 388–389.
-/

public section

open MeasureTheory MvPolynomial
open scoped RealInnerProductSpace ENNReal

namespace TauCeti.SimplicialMesh.IsMixedPoissonSolution

open PDE

variable {d : ℕ} [NeZero d] {M : SimplicialMesh d} {k : ℕ}
  {C : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {g : EuclideanSpace ℝ (Fin d) → ℝ}
  {σ : Fin M.numCells → Fin d → MvPolynomial (Fin d) ℝ}
  {p : Fin M.numCells → MvPolynomial (Fin d) ℝ}
  (h : M.IsMixedPoissonSolution k C g σ p)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Ω" => (M.domainOpens : Set E)
local notation "μ" => volume.restrict Ω
local notation "V" => Lp E 2 μ
local notation "W" => Lp ℝ 2 μ

include h

/-- The discrete constitutive equation in the ambient L² spaces. The test field and its
divergence are any pair in the Raviart–Thomas divergence graph. -/
theorem flux_eq_inner {v : V} {q : W} (hv : (v, q) ∈ M.rtDivergenceGraph k) :
    (∫ x in Ω, matrixBilinearForm (C x) (v x) (M.brokenPolyFieldToL2 σ x)) =
      ⟪q, M.brokenPolyToLp 2 p⟫ := by
  obtain ⟨τ, hτ, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp hv
  let F (x : E) := matrixBilinearForm (C x) (M.brokenPolyFieldToL2 τ x)
    (M.brokenPolyFieldToL2 σ x)
  have he (i : Fin M.numCells) : F =ᵐ[volume.restrict (M.cell i).closedInterior]
      fun x ↦ ∑ l, ∑ m, C x l m * polynomialEvalₗ (Fin d) (σ i m) x *
        polynomialEvalₗ (Fin d) (τ i l) x := by
    filter_upwards [M.coeFn_brokenPolyFieldToL2 τ i, M.coeFn_brokenPolyFieldToL2 σ i]
      with x ht hs
    dsimp only [F]
    rw [matrixBilinearForm_apply_eq_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ht l, hs m, mul_comm, mul_comm (polynomialEvalₗ _ (τ i l) x), ← mul_assoc]
  have hi : IntegrableOn F M.domain := M.integrableOn_domain_iff.mpr fun i ↦
    (h.integrableOn_compliance τ hτ i).congr (he i).symm
  have hf := h.flux_eq τ hτ
  have hp (i : Fin M.numCells) := (M.cell i).integrableOn_polynomialEvalₗ_mul
    (polyDivergence (τ i)) (p i)
  simp only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hp
  simp only [integral_sub (h.integrableOn_compliance τ hτ _) (hp _),
    Finset.sum_sub_distrib, sub_eq_zero] at hf
  rw [M.inner_eq_sum_setIntegral_mul (M.coeFn_brokenPolyToLp 2 _)
    (M.coeFn_brokenPolyToLp 2 p), ← hf]
  have hsum : (∫ x in Ω, F x) = ∑ i, ∫ x in (M.cell i).closedInterior, F x := by
    rw [M.restrict_domainOpens, M.restrict_domain, integral_sum_measure (M.restrict_domain ▸ hi),
      tsum_fintype]
  refine hsum.trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (he i)

variable {Lam : ℝ}
  (hmeas : AEStronglyMeasurable C (volume.restrict M.domainOpens))
  {s : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict M.domainOpens)}
  {r : Lp ℝ 2 (volume.restrict M.domainOpens)}
  (hweak : ∀ v : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict M.domainOpens),
    ∀ q : Lp ℝ 2 (volume.restrict M.domainOpens),
    HasWeakDivergenceOn volume M.domainOpens v q →
    (∫ x in M.domainOpens, (matrixBilinearForm (C x) (v x) (s x) - q x * r x)) = 0)

include hmeas hweak

-- Realize the compliance form with the trial field first, as in Céa's lemma.
private theorem exists_form_galerkin_orthogonality
    (hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam) :
    ∃ A : V →L[ℝ] StrongDual ℝ V, ‖A‖ ≤ |Lam| ∧
      (∀ lam, UniformlyEllipticOn Ω C lam Lam → ∀ v, lam * ‖v‖ ^ 2 ≤ A v v) ∧
      (∀ u v, A u v = ∫ x in Ω, matrixBilinearForm (C x) (v x) (u x)) ∧
      ∀ v q, (v, q) ∈ M.rtDivergenceGraph k →
        A (s - M.brokenPolyFieldToL2 σ) v = ⟪q, r - M.brokenPolyToLp 2 p⟫ := by
  have hΩ : ∀ᵐ x ∂μ, x ∈ Ω := ae_restrict_mem M.domainOpens.isOpen.measurableSet
  have hB := memLp_top_matrixBilinearForm hmeas hb
  let B := hB.toLp (fun x ↦ matrixBilinearForm (C x))
  have hcoe : B =ᵐ[μ] fun x ↦ matrixBilinearForm (C x) := MemLp.coeFn_toLp hB
  let A := (lpBilinearMap (p := 2) (q := 2) μ B).flip
  have happ (u v : V) : A u v = ∫ x in Ω, matrixBilinearForm (C x) (v x) (u x) := by
    dsimp only [A]
    rw [ContinuousLinearMap.flip_apply, lpBilinearMap_apply]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    simp only [hx]
  refine ⟨A, ?_, ?_, happ, ?_⟩
  · dsimp only [A]
    rw [ContinuousLinearMap.opNorm_flip]
    refine (norm_lpBilinearMap_le μ B).trans (Lp.norm_le_of_ae_bound_top (abs_nonneg _) ?_)
    filter_upwards [hb, hcoe] with x hx he
    simpa only [he] using hx.trans (le_abs_self _)
  · intro lam hC v
    dsimp only [A]
    rw [ContinuousLinearMap.flip_apply]
    refine mul_norm_sq_le_lpBilinearMap B ?_ v
    filter_upwards [hΩ, hcoe] with x hx he
    intro w
    simpa only [he, matrixBilinearForm_self] using hC.lower_bound hx w
  · intro v q hv
    have hd : HasWeakDivergenceOn volume M.domainOpens v q := by
      obtain ⟨τ, hτ, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp hv
      exact M.hasWeakDivergenceOn_of_mem_rtFamilies hτ (M.coeFn_brokenPolyFieldToL2 τ)
        (M.coeFn_brokenPolyToLp 2 _)
    have hi := MemLp.integrable_bilinear_apply (𝕜 := ℝ) (p := 2) (q := 2)
      hB (Lp.memLp v) (Lp.memLp s)
    have he := hweak v q hd
    rw [integral_sub (g := fun x ↦ q x * r x) hi
      ((Lp.memLp q).integrable_mul (Lp.memLp r)), sub_eq_zero] at he
    rw [map_sub, sub_apply, happ, happ, h.flux_eq_inner hv, he,
      inner_sub_right, L2.inner_eq_integral_mul (d := r) (Filter.EventuallyEq.refl _ _)]

/-- **Flux comparison for symmetric compliance.** For every conforming comparison
with divergence equal to the projected load, the flux error is bounded by its L²
approximation error times the square root of the ellipticity ratio. No discrete
inf-sup constant enters this bound. -/
theorem norm_sub_flux_le {lam : ℝ} (hC : UniformlyEllipticOn Ω C lam Lam)
    (hsymm : ∀ᵐ x ∂μ, (C x).IsSymm) {v : V}
    (hv : (v, (M.brokenPolyLp 2 k).starProjection (h.memLp.toLp g)) ∈ M.rtDivergenceGraph k) :
    ‖s - M.brokenPolyFieldToL2 σ‖ ≤ √(Lam / lam) * ‖s - v‖ := by
  have hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam :=
    ae_restrict_of_forall_mem M.domainOpens.isOpen.measurableSet fun _ hx ↦
      hC.opNorm_matrixBilinearForm_le hx
  obtain ⟨A, hA, hcoer, happ, horth⟩ := h.exists_form_galerkin_orthogonality hmeas hweak hb
  rw [abs_of_nonneg hC.upper_nonneg] at hA
  have hsym (u w : V) : A u w = A w u := by
    rw [happ, happ]
    refine integral_congr_ae ?_
    filter_upwards [hsymm] with x hx
    exact (matrixBilinearForm_transpose_apply (C x) (u x) (w x)).symm.trans
      (by rw [hx.eq])
  -- Translate the affine constraint by the computed flux.
  let X := (M.rtDivergenceGraph k).comap (LinearMap.inl ℝ V W)
  have hdiff : v - M.brokenPolyFieldToL2 σ ∈ X := by
    have hσ : (M.brokenPolyFieldToL2 σ, (M.brokenPolyLp 2 k).starProjection
        (h.memLp.toLp g)) ∈ M.rtDivergenceGraph k :=
      M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr
        ⟨h.flux_mem, h.starProjection_eq_polyDivergence.symm⟩
    rw [Submodule.mem_comap, LinearMap.inl_apply]
    simpa only [Prod.mk_sub_mk, sub_self] using (M.rtDivergenceGraph k).sub_mem hv hσ
  have ho (w : X) : A (s - M.brokenPolyFieldToL2 σ - ((0 : X) : V)) w = 0 := by
    have hw := w.property
    rw [Submodule.mem_comap, LinearMap.inl_apply] at hw
    rw [Submodule.coe_zero, sub_zero, horth _ _ hw, inner_zero_left]
  have hest := A.norm_sub_le_of_coercive_of_symm X hC.pos (hcoer lam hC) hsym ho
  rw [Submodule.coe_zero, sub_zero] at hest
  have hd := Metric.infDist_le_dist_of_mem (x := s - M.brokenPolyFieldToL2 σ) hdiff
  rw [dist_eq_norm, sub_sub_sub_cancel_right] at hd
  have hlam := hC.pos
  exact hest.trans (by gcongr; exact Metric.infDist_nonneg)

/-- **Pressure comparison.** A discrete lift of the difference between the projected
pressure and the computed pressure, with norm bounded by `D` times that difference,
controls the pressure error. The best approximation term has coefficient one in
squared norms. Only an essential upper bound is required on the measurable compliance. -/
theorem norm_sub_pressure_sq_le (hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam)
    {v : V} {D : ℝ}
    (hv : (v, (M.brokenPolyLp 2 k).starProjection r - M.brokenPolyToLp 2 p) ∈
      M.rtDivergenceGraph k)
    (hD : ‖v‖ ≤ D * ‖(M.brokenPolyLp 2 k).starProjection r - M.brokenPolyToLp 2 p‖) :
    ‖r - M.brokenPolyToLp 2 p‖ ^ 2 ≤ ‖r - (M.brokenPolyLp 2 k).starProjection r‖ ^ 2 +
      (Lam * D * ‖s - M.brokenPolyFieldToL2 σ‖) ^ 2 := by
  obtain ⟨A, hA, -, -, horth⟩ := h.exists_form_galerkin_orthogonality hmeas hweak hb
  let q := (M.brokenPolyLp 2 k).starProjection r - M.brokenPolyToLp 2 p
  have hq : q ∈ M.brokenPolyLp 2 k := (M.rtDivergenceGraph_le_prod k hv).2
  have hperp := Submodule.starProjection_inner_eq_zero r q hq
  have he : r - M.brokenPolyToLp 2 p = r - (M.brokenPolyLp 2 k).starProjection r + q := by
    simp only [q, sub_add_sub_cancel]
  rw [he, norm_add_sq_real, hperp, mul_zero, add_zero]
  refine add_le_add_right ?_ _
  rcases (norm_nonneg q).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_pow two_ne_zero]
    exact sq_nonneg _
  have htest := horth v q hv
  rw [he, inner_add_right, ← real_inner_comm q, hperp, zero_add,
    real_inner_self_eq_norm_sq] at htest
  have hsq : (Lam * D * ‖s - M.brokenPolyFieldToL2 σ‖) ^ 2 =
      (|Lam| * D * ‖s - M.brokenPolyFieldToL2 σ‖) ^ 2 := by simp only [mul_pow, sq_abs]
  rw [hsq]
  refine pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_right ?_ hpos) 2
  calc
    ‖q‖ * ‖q‖ = A (s - M.brokenPolyFieldToL2 σ) v := by rw [htest, sq]
    _ ≤ ‖A‖ * ‖s - M.brokenPolyFieldToL2 σ‖ * ‖v‖ :=
      (Real.le_norm_self _).trans (A.le_opNorm₂ _ _)
    _ ≤ |Lam| * ‖s - M.brokenPolyFieldToL2 σ‖ * (D * ‖q‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hD (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

end TauCeti.SimplicialMesh.IsMixedPoissonSolution
