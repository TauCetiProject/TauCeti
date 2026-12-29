/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.MixedPoisson
import TauCeti.Analysis.InnerProductSpace.Projection.Inner
import TauCeti.Analysis.PDE.EnergyForm.L2
import TauCeti.MeasureTheory.Function.L2Space.Integral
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
  refine (M.setIntegral_domainOpens_eq_sum (hi.mono_set M.domainOpens_subset_domain)).trans ?_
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

private theorem galerkin_orthogonality
    (hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam)
    (v : V) (q : W) (hv : (v, q) ∈ M.rtDivergenceGraph k) :
    energyFormL2 hmeas hb (s - M.brokenPolyFieldToL2 σ) v = ⟪q, r - M.brokenPolyToLp 2 p⟫ := by
  have hd : HasWeakDivergenceOn volume M.domainOpens v q := by
    obtain ⟨τ, hτ, rfl, rfl⟩ := M.mem_rtDivergenceGraph_iff.mp hv
    exact M.hasWeakDivergenceOn_of_mem_rtFamilies hτ (M.coeFn_brokenPolyFieldToL2 τ)
      (M.coeFn_brokenPolyToLp 2 _)
  have hi := MemLp.integrable_bilinear_apply (𝕜 := ℝ) (p := 2) (q := 2)
    (memLp_top_matrixBilinearForm hmeas hb) (Lp.memLp v) (Lp.memLp s)
  have he := hweak v q hd
  rw [integral_sub (g := fun x ↦ q x * r x) hi
    ((Lp.memLp q).integrable_mul (Lp.memLp r)), sub_eq_zero] at he
  rw [map_sub, sub_apply, energyFormL2_apply, energyFormL2_apply, h.flux_eq_inner hv, he,
    inner_sub_right, L2.inner_eq_integral_mul (d := r) (Filter.EventuallyEq.refl _ _)]

/-- **Flux comparison for symmetric compliance.** For every field `v` in the global
Raviart–Thomas space of degree `k` whose divergence equals the projected load, the L²
flux error is at most `√(Lam / lam)` times the L² error of `v`. No discrete inf-sup
constant enters this bound. -/
theorem norm_sub_flux_le {lam : ℝ} (hC : UniformlyEllipticOn Ω C lam Lam)
    (hsymm : ∀ᵐ x ∂μ, (C x).IsSymm) {v : V}
    (hv : (v, (M.brokenPolyLp 2 k).starProjection (h.memLp.toLp g)) ∈ M.rtDivergenceGraph k) :
    ‖s - M.brokenPolyFieldToL2 σ‖ ≤ √(Lam / lam) * ‖s - v‖ := by
  have hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam :=
    ae_restrict_of_forall_mem M.domainOpens.isOpen.measurableSet fun _ hx ↦
      hC.opNorm_matrixBilinearForm_le hx
  let A := energyFormL2 hmeas hb
  have hA : ‖A‖ ≤ |Lam| := norm_energyFormL2_le hmeas hb
  have hcoer := mul_norm_sq_le_energyFormL2 hmeas hb
    (ae_restrict_of_forall_mem M.domainOpens.isOpen.measurableSet fun _ hx ↦ hC.lower_bound hx)
  rw [abs_of_nonneg hC.upper_nonneg] at hA
  have hsym := energyFormL2_comm_of_isSymm_ae hmeas hb hsymm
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
    rw [Submodule.coe_zero, sub_zero, h.galerkin_orthogonality hmeas hweak hb _ _ hw,
      inner_zero_left]
  have hest := A.norm_sub_le_of_coercive_of_symm X hC.pos hcoer hsym ho
  rw [Submodule.coe_zero, sub_zero] at hest
  have hd := Metric.infDist_le_dist_of_mem (x := s - M.brokenPolyFieldToL2 σ) hdiff
  rw [dist_eq_norm, sub_sub_sub_cancel_right] at hd
  have hlam := hC.pos
  exact hest.trans (by gcongr; exact Metric.infDist_nonneg)

/-- Testing the projected pressure error against a discrete divergence costs at most
the essential compliance bound times the L² flux error and the L² test norm. -/
theorem inner_starProjection_sub_pressure_le (hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam)
    {v : V} {q : W} (hv : (v, q) ∈ M.rtDivergenceGraph k) :
    ⟪q, (M.brokenPolyLp 2 k).starProjection r - M.brokenPolyToLp 2 p⟫ ≤
      |Lam| * ‖s - M.brokenPolyFieldToL2 σ‖ * ‖v‖ := by
  have hq : q ∈ M.brokenPolyLp 2 k := (M.rtDivergenceGraph_le_prod k hv).2
  rw [inner_sub_right, Submodule.inner_starProjection_right_of_mem hq, ← inner_sub_right,
    ← h.galerkin_orthogonality hmeas hweak hb v q hv]
  refine (Real.le_norm_self _).trans (((energyFormL2 hmeas hb).le_opNorm₂ _ _).trans ?_)
  gcongr
  exact norm_energyFormL2_le hmeas hb

/-- **Pressure comparison.** Suppose the projected pressure minus the computed pressure
has a discrete divergence lift of L² norm at most `D` times the L² norm of that difference.
Then the squared L² pressure error is at most the squared L² projection error of the exact
pressure plus `(Lam * D) ^ 2` times the squared L² flux error. Only an essential upper bound
is required on the measurable compliance. -/
theorem norm_sub_pressure_sq_le (hb : ∀ᵐ x ∂μ, ‖matrixBilinearForm (C x)‖ ≤ Lam)
    {v : V} {D : ℝ}
    (hv : (v, (M.brokenPolyLp 2 k).starProjection r - M.brokenPolyToLp 2 p) ∈
      M.rtDivergenceGraph k)
    (hD : ‖v‖ ≤ D * ‖(M.brokenPolyLp 2 k).starProjection r - M.brokenPolyToLp 2 p‖) :
    ‖r - M.brokenPolyToLp 2 p‖ ^ 2 ≤ ‖r - (M.brokenPolyLp 2 k).starProjection r‖ ^ 2 +
      (Lam * D * ‖s - M.brokenPolyFieldToL2 σ‖) ^ 2 := by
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
  have htest := h.inner_starProjection_sub_pressure_le hmeas hweak hb hv
  rw [real_inner_self_eq_norm_sq] at htest
  have hsq : (Lam * D * ‖s - M.brokenPolyFieldToL2 σ‖) ^ 2 =
      (|Lam| * D * ‖s - M.brokenPolyFieldToL2 σ‖) ^ 2 := by simp only [mul_pow, sq_abs]
  rw [hsq]
  refine pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_right ?_ hpos) 2
  calc
    ‖q‖ * ‖q‖ ≤ |Lam| * ‖s - M.brokenPolyFieldToL2 σ‖ * ‖v‖ := by rwa [← sq]
    _ ≤ |Lam| * ‖s - M.brokenPolyFieldToL2 σ‖ * (D * ‖q‖) := by gcongr
    _ = _ := by ring

end TauCeti.SimplicialMesh.IsMixedPoissonSolution
