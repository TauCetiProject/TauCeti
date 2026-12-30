/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Rate
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Sobolev
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Approximation
import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Divergence.Error
import TauCeti.NumericalAnalysis.FiniteElement.SobolevSeminorm
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure

/-!
# Convergence of the Raviart–Thomas mixed Poisson method

The canonical Sobolev interpolant approximates the exact flux to order `r` for
`1 ≤ r ≤ k + 1`. Its divergence is the broken orthogonal projection of the load
by `SimplicialMesh.existsUnique_isW1pRaviartThomasInterpolant_mem_rtDivergenceGraph`,
so it is admissible in `SimplicialMesh.IsMixedPoissonSolution.norm_sub_flux_le`.
Consequently the flux rate requires higher regularity only of the flux.

`TauCeti.exists_mixedPoisson_rate` gives all three L² estimates with a common
constant on shape-regular meshes of a fixed domain. The pressure estimate also
uses the regularity of the pressure and depends on the domain diameter. The
divergence estimate uses only the regularity of the load.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Theorem 51.16 (ii), pp. 388–389.
-/

public section

open MeasureTheory MvPolynomial TopologicalSpace

namespace TauCeti.SimplicialMesh

open PDE

section Interpolation

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The conforming Raviart–Thomas interpolant of a field with Hᵐ⁺¹ components has
L² error of order `m + 1` for `m ≤ k`, uniformly over meshes with shape bound `ρ`. -/
theorem exists_norm_sub_le_of_isW1pRaviartThomasInterpolant {m k : ℕ} (hm : m ≤ k) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh (n + 1),
      (∀ i, (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball) →
      ∀ (s : Lp E 2 (volume.restrict M.domainOpens))
        (u : Fin (n + 1) → Wkp volume M.domainOpens 2 (m + 1)),
      (∀ l, Wkp.value (m + 1) (u l) =ᵐ[volume.restrict M.domainOpens] fun x ↦ s x l) →
      ∀ v : Fin M.numCells → raviartThomas (Fin (n + 1)) ℝ k,
      (∀ i, (M.cell i).IsW1pRaviartThomasInterpolant finrank_euclideanSpace_fin
        ENNReal.ofNat_ne_top
        (fun l ↦ W1p.restrictL (M.cellOpen_le_domainOpens i) (Wkp.firstOrder m (u l))) (v i)) →
      ‖s - M.brokenPolyFieldToL2 (fun i ↦ (v i).val)‖ ≤
        C * M.meshSize ^ (m + 1) * ∑ l, Wkp.seminorm (m + 1) (m + 1) le_rfl (u l) := by
  obtain ⟨B, hB, hlocal⟩ :=
    exists_integral_sum_sub_sq_le_of_raviartThomas_moments (n := n) ρ k m hm
  refine ⟨√B, Real.sqrt_nonneg _, fun M hρ s u hu v hv ↦ ?_⟩
  let w := fun i l ↦ Wkp.restrictL (M.cellOpen_le_domainOpens i) (m + 1) (u l)
  have hcell (i : Fin M.numCells) :
      (∫ x in (M.cell i).closedInterior,
        ∑ l, (s x l - polynomialEvalₗ _ ((v i).val l) x) ^ 2) ≤
      B * ∑ l, ((M.cell i).cellDiam ^ (m + 1) *
        Wkp.seminorm (m + 1) (m + 1) le_rfl (w i l)) ^ 2 := by
    have h := hlocal (M.cell i) (hρ i) (w i) _ (v i).property
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    have hi := hv i
    simp only [← Wkp.firstOrder_restrictL] at hi
    have hc := hi.cell
    simp only [Wkp.value_firstOrder] at hc
    simp only [mul_pow, ← Finset.mul_sum, ← mul_assoc]
    refine le_of_eq_of_le (integral_congr_ae ?_) (h hi.facet hc)
    rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
      ← Affine.Simplex.coe_cellOpen]
    filter_upwards [ae_all_iff.mpr fun l ↦
      (Wkp.value_restrictL_ae (M.cellOpen_le_domainOpens i) (m + 1) (u l)).trans
        (ae_restrict_of_ae_restrict_of_subset (M.cellOpen_le_domainOpens i) (hu l))] with x hx
    simp only [w, hx]
  -- Sum over cells for each component before taking the square root.
  have hs (l) := M.sum_cellDiam_pow_mul_seminorm_rpow_le ENNReal.ofNat_ne_top
    (m + 1) le_rfl (u l)
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcell i
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  have htotal := hsum.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hs l) hB)
  have hM := M.meshSize_nonneg
  have hpos (l) := apply_nonneg (Wkp.seminorm (m + 1) (m + 1) le_rfl) (u l)
  apply le_of_sq_le_sq _ (by positivity)
  rw [M.norm_sub_brokenPolyFieldToL2_sq, mul_pow, mul_pow, Real.sq_sqrt hB, mul_assoc]
  refine htotal.trans ?_
  simp only [mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_sq_le_sq_sum_of_nonneg fun l _ ↦ hpos l) (sq_nonneg _)) hB

end Interpolation

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

/-- **Flux rate for symmetric compliance.** If the flux has Hʳ components,
`1 ≤ r ≤ k + 1`, then its L² error is of order `r`. The estimate is independent
of the regularity of the pressure and load, and displays the dependence on the
ellipticity constants separately from the approximation constant. -/
theorem IsMixedPoissonSolution.exists_norm_sub_flux_le {k r : ℕ} (hr : 1 ≤ r)
    (hrk : r ≤ k + 1) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ ρ * (M.cell i).cellInball) →
      ∀ {A : E → Matrix (Fin d) (Fin d) ℝ} {g : E → ℝ}
        {σ : Fin M.numCells → Fin d → P} {p : Fin M.numCells → P},
      M.IsMixedPoissonSolution k A g σ p →
      AEStronglyMeasurable A (volume.restrict M.domainOpens) →
      ∀ {lam Lam : ℝ}, UniformlyEllipticOn M.domainOpens A lam Lam →
      (∀ᵐ x ∂volume.restrict M.domainOpens, (A x).IsSymm) →
      ∀ (s : Lp E 2 (volume.restrict M.domainOpens))
        (w : Lp ℝ 2 (volume.restrict M.domainOpens)),
      HasWeakDivergenceOn volume M.domainOpens s g →
      (∀ (v : Lp E 2 (volume.restrict M.domainOpens)) (q : Lp ℝ 2 (volume.restrict M.domainOpens)),
        HasWeakDivergenceOn volume M.domainOpens v q →
        (∫ x in M.domainOpens, (matrixBilinearForm (A x) (v x) (s x) - q x * w x)) = 0) →
      ∀ u : Fin d → Wkp volume M.domainOpens 2 r,
      (∀ l, Wkp.value r (u l) =ᵐ[volume.restrict M.domainOpens] fun x ↦ s x l) →
      ‖s - M.brokenPolyFieldToL2 σ‖ ≤
        √(Lam / lam) * C * M.meshSize ^ r * ∑ l, Wkp.seminorm r r le_rfl (u l) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨C, hC, happ⟩ :=
    exists_norm_sub_le_of_isW1pRaviartThomasInterpolant (n := n) (Nat.le_of_succ_le_succ hrk) ρ
  refine ⟨C, hC, fun M hρ A g σ p h hm lam Lam hA hsym s w hg hw u hu ↦ ?_⟩
  have hdiv := hg.congr_ae .rfl h.memLp.coeFn_toLp.symm
  obtain ⟨v, hv, hgraph⟩ :=
    (M.existsUnique_isW1pRaviartThomasInterpolant_mem_rtDivergenceGraph k ENNReal.ofNat_ne_top
      (fun l ↦ Wkp.firstOrder m (u l)) (by simpa only [Wkp.value_firstOrder] using hu)
      hdiv).exists
  refine (h.norm_sub_flux_le hm hw hA hsym hgraph).trans ?_
  rw [mul_assoc (√(Lam / lam)) C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (happ M hρ s u hu v hv) (Real.sqrt_nonneg _)

end TauCeti.SimplicialMesh

namespace TauCeti

open PDE SimplicialMesh.IsMixedPoissonSolution

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Error rates for the mixed Poisson method** (Ern–Guermond II, Theorem 51.16 (ii)).
For `1 ≤ r ≤ k + 1`, one constant controls the order-`r` errors in flux, divergence and
pressure on every mesh family of shape bound `ρ` covering `Ω`. It is uniform in the
symmetric compliance with ellipticity bounds `lam`, `Lam`. The functions `u`, `f` and `w`
are the Hʳ representatives of the flux components, load and pressure, respectively. -/
theorem exists_mixedPoisson_rate {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k + 1)
    (ρ lam Lam : ℝ) (Ω : Opens E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : E → Matrix (Fin d) (Fin d) ℝ},
      UniformlyEllipticOn Ω A lam Lam → AEStronglyMeasurable A (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict Ω, (A x).IsSymm) →
      ∀ T : ℕ → SimplicialMesh d, (∀ n, (T n).domainOpens = Ω) → IsShapeRegular T ρ →
      ∀ (s : Lp E 2 (volume.restrict Ω)) (g : E → ℝ)
        (u : Fin d → Wkp volume Ω 2 r) (f w : Wkp volume Ω 2 r),
      HasWeakDivergenceOn volume Ω s g →
      (∀ (v : Lp E 2 (volume.restrict Ω)) (q : Lp ℝ 2 (volume.restrict Ω)),
        HasWeakDivergenceOn volume Ω v q →
        (∫ x in Ω, (matrixBilinearForm (A x) (v x) (s x) - q x * Wkp.value r w x)) = 0) →
      (∀ l, Wkp.value r (u l) =ᵐ[volume.restrict Ω] fun x ↦ s x l) →
      Wkp.value r f =ᵐ[volume.restrict Ω] g →
      ∀ n σ p, (T n).IsMixedPoissonSolution k A g σ p →
        √(∑ i, ∫ x in ((T n).cell i).closedInterior,
            ∑ l, (s x l - polynomialEvalₗ (Fin d) (σ i l) x) ^ 2) ≤
          C * (T n).meshSize ^ r * ∑ l, Wkp.seminorm r r le_rfl (u l) ∧
        √(∑ i, ∫ x in ((T n).cell i).closedInterior,
            (g x - polynomialEvalₗ (Fin d) (polyDivergence (σ i)) x) ^ 2) ≤
          C * (T n).meshSize ^ r * Wkp.seminorm r r le_rfl f ∧
        √(∑ i, ∫ x in ((T n).cell i).closedInterior,
            (Wkp.value r w x - polynomialEvalₗ (Fin d) (p i) x) ^ 2) ≤
          C * (T n).meshSize ^ r *
            ((∑ l, Wkp.seminorm r r le_rfl (u l)) + Wkp.seminorm r r le_rfl w) := by
  obtain ⟨B, _, hflux⟩ := exists_norm_sub_flux_le (d := d) hr hrk ρ
  obtain ⟨D, hD, hdiv⟩ := exists_polyDivergence_error_le (d := d) ρ r
  obtain ⟨P, hP, hpressure⟩ := exists_norm_sub_pressure_le (d := d) hrk ρ
  let F := √(Lam / lam) * B
  let C := max (max F D) (max P (P * Metric.diam (Ω : Set E) * |Lam| * F))
  refine ⟨C, hD.trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun {A} hA hm hsym T hT hρ s g u f w hg hw hu hf n σ p h ↦ ?_⟩
  obtain rfl := hT n
  have hcell (i) : ((T n).cell i).cellDiam ≤ ρ * ((T n).cell i).cellInball := by
    simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.mp hρ n i
  have hs := hflux (T n) hcell h hm hA hsym s _ hg hw u hu
  have ht := (T n).meshSize_nonneg
  refine ⟨?_, ?_, ?_⟩
  · rw [← (T n).norm_sub_brokenPolyFieldToL2_sq, Real.sqrt_sq (norm_nonneg _)]
    refine hs.trans ?_
    gcongr
    exact (le_max_left F D).trans (le_max_left _ _)
  · refine (hdiv (T n) hcell k hrk h f hf).trans ?_
    gcongr
    exact (le_max_right F D).trans (le_max_left _ _)
  · have hb : ∀ᵐ x ∂volume.restrict (T n).domainOpens, ‖matrixBilinearForm (A x)‖ ≤ Lam :=
      ae_restrict_of_forall_mem (T n).domainOpens.isOpen.measurableSet
        fun _ hx ↦ hA.opNorm_matrixBilinearForm_le hx
    have he := (T n).norm_sub_brokenPolyToLp_sq (Lp.memLp (Wkp.value r w)) p
    rw [Lp.toLp_coeFn] at he
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
    refine (hpressure (T n) hcell h hm hb s w hw).trans ?_
    -- Transfer the flux rate to the pressure and collect its two coefficients.
    rw [mul_add, mul_add, add_comm]
    refine add_le_add ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by positivity)) hP).trans ?_) ?_
    · simp only [← mul_assoc]
      gcongr
      rw [← (T n).closure_domainOpens, Metric.diam_closure]
      simp [C, F, le_max_iff, mul_assoc]
    · rw [← mul_assoc]
      gcongr
      exact (le_max_left P _).trans (le_max_right _ _)

end TauCeti
