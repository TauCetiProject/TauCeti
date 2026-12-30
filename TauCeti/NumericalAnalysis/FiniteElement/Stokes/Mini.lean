/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Bubble.Space
public import TauCeti.NumericalAnalysis.Galerkin.Mixed.Stokes.LipschitzDomain
import TauCeti.NumericalAnalysis.FiniteElement.Bubble.MiniElement
import TauCeti.NumericalAnalysis.FiniteElement.ConnectedStars

/-!
# Uniform Stokes stability of the MINI element

The scalar velocity space consists of zero-boundary functions represented by sums
of continuous piecewise affine functions and cell bubbles. The pressure space is the
continuous piecewise affine space, with the mean removed in the inf-sup condition.

Summing the squared componentwise gradient estimates gives a uniform bound for
the MINI Fortin operator on a shape-regular family of meshes. The criterion
`TopologicalSpace.Opens.IsUniformStokesStable.of_fortin_of_isLipschitzDomain`
then gives one inf-sup constant for the whole family.

## References

* D. N. Arnold, F. Brezzi and M. Fortin, *A stable finite element for the Stokes
  equations*, Calcolo 21 (1984), 337–344.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemma 54.5.
-/

public section

open MeasureTheory TopologicalSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

local notation "X" => EuclideanSpace ℝ (Fin d)

/-- **Uniform MINI inf-sup condition.** On any shape-regular family of meshes of a
connected Lipschitz domain, piecewise affine velocities enriched by cell bubbles
stably test continuous piecewise affine pressures of mean zero. The mesh diameters
need not be comparable across the domain. -/
theorem isUniformStokesStable_mini {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : (Ω : Set X).IsLipschitzDomain E) (hc : IsPreconnected (Ω : Set X))
    {T : ℕ → SimplicialMesh d} (hT : ∀ n, (T n).domainOpens = Ω)
    {σ : ℝ} (hσ : IsShapeRegular T σ) :
    letI : IsFiniteMeasure (volume.restrict (Ω : Set X)) := by rw [← hT 0]; infer_instance
    Ω.IsUniformStokesStable (fun n ↦ (T n).miniSubmoduleW1p0 Ω 2)
      (fun n ↦ (T n).lagrangeSubmoduleW1p 1 Ω 2) := by
  have hb : Bornology.IsBounded (Ω : Set X) := by
    rw [← hT 0]
    exact (T 0).isCompact_domain.isBounded.subset (T 0).domainOpens_subset_domain
  obtain ⟨C, hC, hF⟩ := exists_mini_fortin_norm_gradient_le (d := d) (p := 2) (by simp) σ
  refine Opens.IsUniformStokesStable.of_fortin_of_isLipschitzDomain hΩ hb hc hC ?_
  intro n u
  obtain rfl := hT n
  have hcell (j) : ((T n).cell j).cellDiam ≤ σ * ((T n).cell j).cellInball := by
    simpa only [Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def] using
      isShapeRegular_iff.mp hσ n j
  obtain ⟨v, hv, hpair, hgrad⟩ := hF (T n) hcell
    ((T n).hasConnectedStars_of_isLipschitzDomain hΩ) u
  refine ⟨v, fun j ↦ (T n).mem_miniSubmoduleW1p0_iff.mpr (hv j), ?_, ?_⟩
  · intro q hq
    obtain ⟨f, hf, hqf⟩ := (T n).mem_lagrangeSubmoduleW1p_iff.mp hq
    have hcongr (g : X → ℝ) :
        (∫ x in (T n).domainOpens, g x * W1p.value q x) =
          ∫ x in (T n).domainOpens, g x * f x :=
      integral_congr_ae (hqf.mono fun _ hx ↦ congrArg (_ * ·) hx)
    rw [hcongr, hpair f hf, ← hcongr]
  · -- Sum the componentwise estimates for an arbitrary input velocity.
    rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C), Finset.mul_sum]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgrad j) 2)

end TauCeti.SimplicialMesh
