/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient.Fourier
public import TauCeti.Analysis.Fourier.Multiplier.DeLeeuw
import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables

/-!
# Reverse transference along a dual lattice

Let `L` be a full period lattice in Euclidean space and put Haar probability on its quotient.
A symbol strongly continuous off zero is a Euclidean Fourier multiplier whenever its values on
successively finer copies of the dual lattice give uniformly bounded multipliers on mean-zero
Fourier polynomials of the quotient. More precisely, the Euclidean multiplier norm is bounded
by the liminf of the polynomial bounds along any positive mesh sequence tending to zero.

The Fourier modes are `Module.Basis.latticeFourier`; their frequencies are
`Module.Basis.dualLatticePoint`, the inverse transpose of the period basis applied to an integer
index. Circle coordinates identify the quotient measures, while linear coordinate invariance
of Euclidean multiplier norms cancels the determinant factors. No orthogonality or covolume
normalization of the period basis is required.

## References

* K. de Leeuw, *On Lᵖ multipliers*, Ann. of Math. (2) 81 (1965), 364–379.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2 and 5.7.
-/

public section

open MeasureTheory Filter Set UnitAddTorus
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {d X Y : Type*} [Fintype d] [Nonempty d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {L : AddSubgroup (EuclideanSpace ℝ d)} [DiscreteTopology L]
  [IsZLattice ℝ L.toIntSubmodule]
  (b : Module.Basis d ℤ L.toIntSubmodule)
  [MeasurableSpace (EuclideanSpace ℝ d ⧸ L)] [BorelSpace (EuclideanSpace ℝ d ⧸ L)]
  {μ : Measure (EuclideanSpace ℝ d ⧸ L)} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
  {m : EuclideanSpace ℝ d → X →L[ℂ] Y} {p : ℝ≥0∞}

/-- Reverse transference from mean-zero Fourier polynomials on the quotient by any full
period lattice. The Euclidean multiplier norm is at most the liminf of the bounds on the
sampled dual-lattice symbols, for any positive mesh sequence tending to zero. -/
theorem fourierMultiplierNorm_le_liminf_of_eLpNorm_sum_latticeFourier_smul_le
    (hp1 : 1 < p) (hp : p ≠ ∞) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {C : ℕ → ℝ≥0}
    (hC : ∀ k (s : Finset (d → ℤ)), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q •
        m (ε k • b.dualLatticePoint n) (c n)) p μ ≤
      C k * eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • c n) p μ) :
    fourierMultiplierNorm p m ≤ atTop.liminf fun k ↦ (C k : ℝ≥0∞) := by
  let A : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d :=
    ((b.ofZLatticeBasis ℝ L.toIntSubmodule).equivFunL.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : d ↦ ℝ)).symm).adjointEquiv
  have hcont (x : X) : ContinuousOn (fun ξ ↦ m (A ξ) x) {0}ᶜ :=
    (hm x).comp A.continuous.continuousOn (fun ξ hξ ↦ by simpa using hξ)
  have hb : ∀ k (s : Finset (d → ℤ)), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • m (A (ε k • latticePoint n)) (c n)) p volume ≤
      C k * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
    intro k s hs c
    simpa only [b.eLpNorm_sum_latticeFourier_smul, map_smul,
      Module.Basis.dualLatticePoint_def, A] using hC k s hs c
  have h := fourierMultiplierNorm_le_liminf_of_eLpNorm_sum_mFourier_smul_le
    hp1 hp hε hε0 hcont hb
  have hnorm : fourierMultiplierNorm p (fun ξ ↦ m (A ξ)) = fourierMultiplierNorm p m := by
    simpa only [add_zero] using fourierMultiplierNorm_comp_affine (p := p) m A 0
  rwa [hnorm] at h

/-- Uniform bounds on the mean-zero polynomial multipliers sampled on a full dual lattice
give a Euclidean multiplier with the same bound. The torus measure is Haar probability. -/
theorem fourierMultiplierBound_of_eLpNorm_sum_latticeFourier_smul_le
    (hp1 : 1 < p) (hp : p ≠ ∞) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {C : ℝ≥0}
    (hC : ∀ k (s : Finset (d → ℤ)), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q •
        m (ε k • b.dualLatticePoint n) (c n)) p μ ≤
      C * eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • c n) p μ) :
    FourierMultiplierBound p m C := by
  rw [fourierMultiplierBound_iff_norm_le]
  simpa only [liminf_const] using
    fourierMultiplierNorm_le_liminf_of_eLpNorm_sum_latticeFourier_smul_le
      b hp1 hp hε hε0 hm hC

end TauCeti
