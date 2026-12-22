/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.ZLattice.Quotient
public import TauCeti.Analysis.Fourier.Multiplier.Homogeneous
import TauCeti.Analysis.Fourier.Multiplier.AffineChangeOfVariables

/-!
# Transference along a dual lattice

Let `L` be a full period lattice in Euclidean space and put Haar probability on its quotient.
Euclidean Fourier multipliers and multipliers on Fourier polynomials of the quotient are related
in both directions.

* **Restriction.** For `1 ≤ p < ∞`, a Euclidean multiplier bound restricts to the dual lattice:
  at dual-lattice frequencies which are Lebesgue points of the tested orbits, the values of the
  symbol satisfy the same bound on Fourier polynomials of the quotient.
* **Reverse transference.** In positive dimension and for `1 < p < ∞`, a symbol strongly
  continuous off zero is a Euclidean Fourier multiplier whenever its values on successively finer
  copies of the dual lattice give uniformly bounded multipliers on mean-zero Fourier polynomials
  of the quotient. More precisely, the Euclidean multiplier norm is bounded by the liminf of the
  polynomial bounds along any positive mesh sequence tending to zero.
* **Homogeneous symbols.** For a symbol homogeneous of degree zero and strongly continuous off
  zero, `1 < p < ∞`, the Euclidean bound and the bound on all Fourier polynomials of the quotient
  are equivalent, with the same constant, when the zero mode is any value in the closed convex
  hull of the symbol off zero. In positive dimension both are also equivalent to the bound on
  mean-zero Fourier polynomials of the quotient; in dimension zero that bound is vacuous. In
  period coordinates the frequency map is the inverse transpose `A⁻ᵀ` of the period basis, and
  the spherical-average zero mode is the average of `θ ↦ m (A⁻ᵀ θ)` over the unit sphere.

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

variable {d X Y : Type*} [Fintype d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {L : AddSubgroup (EuclideanSpace ℝ d)} [DiscreteTopology L]
  [IsZLattice ℝ L.toIntSubmodule]
  [MeasurableSpace (EuclideanSpace ℝ d ⧸ L)] [BorelSpace (EuclideanSpace ℝ d ⧸ L)]
  {μ : Measure (EuclideanSpace ℝ d ⧸ L)} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
  {m : EuclideanSpace ℝ d → X →L[ℂ] Y} {p : ℝ≥0∞}

namespace TauCeti

/-! ### Restriction to the dual lattice -/

/-- **Restriction of Euclidean multipliers to a dual lattice.** Let `m` satisfy a Fourier
multiplier bound with constant `C` on Bochner `Lᵖ`, `1 ≤ p < ∞`. If the dual-lattice frequency
of each index `n ∈ s` is a Lebesgue point of the orbit `ξ ↦ m ξ (c n)`, with the value of `m`
there, then the dual-lattice values of `m` satisfy the same bound on the Fourier polynomial
`∑ₙ eₙ ⊗ c n` of the quotient. -/
theorem FourierMultiplierBound.eLpNorm_sum_latticeFourier_smul_symbol_dualLatticePoint_le
    {C : ℝ≥0} (h : FourierMultiplierBound p m C) (b : Module.Basis d ℤ L.toIntSubmodule)
    (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (s : Finset (d → ℤ)) (c : (d → ℤ) → X)
    (hc : ∀ n ∈ s, Tendsto (fun r ↦ ⨍ ξ in Metric.ball (b.dualLatticePoint n) r,
      ‖m ξ (c n) - m (b.dualLatticePoint n) (c n)‖) (𝓝[>] 0) (𝓝 0)) :
    eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • m (b.dualLatticePoint n) (c n)) p μ ≤
      C * eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • c n) p μ := by
  rw [b.eLpNorm_sum_latticeFourier_smul, b.eLpNorm_sum_latticeFourier_smul]
  simpa only [Module.Basis.dualLatticePoint_def, add_zero] using
    h.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le hp hp'
      (b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL.adjointEquiv 0 s c
      (by simpa only [Module.Basis.dualLatticePoint_def, add_zero] using hc)

/-! ### Reverse transference -/

variable (b : Module.Basis d ℤ L.toIntSubmodule)

/-- Reverse transference from mean-zero Fourier polynomials on the quotient by any full
period lattice. The Euclidean multiplier norm is at most the liminf of the bounds on the
sampled dual-lattice symbols, for any positive mesh sequence tending to zero. -/
theorem fourierMultiplierNorm_le_liminf_of_eLpNorm_sum_latticeFourier_smul_le [Nonempty d]
    (hp1 : 1 < p) (hp : p ≠ ∞) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ) {C : ℕ → ℝ≥0}
    (hC : ∀ k (s : Finset (d → ℤ)), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q •
        m (ε k • b.dualLatticePoint n) (c n)) p μ ≤
      C k * eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • c n) p μ) :
    fourierMultiplierNorm p m ≤ atTop.liminf fun k ↦ (C k : ℝ≥0∞) := by
  let A : EuclideanSpace ℝ d ≃L[ℝ] EuclideanSpace ℝ d :=
    (b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL.adjointEquiv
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
theorem fourierMultiplierBound_of_eLpNorm_sum_latticeFourier_smul_le [Nonempty d]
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

/-! ### Homogeneous symbols -/

namespace Module.Basis

open TauCeti

variable (b : Module.Basis d ℤ L.toIntSubmodule) {C : ℝ≥0}
  (hhom : ∀ r : ℝ, 0 < r → ∀ ξ, m (r • ξ) = m ξ)
  (hm : ∀ x, ContinuousOn (fun ξ ↦ m ξ x) {0}ᶜ)

include hhom hm in
/-- **Euclidean and mean-zero lattice bounds of homogeneous symbols.** Let `d` be nonempty
(positive dimension), let `1 < p < ∞` and let `m` be homogeneous of degree zero and strongly
continuous off the origin. Then `m` is a Fourier multiplier on `Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` with
constant `C` if and only if its dual-lattice values satisfy the multiplier bound with constant `C`
on the mean-zero Fourier polynomials of the quotient by `L`. -/
theorem fourierMultiplierBound_iff_forall_zero_notMem_eLpNorm_sum_latticeFourier_smul_le
    [Nonempty d] (hp1 : 1 < p) (hp : p ≠ ∞) :
    FourierMultiplierBound p m C ↔ ∀ s : Finset (d → ℤ), 0 ∉ s → ∀ c : (d → ℤ) → X,
      eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • m (b.dualLatticePoint n) (c n)) p μ ≤
        C * eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • c n) p μ := by
  let A := (b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL.adjointEquiv
  rw [← fourierMultiplierBound_comp_affine_iff m A 0]
  simp only [add_zero]
  rw [fourierMultiplierBound_iff_forall_zero_notMem_eLpNorm_sum_mFourier_smul_le hp1 hp
      (fun r hr ξ ↦ by rw [map_smul, hhom r hr])
      (fun x ↦ (hm x).comp A.continuous.continuousOn fun ξ hξ ↦ by simpa using hξ)]
  simp only [b.eLpNorm_sum_latticeFourier_smul, Module.Basis.dualLatticePoint_def, A]

include hhom hm in
/-- **Euclidean and lattice bounds of homogeneous symbols.** Let `1 < p < ∞` and let `m` be
homogeneous of degree zero and strongly continuous off the origin, with `m 0 x` in the closed
convex hull of the values `m ξ x`, `ξ ≠ 0`, for every `x`. Then `m` is a Fourier multiplier on
`Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` with constant `C` if and only if its dual-lattice values satisfy the
multiplier bound with constant `C` on all Fourier polynomials of the quotient by `L`. -/
theorem fourierMultiplierBound_iff_forall_eLpNorm_sum_latticeFourier_smul_le
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (h0 : ∀ x, m 0 x ∈ closedConvexHull ℝ ((fun ξ ↦ m ξ x) '' {0}ᶜ)) :
    FourierMultiplierBound p m C ↔ ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X),
      eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • m (b.dualLatticePoint n) (c n)) p μ ≤
        C * eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • c n) p μ := by
  let A := (b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL.adjointEquiv
  -- The linear equivalence maps the punctured space onto itself, so the hulls agree.
  have himage (x : X) : (fun ξ ↦ m (A ξ) x) '' {0}ᶜ = (fun ξ ↦ m ξ x) '' {0}ᶜ := by
    rw [← Set.image_image (fun ξ ↦ m ξ x) A, Set.image_compl_eq A.bijective, Set.image_singleton,
      map_zero]
  rw [← fourierMultiplierBound_comp_affine_iff m A 0]
  simp only [add_zero]
  rw [fourierMultiplierBound_iff_forall_eLpNorm_sum_mFourier_smul_le hp1 hp
      (fun r hr ξ ↦ by rw [map_smul, hhom r hr])
      (fun x ↦ (hm x).comp A.continuous.continuousOn fun ξ hξ ↦ by simpa using hξ)
      fun x ↦ by simpa only [himage, map_zero] using h0 x]
  simp only [b.eLpNorm_sum_latticeFourier_smul, Module.Basis.dualLatticePoint_def, A]

include hhom hm in
/-- **Euclidean and lattice bounds of homogeneous symbols, spherical average.** Let `1 < p < ∞`
and let `m` be homogeneous of degree zero and strongly continuous off the origin. Let `A⁻ᵀ` be
the inverse transpose of the period basis `b`, which maps integer indices to dual-lattice
frequencies, and let `m 0` be the average of `θ ↦ m (A⁻ᵀ θ)` over the unit sphere on every
vector. Then `m` is a Fourier multiplier on `Lᵖ(ℝᵈ; X) → Lᵖ(ℝᵈ; Y)` with constant `C` if and only
if its dual-lattice values satisfy the multiplier bound with constant `C` on all Fourier
polynomials of the quotient by `L`. -/
theorem fourierMultiplierBound_iff_forall_eLpNorm_sum_latticeFourier_smul_le_of_sphereAverage
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (h0 : ∀ x, m 0 x = ⨍ θ, m ((b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL.adjointEquiv
      θ) x ∂(volume : Measure (EuclideanSpace ℝ d)).toSphere) :
    FourierMultiplierBound p m C ↔ ∀ (s : Finset (d → ℤ)) (c : (d → ℤ) → X),
      eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • m (b.dualLatticePoint n) (c n)) p μ ≤
        C * eLpNorm (fun q ↦ ∑ n ∈ s, b.latticeFourier n q • c n) p μ := by
  let A := (b.ofZLatticeBasis ℝ L.toIntSubmodule).euclideanEquivL.adjointEquiv
  rw [← fourierMultiplierBound_comp_affine_iff m A 0]
  simp only [add_zero]
  rw [fourierMultiplierBound_iff_forall_eLpNorm_sum_mFourier_smul_le_of_sphereAverage hp1 hp
      (fun r hr ξ ↦ by rw [map_smul, hhom r hr])
      (fun x ↦ (hm x).comp A.continuous.continuousOn fun ξ hξ ↦ by simpa using hξ)
      fun x ↦ by simpa only [map_zero] using h0 x]
  simp only [b.eLpNorm_sum_latticeFourier_smul, Module.Basis.dualLatticePoint_def, A]

end Module.Basis
