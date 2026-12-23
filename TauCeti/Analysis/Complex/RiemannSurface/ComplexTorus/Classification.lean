/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Homothety
public import TauCeti.Geometry.Manifold.Algebra.Quotient.Dilation
import TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus

/-!
# Biholomorphism classes of complex tori

A biholomorphism of one-dimensional complex tori induces a homothety of their lattices by
the affine lift theorem. Conversely, multiplication by a unit giving such a homothety
descends to a biholomorphism. For the normalized lattices `ℤ + τ ℤ` and `ℤ + σ ℤ`,
this is equivalent to `τ` and `σ` lying in the same modular orbit.

## Main results

* `Submodule.nonempty_orbitRelQuotientDiffeomorph_iff_exists_smul_eq`: quotients of `ℂ` by
  discrete submodules, with a full source lattice, admit a `C^n` diffeomorphism over `ℂ` for
  nonzero `n` exactly when the submodules are homothetic.
* `UpperHalfPlane.nonempty_biholomorph_iff_exists_smul_eq`: unmarked normalized complex tori
  are biholomorphic exactly when their parameters are in the same `SL(2, ℤ)` orbit.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, §2.3.
* The period-lattice analogue of `Submodule.nonempty_orbitRelQuotientDiffeomorph_iff_exists_smul_eq`
  appears in
  [TorusAffineDescent.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/TorusAffineDescent.lean#L86)
  in shuxuezhuyi/lean-low-dimensional-topology, under the
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
* [NormalizedTorusClassification.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/NormalizedTorusClassification.lean#L23)
  in shuxuezhuyi/lean-low-dimensional-topology, under the
  [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open scoped ContDiff Manifold MatrixGroups Pointwise UpperHalfPlane

/-- With `L` a full lattice and `L'` a discrete submodule, the quotients `ℂ / L` and
`ℂ / L'` admit a `C^n` diffeomorphism over `ℂ` for nonzero `n` exactly when a complex unit
carries `L` onto `L'`. -/
theorem Submodule.nonempty_orbitRelQuotientDiffeomorph_iff_exists_smul_eq
    (L L' : Submodule ℤ ℂ) [DiscreteTopology L] [DiscreteTopology L'] [IsZLattice ℝ L]
    {n : ℕ∞ω} (hn : n ≠ 0) :
    Nonempty (AddAction.orbitRel.Quotient L ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯
      AddAction.orbitRel.Quotient L' ℂ) ↔ ∃ u : ℂˣ, u • L = L' := by
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨L.orbitRelQuotientDilation L' u hu⟩⟩
  rintro ⟨f⟩
  obtain ⟨u, hu, -⟩ := f.contMDiff.exists_units_smul_eq_of_injective hn f.injective
  exact ⟨u, hu⟩

/-- The normalized tori `ℂ / (ℤ + τ ℤ)` and `ℂ / (ℤ + σ ℤ)` are biholomorphic exactly
when `σ` is in the `SL(2, ℤ)` orbit of `τ`. -/
theorem UpperHalfPlane.nonempty_biholomorph_iff_exists_smul_eq {τ σ : ℍ} :
    Nonempty (AddAction.orbitRel.Quotient τ.periodPair.lattice ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      AddAction.orbitRel.Quotient σ.periodPair.lattice ℂ) ↔ ∃ γ : SL(2, ℤ), γ • τ = σ := by
  rw [← UpperHalfPlane.homothetic_periodPair_iff, PeriodPair.homothetic_def]
  simp only [PeriodPair.lattice_smul]
  -- The image under multiplication by a unit is the pointwise action on the lattice.
  change Nonempty _ ↔ ∃ u : ℂˣ, σ.periodPair.lattice = u • τ.periodPair.lattice
  exact (τ.periodPair.lattice.nonempty_orbitRelQuotientDiffeomorph_iff_exists_smul_eq
    σ.periodPair.lattice (by simp)).trans (exists_congr fun _ ↦ eq_comm)
