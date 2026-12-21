/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.RepresentationTheory.Continuous.FunctionalCalculus

/-!
# The spectral powers of an invariant elliptic operator on a vector bundle

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, and `E` a smooth complex vector bundle over `M` with Hermitian fibres. Let a group `G` act
on `M`, preserving `μ`, and on `E` by fibrewise linear isometries `Φ` covering this action
(`TauCeti.IsometricBundleAction`), so that `G` acts on `L²(E, μ)` by the unitary representation
`Φ.lpSectionRepresentation`. Let `P : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential
operator of order `m ≥ 0` commuting with the action, and `A` its realization in `L²(E, μ)` with
domain `H^m(M; E)` (`TauCeti.sectionChartSobolevRealization`), which then commutes with the
representation
(`TauCeti.IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization`).

When `A` is self-adjoint, its spectral projections commute with the representation, so its
spectral subspaces are invariant
(`TauCeti.IsSectionClassicalElliptic.commute_spectralPVM_proj_sectionChartSobolevRealization`).
When `A` moreover has compact resolvent, as for `1 + ∇*∇` with a
`G`-invariant metric connection `∇`, its spectral powers are invariant: every negative power
`A^{-s}` commutes with the representation
(`TauCeti.IsSectionClassicalElliptic.commute_negPow_sectionChartSobolevRealization`), and the
action preserves the domain of every positive power `A^s` and commutes with `A^s` there
(`TauCeti.IsSectionClassicalElliptic.isEquivariant_posPow_sectionChartSobolevRealization`).
The same holds for the complex powers of Seeley's construction: when `A` has nonnegative
quadratic form, every complex negative power `A^{-s}`, `0 < re s`, commutes with the representation
(`TauCeti.IsSectionClassicalElliptic.commute_negCpow_sectionChartSobolevRealization`), and when
`A` is moreover injective, the action preserves the domain of every positive complex power `A^s`
and commutes with `A^s` there
(`TauCeti.IsSectionClassicalElliptic.isEquivariant_posCpow_sectionChartSobolevRealization`).
In the strictly positive case these powers change the order of an equivariant elliptic operator
while preserving equivariance. In general the negative powers are powers of the Green operator,
zero outside the nonnegative cone. Their graph inverses act as zero on the range whenever the
corresponding Green power is noninjective.

## Main results

* `TauCeti.IsSectionClassicalElliptic.commute_spectralPVM_proj_sectionChartSobolevRealization`:
  the spectral projections of an invariant self-adjoint elliptic operator commute with the
  representation.
* `TauCeti.IsSectionClassicalElliptic.commute_negPow_sectionChartSobolevRealization`: for compact
  resolvent, its negative powers commute with the representation.
* `TauCeti.IsSectionClassicalElliptic.isEquivariant_posPow_sectionChartSobolevRealization`: for
  compact resolvent, its positive powers are equivariant.
* `TauCeti.IsSectionClassicalElliptic.commute_negCpow_sectionChartSobolevRealization`,
  `TauCeti.IsSectionClassicalElliptic.isEquivariant_posCpow_sectionChartSobolevRealization`: so are
  its complex powers, for nonnegative, respectively strictly positive, `A`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6 (`G`-invariant elliptic operators).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
  {hm : 0 ≤ m}
  {G : Type*} [Group G] [MulAction G M] (Φ : IsometricBundleAction ℂ V E G)
  (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
  (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Φ g y (P u (g⁻¹ • y)))
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
include hP hPe hΦ hPG

/-- **The spectral projections of an invariant elliptic operator are invariant.** Let a group `G`
act on a compact manifold, preserving `μ`, and on a Hermitian bundle `E` by fibrewise linear
isometries `Φ`, mapping smooth sections to smooth sections. If an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(E)` of order `m ≥ 0` commutes with the action and its
realization `A` in `L²(E, μ)` is self-adjoint, then every spectral projection of `A` commutes
with the representation of `G` on `L²(E, μ)`. -/
theorem IsSectionClassicalElliptic.commute_spectralPVM_proj_sectionChartSobolevRealization
    (B : Set ℝ) (hB : MeasurableSet B) (g : G) :
    Commute ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).spectralPVM hA |>.proj B hB) (Φ.lpSectionRepresentation hμG 2 g) :=
  (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    hm Φ Φ hμG hP hΦ hPG).commute_spectralPVM_proj hA B hB g

variable (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
  hm).HasCompactResolvent)

/-- **The negative powers of an invariant elliptic operator are invariant.** Let a group `G` act
on a compact manifold, preserving `μ`, and on a Hermitian bundle `E` by fibrewise linear isometries
`Φ`, mapping smooth sections to smooth sections. If an elliptic classical pseudodifferential
operator `P : Γ(E) → Γ(E)` of order `m ≥ 0` commutes with the action and its realization `A` in
`L²(E, μ)` is self-adjoint with compact resolvent, then every negative power
`A^{-s}` commutes with the representation of `G` on `L²(E, μ)`. -/
theorem IsSectionClassicalElliptic.commute_negPow_sectionChartSobolevRealization
    (s : ℝ≥0) (g : G) :
    Commute ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).negPow hA h s) (Φ.lpSectionRepresentation hμG 2 g) :=
  (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    hm Φ Φ hμG hP hΦ hPG).commute_negPow s g

/-- **The positive powers of an invariant elliptic operator are invariant.** Let a group `G` act
on a compact manifold, preserving `μ`, and on a Hermitian bundle `E` by fibrewise linear isometries
`Φ`, mapping smooth sections to smooth sections. If an elliptic classical pseudodifferential
operator `P : Γ(E) → Γ(E)` of order `m ≥ 0` commutes with the action and its realization `A` in
`L²(E, μ)` is self-adjoint with compact resolvent, then the
representation of `G` on `L²(E, μ)` preserves the domain of every positive power `A^s` and
commutes with `A^s` there. -/
theorem IsSectionClassicalElliptic.isEquivariant_posPow_sectionChartSobolevRealization
    (s : ℝ≥0) :
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).posPow hA h s).IsEquivariant (Φ.lpSectionRepresentation hμG 2)
      (Φ.lpSectionRepresentation hμG 2) :=
  (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    hm Φ Φ hμG hP hΦ hPG).posPow s

variable (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    P hm).domain,
  0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm u,
    (u : LpSection ℂ V E 2 μ)⟫_ℂ)
include hpos

/-- **The complex negative powers of an invariant elliptic operator are invariant.** Let a group
`G` act on a compact manifold, preserving `μ`, and on a Hermitian bundle `E` by fibrewise linear
isometries `Φ`, mapping smooth sections to smooth sections. If an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(E)` of order `m ≥ 0` commutes with the action and its
realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent and nonnegative quadratic
form, then every complex negative power `A^{-s}`, `0 < re s`, commutes with the representation of
`G` on `L²(E, μ)`. -/
theorem IsSectionClassicalElliptic.commute_negCpow_sectionChartSobolevRealization
    {s : ℂ} (hs : 0 < s.re) (g : G) :
    Commute ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).negCpow hA h s) (Φ.lpSectionRepresentation hμG 2 g) :=
  (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    hm Φ Φ hμG hP hΦ hPG).commute_negCpow hpos hs g

/-- **The positive complex powers of an invariant elliptic operator are invariant.** Let a group
`G` act on a compact manifold, preserving `μ`, and on a Hermitian bundle `E` by fibrewise linear
isometries `Φ`, mapping smooth sections to smooth sections. If an elliptic classical
pseudodifferential operator `P : Γ(E) → Γ(E)` of order `m ≥ 0` commutes with the action and its
realization `A` in `L²(E, μ)` is self-adjoint with compact resolvent, nonnegative quadratic form
and trivial kernel, then the representation of `G` on `L²(E, μ)` preserves the domain of every
positive complex power `A^s`, `0 < re s`, and commutes with `A^s` there. -/
theorem IsSectionClassicalElliptic.isEquivariant_posCpow_sectionChartSobolevRealization
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) {s : ℂ} (hs : 0 < s.re) :
    ((sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).posCpow hA h s).IsEquivariant (Φ.lpSectionRepresentation hμG 2)
      (Φ.lpSectionRepresentation hμG 2) :=
  (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    hm Φ Φ hμG hP hΦ hPG).posCpow hpos hker hs

end TauCeti
