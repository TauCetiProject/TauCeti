/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence
public import TauCeti.Geometry.Manifold.Morse.DG.Fibration.Homology
import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.RowFinite
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.PathConnected
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Levels
import TauCeti.Geometry.Manifold.Morse.DG.CriticalLevel.Representing
import TauCeti.Geometry.Manifold.Morse.Stable.Existence
import TauCeti.Topology.Homotopy.Extension.Finite

/-!
# The index spectral sequence of the DG Morse complex is the Serre spectral sequence

Let `f` be a Morse function on a compact boundaryless manifold `M` with a Morse–Smale adapted
pseudo-gradient `X`, `θ : M → Y` a weak homotopy equivalence sending every critical point to one
point `y₀` of a path-connected space `Y`, and `S` a chain system representing the fundamental
classes of the trajectory spaces. For a Serre fibration `p : Z → Y`, the DG Morse complex with
coefficients in the chains `C_*(F')` on the fibre at `y₀` of the Moore-path replacement of `p`
computes the homology of `Z`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_dgMorseFibrationHomologyIso_naturality`).
Filtering it by the Morse index gives the index spectral sequence, and filtering the chains of `Z`
by the skeleta of a CW approximation of `Y` gives the Serre spectral sequence of `p`
(`TopCat.Hom.arbitraryBaseSerreSpectralSequence`). This file proves that the two are isomorphic
from the second page on, page `3` in Mathlib's numbering, over a commutative ring whose only unit
is `1`, such as `ZMod 2` (in the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`,
`exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence`). For a closed connected manifold `M`,
the case `Y = M` and `θ` homotopic to the identity, all the data exist for every Morse function
(`TauCeti.IsMorse.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence`).

The first pages differ in general: that of the index spectral sequence is a sum over the critical
points of `f`, that of the Serre spectral sequence a sum over the cells of the CW approximation.

The proof reads the DG Morse complex as the twisted complex of a Brown model whose cocycle is the
Barraud–Cornea cocycle of `S`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_brownModel_cocycle_eq`), so the result is the
one for every Brown model over a path-connected base (in the namespace `TauCeti.BrownModel`,
`exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence`). The isomorphism is not claimed to be
induced by a filtered map from the DG Morse complex to the chains of `Z`, nor to be natural in `p`.

## Main results

* `exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`: the index spectral sequence of the DG Morse
  complex with coefficients in the chains on the fibre of a Serre fibration is the Serre spectral
  sequence from `E²` on.
* `TauCeti.IsMorse.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence`: the same for every
  Morse function on a closed connected manifold, with all the data provided.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient.IsMorseSmale

/-- **The index spectral sequence of the DG Morse complex is the Serre spectral sequence from `E²`
on.** Let `θ : M → Y` be a weak homotopy equivalence to a path-connected space sending the critical
points of the Morse function `f` to `y₀`, and `S` a chain system representing the fundamental
classes of the trajectory spaces, over a commutative ring whose only unit is `1`. For every Serre
fibration `p : Z → Y`, there is a morphism from the index spectral sequence of the DG Morse complex
with coefficients in the chains on the fibre of the Moore-path replacement of `p` to the Serre
spectral sequence of `p`, which is an isomorphism on every page `r ≥ 3`, that is from `E²` on. -/
theorem exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
    [Countable ι] {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {c : ι → ℝ}
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = y₀)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
    {k : Type} [CommRing k] [Subsingleton kˣ] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.RepresentsFundamentalClasses hc S) (hθw : θ.IsWeakHomotopyEquivalence)
    {Z : Type} [TopologicalSpace Z] {p : C(Z, Y)} (hp : TopCat.serreFibrations (TopCat.ofHom p)) :
    ∃ φ : (hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence
        (fibrationLocalSystem k p y₀).differential (fibrationLocalSystem k p y₀).isDGRightModule ⟶
      (TopCat.ofHom p).arbitraryBaseSerreSpectralSequence k,
      ∀ (r : ℤ) (hr : 3 ≤ r), IsIso (φ.hom r) := by
  obtain ⟨N, hN⟩ := h.exists_brownModel_cocycle_eq hf hdense hθ hc hS hθw Unit
  -- The cocycle of `N` is the row-finite form of the Barraud–Cornea cocycle.
  have key : ∀ m, N.cocycle = m → ∀ hm, ∃ φ : m.indexSpectralSequence
      (fibrationLocalSystem k p y₀).isDGRightModule hm ⟶
        (TopCat.ofHom p).arbitraryBaseSerreSpectralSequence k,
      ∀ (r : ℤ) (hr : 3 ≤ r), IsIso (φ.hom r) := by
    rintro _ rfl _
    exact N.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence hp
  obtain ⟨φ, hφ⟩ := key _ hN (TwistingCocycle.toRowFinite_m_eq_zero_of_le _)
  refine ⟨(TwistingCocycle.indexSpectralSequenceIsoToRowFinite _ _).hom ≫ φ, fun r hr ↦ ?_⟩
  have := hφ r hr
  rw [SpectralSequence.comp_hom]
  infer_instance

end IsAdaptedPseudoGradient.IsMorseSmale

/-- **The index spectral sequence over a closed connected manifold is the Serre spectral sequence
from `E²` on.** Let `f` be a Morse function on a closed connected manifold `M` and `m₀` a point of
`M`. Then `f` has a Morse–Smale adapted pseudo-gradient `X`, levels `c` on which to record its
trajectories, a map `θ : M → M` homotopic to the identity which sends every critical point to `m₀`,
and a chain system `S` representing the fundamental classes of the trajectory spaces, over any
commutative ring whose only unit is `1`, such as `ZMod 2`. With all these data, for every Serre
fibration `p : Z → M` there is a morphism from the index spectral sequence of the DG Morse complex
with coefficients in the chains on the fibre of the Moore-path replacement of `p` to the Serre
spectral sequence of `p`, which is an isomorphism on every page `r ≥ 3`, that is from `E²` on. -/
theorem IsMorse.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] {f : M → ℝ} (hf : IsMorse 𝓘(ℝ, E) f) (m₀ : M)
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ] :
    ∃ (X : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hX : IsAdaptedPseudoGradient f X) (ι : Type)
      (_ : Countable ι) (c : ι → ℝ) (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
      (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
      (θ : C(M, M)) (hθ : ∀ x : criticalPoints 𝓘(ℝ, E) f, θ x = m₀)
      (S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k),
      hX.IsMorseSmale ∧ (ContinuousMap.id M).Homotopic θ ∧
      hX.RepresentsFundamentalClasses hc S ∧
      ∀ (Z : Type) [TopologicalSpace Z] (p : C(Z, M)),
        TopCat.serreFibrations (TopCat.ofHom p) →
        ∃ φ : (hX.barraudCorneaCocycle hf hdense hθ hc S).indexSpectralSequence
            (fibrationLocalSystem k p m₀).differential
            (fibrationLocalSystem k p m₀).isDGRightModule ⟶
          (TopCat.ofHom p).arbitraryBaseSerreSpectralSequence k,
          ∀ (r : ℤ) (hr : 3 ≤ r), IsIso (φ.hom r) := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace M›
  obtain ⟨X, hX, h⟩ := hf.exists_isMorseSmale
  obtain ⟨c, hc, hdense⟩ := hf.exists_levels
  obtain ⟨θ, hθ, hθm⟩ := hf.finite_criticalPoints.exists_homotopic_forall_eq E
    (ContinuousMap.id M) (y := fun _ ↦ m₀) fun x _ ↦ PathConnectedSpace.joined x m₀
  obtain ⟨S, hS⟩ := h.exists_representsFundamentalClasses hf hc hdense k
  exact ⟨X, hX, ℕ, inferInstance, c, hc, hdense, θ, fun x ↦ hθm x x.property, S, h, hθ, hS,
    fun _ _ _ hp ↦ h.exists_forall_isIso_hom_arbitraryBaseSerreSpectralSequence hf hdense _ hc hS
      (.of_homotopic .id hθ) hp⟩

end TauCeti
