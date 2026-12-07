/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Circle.Fibration
public import TauCeti.Geometry.Manifold.Morse.DG.SpectralSequence
public import TauCeti.Topology.CWComplex.Classical.Circle

/-!
# The index spectral sequence of the height function of the circle

Let `X` be a pseudo-gradient adapted to the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`, with its maximum at `0` and its minimum at `π`, and let `θ` be a self-map of the
circle homotopic to the identity relative to `0` that sends both critical points to `0`. For
twisting and cell chain systems `S` and `Γ` as in the fibration theorem for the circle
(`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_circleCos`), the
path-loop hypothesis of the Morse Brown model holds
(`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_circleCos`). This file adds
the comparison of spectral sequences: for every map `p : Z → S¹`, the index spectral sequence of
the DG Morse complex with coefficients in the chains on the fibre of the Moore-path replacement of
`p` is the Serre spectral sequence of `Z' → S¹` for the two-cell decomposition of the circle, from
the first page on (`isIso_serreSpectralSequenceMap_morseBrownModel_circleCos`).

The cosine has a single minimum, of index `0`, and its only other critical point, the maximum,
has index `1`; the two-cell decomposition of the circle (`TauCeti.addCircleCWComplex`) has the
point `0` as its `0`-skeleton (`TauCeti.skeletonLT_addCircleCWComplex_one`) and everything as its
`1`-skeleton (`TauCeti.skeletonLT_addCircleCWComplex_two`). These are the hypotheses of the
comparison for Morse functions with a single minimum and all other critical points of one index
(`TauCeti.IsAdaptedPseudoGradient.isIso_serreSpectralSequenceMap_morseBrownModel`), here in index
`1`; the spheres of dimension at least two are
`TauCeti.Geometry.Manifold.Morse.DG.Sphere.SpectralSequence`.

The declarations named without namespace above are in the namespace
`TauCeti.IsAdaptedPseudoGradient`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isIso_serreSpectralSequenceMap_morseBrownModel_circleCos`: the index spectral sequence of the
  DG Morse complex of the circle is the Serre spectral sequence.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

open CategoryTheory Set Topology Topology.RelCWComplex
open scoped Manifold Real

namespace TauCeti

local instance morseDGCircleSpectralSequenceTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

local instance morseDGCircleSpectralSequenceTwoPiNeZero : NeZero (2 * π) :=
  ⟨Real.two_pi_pos.ne'⟩

namespace IsAdaptedPseudoGradient

variable {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient circleCos X) {ι : Type*} [Countable ι] {c : ι → ℝ}
  {θ : C(AddCircle (2 * π), AddCircle (2 * π))}
  {R : Type} [CommRing R] {ind : criticalPoints 𝓘(ℝ) circleCos → ℤ}
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ) circleCos,
    Ioo (circleCos y) (circleCos x) ⊆ closure (range c))
  (hθ : ∀ x : criticalPoints 𝓘(ℝ) circleCos, θ x = 0)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ) circleCos), c i ≠ circleCos x)
  {S : TwistingChainSystem ind (hX.morseBrokenTrajectorySpaceComp hc) R}
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)
  (hθ' : θ.HomotopicRel (ContinuousMap.id _) {0}) {r : R}
  (hS₁ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c 1) = r)
  (hS₂ : NormalizedCubicalChain.zeroEquiv _ R (S.chain circleCosMaxCrit circleCosMinCrit 0)
    (hX.circleCosTrajectory c (-1)) = -r)
  (hmin : ind circleCosMinCrit = 0) (hmax : ind circleCosMaxCrit = 1) (hr : IsUnit r)
  (hΓ : IsUnit (NormalizedCubicalChain.augment _ R (Γ.chain circleCosMinCrit 0)))

include hθ' hS₁ hS₂ hmin hmax hr hΓ in
/-- **The index spectral sequence of the DG Morse complex of the circle is the Serre spectral
sequence** (Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, the comparison of spectral
sequences, for `B = S¹`). Let `θ` be homotopic to the identity relative to `0` and send the
critical points of the cosine to `0`, let `S` give the two trajectories from the maximum to the
minimum opposite unit coefficients, let the minimum have index `0` and the maximum index `1`, and
let the chain of the Latour cell of the minimum have unit augmentation. Give the circle its two-cell
decomposition, with Moore paths `τ` from `0` to the centres of its cells. Then for every map
`p : Z → S¹` the fibration comparison induces an isomorphism from the index spectral sequence of
the DG Morse complex with coefficients in the chains on the fibre `F'_0` of the Moore-path
replacement of `p` to the Serre spectral sequence on cubical chains of `Z' → S¹`, on every page
from the first one on. -/
theorem isIso_serreSpectralSequenceMap_morseBrownModel_circleCos
    (τ : letI := addCircleCWComplex (2 * π)
      ∀ (n : ℕ) (j : cell (univ : Set (AddCircle (2 * π))) n),
        MoorePathBetween (AddCircle (2 * π)) 0 (map n j 0))
    {Z : Type} [TopologicalSpace Z] (p : C(Z, AddCircle (2 * π))) :
    letI := addCircleCWComplex (2 * π)
    IsIso ((hX.morseBrownModel
        (hX.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ))
        isMorse_circleCos hc hdense hθ K Γ
        (exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_circleCos hX hdense
          hθ hc K Γ hθ' hS₁ hS₂ (by omega) hr hΓ)).serreSpectralSequenceMap p
      (hX.morseBrownModel_comparison_mem_pathFromChainSkeleton _ _ hc hdense hθ K Γ _ (n := 1)
        circleCos_circleCosMinCrit_le hmin
        (fun x hx ↦
          (congrArg ind ((eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).resolve_right hx)).trans
            hmax)
        (by rw [Nat.cast_one, skeletonLT_addCircleCWComplex_one]; exact mem_singleton _)
        (skeletonLT_addCircleCWComplex_two (2 * π)))
      (fun _ _ ↦ hX.morseBrownModel_cocycle_m_eq_zero _ _ hc hdense hθ K Γ _)) :=
  letI := addCircleCWComplex (2 * π)
  hX.isIso_serreSpectralSequenceMap_morseBrownModel _ _ hc hdense hθ K Γ _ (n := 1) p
    circleCos_circleCosMinCrit_le hmin
    (fun x hx ↦
      (congrArg ind ((eq_circleCosMaxCrit_or_eq_circleCosMinCrit x).resolve_right hx)).trans hmax)
    hΓ
    (fun k hk hk₁ ↦ by
      obtain rfl : k = 1 := le_antisymm hk₁ hk
      rw [Nat.cast_one, skeletonLT_addCircleCWComplex_one])
    (skeletonLT_addCircleCWComplex_two (2 * π)) τ

end IsAdaptedPseudoGradient

end TauCeti
