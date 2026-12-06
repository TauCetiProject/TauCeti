/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.Fibration
public import TauCeti.Geometry.Manifold.Morse.DG.SpectralSequence
public import TauCeti.Topology.CWComplex.Classical.Sphere.Subtype

/-!
# The index spectral sequence of the height function of the sphere

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere
`Sⁿ`, `n = m + 2`, with its maximum at the north pole `p = v` and its minimum at the south pole
`q = -v`, and let `θ : Sⁿ → Sⁿ`, homotopic to the identity, send both critical points to the pole
`b = spherePolePoint h` of the two-cell decomposition of the sphere as a space
(`TauCeti.sphereSpaceCWComplex`). For a twisting chain system representing a fundamental class of
the trajectory space `L(p, q) ≅ Sⁿ⁻¹`, the fibration theorem for the sphere
(`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`) rests on
the path-loop hypothesis of the Morse Brown model, which holds
(`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic`).
This file adds the comparison of spectral sequences: for every map `p' : Z → Sⁿ`, the index
spectral sequence of the DG Morse complex with coefficients in the chains on the fibre of the
Moore-path replacement of `p'` is the Serre spectral sequence of `Z' → Sⁿ` for the two-cell
decomposition, from the first page on
(`isIso_serreSpectralSequenceMap_morseBrownModel_sphereHeight`).

The height function has a single minimum, of index `0`, and its only other critical point has
index `n`; the two-cell decomposition has the pole as its `(n - 1)`-skeleton
(`TauCeti.skeletonLT_sphereSpaceCWComplex`) and everything as its `n`-skeleton
(`TauCeti.skeletonLT_sphereSpaceCWComplex_eq_univ`). These are the hypotheses of the comparison
for Morse functions with a single minimum and all other critical points of one index
(`TauCeti.IsAdaptedPseudoGradient.isIso_serreSpectralSequenceMap_morseBrownModel`).

The declarations named without namespace above are in the namespace
`TauCeti.IsAdaptedPseudoGradient`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic`:
  the path-loop hypothesis of the Morse Brown model of the sphere, from the geometric hypotheses.
* `isIso_serreSpectralSequenceMap_morseBrownModel_sphereHeight`: the index spectral sequence of the
  DG Morse complex of the sphere is the Serre spectral sequence.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

open CategoryTheory Metric Module Set Topology Topology.RelCWComplex
open scoped Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {ι : Type} [Fintype ι] {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ ι) = m + 2 + 1)]
  {v : sphere (0 : EuclideanSpace ℝ ι) 1}
  {p q : criticalPoints (𝓡 (m + 2)) (sphereHeight v)} (hp : (p : sphere _ 1) = v)
  (hq : (q : sphere _ 1) = -v)
  (h : Fintype.card ι = m + 3)
  {X : (x : sphere (0 : EuclideanSpace ℝ ι) 1) → TangentSpace (𝓡 (m + 2)) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {κ : Type} [Countable κ] {c : κ → ℝ}
  (hc : ∀ i (x : criticalPoints (𝓡 (m + 2)) (sphereHeight v)), c i ≠ sphereHeight v x)
  (hdense : ∀ x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v),
    Ioo (sphereHeight v y) (sphereHeight v x) ⊆ closure (range c))
  [Fintype (criticalPoints (𝓡 (m + 2)) (sphereHeight v))] {k : Type} [CommRing k]
  {θ : C(sphere (0 : EuclideanSpace ℝ ι) 1, sphere (0 : EuclideanSpace ℝ ι) 1)}
  (hθ : ∀ x : criticalPoints (𝓡 (m + 2)) (sphereHeight v), θ x = spherePolePoint h)
  (S : TwistingChainSystem
    (M := fun x y : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints (𝓡 (m + 2)) (sphereHeight v) ↦
      (manifoldMorseIndex (𝓡 (m + 2)) (sphereHeight v) x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k)
  (K : Type*) (Γ : CellChainSystem (hX.morseLatourCellComp hc) S)

include hp hq in
/-- **The path-loop hypothesis of the Morse Brown model of the sphere, from the geometric
hypotheses.** If `θ` is homotopic to the identity, the chain of `S` on the trajectory space
`L(p, q) ≅ Sⁿ⁻¹` represents a class generating its local homology at some trajectory, and the chain
of the Latour cell of the south pole has unit augmentation, then the augmentation `u ↦ ε(g(u))` of
the evaluated Latour cells is a quasi-isomorphism from the DG Morse complex with coefficients in the
chains `C_*(Ω_b Sⁿ)` onto the ground ring: every relative cycle `(u, w)` is a relative boundary. -/
theorem
    exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic
    (hθh : θ.Homotopic (ContinuousMap.id _))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
        hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1)}
    (hμS : IsRepresentingChain (S.chain p q) μ)
    (t : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self t)) (m + 1)
        ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ)) = ⊤)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ k (Γ.chain q 0)))
    (u : criticalPoints (𝓡 (m + 2)) (sphereHeight v) →₀
      loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k)
    (w : Bimodule (loopChainAugmentation (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)
      k).toGradedAlgHom.toAlgHom)
    (hu : rowFiniteTwistedDifferential (R := k)
      (A := loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k)
      (𝒜 := cubicalChainGrading (MooreLoopSpace _ (spherePolePoint h)) k)
      (d := cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k)
      (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite.m u = 0)
    (hw : Finsupp.linearCombination
        (loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k)
        (pathFromChainAugmentationHom _ (spherePolePoint h) K k ∘
          Γ.evaluatedChain (hX.morseCellEvaluation hX.isMorseSmale_sphereHeight
            (isMorse_sphereHeight v) hc hdense hθ) K) u =
      (loopChainAugmentation _ (spherePolePoint h) k).bimoduleDifferential w) :
    ∃ u' w', rowFiniteTwistedDifferential (R := k)
        (A := loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k)
        (𝒜 := cubicalChainGrading (MooreLoopSpace _ (spherePolePoint h)) k)
        (d := cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k)
        (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite.m u' = u ∧
      Finsupp.linearCombination
          (loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k)
          (pathFromChainAugmentationHom _ (spherePolePoint h) K k ∘
            Γ.evaluatedChain (hX.morseCellEvaluation hX.isMorseSmale_sphereHeight
              (isMorse_sphereHeight v) hc hdense hθ) K) u' +
        (loopChainAugmentation _ (spherePolePoint h) k).bimoduleDifferential w' = w := by
  obtain ⟨a, y, hy⟩ :=
    exists_smul_sphereAttachingChain_add_eq_barraudCorneaCocycle_m hp hq h hX hc hdense hθ S
  exact exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight hp hq h hX
    hc hdense hθ S K Γ
    (isUnit_of_barraudCorneaCocycle_m_eq_smul_add hp hq h hX hc hdense hθ S hθh hμS t hμ hy.symm)
    hy.symm hΓ u w hu hw

include hp hq in
/-- **The index spectral sequence of the DG Morse complex of the sphere is the Serre spectral
sequence** (Barraud, Damian, Humilière and Oancea, Theorem 7.2.1, the comparison of spectral
sequences, for `B = Sⁿ`, `n = m + 2`). Let `p` and `q` be the north and south poles, as critical
points, and `θ` a map homotopic to the identity and sending them to the pole
`b = spherePolePoint h`. Suppose that the chain of `S` on the trajectory space `L(p, q) ≅ Sⁿ⁻¹`
represents a class generating its local homology at some trajectory, as a fundamental class does,
and that the chain of the Latour cell of the south pole has unit augmentation. Give the sphere its
two-cell decomposition, with Moore paths `τ` from the pole to the centres of its cells. Then for
every map `p' : Z → Sⁿ` the fibration comparison induces an isomorphism from the index spectral
sequence of the DG Morse complex with coefficients in the chains on the fibre `F'_b` of the
Moore-path replacement of `p'` to the Serre spectral sequence on cubical chains of `Z' → Sⁿ`, on
every page from the first one on. -/
theorem isIso_serreSpectralSequenceMap_morseBrownModel_sphereHeight
    (hθh : θ.Homotopic (ContinuousMap.id _))
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c p q))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ →
        hX.morseBrokenTrajectorySpace c p q))ᶜ).cubicalChainComplex k).homology (m + 1)}
    (hμS : IsRepresentingChain (S.chain p q) μ)
    (t : ↥(hX.morseBrokenTrajectorySpaceBoundary c p q)ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self t)) (m + 1)
        ((TopPair.singularCubicalHomologyIso k _ (m + 1)).inv.hom μ)) = ⊤)
    (hΓ : IsUnit (NormalizedCubicalChain.augment _ k (Γ.chain q 0)))
    (τ : letI := sphereSpaceCWComplex h
      ∀ (n : ℕ) (j : cell (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) n),
        MoorePathBetween (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) (map n j 0))
    {Z : Type} [TopologicalSpace Z] (p' : C(Z, sphere (0 : EuclideanSpace ℝ ι) 1)) :
    letI := sphereSpaceCWComplex h
    IsIso ((hX.morseBrownModel hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc hdense hθ
        K Γ
      (exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic
          hp hq h hX hc hdense hθ S K Γ hθh hμS t hμ hΓ)).serreSpectralSequenceMap p'
      (hX.morseBrownModel_comparison_mem_pathFromChainSkeleton _ _ hc hdense hθ K Γ _ (n := m + 2)
        (fun y ↦ by
          rw [hq, sphereHeight_neg_self]
          exact neg_one_le_sphereHeight v y)
        (by rw [manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq, Nat.cast_zero])
        (fun x hx ↦ by
          rw [(eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq x).resolve_right hx,
            manifoldMorseIndex_sphereHeight_of_coe_eq_self hp])
        (by
          rw [skeletonLT_sphereSpaceCWComplex h (k := ((1 : ℕ) : ℕ∞)) (by simp)
            (by exact_mod_cast (by omega : 1 ≤ m + 2))]
          exact mem_singleton _)
        (skeletonLT_sphereSpaceCWComplex_eq_univ h))
      (fun _ _ ↦ hX.morseBrownModel_cocycle_m_eq_zero _ _ hc hdense hθ K Γ _)) :=
  letI := sphereSpaceCWComplex h
  hX.isIso_serreSpectralSequenceMap_morseBrownModel _ _ hc hdense hθ K Γ _ p'
    (fun y ↦ by
      rw [hq, sphereHeight_neg_self]
      exact neg_one_le_sphereHeight v y)
    (by rw [manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq, Nat.cast_zero])
    (fun x hx ↦ by
      rw [(eq_or_eq_of_mem_criticalPoints_sphereHeight hp hq x).resolve_right hx,
        manifoldMorseIndex_sphereHeight_of_coe_eq_self hp])
    hΓ
    (fun j hj hjn ↦ skeletonLT_sphereSpaceCWComplex h (by exact_mod_cast hj)
      (by exact_mod_cast hjn))
    (skeletonLT_sphereSpaceCWComplex_eq_univ h) τ

end IsAdaptedPseudoGradient

end TauCeti
