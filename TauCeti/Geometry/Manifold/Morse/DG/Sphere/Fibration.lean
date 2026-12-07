/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Fibration
public import TauCeti.Geometry.Manifold.Morse.DG.Sphere.AttachingCoefficient
public import TauCeti.Geometry.Manifold.Morse.Sphere.Boundary

/-!
# The fibration theorem for the height function of the sphere

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere
`Sⁿ`, `n = m + 2`, with its maximum at the north pole `p = v` and its minimum at the south pole
`q = -v`, and let `θ : Sⁿ → Sⁿ` send both critical points to the pole `b = spherePolePoint h` of
the two-cell decomposition of `Sⁿ` (`TauCeti.spherePolePoint`). A twisting chain system `S` on the
trajectory spaces gives the Barraud–Cornea cocycle over the chains `C_*(Ω_b Sⁿ)` on the Moore loops
at `b`, and a cell chain system `Γ` over `S` on the Latour cells, evaluated into the Moore paths
from `b`, gives chains `g(x)` of the contractible based path space `P_b Sⁿ`
(`TauCeti.IsAdaptedPseudoGradient.morseFibrationComparison`).

The fibration theorem of Barraud, Damian, Humilière and Oancea for a Morse function reduces, after
Brown, to the path-loop fibration: once the augmentation `u ↦ ε(g(u))` of the evaluated Latour
cells is a quasi-isomorphism from the DG Morse complex with coefficients in `C_*(Ω_b Sⁿ)` onto the
ground ring, the cocycle with the evaluated cells is a Brown model
(`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`), and Brown's theorem applies to every map into
the base. This file proves that hypothesis for the sphere, as
`TauCeti.Geometry.Manifold.Morse.DG.Circle.Fibration` does for the circle.

* **The path-loop fibration.** The south pole has the minimal index `0`, and the entries of the
  Barraud–Cornea cocycle ending there have augmentation zero
  (`TauCeti.IsAdaptedPseudoGradient.loopChainAugmentation_barraudCorneaCocycle_m_sphereHeight`).
  When the entry from the north to the south pole is homologous to `a x` for a unit `a` and the
  attaching cycle `x` of the top cell, every cycle of the DG Morse complex with coefficients in
  `C_*(Ω_b Sⁿ)` whose coefficient of the south pole has augmentation zero is a boundary
  (`TauCeti.IsAdaptedPseudoGradient.exists_twistedDifferential_eq_sphereHeight_of_eq_smul_add`). If
  moreover the chain of the Latour cell of the south pole, a point, has unit augmentation, as a
  chain representing its fundamental class does, the hypothesis of the Morse Brown model follows
  (`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight`), through
  the reduction to a critical point of minimal index
  (`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_augmentation`).
* **The fibration theorem.** The coefficient `a` is a unit as soon as `θ` is homotopic to the
  identity and the chain of `S` on the trajectory space `L(p, q) ≅ Sⁿ⁻¹` represents a class
  generating its local homology at some trajectory, as a fundamental class does
  (`TauCeti.IsAdaptedPseudoGradient.isUnit_of_barraudCorneaCocycle_m_eq_smul_add`), so the
  hypothesis of the Morse Brown model follows from these geometric hypotheses
  (`exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic`).
  Then for every map `p' : Z → Sⁿ` the Morse fibration comparison
  `C_*(F'_b) ⊗ ⟨Crit⟩ → C_*(Z')`, from the DG Morse complex with coefficients in the chains on the
  fibre of the Moore-path replacement of `p'` to the chains on its total space, is a
  quasi-isomorphism
  (`exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`). So the DG
  Morse homology `H_*(Sⁿ; C_*(F'))` is the homology of `Z' ≃ Z`. As in Brown's theorem
  (`TauCeti.BrownModel.exists_coefficientDifferential_eq_and_fibrationComparison_add_eq`), the
  sphere is given a CW structure, which is arbitrary: it need not be the two-cell decomposition
  whose pole is `b`.

The lemmas named without namespace above are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight`: the
  Barraud–Cornea cocycle of the sphere with its evaluated Latour cells satisfies the hypothesis of
  `TauCeti.IsAdaptedPseudoGradient.morseBrownModel`.
* `exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic`:
  the same hypothesis, from the geometric hypotheses on `θ`, `S` and `Γ`.
* `exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight`: the
  fibration theorem for the height function of the sphere.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

open Metric Module Set Topology Topology.RelCWComplex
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
/-- **The path-loop hypothesis of the Morse Brown model holds for the sphere.** Let `p` and `q` be
the north and south poles of the height function on `Sⁿ`, `n = m + 2`, as critical points, `θ` a
map sending them to the pole `b = spherePolePoint h` of the two-cell decomposition, and suppose
that the entry of the Barraud–Cornea cocycle of `S` at `(p, q)` is `a x + d y` for a unit `a` of
`k` and the attaching cycle `x` of the top cell (`TauCeti.sphereAttachingChain`), and that the chain
of the Latour cell of the south pole has unit augmentation. Then the augmentation `u ↦ ε(g(u))` of
the evaluated Latour cells is a quasi-isomorphism from the DG Morse complex with coefficients in the
chains `C_*(Ω_b Sⁿ)` onto the ground ring: every relative cycle `(u, w)` is a relative boundary.
This is the hypothesis of `TauCeti.IsAdaptedPseudoGradient.morseBrownModel`. -/
theorem exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight
    {a : k} (ha : IsUnit a)
    {y : loopChainAlgebra (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) k}
    (hS : (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).m p q =
      a • sphereAttachingChain h k +
        cubicalChainDifferential (MooreLoopSpace _ (spherePolePoint h)) k y)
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
        (loopChainAugmentation _ (spherePolePoint h) k).bimoduleDifferential w' = w :=
  hX.exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_of_augmentation
    hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc hdense hθ K Γ
    (fun x hx ↦ by
      rw [manifoldMorseIndex_sphereHeight_of_ne hp hq hx,
        manifoldMorseIndex_sphereHeight_of_coe_eq_neg hq]
      omega)
    (loopChainAugmentation_barraudCorneaCocycle_m_sphereHeight hp hq h hX hc hdense hθ S) hΓ
    (fun _ hu hε ↦
      exists_twistedDifferential_eq_sphereHeight_of_eq_smul_add hp hq h hX hc hdense hθ S ha hS hu
        hε)
    u w hu hw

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
/-- **The fibration theorem for the height function of the sphere** (Barraud, Damian, Humilière
and Oancea, Theorem 7.2.1, for `B = Sⁿ`, `n = m + 2`). Let `p` and `q` be the north and south
poles, as critical points, and `θ` a map homotopic to the identity and sending them to the pole
`b = spherePolePoint h` of the two-cell decomposition. Suppose that the chain of `S` on the
trajectory space `L(p, q) ≅ Sⁿ⁻¹` represents a class `μ` generating the local homology of `L(p, q)`
at some trajectory, as a fundamental class does, and that the chain of the Latour cell of the south
pole has unit augmentation. Then for every map `p' : Z → Sⁿ` and every CW structure on the sphere
used for Brown's theorem, which is arbitrary and need not be the two-cell decomposition, the Morse
fibration comparison `C_*(F'_b) ⊗ ⟨Crit⟩ → C_*(Z')` is a quasi-isomorphism: every relative cycle
`(u, w)`, with `D u = 0` and `Ψ u = ∂ w`, is a relative boundary `(D u', Ψ u' + ∂ w')`. So the DG
Morse homology of the sphere with coefficients in the chains on the fibre of the Moore-path
replacement of `p'` is the homology of its total space `Z' ≃ Z`. -/
theorem exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq_sphereHeight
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
    {W : Set (sphere (0 : EuclideanSpace ℝ ι) 1)} [CWComplex W] (hW : W = univ)
    (τ : ∀ (n : ℕ) (j : cell W n),
      MoorePathBetween (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h) (map n j 0))
    {Z : Type} [TopologicalSpace Z] {p' : C(Z, sphere (0 : EuclideanSpace ℝ ι) 1)}
    (u : criticalPoints (𝓡 (m + 2)) (sphereHeight v) →₀
      cubicalChainModule (MooreReplacement.Fiber p' (spherePolePoint h))
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k)
    (w : cubicalChainModule (MooreReplacement p') K k)
    (hu : RowFiniteTwistingCocycle.coefficientDifferential
      (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite
      (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p' (spherePolePoint h))
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) u = 0)
    (hw : hX.morseFibrationComparison hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc
        hdense hθ K Γ p' u =
      cubicalChainModuleDifferential (MooreReplacement p') K k w) :
    ∃ u' w', RowFiniteTwistingCocycle.coefficientDifferential
        (hX.barraudCorneaCocycle (isMorse_sphereHeight v) hdense hθ hc S).toRowFinite
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber p' (spherePolePoint h))
          (MooreLoopSpace (sphere (0 : EuclideanSpace ℝ ι) 1) (spherePolePoint h)) k) u' = u ∧
      hX.morseFibrationComparison hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc hdense
          hθ K Γ p' u' +
        cubicalChainModuleDifferential (MooreReplacement p') K k w' = w :=
  hX.exists_coefficientDifferential_eq_and_morseFibrationComparison_add_eq
    hX.isMorseSmale_sphereHeight (isMorse_sphereHeight v) hc hdense hθ K Γ
    (exists_rowFiniteTwistedDifferential_eq_and_linearCombination_add_eq_sphereHeight_of_homotopic
      hp hq h hX hc hdense hθ S K Γ hθh hμS t hμ hΓ)
    τ (hW ▸ subset_univ _) (hW ▸ subset_univ _) u w hu hw

end IsAdaptedPseudoGradient

end TauCeti
