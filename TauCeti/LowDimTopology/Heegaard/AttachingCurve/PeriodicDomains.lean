/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.AttachingCurve.CurveHomology
public import TauCeti.LowDimTopology.Heegaard.CurveSystem.RegionDecomposition

/-!
# Periodic domains and the homology of a closed three-manifold

Let `M` be a `3`-manifold with a Heegaard splitting along the surface `Σ`, and let
`(Σ, α, β, z)` be a pointed Heegaard diagram of `M`: a region system `H` drawn on `Σ` by the
attaching curves of the two handlebodies, with the regions of `H` the components of `Σ ∖ (α ∪ β)`
(`TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition`), and with an intersection point on
every curve. This file identifies the combinatorial homology groups of `H` with homology of `M`.

* For a diagram with one basepoint, the group of periodic domains is isomorphic to `H₂(M; ℤ)`:
  `IsRegionDecomposition.nonempty_periodicDomains_addEquiv_homology_two`.
  This is the content for domains of Proposition 2.15 of Ozsváth and Szabó. Both groups are the
  group of relations `∑ aᵢ [αᵢ] + ∑ bⱼ [βⱼ] = 0` between the attaching curves in `H₁(Σ; ℤ)`, by
  `TauCeti.HeegaardRegionSystem.Drawing.IsRegionDecomposition.exists_periodicDomains_addEquiv_ker`
  and `TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_ker_attachingClass`.
* The homomorphism from curve homology to `H₁(M; ℤ)` is defined and injective:
  `IsRegionDecomposition.curveHomologyToManifoldHomology_injective`.
  So the class `ε(x, y)` of two generators vanishes in curve homology when its image in `H₁(M; ℤ)`
  does.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4 (Definition 2.11 of
  `ε(x, y)`, periodic domains and Proposition 2.15).
-/

public section

noncomputable section

open Module Set
open scoped Real

namespace TauCeti

namespace HeegaardRegionSystem.Drawing.IsRegionDecomposition

/-- The circles `ℝ / 2πℤ` parametrizing the attaching curves have positive length. -/
local instance factTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

universe u v w

variable {Point : Type u} {Region : Type v} {Basepoint : Type w} {E : Type*} {M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  {s : HeegaardSplitting M} [T2Space ↥(s.left ∩ s.right)]
  {hE : finrank ℝ E = 3} {φ : s.left ≃ₜ handlebody s.genus}
  {ψ : s.right ≃ₜ handlebody s.genus}
  {H : HeegaardRegionSystem s.genus Point Region Basepoint}
  {d : H.Drawing (2 * π) ↥(s.left ∩ s.right)}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥(s.left ∩ s.right)]
  {o : HomologicalOrientation ↥(s.left ∩ s.right) F 2} {R : Region → Set ↥(s.left ∩ s.right)}

/-- **Boundaries of domains are null-homologous in the Heegaard surface**, when
the surface is decomposed into the regions of the drawn region system and every curve carries an
intersection point. -/
theorem arcClass_domainBoundary_of_splitting (hR : d.IsRegionDecomposition o R)
    (hF : finrank ℝ F = 2) (hαs : Function.Surjective H.alpha) (hβs : Function.Surjective H.beta)
    (D : Region → ℤ) : d.arcClass ⟨_, H.domainBoundary_mem_arcCycles D⟩ = 0 :=
  have := isCompact_iff_compactSpace.1 s.isCompact_left_inter_right
  hR.arcClass_domainBoundary hF hαs hβs D

/-- **Curve homology embeds in the first homology of the manifold.** For a Heegaard diagram of a
closed `3`-manifold `M`, drawn by the attaching curves of a splitting on a surface decomposed into
its regions, the homomorphism `CurveHomology → H₁(M; ℤ)` is injective if every attaching curve meets
the other family. -/
theorem curveHomologyToManifoldHomology_injective (hR : d.IsRegionDecomposition o R)
    (hF : finrank ℝ F = 2)
    (hα : ∀ k, d.curves.alpha.curve k = s.leftAttachingCurve hE φ k)
    (hβ : ∀ k, d.curves.beta.curve k = s.rightAttachingCurve hE ψ k)
    (hαs : Function.Surjective H.alpha) (hβs : Function.Surjective H.beta) :
    Function.Injective (d.curveHomologyToManifoldHomology hα hβ
      (hR.arcClass_domainBoundary_of_splitting hF hαs hβs)) :=
  d.curveHomologyToManifoldHomology_injective hα hβ _ hαs hβs fun _ ↦
    hR.mem_range_domainBoundary hF

/-- **Periodic domains and the second homology of the manifold.** For a Heegaard diagram of a closed
`3`-manifold `M` with one basepoint, drawn on the surface of a splitting decomposed into its
regions, such that every curve meets the other family and the curves have the homology classes of
the attaching curves of the splitting, the group of periodic domains is isomorphic to `H₂(M; ℤ)`.
When the curves are the attaching curves themselves, the hypotheses on the classes are
`TauCeti.HeegaardRegionSystem.Drawing.alphaClass_eq_leftAttachingClass` and
`TauCeti.HeegaardRegionSystem.Drawing.betaClass_eq_rightAttachingClass`. -/
theorem nonempty_periodicDomains_addEquiv_homology_two [Subsingleton Basepoint] [Nonempty Basepoint]
    (hR : d.IsRegionDecomposition o R) (hF : finrank ℝ F = 2)
    (hα : ∀ k, d.alphaClass k = s.leftAttachingClass hE φ k)
    (hβ : ∀ k, d.betaClass k = s.rightAttachingClass hE ψ k)
    (hαs : Function.Surjective H.alpha) (hβs : Function.Surjective H.beta) :
    Nonempty (H.periodicDomains ≃+ ((singularChains ℤ).obj (TopCat.of M)).homology 2) := by
  have := isCompact_iff_compactSpace.1 s.isCompact_left_inter_right
  have := isPathConnected_iff_pathConnectedSpace.1 (s.isPathConnected_left_inter_right hE)
  obtain ⟨e, -⟩ := hR.exists_periodicDomains_addEquiv_ker hF hαs hβs
  obtain ⟨e'⟩ := s.nonempty_homology_two_linearEquiv_ker_attachingClass hE φ ψ
  rw [funext hα, funext hβ] at e
  exact ⟨e.trans e'.symm.toAddEquiv⟩

end HeegaardRegionSystem.Drawing.IsRegionDecomposition

end TauCeti
