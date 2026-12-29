/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Representing

/-!
# Continuation chain systems representing the fundamental classes

Let `f₀` and `f₁` be Morse functions on compact boundaryless manifolds `M` and `M'` with adapted
pseudo-gradients, and let `φ : M → M'` be a continuous map. A continuation chain system on the
continuation spaces `N(x, y)` along `φ` represents the fundamental classes
(`TauCeti.IsAdaptedPseudoGradient.ContinuationRepresentsFundamentalClasses`) when its chains
represent classes of the pairs `(N(x, y), ∂N(x, y))` which generate the local homology at every
unbroken configuration. This is the condition under which a continuation chain system computes the
direct map of `φ` on DG Morse homology, stated without a choice of the classes, as
`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses` does for twisting chain systems.

For a Morse–Smale map `φ` of class `C¹` and coefficients in a ring whose only unit is `1`, such as
`ZMod 2`, such chain systems exist between any two twisting chain systems representing the
fundamental classes
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_continuationRepresentsFundamentalClasses`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {ι : Type}

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : C(M, M')) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (hf₁ : IsMorse 𝓘(ℝ, E') f₁) {c₀ c₁ : ι → ℝ}
  (hc₀ : ∀ i (x : criticalPoints 𝓘(ℝ, E) f₀), c₀ i ≠ f₀ x)
  (hc₁ : ∀ i (x : criticalPoints 𝓘(ℝ, E') f₁), c₁ i ≠ f₁ x)
  [Fintype (criticalPoints 𝓘(ℝ, E) f₀)] [Fintype (criticalPoints 𝓘(ℝ, E') f₁)]
  {k : Type} [CommRing k]
  {S₀ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f₀ ↦
    (manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ)) (hX₀.morseBrokenTrajectorySpaceComp hc₀) k}
  {S₁ : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E') f₁ ↦
    (manifoldMorseIndex 𝓘(ℝ, E') f₁ x : ℤ)) (hX₁.morseBrokenTrajectorySpaceComp hc₁) k}

/-- A continuation chain system on the continuation spaces `N(x, y)` along `φ` **represents the
fundamental classes** if its chain at each pair represents a class of
`H_{ind x - ind y}(N(x, y), ∂N(x, y); k)` which generates the local homology at every unbroken
configuration. -/
def ContinuationRepresentsFundamentalClasses (T : ContinuationChainSystem
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁) : Prop :=
  ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
      ((TopPair.ofSubset
        (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
        (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
    (∀ x y, IsFundamentalClassRel (ν x y)) ∧
    T.IsRepresenting
      (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
        TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
      (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν

/-- A continuation chain system represents the fundamental classes when it represents, relative to
the boundaries of the continuation spaces, a family of fundamental classes. -/
theorem continuationRepresentsFundamentalClasses_iff {T : ContinuationChainSystem
    (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
      TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
    (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
    (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
      hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁} :
    hX₀.ContinuationRepresentsFundamentalClasses φ hX₁ hf₁ hc₀ hc₁ T ↔
      ∃ ν : ∀ (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁),
          ((TopPair.ofSubset
            (X := TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
            (hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y)).cubicalChainComplex
              k).homology
            ((manifoldMorseIndex 𝓘(ℝ, E) f₀ x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E') f₁ y).toNat,
        (∀ x y, IsFundamentalClassRel (ν x y)) ∧
        T.IsRepresenting
          (N := fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y : criticalPoints 𝓘(ℝ, E') f₁) ↦
            TopCat.of (hX₀.morseContinuationSpace φ hX₁ hf₁ c₀ c₁ x y))
          (fun x y ↦ hX₀.morseContinuationSpaceBoundary φ hX₁ hf₁ c₀ c₁ x y) ν :=
  Iff.rfl

variable {hX₀ φ hX₁}

/-- **Continuation chain systems representing the fundamental classes exist** along every
Morse–Smale map of class `C¹`, between twisting chain systems representing the fundamental classes,
with coefficients in a ring whose only unit is `1`. -/
theorem IsMorseSmaleMap.exists_continuationRepresentsFundamentalClasses [Countable ι]
    (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    (hdense₀ : ∀ x y : criticalPoints 𝓘(ℝ, E) f₀, Ioo (f₀ y) (f₀ x) ⊆ closure (range c₀))
    (hdense₁ : ∀ x y : criticalPoints 𝓘(ℝ, E') f₁, Ioo (f₁ y) (f₁ x) ⊆ closure (range c₁))
    [Subsingleton kˣ] (hS₀ : hX₀.RepresentsFundamentalClasses hc₀ S₀)
    (hS₁ : hX₁.RepresentsFundamentalClasses hc₁ S₁) :
    ∃ T : ContinuationChainSystem
      (fun (x y : criticalPoints 𝓘(ℝ, E) f₀) (z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceSourceComp φ hX₁ hf₁ hc₀ x y z)
      (fun (x : criticalPoints 𝓘(ℝ, E) f₀) (y z : criticalPoints 𝓘(ℝ, E') f₁) ↦
        hX₀.morseContinuationSpaceTargetComp φ hX₁ hf₁ hc₁ x y z) S₀ S₁,
      hX₀.ContinuationRepresentsFundamentalClasses φ hX₁ hf₁ hc₀ hc₁ T :=
  let ⟨_, hμ₀, hS₀⟩ := (hX₀.representsFundamentalClasses_iff hc₀).1 hS₀
  let ⟨_, hμ₁, hS₁⟩ := (hX₁.representsFundamentalClasses_iff hc₁).1 hS₁
  let ⟨ν, hν, T, hT⟩ := h.exists_continuationChainSystem_isRepresenting h₀ h₁ hf₀ hφ hc₀ hc₁
    hdense₀ hdense₁ k hμ₀ hS₀ hμ₁ hS₁
  ⟨T, ν, hν, hT⟩

end IsAdaptedPseudoGradient

end TauCeti
