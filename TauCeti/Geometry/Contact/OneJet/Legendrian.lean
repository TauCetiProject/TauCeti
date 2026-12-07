/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Contact.OneJet.Cartan
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Section
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Legendrian sections of the first jets of a real line bundle

Let `V` be a smooth real line bundle over a smooth boundaryless manifold `M` of dimension `n`, and
equip the total space of its first-jet bundle `J¹V`, of dimension `2 n + 1`, with the Cartan
contact structure (`TauCeti.FirstJetBundle.cartanDistribution`,
`TauCeti.FirstJetBundle.isContactDistribution_cartanDistribution`). This file identifies the
Legendrian sections of `J¹V → M`: they are exactly the first-jet extensions of the smooth sections
of `V`.

A smooth section `σ` of `J¹V` is an embedding, with the bundle projection as a smooth left inverse,
and its source has half the dimension of the Cartan hyperplanes. So it is a Legendrian embedding
exactly when it is horizontal for the Cartan distribution
(`TauCeti.FirstJetBundle.isLegendrianEmbedding_iff_isHorizontalMap`), and by the graph criterion
`TauCeti.FirstJetBundle.isHorizontalMap_cartanDistribution_iff` exactly when `σ` is the first jet
of its value section `y ↦ value (σ y)`
(`TauCeti.FirstJetBundle.isLegendrianEmbedding_iff_eq_jet`). In particular the first jet
`y ↦ j¹s(y)` of every smooth section `s` of `V` is a Legendrian embedding
(`TauCeti.FirstJetBundle.isLegendrianEmbedding_jet`), and so is the zero section of `J¹V`
(`TauCeti.FirstJetBundle.isLegendrianEmbedding_zeroSection`), the first jet of the zero section of
`V`.

This is the twisted form of the graph criterion for `J¹M = T*M × ℝ` with the contact form
`dz - λ` (`TauCeti.CotangentBundle.isLegendrianEmbedding_contactization_liouvilleForm_iff`), in
which the contact line `V` may be a nontrivial line bundle. The zero section of `J¹V` is the
Legendrian submanifold of the one-jet model of a neighbourhood of a Legendrian submanifold whose
contact line is `V`.

## Main results

* `TauCeti.FirstJetBundle.isLegendrianEmbedding_iff_eq_jet`: a smooth section of `J¹V` is a
  Legendrian embedding exactly when it is the first jet of its value section.
* `TauCeti.FirstJetBundle.isLegendrianEmbedding_jet`: first jets of smooth sections of `V` are
  Legendrian embeddings.
* `TauCeti.FirstJetBundle.isLegendrianEmbedding_zeroSection`: the zero section of `J¹V` is a
  Legendrian embedding.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer (1989), Appendix 4 (Legendrian submanifolds of the space of one-jets).
* D. J. Saunders, *The Geometry of Jet Bundles*, London Math. Soc. Lecture Note Series 142,
  Chapter 4 (first-order jet bundles and their contact structure).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.FirstJetBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I]

/-- **Horizontal sections of `J¹V` are Legendrian.** For a contact structure `D` on the total
space of the first jets of a real line bundle, such as the Cartan distribution, a smooth section
`σ` of `J¹V` is a Legendrian embedding for `D` exactly when it is horizontal: the bundle
projection is a smooth left inverse, and the base has half the dimension of the contact
hyperplanes. -/
theorem isLegendrianEmbedding_iff_isHorizontalMap
    {D : Π j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V),
      Submodule ℝ (TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j)}
    (hD : IsContactDistribution (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) 1 D)
    {σ : Π x, FirstJetBundle I ℝ V x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ∞
      (fun y ↦ TotalSpace.mk' (ℝ × (E →L[ℝ] ℝ)) y (σ y))) :
    IsLegendrianEmbedding I D (fun y ↦ TotalSpace.mk' (ℝ × (E →L[ℝ] ℝ)) y (σ y)) ↔
      IsHorizontalMap I D (fun y ↦ TotalSpace.mk' (ℝ × (E →L[ℝ] ℝ)) y (σ y)) := by
  refine ⟨fun h ↦ h.isHorizontalMap, fun h ↦ ?_⟩
  -- The bundle projection of `J¹V` is a smooth left inverse of the section.
  have hemb := hσ.isSmoothEmbedding_of_leftInverse (by simp)
    (contMDiff_proj (FirstJetBundle I ℝ V)) (g := TotalSpace.proj) fun _ ↦ rfl
  refine (isLegendrianEmbedding_iff_of_isSmoothEmbedding hemb).2
    ⟨hD, hemb.isImmersion, h, ?_⟩
  rw [finrank_prod, finrank_prod, finrank_self, ContinuousLinearMap.dual_finrank_eq]
  ring

/-- **The Legendrian sections of `J¹V` are the first jets.** A smooth section `σ` of the first
jets of a real line bundle is a Legendrian embedding for the Cartan contact structure exactly when
it is the first-jet extension of its value section `y ↦ value (σ y)`. -/
theorem isLegendrianEmbedding_iff_eq_jet {σ : Π x, FirstJetBundle I ℝ V x}
    (hσ : ContMDiff I (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ∞
      (fun y ↦ TotalSpace.mk' (ℝ × (E →L[ℝ] ℝ)) y (σ y))) :
    IsLegendrianEmbedding I (cartanDistribution I ℝ V)
        (fun y ↦ TotalSpace.mk' (ℝ × (E →L[ℝ] ℝ)) y (σ y)) ↔
      σ = jet I ℝ (fun y ↦ value I ℝ y (σ y)) :=
  (isLegendrianEmbedding_iff_isHorizontalMap isContactDistribution_cartanDistribution hσ).trans
    (isHorizontalMap_cartanDistribution_iff (hσ.mdifferentiable (by simp)))

/-- **First jets are Legendrian.** For a smooth section `s` of a real line bundle `V`, the
first-jet extension `y ↦ j¹s(y)` is a Legendrian embedding into `J¹V` with its Cartan contact
structure. -/
theorem isLegendrianEmbedding_jet {s : Π x, V x}
    (hs : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ fun x ↦ TotalSpace.mk' ℝ x (s x)) :
    IsLegendrianEmbedding I (cartanDistribution I ℝ V)
      (fun y ↦ TotalSpace.mk' (ℝ × (E →L[ℝ] ℝ)) y (jet I ℝ s y)) := by
  have hjet := (jetExtension I ℝ V ⟨s, hs⟩).contMDiff
  simp only [jetExtension_apply, ContMDiffSection.coeFn_mk] at hjet
  exact (isLegendrianEmbedding_iff_eq_jet hjet).2 <| by simp only [value_jet]

/-- **The zero section of `J¹V` is Legendrian.** The zero section of the first jets of a real
line bundle, the first-jet extension of the zero section of the bundle, is a Legendrian embedding
for the Cartan contact structure. -/
theorem isLegendrianEmbedding_zeroSection :
    IsLegendrianEmbedding I (cartanDistribution I ℝ V)
      (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) := by
  -- The zero section of `J¹V` is the graph of the first jet of the zero section of `V`: both
  -- send `y` to the point `⟨y, 0⟩` of the total space, by definition of `zeroSection`.
  have hzero : zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) =
      fun y ↦ TotalSpace.mk' (ℝ × (E →L[ℝ] ℝ)) y (jet I ℝ (0 : Π x, V x) y) :=
    funext fun y ↦ by rw [jet_zero]; rfl
  rw [hzero]
  -- The zero section of `V` is `fun y ↦ ⟨y, 0⟩` by definition, so it is the graph of `s := 0`.
  exact isLegendrianEmbedding_jet (s := 0) (contMDiff_zeroSection ℝ V)

end TauCeti.FirstJetBundle
