/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.VectorFieldClass
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Turaev.Localization

/-!
# The difference of two cancellations of a Morse gradient

Let `f` be a Morse function on a closed oriented Riemannian three-manifold `M`. Two systems `B` and
`B'` of cancelling balls (`TauCeti.CancellingBalls`), which may pair the critical points of `f` in
different ways, give two classes of nowhere vanishing vector fields
(`TauCeti.CancellingBalls.vectorFieldClass`). Both are represented by fields which agree with the
gradient of `f` outside the balls. So the two representatives agree, and are homotopic, outside the
balls of `B` and `B'` (`TauCeti.nonvanishingHomotopicOn_compl_of_eq_mgradient`), and the Poincaré
dual in `H₁(M; ℤ)` of the difference of the two classes is carried by every open neighbourhood of
the closure of the union of these balls
(`TauCeti.CancellingBalls.intCohomologyPoincareDualEquiv_vectorFieldClass_vsub_mem_range`).

Ozsváth and Szabó associate a system of balls with an intersection point `x` of the two tori of a
pointed Heegaard diagram of `M`: neighbourhoods of the gradient trajectories through the points of
`x` and through the basepoint. For two intersection points `x` and `y` the theorem then says that
the difference of the two classes is dual to a class carried by a neighbourhood of the trajectories
through `x`, `y` and the basepoint.

## Main results

* `TauCeti.CancellingBalls.intCohomologyPoincareDualEquiv_vectorFieldClass_vsub_mem_range`: the
  Poincaré dual of the difference of the two classes is carried by the neighbourhoods of the balls.

## References

* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
  arXiv:math/0101206, Section 2.6, Definition 2.11 and Lemma 2.19.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.CancellingBalls

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne

variable {E : Type} {H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {ι ι' : Type*} [I.Boundaryless] [T2Space M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **The classes of two cancellations of a Morse gradient differ near the balls.** Let `B` and `B'`
be two systems of cancelling balls for a Morse function `f` on a closed oriented Riemannian
three-manifold `M`. Then the Poincaré dual of the difference of the classes of vector fields
obtained from the gradient of `f` by cancelling its critical points in the balls of `B'` and in
those of `B` lies in the image of `H₁(N; ℤ) → H₁(M; ℤ)`, for every open neighbourhood `N` of the
closure of the union of all these balls. -/
theorem intCohomologyPoincareDualEquiv_vectorFieldClass_vsub_mem_range [ChartedSpace E M]
    (oM : HomologicalOrientation M E 3)
    (s : VectorBundleOrientation E (TangentSpace I : M → Type) (Fin 3))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) (hE : finrank ℝ E = 3)
    (B : CancellingBalls I f 3 ι) (B' : CancellingBalls I f 3 ι') (hf : IsMorse I f) (N : Opens M)
    (hN : closure (B.support ∪ B'.support) ⊆ N) :
    haveI := B.finite hf.finite_criticalPoints
    haveI := B'.finite hf.finite_criticalPoints
    haveI := I.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact H M
    haveI : Nonempty (VectorFieldClass E (TangentSpace I : M → Type)) := ⟨B.vectorFieldClass hf⟩
    letI := VectorFieldClass.addTorsor I (V := (TangentSpace I : M → Type)) s o hE hE
    oM.intCohomologyPoincareDualEquiv hE (p := 2) (q := 1) rfl
        (B'.vectorFieldClass hf -ᵥ B.vectorFieldClass hf) ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of N ⟶ TopCat.of M)).hom := by
  have := B.finite hf.finite_criticalPoints
  have := B'.finite hf.finite_criticalPoints
  have : Nonempty (VectorFieldClass E (TangentSpace I : M → Type)) := ⟨B.vectorFieldClass hf⟩
  obtain ⟨V, hV, hV₀, h⟩ := B.exists_continuous_ne_zero le_rfl hf
  obtain ⟨W, hW, hW₀, h'⟩ := B'.exists_continuous_ne_zero le_rfl hf
  rw [B.vectorFieldClass_eq_mk hf hV hV₀ h, B'.vectorFieldClass_eq_mk hf hW hW₀ h']
  have hcrit : criticalPoints I f ⊆ B.support ∪ B'.support :=
    (B.support_def ▸ B.criticalPoints_subset).trans subset_union_left
  exact VectorFieldClass.intCohomologyPoincareDualEquiv_vsub_mem_range s o I hE hE oM
    isClosed_closure
    ((nonvanishingHomotopicOn_compl_of_eq_mgradient hcrit hV.continuousOn
      (fun x hx ↦ h x fun hB ↦ hx (.inl hB)) fun x hx ↦ h' x fun hB ↦ hx (.inr hB)).mono
        (compl_subset_compl.2 subset_closure)) N hN

end TauCeti.CancellingBalls
