/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.VectorFieldClass
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Turaev.Localization
public import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The difference of two cancellations of a Morse gradient

Let `f` be a Morse function on a closed oriented Riemannian three-manifold `M`. Two systems `B` and
`B'` of cancelling balls (`TauCeti.CancellingBalls`), which may pair the critical points of `f` in
different ways, give two classes of nowhere vanishing vector fields
(`TauCeti.CancellingBalls.vectorFieldClass`). Both are represented by fields which agree with the
gradient of `f` outside the balls. So the two representatives agree outside the balls of `B` and
`B'`, and the Poincaré dual in `H₁(M; ℤ)` of the difference of the two classes is carried by every
open neighbourhood of the closure of the union of these balls
(`TauCeti.CancellingBalls.poincareDual_vectorFieldClass_vsub_mem_range`).

Ozsváth and Szabó associate a system of balls with an intersection point `x` of the two tori of a
pointed Heegaard diagram of `M`: neighbourhoods of the gradient trajectories through the points of
`x` and through the basepoint. For two intersection points `x` and `y` the theorem then says that
the difference of the two classes is dual to a class carried by a neighbourhood of the trajectories
through `x`, `y` and the basepoint.

## Main results

* `TauCeti.CancellingBalls.nonvanishingHomotopicOn_compl`: vector fields without zeros which agree
  with the gradient outside two systems of balls are homotopic there through such fields.
* `TauCeti.CancellingBalls.poincareDual_vectorFieldClass_vsub_mem_range`: the Poincaré dual of the
  difference of the two classes is carried by the neighbourhoods of the balls.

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
  {f : M → ℝ} {ι ι' : Type*}

/-- **Two modifications of a Morse gradient are homotopic outside the balls.** Let `V` and `W` be
vector fields which agree with the gradient of `f` outside the open balls of two systems `B` and
`B'` of cancelling balls, with `V` continuous and nowhere vanishing. Then `V` and `W` agree outside
the closure of the union of these balls, and so are homotopic there through sections without
zeros. -/
theorem nonvanishingHomotopicOn_compl {d : ℕ} (B : CancellingBalls I f d ι)
    (B' : CancellingBalls I f d ι') {V W : ∀ x : M, TangentSpace I x}
    (hV : Continuous fun x ↦ (V x : TangentBundle I M)) (hV₀ : ∀ x, V x ≠ 0)
    (h : ∀ x ∉ B.support, V x = Manifold.mgradient I f x)
    (h' : ∀ x ∉ B'.support, W x = Manifold.mgradient I f x) :
    NonvanishingHomotopicOn E (closure (B.support ∪ B'.support))ᶜ V W :=
  (NonvanishingHomotopicOn.refl hV.continuousOn fun x _ ↦ hV₀ x).congr (fun _ _ ↦ rfl) fun x hx ↦
    have hx' := notMem_subset subset_closure hx
    (h x fun hB ↦ hx' (.inl hB)).trans (h' x fun hB ↦ hx' (.inr hB)).symm

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [Finite ι] [Finite ι']

/-- **The classes of two cancellations of a Morse gradient differ near the balls.** Let `B` and `B'`
be two systems of cancelling balls for a Morse function `f` on a closed oriented Riemannian
three-manifold `M`. Then the Poincaré dual of the difference of the classes of vector fields
obtained from the gradient of `f` by cancelling its critical points in the balls of `B'` and in
those of `B` lies in the image of `H₁(N; ℤ) → H₁(M; ℤ)`, for every open neighbourhood `N` of the
closure of the union of all these balls. -/
theorem poincareDual_vectorFieldClass_vsub_mem_range [ChartedSpace E M]
    (oM : HomologicalOrientation M E 3)
    (s : VectorBundleOrientation E (TangentSpace I : M → Type) (Fin 3))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) (hE : finrank ℝ E = 3)
    (B : CancellingBalls I f 3 ι) (B' : CancellingBalls I f 3 ι') (hf : IsMorse I f) (N : Opens M)
    (hN : closure (B.support ∪ B'.support) ⊆ N) :
    haveI : Nonempty (VectorFieldClass E (TangentSpace I : M → Type)) := ⟨B.vectorFieldClass hf⟩
    letI := VectorFieldClass.addTorsor I (V := (TangentSpace I : M → Type)) s o hE hE
    oM.intCohomologyPoincareDualEquiv hE (p := 2) (q := 1) rfl
        (B'.vectorFieldClass hf -ᵥ B.vectorFieldClass hf) ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of N ⟶ TopCat.of M)).hom := by
  have : Nonempty (VectorFieldClass E (TangentSpace I : M → Type)) := ⟨B.vectorFieldClass hf⟩
  obtain ⟨V, hV, hV₀, h⟩ := B.exists_continuous_ne_zero le_rfl hf
  obtain ⟨W, hW, hW₀, h'⟩ := B'.exists_continuous_ne_zero le_rfl hf
  rw [B.vectorFieldClass_eq_mk hf hV hV₀ h, B'.vectorFieldClass_eq_mk hf hW hW₀ h']
  exact VectorFieldClass.poincareDual_vsub_mem_range I s o hE hE oM isClosed_closure
    (B.nonvanishingHomotopicOn_compl B' hV hV₀ h h') N hN

end TauCeti.CancellingBalls
