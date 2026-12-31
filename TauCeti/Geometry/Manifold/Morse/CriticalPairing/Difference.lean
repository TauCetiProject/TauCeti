/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPairing
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Turaev.Localization

/-!
# Changing some trajectories of a critical pairing

Let `f` be a Morse function on a closed Riemannian three-manifold `M`, with an adapted
pseudo-gradient. A critical pairing `y`, a family of trajectories which join the critical points of
`f` in pairs, gives a class of nowhere vanishing vector fields, by cancelling the critical points of
the gradient of `f` along the trajectories
(`TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.vectorFieldClass`). This file compares the
classes of two critical pairings `y` and `y'` which share some of their trajectories.

The gradient can be modified in the same way near the common trajectories. So the two classes are
represented by vector fields which agree outside any given neighbourhood `N` of the trajectories
that belong to only one of the pairings
(`TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.exists_vectorFieldClass_eq_mk_eqOn_compl`).
If `M` is oriented, the classes of vector fields form a torsor under `H²(M; ℤ)`, and the Poincaré
dual in `H₁(M; ℤ)` of the difference of the two classes is therefore carried by `N`
(`TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.intCohomologyPoincareDualEquiv_vsub_mem_range`).

In Heegaard Floer homology, `y` and `y'` come from two intersection points of the tori of a pointed
Heegaard diagram. The trajectories that belong to only one of them then form, with the critical
points at their ends, a union of closed curves, and Ozsváth and Szabó identify the dual of the
difference with the class of these curves. The theorem here says that the dual is carried near the
curves; it does not compute the coefficients.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.exists_vectorFieldClass_eq_mk_eqOn_compl`: the
  classes of two critical pairings are represented by vector fields which agree away from the
  trajectories that are not common to both.
* `TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.intCohomologyPoincareDualEquiv_vsub_mem_range`:
  the Poincaré dual of the difference of the two classes is carried by every open neighbourhood of
  these trajectories.
* `TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.vectorFieldClass_eq_of_homologyMap_eq_zero`:
  the two classes agree if these trajectories have a homologically trivial neighbourhood.

## References

* P. Ozsváth, Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
  arXiv:math/0101206, Section 2.6, Definition 2.11 and Lemma 2.19.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Metric Module MonoidalCategory Set
  TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing

section Representatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  {ι κ : Type*} {y : ι → M} {y' : κ → M} {N : Set M}

/-- The trajectories which belong to only one of two critical pairings can be separated from the
common ones: they have an open neighbourhood `Q`, with closure in a given neighbourhood `N`, whose
closure does not meet the closures of the common trajectories. -/
private theorem exists_isOpen_closure_subset (h : hX.IsCriticalPairing y)
    (h' : hX.IsCriticalPairing y') (hf : IsMorse 𝓘(ℝ, E) f) (hN : IsOpen N)
    (hyN : ∀ i, (∀ j, y i ∉ hX.flow.orbit (y' j)) → closure (hX.flow.orbit (y i)) ⊆ N)
    (hyN' : ∀ j, (∀ i, y' j ∉ hX.flow.orbit (y i)) → closure (hX.flow.orbit (y' j)) ⊆ N) :
    ∃ Q : Set M, IsOpen Q ∧ closure Q ⊆ N ∧
      (∀ i, (∀ j, y i ∉ hX.flow.orbit (y' j)) → closure (hX.flow.orbit (y i)) ⊆ Q) ∧
      (∀ j, (∀ i, y' j ∉ hX.flow.orbit (y i)) → closure (hX.flow.orbit (y' j)) ⊆ Q) ∧
      ∀ i j, y i ∈ hX.flow.orbit (y' j) → closure (hX.flow.orbit (y i)) ⊆ (closure Q)ᶜ := by
  have := h.finite hf
  have := h'.finite hf
  -- The union `D` of the trajectories which are not common, and the union `C` of the common ones.
  let D : Set M := (⋃ i : {i // ∀ j, y i ∉ hX.flow.orbit (y' j)}, closure (hX.flow.orbit (y i))) ∪
    ⋃ j : {j // ∀ i, y' j ∉ hX.flow.orbit (y i)}, closure (hX.flow.orbit (y' j))
  let C : Set M := ⋃ i : {i // ∃ j, y i ∈ hX.flow.orbit (y' j)}, closure (hX.flow.orbit (y i))
  have hD : IsClosed D := (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure).union
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  have hDC : Disjoint D C := by
    refine disjoint_iUnion_right.2 fun ⟨i, j, hij⟩ ↦ disjoint_union_left.2
      ⟨disjoint_iUnion_left.2 fun ⟨k, hk⟩ ↦ h.pairwise_disjoint_closure_orbit ?_,
        disjoint_iUnion_left.2 fun ⟨k, hk⟩ ↦ ?_⟩
    · rintro rfl
      exact hk j hij
    · -- The `i`-th trajectory of `y` is the `j`-th trajectory of `y'`.
      dsimp only
      rw [hX.flow.orbit_eq_iff.2 hij]
      refine h'.pairwise_disjoint_closure_orbit ?_
      rintro rfl
      exact hk i (hX.flow.orbit_eq_iff.2 hij ▸ hX.flow.mem_orbit_self _)
  obtain ⟨Q, hQ, hDQ, hQN⟩ := normal_exists_closure_subset hD (hN.inter hC.isOpen_compl)
    (subset_inter (union_subset (iUnion_subset fun i ↦ hyN i i.property)
      (iUnion_subset fun j ↦ hyN' j j.property)) hDC.subset_compl_right)
  refine ⟨Q, hQ, hQN.trans inter_subset_left, fun i hi ↦ ?_, fun j hj ↦ ?_, fun i j hij ↦ ?_⟩
  · exact (subset_iUnion_of_subset ⟨i, hi⟩ subset_rfl).trans (subset_union_left.trans hDQ)
  · exact (subset_iUnion_of_subset ⟨j, hj⟩ subset_rfl).trans (subset_union_right.trans hDQ)
  · exact subset_compl_comm.1 ((hQN.trans inter_subset_right).trans
      (compl_subset_compl.2 (subset_iUnion_of_subset ⟨i, j, hij⟩ subset_rfl)))

/-- For two critical pairings there are cancelling balls around the trajectories of each, such that
the balls around the common trajectories are inside those of the second pairing, and the balls
around the other trajectories are inside a given separating set `Q`. -/
private theorem exists_cancellingBalls_support_subset (h : hX.IsCriticalPairing y)
    (h' : hX.IsCriticalPairing y') (hf : IsMorse 𝓘(ℝ, E) f) {d : ℕ} (hd : finrank ℝ E = d)
    {Q : Set M} (hQ : IsOpen Q)
    (hyQ : ∀ i, (∀ j, y i ∉ hX.flow.orbit (y' j)) → closure (hX.flow.orbit (y i)) ⊆ Q)
    (hyQ' : ∀ j, (∀ i, y' j ∉ hX.flow.orbit (y i)) → closure (hX.flow.orbit (y' j)) ⊆ Q)
    (hcQ : ∀ i j, y i ∈ hX.flow.orbit (y' j) → closure (hX.flow.orbit (y i)) ⊆ (closure Q)ᶜ) :
    ∃ (B : CancellingBalls 𝓘(ℝ, E) f d ι) (B' : CancellingBalls 𝓘(ℝ, E) f d κ),
      (∀ i, closure (hX.flow.orbit (y i)) ⊆ B.support) ∧
      (∀ j, closure (hX.flow.orbit (y' j)) ⊆ B'.support) ∧
      B.support ⊆ Q ∪ ((closure Q)ᶜ ∩ B'.support) ∧ B'.support ⊆ Q ∪ (closure Q)ᶜ := by
  classical
  have hP : IsOpen (closure Q)ᶜ := isClosed_closure.isOpen_compl
  -- Balls around the trajectories of `y'`, inside `Q` or outside its closure.
  obtain ⟨B', hB'⟩ := h'.exists_cancellingBalls hf hd
    (U := fun j ↦ if ∀ i, y' j ∉ hX.flow.orbit (y i) then Q else (closure Q)ᶜ)
    (fun j ↦ by split_ifs <;> assumption) fun j ↦ by
      split_ifs with hj
      · exact hyQ' j hj
      · push Not at hj
        obtain ⟨i, hi⟩ := hj
        have hij := hX.flow.orbit_eq_iff.2 hi
        exact hij ▸ hcQ i j (hij ▸ hX.flow.mem_orbit_self _)
  have hyB' (j : κ) : closure (hX.flow.orbit (y' j)) ⊆ B'.support :=
    B'.support_def ▸ subset_iUnion_of_subset j (hB' j).1
  -- Balls around the trajectories of `y`: the common ones lie in the balls around those of `y'`.
  obtain ⟨B, hB⟩ := h.exists_cancellingBalls hf hd
    (U := fun i ↦ if ∀ j, y i ∉ hX.flow.orbit (y' j) then Q else (closure Q)ᶜ ∩ B'.support)
    (fun i ↦ by split_ifs; exacts [hQ, hP.inter B'.isOpen_support]) fun i ↦ by
      split_ifs with hi
      · exact hyQ i hi
      · push Not at hi
        obtain ⟨j, hj⟩ := hi
        exact subset_inter (hcQ i j hj) (hX.flow.orbit_eq_iff.2 hj ▸ hyB' j)
  have hyB (i : ι) : closure (hX.flow.orbit (y i)) ⊆ B.support :=
    B.support_def ▸ subset_iUnion_of_subset i (hB i).1
  have hBsub : B.support ⊆ Q ∪ ((closure Q)ᶜ ∩ B'.support) := by
    refine B.support_def ▸ iUnion_subset fun i ↦
      (image_subset_range _ _).trans ((hB i).2.trans ?_)
    split_ifs
    exacts [subset_union_left, subset_union_right]
  have hBsub' : B'.support ⊆ Q ∪ (closure Q)ᶜ := by
    refine B'.support_def ▸ iUnion_subset fun j ↦
      (image_subset_range _ _).trans ((hB' j).2.trans ?_)
    split_ifs
    exacts [subset_union_left, subset_union_right]
  exact ⟨B, B', hyB, hyB', hBsub, hBsub'⟩

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Two critical pairings give vector fields which agree away from the trajectories that are not
common.** Let `y` and `y'` be critical pairings for a Morse function on a closed Riemannian
three-manifold, and let the open set `N` contain the closures of the trajectories which belong to
only one of the two. Then the classes of vector fields of `y` and `y'` are represented by nowhere
vanishing vector fields which agree outside a closed set `K ⊆ N`. -/
theorem exists_vectorFieldClass_eq_mk_eqOn_compl (h : hX.IsCriticalPairing y)
    (h' : hX.IsCriticalPairing y') (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) (hN : IsOpen N)
    (hyN : ∀ i, (∀ j, y i ∉ hX.flow.orbit (y' j)) → closure (hX.flow.orbit (y i)) ⊆ N)
    (hyN' : ∀ j, (∀ i, y' j ∉ hX.flow.orbit (y i)) → closure (hX.flow.orbit (y' j)) ⊆ N) :
    ∃ (V W : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
      (hV : Continuous fun x ↦ (V x : TangentBundle 𝓘(ℝ, E) M)) (hV₀ : ∀ x, V x ≠ 0)
      (hW : Continuous fun x ↦ (W x : TangentBundle 𝓘(ℝ, E) M)) (hW₀ : ∀ x, W x ≠ 0) (K : Set M),
      IsClosed K ∧ K ⊆ N ∧ (∀ x ∉ K, V x = W x) ∧
        h.vectorFieldClass hf hd = .mk hV hV₀ ∧ h'.vectorFieldClass hf hd = .mk hW hW₀ := by
  classical
  have := h.finite hf
  have := h'.finite hf
  obtain ⟨Q, hQ, hQN, hyQ, hyQ', hcQ⟩ := h.exists_isOpen_closure_subset h' hf hN hyN hyN'
  obtain ⟨B, B', hyB, hyB', hBsub, hBsub'⟩ :=
    h.exists_cancellingBalls_support_subset h' hf hd hQ hyQ hyQ' hcQ
  obtain ⟨V, hV, hV₀, hVf⟩ := B.exists_continuous_ne_zero le_rfl hf
  obtain ⟨W, hW, hW₀, hWf⟩ := B'.exists_continuous_ne_zero le_rfl hf
  -- On the frontier of `Q` both fields are the gradient, so `W` on `Q` and `V` elsewhere fit.
  have hglue : Continuous fun x ↦ (Q.piecewise W V x : TangentBundle 𝓘(ℝ, E) M) := by
    refine (hW.piecewise (s := Q) (fun x hx ↦ ?_) hV).congr fun x ↦ ?_
    · have hxQ : x ∉ Q := hQ.frontier_eq ▸ hx |>.2
      have hxP : x ∉ (closure Q)ᶜ := not_not.2 (frontier_subset_closure hx)
      rw [hVf x fun hxB ↦ (hBsub hxB).elim hxQ fun h ↦ hxP h.1,
        hWf x fun hxB ↦ (hBsub' hxB).elim hxQ hxP]
    · by_cases hx : x ∈ Q <;> simp [hx]
  have hglue₀ (x : M) : Q.piecewise W V x ≠ 0 := by
    by_cases hx : x ∈ Q <;> simp [hx, hV₀, hW₀]
  refine ⟨V, Q.piecewise W V, hV, hV₀, hglue, hglue₀, closure Q, isClosed_closure, hQN,
    fun x hx ↦ (piecewise_eq_of_notMem _ _ _ fun hxQ ↦ hx (subset_closure hxQ)).symm,
    (h.vectorFieldClass_eq hf hd B hyB).trans (B.vectorFieldClass_eq_mk hf hV hV₀ hVf),
    (h'.vectorFieldClass_eq hf hd B' hyB').trans (B'.vectorFieldClass_eq_mk hf hglue hglue₀
      fun x hx ↦ ?_)⟩
  by_cases hxQ : x ∈ Q
  · rw [piecewise_eq_of_mem _ _ _ hxQ, hWf x hx]
  · rw [piecewise_eq_of_notMem _ _ _ hxQ, hVf x fun hxB ↦ (hBsub hxB).elim hxQ fun h ↦ hx h.2]

end Representatives

section Difference

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  {ι κ : Type*} {y : ι → M} {y' : κ → M}

/-- **The classes of two critical pairings differ near the trajectories that are not common.** Let
`y` and `y'` be critical pairings for a Morse function on a closed oriented Riemannian
three-manifold `M`, and let the open set `N` contain the closures of the trajectories which belong
to only one of the two. Then the Poincaré dual of the difference of the classes of vector fields of
`y'` and `y` lies in the image of `H₁(N; ℤ) → H₁(M; ℤ)`. -/
theorem intCohomologyPoincareDualEquiv_vsub_mem_range (oM : HomologicalOrientation M E 3)
    (s : VectorBundleOrientation E (TangentSpace 𝓘(ℝ, E) : M → Type) (Fin 3))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) (h : hX.IsCriticalPairing y)
    (h' : hX.IsCriticalPairing y') (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) (N : Opens M)
    (hyN : ∀ i, (∀ j, y i ∉ hX.flow.orbit (y' j)) → closure (hX.flow.orbit (y i)) ⊆ N)
    (hyN' : ∀ j, (∀ i, y' j ∉ hX.flow.orbit (y i)) → closure (hX.flow.orbit (y' j)) ⊆ N) :
    haveI := 𝓘(ℝ, E).secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact E M
    haveI : Nonempty (VectorFieldClass E (TangentSpace 𝓘(ℝ, E) : M → Type)) :=
      ⟨h.vectorFieldClass hf hd⟩
    letI := VectorFieldClass.addTorsor 𝓘(ℝ, E) (V := (TangentSpace 𝓘(ℝ, E) : M → Type)) s o hd hd
    oM.intCohomologyPoincareDualEquiv hd (p := 2) (q := 1) rfl
        (h'.vectorFieldClass hf hd -ᵥ h.vectorFieldClass hf hd) ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of N ⟶ TopCat.of M)).hom := by
  have : Nonempty (VectorFieldClass E (TangentSpace 𝓘(ℝ, E) : M → Type)) :=
    ⟨h.vectorFieldClass hf hd⟩
  obtain ⟨V, W, hV, hV₀, hW, hW₀, K, hK, hKN, hVW, hyV, hyW⟩ :=
    h.exists_vectorFieldClass_eq_mk_eqOn_compl h' hf hd N.isOpen hyN hyN'
  rw [hyV, hyW]
  exact VectorFieldClass.intCohomologyPoincareDualEquiv_vsub_mem_range s o 𝓘(ℝ, E) hd hd oM hK
    ((NonvanishingHomotopicOn.refl hV.continuousOn fun x _ ↦ hV₀ x).congr (fun _ _ ↦ rfl) hVW) N hKN

/-- **Critical pairings which differ by homologically trivial curves have the same class.** Let `y`
and `y'` be critical pairings for a Morse function on a closed oriented Riemannian three-manifold
`M`, and let the open set `N` contain the closures of the trajectories which belong to only one of
the two. If the inclusion of `N` is zero on `H₁(-; ℤ)`, then `y` and `y'` give the same class of
nowhere vanishing vector fields. -/
theorem vectorFieldClass_eq_of_homologyMap_eq_zero (oM : HomologicalOrientation M E 3)
    (s : VectorBundleOrientation E (TangentSpace 𝓘(ℝ, E) : M → Type) (Fin 3))
    (h : hX.IsCriticalPairing y) (h' : hX.IsCriticalPairing y') (hf : IsMorse 𝓘(ℝ, E) f)
    (hd : finrank ℝ E = 3) (N : Opens M)
    (hyN : ∀ i, (∀ j, y i ∉ hX.flow.orbit (y' j)) → closure (hX.flow.orbit (y i)) ⊆ N)
    (hyN' : ∀ j, (∀ i, y' j ∉ hX.flow.orbit (y i)) → closure (hX.flow.orbit (y' j)) ⊆ N)
    (hN₀ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of N ⟶ TopCat.of M) = 0) :
    h.vectorFieldClass hf hd = h'.vectorFieldClass hf hd := by
  obtain ⟨V, W, hV, hV₀, hW, hW₀, K, hK, hKN, hVW, hyV, hyW⟩ :=
    h.exists_vectorFieldClass_eq_mk_eqOn_compl h' hf hd N.isOpen hyN hyN'
  rw [hyV, hyW]
  exact VectorFieldClass.mk_eq_mk_of_nonvanishingHomotopicOn_compl s 𝓘(ℝ, E) hd hd oM hK
    ((NonvanishingHomotopicOn.refl hV.continuousOn fun x _ ↦ hV₀ x).congr (fun _ _ ↦ rfl) hVW) N
    hKN hN₀

end Difference

end TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing
