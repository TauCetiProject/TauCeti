/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.Morse.VectorFieldClass
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Morse.Stable.TrajectoryBall

/-!
# Cancelling the critical points of a Morse function along trajectories

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted pseudo-gradient
`X`. A family of points `y i` of `M` is a *critical pairing* if every critical point of `f` is an
end of the trajectory of exactly one of the points `y i`, and the two ends of each of these
trajectories have Morse indices of opposite parity
(`TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing`).

The closures of the trajectories of a critical pairing are disjoint, and they have disjoint
neighbourhoods which are embedded balls
(`TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.exists_cancellingBalls`). So the critical points
can be cancelled in pairs along the trajectories. On a Riemannian three-manifold this gives a class
of nowhere vanishing vector fields for Turaev's homology relation, represented by the vector fields
which agree with the gradient of `f` outside such balls
(`TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.vectorFieldClass`). It depends only on the
trajectories and not on the balls: two systems of balls around the trajectories contain a common
third one (`TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.vectorFieldClass_eq`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing`: a family of points whose trajectories join
  the critical points in pairs of indices of opposite parity.
* `TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.vectorFieldClass`: the class of nowhere
  vanishing vector fields obtained from the gradient by cancelling the critical points along the
  trajectories.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.exists_cancellingBalls`: disjoint embedded
  balls around the trajectories of a critical pairing, in prescribed neighbourhoods.
* `TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.vectorFieldClass_eq`: the class can be computed
  with any cancelling balls which contain the trajectories.
* `TauCeti.IsAdaptedPseudoGradient.IsCriticalPairing.vectorFieldClass_congr`: the class depends only
  on the union of the trajectories.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
-/

public section

noncomputable section

open Bundle Function Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X)
  {ι κ : Type*} {y : ι → M} {y' : κ → M}

/-- **Trajectories pairing the critical points.** The points `y i` form a critical pairing for the
pseudo-gradient `X` if the critical points at the two ends of the trajectory of each `y i` have
Morse indices of opposite parity, and every critical point is an end of the trajectory of exactly
one `y i`. -/
structure IsCriticalPairing (y : ι → M) : Prop where
  /-- The indices of the two ends of each trajectory have opposite parity. -/
  odd_add : ∀ i p q, y i ∈ hX.flow.unstableSet p → y i ∈ hX.flow.stableSet q →
    Odd (manifoldMorseIndex 𝓘(ℝ, E) f p + manifoldMorseIndex 𝓘(ℝ, E) f q)
  /-- Every critical point is an end of exactly one of the trajectories. -/
  existsUnique : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f,
    ∃! i, y i ∈ hX.flow.unstableSet p ∨ y i ∈ hX.flow.stableSet p

namespace IsCriticalPairing

variable {hX}

/-- The closures of the trajectories of a critical pairing are pairwise disjoint. -/
theorem pairwise_disjoint_closure_orbit (h : hX.IsCriticalPairing y) :
    Pairwise (Disjoint on fun i ↦ closure (hX.flow.orbit (y i))) := by
  intro i j hij
  refine disjoint_left.2 fun z hi hj ↦ hij ?_
  -- The upper end of the trajectory of `z` is a limit of both trajectories.
  obtain ⟨p, -, hp⟩ := hX.exists_mem_unstableSet z
  have hpc := hX.mem_criticalPoints_of_mem_unstableSet hp
  have key {k : ι} (hk : z ∈ closure (hX.flow.orbit (y k))) :
      y k ∈ hX.flow.unstableSet p ∨ y k ∈ hX.flow.stableSet p :=
    (hX.mem_closure_orbit_iff hpc).1 <| isClosed_closure.mem_of_tendsto (Flow.mem_unstableSet.1 hp)
      (.of_forall fun t ↦ (hX.flow.isInvariant_orbit _ t).closure (hX.flow.continuous_toFun t) hk)
  exact (h.existsUnique p hpc).unique (key hi) (key hj)

/-- A critical pairing is a finite family: a Morse function on a compact manifold has finitely many
critical points. -/
theorem finite (h : hX.IsCriticalPairing y) (hf : IsMorse 𝓘(ℝ, E) f) : Finite ι := by
  have := hf.finite_criticalPoints.to_subtype
  choose p _ hyp using fun i ↦ hX.exists_mem_unstableSet (y i)
  refine Finite.of_injective
    (fun i ↦ (⟨p i, hX.mem_criticalPoints_of_mem_unstableSet (hyp i)⟩ : criticalPoints 𝓘(ℝ, E) f))
    fun i j hij ↦ ?_
  have hij : p i = p j := congrArg Subtype.val hij
  exact (h.existsUnique (p i) (hX.mem_criticalPoints_of_mem_unstableSet (hyp i))).unique
    (.inl (hyp i)) (.inl (hij ▸ hyp j))

/-- **Balls around the trajectories of a critical pairing.** Let `U i` be an open neighbourhood of
the closure of the trajectory of `y i`, for each point `y i` of a critical pairing. There are
cancelling balls for `f`, the `i`-th of which contains this closure and lies in `U i`. -/
theorem exists_cancellingBalls (h : hX.IsCriticalPairing y) (hf : IsMorse 𝓘(ℝ, E) f) {d : ℕ}
    (hd : finrank ℝ E = d) {U : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hyU : ∀ i, closure (hX.flow.orbit (y i)) ⊆ U i) :
    ∃ B : CancellingBalls 𝓘(ℝ, E) f d ι, ∀ i,
      closure (hX.flow.orbit (y i)) ⊆ B.toFun i '' ball 0 1 ∧ range (B.toFun i) ⊆ U i := by
  have := h.finite hf
  -- Choose disjoint open neighbourhoods `V i ⊆ U i`, and a ball in each.
  obtain ⟨V, hV, hVd⟩ := Pairwise.exists_mem_filter_basis_of_disjoint
    (l := fun i ↦ 𝓝ˢ (closure (hX.flow.orbit (y i))))
    (fun i j hij ↦ separatedNhds_iff_disjoint.1 <| .of_isCompact_isCompact
      isClosed_closure.isCompact isClosed_closure.isCompact (h.pairwise_disjoint_closure_orbit hij))
    fun i ↦ hasBasis_nhdsSet _
  choose κ hκ hκi hyκ hκU using fun i ↦ hX.exists_isLocalDiffeomorph_closure_orbit_subset hf hd
    ((hU i).inter (hV i).1) (subset_inter (hyU i) (hV i).2)
  have hdisj : Pairwise (Disjoint on fun i ↦ range (κ i)) := fun i j hij ↦
    (hVd hij).mono ((hκU i).trans inter_subset_right) ((hκU j).trans inter_subset_right)
  have hend {p : M} {i : ι} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
      (hpi : y i ∈ hX.flow.unstableSet p ∨ y i ∈ hX.flow.stableSet p) : p ∈ κ i '' ball 0 1 :=
    hyκ i ((hX.mem_closure_orbit_iff hp).2 hpi)
  refine ⟨⟨κ, fun i ↦ IsLocalDiffeomorph.of_le (hκ i) (by simp), hκi, fun i j hij ↦ (hdisj hij).mono
    (image_subset_range _ _) (image_subset_range _ _), fun i ↦ ?_, fun p hp ↦ ?_⟩,
    fun i ↦ ⟨hyκ i, (hκU i).trans inter_subset_left⟩⟩
  · obtain ⟨p, -, hp⟩ := hX.exists_mem_unstableSet (y i)
    obtain ⟨q, -, hq⟩ := hX.exists_mem_stableSet (y i)
    have hpc := hX.mem_criticalPoints_of_mem_unstableSet hp
    have hqc := hX.mem_criticalPoints_of_mem_stableSet hq
    refine ⟨p, q, Subset.antisymm ?_ (insert_subset ⟨hend hpc (.inl hp), hpc⟩
      (singleton_subset_iff.2 ⟨hend hqc (.inr hq), hqc⟩)), h.odd_add i p q hp hq⟩
    rintro r ⟨hr, hrc⟩
    -- The critical point `r` is an end of some trajectory, which can only be the `i`-th.
    obtain ⟨j, hj, -⟩ := h.existsUnique r hrc
    obtain rfl : j = i := by
      by_contra hji
      exact disjoint_left.1 (hdisj hji) (image_subset_range _ _ (hend hrc hj))
        (image_subset_range _ _ hr)
    rcases hj with hj | hj
    · exact .inl (tendsto_nhds_unique (Flow.mem_unstableSet.1 hj) (Flow.mem_unstableSet.1 hp))
    · exact .inr (Flow.eq_of_mem_stableSet_of_mem_stableSet hj hq)
  · obtain ⟨i, hi, -⟩ := h.existsUnique p hp
    exact mem_iUnion_of_mem i (hend hp hi)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The class of vector fields of a critical pairing.** Let `f` be a Morse function on a closed
Riemannian three-manifold, and let the trajectories of the points `y i` pair the critical points of
`f`. This is the class, for Turaev's homology relation, of the continuous nowhere vanishing vector
fields which agree with the gradient of `f` outside disjoint embedded balls around the
trajectories. -/
def vectorFieldClass (h : hX.IsCriticalPairing y) (hf : IsMorse 𝓘(ℝ, E) f)
    (hd : finrank ℝ E = 3) : VectorFieldClass E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
  have := h.finite hf
  (h.exists_cancellingBalls hf hd (fun _ ↦ isOpen_univ)
    fun _ ↦ subset_univ _).choose.vectorFieldClass hf

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
private theorem isOpen_support {d : ℕ} (B : CancellingBalls 𝓘(ℝ, E) f d κ) : IsOpen B.support := by
  rw [B.support_def]
  exact isOpen_iUnion fun i ↦ (B.isLocalDiffeomorph_toFun i).isOpenMap _ isOpen_ball

/-- Two systems of cancelling balls which both contain the trajectories of a critical pairing give
the same class of vector fields. -/
private theorem cancellingBalls_vectorFieldClass_eq
    (h : hX.IsCriticalPairing y) (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3)
    {κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    (B₁ : CancellingBalls 𝓘(ℝ, E) f 3 κ₁) (B₂ : CancellingBalls 𝓘(ℝ, E) f 3 κ₂)
    (h₁ : ∀ i, closure (hX.flow.orbit (y i)) ⊆ B₁.support)
    (h₂ : ∀ i, closure (hX.flow.orbit (y i)) ⊆ B₂.support) :
    B₁.vectorFieldClass hf = B₂.vectorFieldClass hf := by
  have := h.finite hf
  -- A third system inside both, and a field which agrees with the gradient outside its balls.
  obtain ⟨B, hB⟩ := h.exists_cancellingBalls hf hd
    (fun _ ↦ (isOpen_support B₁).inter (isOpen_support B₂)) fun i ↦ subset_inter (h₁ i) (h₂ i)
  have hsub : B.support ⊆ B₁.support ∩ B₂.support := by
    rw [B.support_def]
    exact iUnion_subset fun i ↦ (image_subset_range _ _).trans (hB i).2
  obtain ⟨W, hW, hW₀, hWf⟩ := B.exists_continuous_ne_zero le_rfl hf
  rw [B₁.vectorFieldClass_eq_mk hf hW hW₀ fun x hx ↦ hWf x fun hxB ↦ hx (hsub hxB).1,
    B₂.vectorFieldClass_eq_mk hf hW hW₀ fun x hx ↦ hWf x fun hxB ↦ hx (hsub hxB).2]

/-- **The class does not depend on the balls.** The class of vector fields of a critical pairing is
the one given by any system of finitely many cancelling balls which contain the trajectories. -/
theorem vectorFieldClass_eq (h : hX.IsCriticalPairing y)
    (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) [Finite κ]
    (B : CancellingBalls 𝓘(ℝ, E) f 3 κ)
    (hB : ∀ i, closure (hX.flow.orbit (y i)) ⊆ B.support) :
    h.vectorFieldClass hf hd = B.vectorFieldClass hf := by
  have := h.finite hf
  refine h.cancellingBalls_vectorFieldClass_eq hf hd _ B (fun i ↦ ?_) hB
  rw [CancellingBalls.support_def]
  exact subset_iUnion_of_subset i ((h.exists_cancellingBalls hf hd (fun _ ↦ isOpen_univ)
    fun _ ↦ subset_univ _).choose_spec i).1

/-- **The class depends only on the trajectories.** Two critical pairings, possibly indexed by
different types, whose trajectories have the same union have the same class of vector fields. -/
theorem vectorFieldClass_congr (h : hX.IsCriticalPairing y) (h' : hX.IsCriticalPairing y')
    (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3)
    (hyy' : ⋃ i, hX.flow.orbit (y i) = ⋃ j, hX.flow.orbit (y' j)) :
    h.vectorFieldClass hf hd = h'.vectorFieldClass hf hd := by
  have := h.finite hf
  have := h'.finite hf
  obtain ⟨B, hB⟩ := h.exists_cancellingBalls hf hd (fun _ ↦ isOpen_univ) fun _ ↦ subset_univ _
  have hsub (i : ι) : closure (hX.flow.orbit (y i)) ⊆ B.support := by
    rw [B.support_def]
    exact subset_iUnion_of_subset i (hB i).1
  refine (h.vectorFieldClass_eq hf hd B hsub).trans (h'.vectorFieldClass_eq hf hd B fun j ↦ ?_).symm
  -- The union of the closures is closed and contains every trajectory of the second pairing.
  refine (closure_minimal ?_ (isClosed_iUnion_of_finite fun i ↦
    isClosed_closure (s := hX.flow.orbit (y i)))).trans (iUnion_subset hsub)
  exact ((subset_iUnion _ j).trans hyy'.ge).trans (iUnion_mono fun _ ↦ subset_closure)

end IsCriticalPairing

end IsAdaptedPseudoGradient

end TauCeti
