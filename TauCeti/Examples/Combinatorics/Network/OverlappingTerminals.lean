/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Menger.Reduction.Vertex.SetToSet
public import TauCeti.Combinatorics.Network.Path.Trimming

/-!
# A split network with overlapping terminal sets

On the chain `0 → 1 → 2`, take sources `{0, 1}` and targets `{1, 2}`. Every walk between
the sets visits `1`. Trimming any projected walk to its last source and first subsequent
target gives the empty walk at `1`, even when the projection traverses both arrows.

We use the split network of `TauCeti.setVertexMengerCapacity`. The empty walk lifts to
a three-arrow path. Sending the capacity of vertex `1` along it is optimal, whatever the
capacities at the other two vertices. Every separator, including one with redundant
vertices of weight zero, is recovered exactly from a cut of the same weight.
-/

public section

namespace TauCeti.Examples.OverlappingTerminals

open Finset Sum SplitAuxTerminalHom SplitHom

/-- Each arrow advances one step along the directed chain on three vertices. -/
abbrev ChainHom (x y : Fin 3) := PLift (x.val + 1 = y.val)

/-- The first two vertices are sources. -/
abbrev sources : Finset (Fin 3) := {0, 1}

/-- The last two vertices are targets. -/
abbrev targets : Finset (Fin 3) := {1, 2}

/-! ### The common terminal -/

private theorem one_mem_vertices {a b : Fin 3} (ha : a ∈ sources) (hb : b ∈ targets)
    (p : ArrowWalk ChainHom a b) : 1 ∈ p.vertices := by
  simp only [sources, targets, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · exact @Quiver.Path.end_mem_vertices _ ⟨ChainHom⟩ _ _ p
    have hadj : IsEmpty (ChainHom 0 2) := by
      refine ⟨fun e ↦ ?_⟩
      have := e.down
      omega
    obtain ⟨v, hv, hv0, hv2⟩ := p.exists_mem_vertices_ne_ne (by decide) hadj
    have hv1 : v = 1 := by omega
    exact hv1 ▸ hv
  · exact @Quiver.Path.start_mem_vertices _ ⟨ChainHom⟩ _ _ p

/-- The separators are exactly the sets containing the middle vertex. -/
theorem separator_iff (X : Set (Fin 3)) :
    (∀ a ∈ sources, ∀ b ∈ targets, ¬ReachableAvoiding ChainHom X a b) ↔ 1 ∈ X := by
  constructor
  · intro h
    exact not_not.mp fun hx ↦ h 1 (by decide) 1 (by decide) (.refl hx)
  · intro hx a ha b hb h
    obtain ⟨p, hp⟩ := reachableAvoiding_def.mp h
    exact hp 1 (one_mem_vertices ha hb p) hx

/-- Projecting any walk between the fresh terminals and trimming the projection leaves just
the common vertex. -/
theorem vertices_trimToSets_project
    (p : ArrowWalk (SplitAuxTerminalHom ChainHom sources targets) (inr false) (inr true)) :
    let w := (walkEquiv ChainHom sources targets).symm p
    (w.2.2.trimToSets (mem_coe.mpr w.1.property) (mem_coe.mpr w.2.1.property)).vertices = [1] := by
  generalize (walkEquiv ChainHom sources targets).symm p = w
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, q⟩ := w
  dsimp only
  have hs := mem_coe.mpr ha
  have ht := mem_coe.mpr hb
  have h := one_mem_vertices (mem_coe.mp (q.trimToSetsSource_mem hs ht))
    (mem_coe.mp (q.trimToSetsTarget_mem hs ht)) (q.trimToSets hs ht)
  have h1 : q.trimToSetsSource hs ht = 1 := by
    by_contra hne
    exact q.notMem_of_mem_vertices_trimToSets_of_ne_trimToSetsSource hs ht h (Ne.symm hne)
      (mem_coe.mpr (by decide))
  have hzero := (q.length_trimToSets_eq_zero_iff hs ht).2
    ((q.trimToSetsSource_eq_trimToSetsTarget_iff_trimToSetsSource_mem hs ht).2
      (h1.symm ▸ mem_coe.mpr (by decide)))
  exact (ArrowWalk.vertices_eq_singleton_iff.mpr hzero).trans (by rw [h1])

/-- The two-arrow walk also yields a path through the split network. Its projection has
length two before trimming, unlike the direct route through the middle vertex. -/
example :
    ∃ p : ArrowWalk (SplitAuxTerminalHom ChainHom sources targets) (inr false) (inr true),
      p.IsPath ∧ p.length = 7 ∧
      ((walkEquiv ChainHom sources targets).symm p).2.2.vertices = [0, 1, 2] := by
  let q : ArrowWalk ChainHom 0 2 :=
    ((ArrowWalk.nil 0).cons (x := 1) ⟨rfl⟩).cons ⟨rfl⟩
  let w : Σ a : sources, Σ b : targets, ArrowWalk ChainHom a b :=
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, q⟩
  refine ⟨walkEquiv ChainHom sources targets w, ?_⟩
  rw [Equiv.symm_apply_apply, walkEquiv_apply, isPath_lift, length_lift]
  simp [w, q, ArrowWalk.isPath_def]

/-- The lift of the length-zero walk at the common terminal. -/
noncomputable def route :
    ArrowWalk (SplitAuxTerminalHom ChainHom sources targets) (inr false) (inr true) :=
  lift (a := 1) (b := 1) (by decide) (by decide) (ArrowWalk.nil 1)

/-- Deleting the terminal arrows and projecting the split arrow recovers the empty walk. -/
@[simp]
theorem project_route :
    (walkEquiv ChainHom sources targets).symm route =
      ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ArrowWalk.nil 1⟩ := by
  rw [Equiv.symm_apply_eq, walkEquiv_apply, route]

@[simp]
theorem isPath_route : route.IsPath := by simp [route]

@[simp]
theorem length_route : route.length = 3 := by simp [route]

/-- The route visits both copies of the middle vertex and no other original vertex. -/
@[simp]
theorem vertices_route :
    route.vertices = [inr false, inl (1, false), inl (1, true), inr true] := by
  simp [route, vertices_lift]

/-! ### Cuts and separators -/

/-- Include the entrance of each vertex to be cut. At `0` also include its entrance
unconditionally, and include its exit exactly when it is to survive. -/
def side (X : Finset (Fin 3)) : Finset ((Fin 3 × Bool) ⊕ Bool) :=
  (entrances (insert 0 X) ∪ exits ({0} \ X)).disjSum {false}

@[simp]
theorem inl_mem_side {X : Finset (Fin 3)} {v : Fin 3} {b : Bool} :
    inl (v, b) ∈ side X ↔
      ((v = 0 ∨ v ∈ X) ∧ b = false) ∨ ((v = 0 ∧ v ∉ X) ∧ b = true) := by
  simp [side]

@[simp]
theorem inr_mem_side {X : Finset (Fin 3)} {b : Bool} :
    inr b ∈ side X ↔ b = false := by simp [side]

/-- The split arrows leaving the displayed side recover the selected vertices exactly. -/
@[simp]
theorem cutVertices_side (X : Finset (Fin 3)) : cutVertices (side X).toLeft = X := by
  ext v
  simp only [mem_cutVertices, mem_toLeft, inl_mem_side]
  grind

variable (c : Fin 3 → ℕ)

/-- When the middle vertex is selected, no original arrow or terminal arrow leaves the
side. The only contribution to the cut capacity comes from the selected split arrows. -/
theorem arrowSum_side {X : Finset (Fin 3)} (hx : 1 ∈ X) :
    arrowSum (setVertexMengerCapacity (Q := ChainHom) c sources targets)
      (side X) (side X)ᶜ = ∑ v ∈ X, (c v : ℤ) := by
  have ha : entrances sources ⊆ (side X).toLeft := by
    rintro ⟨v, b⟩ h
    simp [sources] at h
    simp only [mem_toLeft, inl_mem_side]
    grind
  have hb : exits targets ∩ (side X).toLeft = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨v, b⟩
    simp [targets]
    grind
  have he : cutArrows ChainHom (side X).toLeft = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨v, w, e⟩
    have h := e.down
    simp only [mem_cutArrows, mem_toLeft, inl_mem_side]
    grind
  rw [arrowSum_setVertexMengerCapacity c (by simp) (by simp), cutVertices_side,
    sdiff_eq_empty_iff_subset.mpr ha, hb, he]
  simp

/-- A set separates the terminals exactly when its split arrows are precisely those
crossing a cut of the same weight. Such a cut is automatically below the large capacity. -/
theorem separator_iff_exists_cut (X : Finset (Fin 3)) :
    (∀ a ∈ sources, ∀ b ∈ targets, ¬ReachableAvoiding ChainHom (X : Set (Fin 3)) a b) ↔
      ∃ S : Finset ((Fin 3 × Bool) ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
        cutVertices S.toLeft = X ∧
        arrowSum (setVertexMengerCapacity (Q := ChainHom) c sources targets) S Sᶜ =
          ∑ v ∈ X, (c v : ℤ) := by
  constructor
  · intro h
    exact ⟨side X, by simp, by simp, cutVertices_side X,
      arrowSum_side c (mem_coe.mp ((separator_iff _).mp h))⟩
  · rintro ⟨S, hs, ht, rfl, he⟩
    exact (setSeparator_of_arrowSum_setVertexMengerCapacity_lt hs ht
      (he.trans_lt (sum_lt_vertexMengerBound c _))).1

/-! ### A maximum flow supported on the three-arrow route -/

private theorem le_capacity_of_mem_arrows_route :
    ∀ e ∈ route.arrows, (c 1 : ℤ) ≤
      setVertexMengerCapacity (Q := ChainHom) c sources targets e.2.2 := by
  have h : (c 1 : ℤ) < vertexMengerBound c := by
    simpa using sum_lt_vertexMengerBound c {1}
  simp [route, lift_eq, AuxTerminalHom.originalArrow_mk, h.le]

/-- Sending `c 1` units along the lift of the empty walk attains the cut at `{1}`.
This remains true when the common terminal has zero capacity. -/
theorem exists_isMaximum_route :
    ∃ f : Flow (setVertexMengerCapacity (Q := ChainHom) c sources targets) (inr false) (inr true),
      f.toFun = walkAssignment route (c 1 : ℤ) ∧ f.val = c 1 ∧ f.IsMaximum := by
  let f := walkFlow route isPath_route.nodup_arrows (Int.natCast_nonneg _)
    (setVertexMengerCapacity_nonneg c sources targets) (le_capacity_of_mem_arrows_route c)
  have hval : f.val = c 1 := val_walkFlow (by simp)
  refine ⟨f, walkFlow_toFun, hval, Flow.isMaximum_iff.mpr fun g ↦ ?_⟩
  have h := g.val_le_arrowSum (S := side {1}) (by simp) (by simp)
  rwa [arrowSum_side c (by simp), sum_singleton, ← hval] at h

end TauCeti.Examples.OverlappingTerminals
