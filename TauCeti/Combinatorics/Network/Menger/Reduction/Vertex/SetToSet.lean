/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.AugmentingPath
public import TauCeti.Combinatorics.Network.AuxiliaryTerminals.VertexSplitting
public import TauCeti.Combinatorics.Network.Decomposition
public import TauCeti.Combinatorics.Network.Menger.Reduction.Vertex.Capacity
public import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# The split-network reduction for set-to-set vertex Menger

Let `A` and `B` be sets of vertices and let `c v : ℕ` be a capacity on every vertex. Split every
vertex `v` into an entrance and an exit joined by an arrow of capacity `c v`, join a fresh source
to the entrance of every `a ∈ A` and the exit of every `b ∈ B` to a fresh sink, and give the
original arrows and the new terminal arrows the large capacity `M = (∑ v, c v) + 1`
(`TauCeti.vertexMengerBound`). This is the network `TauCeti.setVertexMengerCapacity` on the arrow
family `TauCeti.SplitAuxTerminalHom Q A B`.

The file proves that this network turns the vertex-capacitated set-to-set form of Menger's theorem
into an instance of max-flow/min-cut, recovering actual separators and path families:

* `TauCeti.setSeparator_of_arrowSum_setVertexMengerCapacity_lt`: a cut cheaper than `M` crosses
  only split arrows, and its crossing split arrows form a separator between `A` and `B` of exactly
  the capacity of the cut. The separator may meet `A ∪ B`.
* `TauCeti.exists_arrowSum_setVertexMengerCapacity_le_of_setSeparator`: conversely, every
  separator between `A` and `B` gives a cut of no greater capacity; with the separator of all
  vertices, some cut is cheaper than `M`.
* `TauCeti.Flow.IsMaximum.exists_setSeparator_sum_eq_val`: a maximum flow has the value of the
  weight of some separator.
* `TauCeti.PathCycleDecomposition.exists_paths_card_eq_val_setVertexMenger`: an integral flow
  gives as many `A`–`B` paths, with interiors avoiding `A ∪ B`, as its value, each vertex `v`
  lying on at most `c v` of them and on at most as many as the flow through its split arrow.
* `TauCeti.exists_setVertexMengerFlow_of_paths`: a family of directed paths from `A` to `B` in
  which every vertex `v` lies on at most `c v` members gives a flow of value its size, carrying on
  each split arrow exactly the number of members through that vertex.

A vertex of `A ∩ B` contributes the route from the source through its split arrow to the sink,
which projects to the path of length zero at that vertex and may be repeated up to its capacity.
The sets `A` and `B` may be empty or overlap. For `c = 1` the packings are vertex-disjoint
families.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, Springer, 2000,
  Section 3.2.4 and the proof of Theorem 7.3.1.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 9.1.
-/

public section

namespace TauCeti

open Finset Sum SplitHom SplitAuxTerminalHom

universe u v

variable {V : Type u} {Q : V → V → Type v} {A B : Finset V}

/-! ### Capacities -/

section Capacity

variable [Fintype V] (c : V → ℕ) (A B : Finset V)

/-- Capacities for set-to-set vertex Menger after splitting every vertex and adjoining auxiliary
terminals: `c v` on the split arrow of `v`, and the large capacity `vertexMengerBound c` on every
original arrow and on every arrow at a fresh terminal. -/
def setVertexMengerCapacity : Assignment (SplitAuxTerminalHom Q A B) ℤ :=
  SplitAuxTerminalHom.capacity (fun _ _ _ ↦ vertexMengerBound c) (fun v ↦ (c v : ℤ))
    (fun _ ↦ vertexMengerBound c) fun _ ↦ vertexMengerBound c

theorem setVertexMengerCapacity_def :
    setVertexMengerCapacity (Q := Q) c A B =
      SplitAuxTerminalHom.capacity (fun _ _ _ ↦ vertexMengerBound c) (fun v ↦ (c v : ℤ))
        (fun _ ↦ vertexMengerBound c) fun _ ↦ vertexMengerBound c :=
  (rfl)

variable {c A B}

@[simp]
theorem setVertexMengerCapacity_original {x y : V} (e : Q x y) :
    setVertexMengerCapacity c A B (AuxTerminalHom.original (SplitHom.original e)) =
      vertexMengerBound c := by
  rw [setVertexMengerCapacity_def, capacity_original]

@[simp]
theorem setVertexMengerCapacity_split (x : V) :
    setVertexMengerCapacity (Q := Q) c A B (AuxTerminalHom.original (SplitHom.split x)) =
      c x := by
  rw [setVertexMengerCapacity_def, capacity_split]

@[simp]
theorem setVertexMengerCapacity_source {x : V × Bool} (hx : x ∈ entrances A) :
    setVertexMengerCapacity (Q := Q) c A B (AuxTerminalHom.source hx) = vertexMengerBound c := by
  rw [setVertexMengerCapacity_def, capacity_source]

@[simp]
theorem setVertexMengerCapacity_sink {x : V × Bool} (hx : x ∈ exits B) :
    setVertexMengerCapacity (Q := Q) c A B (AuxTerminalHom.sink hx) = vertexMengerBound c := by
  rw [setVertexMengerCapacity_def, capacity_sink]

variable (c A B) in
theorem setVertexMengerCapacity_nonneg : 0 ≤ setVertexMengerCapacity (Q := Q) c A B := by
  have h := (vertexMengerBound_pos c).le
  exact capacity_nonneg (fun _ _ _ ↦ h) (fun _ ↦ Int.natCast_nonneg _) (fun _ _ ↦ h)
    fun _ _ ↦ h

end Capacity

/-! ### Cuts and separators -/

section Cut

variable [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {c : V → ℕ}
  {S : Finset ((V × Bool) ⊕ Bool)}

/-- The capacity of a cut between the fresh terminals is the weight of the vertices whose split
arrows it crosses plus the large capacity for each source arrow to an omitted entrance, each sink
arrow from an included exit, and each crossing original arrow. -/
theorem arrowSum_setVertexMengerCapacity (c : V → ℕ) (hσ : inr false ∈ S) (hτ : inr true ∉ S) :
    arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ =
      ∑ v ∈ cutVertices S.toLeft, (c v : ℤ) +
        (#(entrances A \ S.toLeft) + #(exits B ∩ S.toLeft) + #(cutArrows Q S.toLeft)) •
          vertexMengerBound c := by
  rw [setVertexMengerCapacity_def, SplitAuxTerminalHom.arrowSum_capacity _ _ _ _ hσ hτ]
  simp only [sum_const, add_nsmul]
  abel

omit [DecidableEq V] [∀ x y, Fintype (Q x y)] in
/-- A nonnegative weight plus a multiple of the large capacity stays below the large capacity
only for the zero multiple. -/
private theorem eq_zero_of_add_nsmul_lt_vertexMengerBound (c : V → ℕ) {x : ℤ} (hx : 0 ≤ x)
    {n : ℕ} (h : x + n • vertexMengerBound c < vertexMengerBound c) : n = 0 := by
  by_contra hn
  have hle : 1 • vertexMengerBound c ≤ n • vertexMengerBound c :=
    nsmul_le_nsmul_left (vertexMengerBound_pos c).le (Nat.one_le_iff_ne_zero.2 hn)
  rw [one_nsmul] at hle
  exact h.not_ge (le_add_of_nonneg_of_le hx hle)

/-- **Cheap cuts give separators.** A cut between the fresh terminals cheaper than the large
capacity crosses only split arrows. The vertices whose split arrows it crosses meet every walk from
a vertex of `A` to a vertex of `B`, and their weight is the capacity of the cut. -/
theorem setSeparator_of_arrowSum_setVertexMengerCapacity_lt (hσ : inr false ∈ S)
    (hτ : inr true ∉ S)
    (h : arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ < vertexMengerBound c) :
    (∀ a ∈ A, ∀ b ∈ B, ¬ReachableAvoiding Q (cutVertices S.toLeft : Set V) a b) ∧
      arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ =
        ∑ v ∈ cutVertices S.toLeft, (c v : ℤ) := by
  rw [arrowSum_setVertexMengerCapacity c hσ hτ] at h ⊢
  have hn := eq_zero_of_add_nsmul_lt_vertexMengerBound c
    (sum_nonneg fun _ _ ↦ Int.natCast_nonneg _) h
  simp only [Nat.add_eq_zero_iff, card_eq_zero, sdiff_eq_empty_iff_subset] at hn
  obtain ⟨⟨hA, hB⟩, hF⟩ := hn
  refine ⟨fun a ha b hb hab ↦ ?_, by simp [hA, hB, hF]⟩
  -- A vertex outside the separator whose entrance lies in the cut has its exit there too.
  have hexit {v : V} (hv : (v, false) ∈ S.toLeft)
      (hvX : v ∉ (cutVertices S.toLeft : Set V)) : (v, true) ∈ S.toLeft :=
    not_not.1 fun h ↦ hvX (by simpa using And.intro hv h)
  -- Walking from `a` while avoiding the separator never leaves the cut, since no original arrow
  -- leaves it.
  have hb' : (b, true) ∈ S.toLeft :=
    hab.mem_of_mem (C := {x | (x, true) ∈ S.toLeft})
      (hexit (hA (mem_entrances.2 ⟨ha, rfl⟩)) hab.source_notMem)
      fun v w e hv _ hw ↦ hexit (not_not.1 fun h ↦
        (eq_empty_iff_forall_notMem.1 hF) ⟨v, w, e⟩ ((mem_cutArrows Q _).2 ⟨hv, h⟩)) hw
  exact (eq_empty_iff_forall_notMem.1 hB) (b, true) (mem_inter.2 ⟨mem_exits.2 ⟨hb, rfl⟩, hb'⟩)

/-- **Separators give cuts.** Every set `X` of vertices meeting every walk from a vertex of `A` to
a vertex of `B` gives a cut between the fresh terminals whose capacity is at most the weight of
`X`. -/
theorem exists_arrowSum_setVertexMengerCapacity_le_of_setSeparator (c : V → ℕ) {X : Finset V}
    (hX : ∀ a ∈ A, ∀ b ∈ B, ¬ReachableAvoiding Q (X : Set V) a b) :
    ∃ S : Finset ((V × Bool) ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
      arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ ≤ ∑ v ∈ X, (c v : ℤ) := by
  classical
  -- The exits in the cut are those of the vertices reachable from `A` avoiding `X`; the entrances
  -- are those of `A` and of the vertices one arrow beyond.
  let R : V → Prop := fun y ↦ ∃ a ∈ A, ReachableAvoiding Q (X : Set V) a y
  let T : Finset (V × Bool) :=
    {x | if x.2 then R x.1 else x.1 ∈ A ∨ ∃ y, R y ∧ Nonempty (Q y x.1)}
  have hT {v : V} {d : Bool} :
      (v, d) ∈ T ↔ if d then R v else v ∈ A ∨ ∃ y, R y ∧ Nonempty (Q y v) := by
    simp [T]
  refine ⟨T.disjSum {false}, by simp, by simp, ?_⟩
  have hentrances : entrances A \ T = ∅ := by
    refine sdiff_eq_empty_iff_subset.2 fun x hx ↦ ?_
    obtain ⟨hxA, hx2⟩ := mem_entrances.1 hx
    obtain ⟨v, d⟩ := x
    subst hx2
    exact hT.2 (by simpa using Or.inl hxA)
  have hexits : exits B ∩ T = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    obtain ⟨hxB, hxT⟩ := mem_inter.1 hx
    obtain ⟨hb, hx2⟩ := mem_exits.1 hxB
    obtain ⟨v, d⟩ := x
    subst hx2
    obtain ⟨a, ha, hav⟩ := by simpa using hT.1 hxT
    exact hX a ha v hb hav
  have harrows : cutArrows Q T = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun ⟨y, x, e⟩ he ↦ ?_
    obtain ⟨hy, hx⟩ := (mem_cutArrows Q T).1 he
    exact hx (hT.2 (by simpa using Or.inr ⟨y, by simpa using hT.1 hy, ⟨e⟩⟩))
  have hvertices : cutVertices T ⊆ X := by
    intro v hv
    obtain ⟨hentrance, hexit⟩ := (mem_cutVertices T).1 hv
    by_contra hvX
    have hvX' : v ∉ (X : Set V) := by simpa using hvX
    refine hexit (hT.2 ?_)
    simp only [↓reduceIte]
    rcases (by simpa using hT.1 hentrance : v ∈ A ∨ ∃ y, R y ∧ Nonempty (Q y v)) with
      hvA | ⟨y, ⟨a, ha, hay⟩, ⟨e⟩⟩
    · exact ⟨v, hvA, ReachableAvoiding.refl hvX'⟩
    · exact ⟨a, ha, hay.tail e hvX'⟩
  rw [arrowSum_setVertexMengerCapacity c (by simp) (by simp), toLeft_disjSum, hentrances,
    hexits, harrows]
  simpa using sum_le_sum_of_subset_of_nonneg hvertices fun _ _ _ ↦ Int.natCast_nonneg _

/-- Deleting all split arrows separates the fresh terminals, so some cut between them is cheaper
than the large capacity. -/
theorem exists_arrowSum_setVertexMengerCapacity_lt (c : V → ℕ) (A B : Finset V) :
    ∃ S : Finset ((V × Bool) ⊕ Bool), inr false ∈ S ∧ inr true ∉ S ∧
      arrowSum (setVertexMengerCapacity (Q := Q) c A B) S Sᶜ < vertexMengerBound c := by
  obtain ⟨S, hσ, hτ, h⟩ := exists_arrowSum_setVertexMengerCapacity_le_of_setSeparator
    (Q := Q) (A := A) (B := B) c (X := univ) fun _ _ _ _ h ↦ h.source_notMem (by simp)
  exact ⟨S, hσ, hτ, h.trans_lt (sum_lt_vertexMengerBound c univ)⟩

/-- **Maximum flows give separators.** The value of a maximum flow of the split network with
auxiliary terminals is the weight of a set of vertices meeting every walk from a vertex of `A` to
a vertex of `B`. This theorem does not state minimality of that separator; it follows from
`TauCeti.exists_arrowSum_setVertexMengerCapacity_le_of_setSeparator` and `Flow.val_le_arrowSum`. -/
theorem Flow.IsMaximum.exists_setSeparator_sum_eq_val
    {f : Flow (setVertexMengerCapacity (Q := Q) c A B) (inr false) (inr true)}
    (hf : f.IsMaximum) :
    ∃ X : Finset V, (∀ a ∈ A, ∀ b ∈ B, ¬ReachableAvoiding Q (X : Set V) a b) ∧
      ∑ v ∈ X, (c v : ℤ) = f.val := by
  obtain ⟨S, hσ, hτ, hval⟩ := hf.exists_val_eq_arrowSum (by simp)
  obtain ⟨S', hσ', hτ', hS'⟩ := exists_arrowSum_setVertexMengerCapacity_lt (Q := Q) c A B
  have hlt := hval ▸ (f.val_le_arrowSum hσ' hτ').trans_lt hS'
  obtain ⟨hX, heq⟩ := setSeparator_of_arrowSum_setVertexMengerCapacity_lt hσ hτ hlt
  exact ⟨cutVertices S.toLeft, hX, heq.symm.trans hval.symm⟩

end Cut

/-! ### Flows and packings -/

section Packing

variable {ι : Type*} [Fintype ι] {a b : ι → V}

/-- Traffic through a split arrow. For a family of combined lifts of directed paths, each with
weight `w`, the traffic on the split arrow of `x` is `w` times the number of paths through `x`. -/
theorem SplitAuxTerminalHom.sum_walkAssignment_lift_split {K : Type*} [AddCommMonoid K]
    [DecidableEq V] (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) {P : ∀ i, ArrowWalk Q (a i) (b i)}
    (hP : ∀ i, (P i).IsPath) (w : K) (x : V) :
    (∑ i, walkAssignment (lift (ha i) (hb i) (P i)) w)
        (AuxTerminalHom.original (SplitHom.split x)) =
      #{i | x ∈ (P i).vertices} • w := by
  simp only [Fintype.sum_apply, ← sum_const, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  have hnodup := ((isPath_lift (ha i) (hb i) (P i)).2 (hP i)).nodup_arrows
  split_ifs with hx
  · exact walkAssignment_eq_of_mem hnodup w ((split_mem_arrows_lift (ha i) (hb i) (P i)).2 hx)
  · exact walkAssignment_eq_zero_of_notMem _ w (mt (split_mem_arrows_lift _ _ _).1 hx)

variable [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)] {c : V → ℕ}

/-- **Integral flows give packings.** Removing the cycles of an integral flow of the split
network with auxiliary terminals and projecting its unit paths gives as many directed paths as the
value of the flow, each from a vertex of `A` to a vertex of `B` with its other vertices in neither
`A` nor `B`. Every vertex `v` lies on at most `c v` of them, and on at most as many as the path
part of the flow carries through the split arrow of `v`. -/
theorem PathCycleDecomposition.exists_paths_card_eq_val_setVertexMenger
    {f : Flow (setVertexMengerCapacity (Q := Q) c A B) (inr false) (inr true)}
    (D : PathCycleDecomposition f.toFun) :
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i, ArrowWalk Q (a i) (b i)), (k : ℤ) = f.val ∧
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).vertices, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      ∀ v, (#{i | v ∈ (P i).vertices} : ℤ) ≤
          D.pathAssignment (AuxTerminalHom.original (SplitHom.split v)) ∧
        #{i | v ∈ (P i).vertices} ≤ c v := by
  obtain ⟨k, L, hk, hL, hsum⟩ := D.exists_paths_sum_walkAssignment_eq
  -- Remove the auxiliary arrows and forget the split arrows of every unit path.
  let W (i : Fin k) := (walkEquiv Q A B).symm (L i)
  have hW (i : Fin k) : lift (W i).1.property (W i).2.1.property (W i).2.2 = L i := by
    rw [← walkEquiv_apply, Equiv.apply_symm_apply]
  have hWp (i : Fin k) : (W i).2.2.IsPath := by
    rw [← isPath_lift (W i).1.property (W i).2.1.property, hW]
    exact hL i
  -- Trim each projected path so that its interior avoids `A ∪ B`.
  choose a ha b hb P hP hPv _ hint using fun i ↦
    ArrowWalk.exists_isPath_interior_notMem (A := (A : Set V)) (B := (B : Set V)) (W i).2.2
      (W i).1.property (W i).2.1.property
  refine ⟨k, a, b, P, hk, fun i ↦ by simpa using ha i, fun i ↦ by simpa using hb i, hP,
    fun i v hv hva hvb ↦ by simpa using hint i v hv hva hvb, fun v ↦ ?_⟩
  -- A trimmed path through `v` comes from a unit path through the split arrow of `v`.
  have husage : (#{i | v ∈ (P i).vertices} : ℤ) ≤
      D.pathAssignment (AuxTerminalHom.original (SplitHom.split v)) := by
    rw [← hsum]
    simp only [← hW]
    rw [sum_walkAssignment_lift_split (fun i ↦ (W i).1.property) (fun i ↦ (W i).2.1.property)
      hWp,
      nsmul_one]
    exact_mod_cast card_le_card fun i hi ↦ by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hPv i hi
  have hle := husage.trans ((D.pathAssignment_le _ _ _).trans (f.le_upper _))
  rw [setVertexMengerCapacity_split] at hle
  exact ⟨husage, Int.ofNat_le.mp hle⟩

/-- **Packings give flows.** A family of directed paths, each from a vertex of `A` to a vertex of
`B`, in which every vertex `v` lies on at most `c v` members, lifts to a flow of the split network
with auxiliary terminals whose value is the number of members. The flow carries on the split arrow
of every vertex exactly the number of members through it. -/
theorem exists_setVertexMengerFlow_of_paths (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    {P : ∀ i, ArrowWalk Q (a i) (b i)} (hP : ∀ i, (P i).IsPath)
    (husage : ∀ v, #{i | v ∈ (P i).vertices} ≤ c v) :
    ∃ f : Flow (setVertexMengerCapacity (Q := Q) c A B) (inr false) (inr true),
      f.val = Fintype.card ι ∧
      ∀ v, f.toFun (AuxTerminalHom.original (SplitHom.split v)) =
        (#{i | v ∈ (P i).vertices} : ℤ) := by
  let L (i : ι) := lift (ha i) (hb i) (P i)
  have hL (i : ι) : (L i).arrows.Nodup := ((isPath_lift (ha i) (hb i) (P i)).2 (hP i)).nodup_arrows
  have hsplit (v : V) :
      (∑ i, walkAssignment (L i) (1 : ℤ)) (AuxTerminalHom.original (SplitHom.split v)) =
        (#{i | v ∈ (P i).vertices} : ℤ) := by
    rw [sum_walkAssignment_lift_split ha hb hP, nsmul_one]
  -- Every member passes through its first vertex, so the family has at most `∑ v, c v` members.
  have hcard : (Fintype.card ι : ℤ) < vertexMengerBound c := by
    have h := card_le_sum_of_forall_not_reachableAvoiding ha hb husage (X := univ)
      fun _ _ _ _ h ↦ h.source_notMem (by simp)
    exact lt_of_le_of_lt (by exact_mod_cast h) (sum_lt_vertexMengerBound c univ)
  have hbound {x y} (e : SplitAuxTerminalHom Q A B x y) :
      (∑ i, walkAssignment (L i) (1 : ℤ)) e ≤ Fintype.card ι := by
    simp only [Fintype.sum_apply]
    exact (sum_le_sum fun i _ ↦ walkAssignment_le (hL i) (q := (1 : ℤ)) zero_le_one e).trans
      (by simp)
  have hle : ∑ i, walkAssignment (L i) (1 : ℤ) ≤ setVertexMengerCapacity c A B := by
    refine AuxTerminalHom.forall_iff.2 ⟨fun _ _ e ↦ ?_, fun _ hx ↦ ?_, fun _ hx ↦ ?_⟩
    · cases e using SplitHom.induction_on with
      | horiginal e =>
        rw [setVertexMengerCapacity_original]
        exact (hbound _).trans hcard.le
      | hsplit v =>
        rw [setVertexMengerCapacity_split, hsplit]
        exact Int.ofNat_le.2 (husage v)
    · rw [setVertexMengerCapacity_source]
      exact (hbound _).trans hcard.le
    · rw [setVertexMengerCapacity_sink]
      exact (hbound _).trans hcard.le
  have hval : excessAt (∑ i, walkAssignment (L i) (1 : ℤ)) (inr true) = Fintype.card ι := by
    rw [excessAt_sum_walkAssignment]
    simp
  refine ⟨{ toFun := ∑ i, walkAssignment (L i) 1
            mem_Icc := ⟨sum_nonneg fun i _ ↦ walkAssignment_nonneg (L i) zero_le_one, hle⟩
            conserve := fun x hσ hτ ↦ ?_
            excessAt_sink_nonneg := (Int.natCast_nonneg _).trans hval.ge },
    BoundedFlow.val_def _ |>.trans hval, hsplit⟩
  rw [excessAt_sum_walkAssignment]
  simp [hσ, hτ]

end Packing

end TauCeti
