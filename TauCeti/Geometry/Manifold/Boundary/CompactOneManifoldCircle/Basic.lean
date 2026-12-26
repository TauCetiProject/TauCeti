/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.UnitInterval
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional.Basic
import all TauCeti.Geometry.Manifold.Boundary.OneDimensional.Basic

/-!
# Ends of a cut set and cyclic chart-arc decompositions

This file collects the ends API on the cut set of a compact connected one-manifold, the
`CycleDecomposition` structure and the open-arc homeomorphisms derived from it: the combinatorial
input to the circle classification.

The ends of a cut set are the two sides of every cut point; `otherEnd` pairs the two ends of one
arc and `nextEnd` moves to the other end of the arc and then switches sides. This is a
fixed-point-free permutation of the ends which walks from one arc to the next around the
manifold. The ends API is private to the `CompactOneManifoldCircle` modules and is shared with
`Gluing.lean` through `import all`.

This file also constructs the open-arc homeomorphism `CycleDecomposition.homeomorphIoo` from
each arc to `Ioo 0 1`, derived from the closed-arc parametrization `arcHomeo`. The orbit cover of
the manifold by the cyclic successor and the assembly of a `CycleDecomposition` live in
`Gluing.lean`. The final step of the circle classification, constructing a homeomorphism
`M ≃ₜ Circle` from a `CycleDecomposition`, is not proved here.
-/

public section

open Set Topology Filter
open scoped Manifold
open TauCeti.EuclideanHalfSpace

namespace TauCeti

noncomputable section

/-! ## Ends and the cyclic successor on the cut set

For a cut set `P`, the ends are the two sides of each point of `P` together with the boundary
points. Every arc has exactly two ends; `otherEnd` pairs the two ends of an arc, and `nextEnd`
first moves to the other end of the arc and then switches sides at the arrival point. This is a
fixed-point-free permutation of the ends which walks from one arc to the next around the manifold.
-/

namespace CutData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]

/-- Flip the side of a cut point; boundary ends are fixed. -/
private def flipEnd {M : Type*} (ω : M × Bool ⊕ M) : M × Bool ⊕ M :=
  match ω with
  | .inl (p, c) => .inl (p, !c)
  | .inr y => .inr y

@[simp]
private lemma flipEnd_inl {M : Type*} (p : M) (c : Bool) :
    flipEnd (.inl (p, c) : M × Bool ⊕ M) = .inl (p, !c) := rfl

@[simp]
private lemma flipEnd_inr {M : Type*} (y : M) :
    flipEnd (.inr y : M × Bool ⊕ M) = .inr y := rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M] in
private lemma flipEnd_involutive :
    Function.Involutive (flipEnd (M := M)) := by
  rintro (⟨p, c⟩ | y)
  · cases c <;> simp
  · simp

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M] in
/-- The underlying point of an end. -/
private def endPoint {M : Type*} (ω : M × Bool ⊕ M) : M := Sum.elim Prod.fst id ω

@[simp]
private lemma endPoint_inl {M : Type*} (p : M) (c : Bool) :
    endPoint (.inl (p, c) : M × Bool ⊕ M) = p := rfl

@[simp]
private lemma endPoint_inr {M : Type*} (y : M) :
    endPoint (.inr y : M × Bool ⊕ M) = y := rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M] in
@[simp]
private lemma endPoint_flipEnd {M : Type*} (ω : M × Bool ⊕ M) :
    endPoint (flipEnd ω) = endPoint ω := by
  rcases ω with ⟨p, _⟩ | y <;> simp

private lemma flipEnd_mem_ends (D : CutData M) {B : Finset M} {ω : M × Bool ⊕ M}
    (hω : ω ∈ D.ends B) : flipEnd ω ∈ D.ends B := by
  rw [CutData.ends_def] at hω
  rcases Finset.mem_disjSum.1 hω with ⟨⟨p, c⟩, hpc, rfl⟩ | ⟨y, hy, rfl⟩
  · exact Finset.inl_mem_disjSum.2
      (Finset.mem_product.2 ⟨(Finset.mem_product.1 hpc).1, Finset.mem_univ _⟩)
  · exact Finset.inr_mem_disjSum.2 hy

/-- The ends of the cut set: the two sides of each cut point, and boundary points. -/
private abbrev Ends (D : CutData M) (B : Finset M) := {ω : M × Bool ⊕ M // ω ∈ D.ends B}

@[simp]
private lemma inl_mem_ends_iff (D : CutData M) {B : Finset M} {p : M} {c : Bool} :
    (.inl (p, c) : M × Bool ⊕ M) ∈ D.ends B ↔ p ∈ D.P := by
  simp [CutData.ends_def, D.finite.mem_toFinset]

/-- For a finite set of boundary points `B = ∅`, every end is a side of a cut point. -/
private lemma exists_inl_of_mem_ends (D : CutData M) {B : Finset M} (hB : B = ∅)
    {ω : M × Bool ⊕ M} (hω : ω ∈ D.ends B) : ∃ p c, ω = .inl (p, c) := by
  rw [CutData.ends_def, hB, Finset.mem_disjSum] at hω
  rcases hω with ⟨⟨p, c⟩, -, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨p, c, rfl⟩
  · simp at hy

/-- Flipping the side at the underlying end. -/
private noncomputable def flipEnds (D : CutData M) {B : Finset M} (ω : D.Ends B) :
    D.Ends B :=
  ⟨flipEnd ω.val, D.flipEnd_mem_ends ω.property⟩

@[simp]
private lemma flipEnds_val (D : CutData M) {B : Finset M} (ω : D.Ends B) :
    (D.flipEnds ω).val = flipEnd ω.val := rfl

private lemma flipEnds_involutive (D : CutData M) {B : Finset M} :
    Function.Involutive (D.flipEnds (B := B)) := by
  intro ω
  apply Subtype.ext
  rw [flipEnds_val, flipEnds_val]
  exact flipEnd_involutive (M := M) ω.val

@[simp]
private lemma flipEnds_flipEnds (D : CutData M) {B : Finset M} (ω : D.Ends B) :
    D.flipEnds (D.flipEnds ω) = ω :=
  D.flipEnds_involutive ω

private lemma flipEnds_bijective (D : CutData M) {B : Finset M} :
    Function.Bijective (D.flipEnds (B := B)) :=
  (D.flipEnds_involutive).bijective

@[simp]
private lemma endPoint_flipEnds (D : CutData M) {B : Finset M} (ω : D.Ends B) :
    endPoint (D.flipEnds ω).val = endPoint ω.val := by
  rw [flipEnds_val]
  exact endPoint_flipEnd ω.val

/-- With no boundary ends, flipping the side never fixes an end. -/
private lemma flipEnds_ne (D : CutData M) {B : Finset M} (hB : B = ∅) (ω : D.Ends B) :
    D.flipEnds ω ≠ ω := by
  obtain ⟨p, c, hω⟩ := D.exists_inl_of_mem_ends hB ω.property
  intro h
  have hval : (D.flipEnds ω).val = ω.val := congrArg Subtype.val h
  rw [flipEnds_val, hω, flipEnd_inl] at hval
  have hs := congrArg Prod.snd (Sum.inl.inj hval)
  cases c <;> simp at hs

/-- The underlying point of an end belongs to the cut set. -/
private lemma endPoint_mem_P (D : CutData M) {B : Finset M} (hB : B = ∅) (ω : D.Ends B) :
    endPoint ω.val ∈ D.P := by
  obtain ⟨p, c, hω⟩ := D.exists_inl_of_mem_ends hB ω.property
  have hmem : (.inl (p, c) : M × Bool ⊕ M) ∈ D.ends B := hω ▸ ω.property
  have hp : p ∈ D.P := (D.inl_mem_ends_iff (B := B)).1 hmem
  rw [hω, endPoint_inl]
  exact hp

/-- An end is a side of its point, and that side lies in its arc. -/
private lemma exists_side_of_end (D : CutData M) {B : Finset M} (hB : B = ∅) (ω : D.Ends B) :
    ∃ c : Bool, ω.val = .inl (endPoint ω.val, c) ∧
      D.J (endPoint ω.val) c ⊆ D.arcOf ω.val := by
  obtain ⟨p, c, hω⟩ := D.exists_inl_of_mem_ends hB ω.property
  have hmem : (.inl (p, c) : M × Bool ⊕ M) ∈ D.ends B := hω ▸ ω.property
  have hp : p ∈ D.P := (D.inl_mem_ends_iff (B := B)).1 hmem
  refine ⟨c, ?_, ?_⟩
  · rw [hω, endPoint_inl]
  · rw [hω, endPoint_inl]
    exact D.J_subset_arcOf hp c

/-- An end determines a side, and the opposite side lies in the arc of the flipped end. -/
private lemma exists_side_and_flip_subset_arcOf (D : CutData M) {B : Finset M} (hB : B = ∅)
    (ω : D.Ends B) :
    ∃ c : Bool, ω.val = .inl (endPoint ω.val, c) ∧
      D.J (endPoint ω.val) c ⊆ D.arcOf ω.val ∧
      D.J (endPoint ω.val) (!c) ⊆ D.arcOf (D.flipEnds ω).val := by
  obtain ⟨c, hω, hJ⟩ := D.exists_side_of_end hB ω
  refine ⟨c, hω, hJ, ?_⟩
  have hp : endPoint ω.val ∈ D.P := D.endPoint_mem_P hB ω
  have hflip : (D.flipEnds ω).val = .inl (endPoint ω.val, !c) := by
    rw [flipEnds_val]
    conv_lhs => rw [hω]
    rw [flipEnd_inl]
  have h := D.J_subset_arcOf hp (!c)
  rw [← hflip] at h
  exact h

private lemma arcOf_subset_compl_P (D : CutData M) (ω : M × Bool ⊕ M) :
    D.arcOf ω ⊆ D.Pᶜ := by
  rw [CutData.arcOf_def]
  exact connectedComponentIn_subset D.Pᶜ (D.base ω)

variable [T2Space M]

/-- Every end has another end on the same arc. -/
private lemma exists_otherEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) :
    ∃ x, x ∈ D.ends hB.toFinset ∧ x ≠ ω.val ∧ D.arcOf x = D.arcOf ω.val := by
  classical
  let F := (D.ends hB.toFinset).filter (fun ω' => D.arcOf ω' = D.arcOf ω.val)
  have hcard : F.card = 2 := D.card_filter_arcOf_eq_two hB ω.property
  obtain ⟨x, hxF, hxne⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) ω.val
  rw [Finset.mem_filter] at hxF
  exact ⟨x, hxF.1, hxne, hxF.2⟩

/-- The other end of the arc of an end. -/
private noncomputable def otherEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) : D.Ends hB.toFinset :=
  ⟨Classical.choose (D.exists_otherEnd hB ω),
    (Classical.choose_spec (D.exists_otherEnd hB ω)).1⟩

private lemma otherEnd_ne (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) : (D.otherEnd hB ω).val ≠ ω.val :=
  (Classical.choose_spec (D.exists_otherEnd hB ω)).2.1

@[simp]
private lemma arcOf_otherEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) :
    D.arcOf (D.otherEnd hB ω).val = D.arcOf ω.val :=
  (Classical.choose_spec (D.exists_otherEnd hB ω)).2.2

/-- An end on the same arc, different from `ω`, is the other end. -/
private lemma eq_otherEnd_of_mem (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) {ω' : M × Bool ⊕ M} (hω' : ω' ∈ D.ends hB.toFinset)
    (harc : D.arcOf ω' = D.arcOf ω.val) (hne : ω' ≠ ω.val) :
    ω' = (D.otherEnd hB ω).val := by
  classical
  by_contra hne'
  let F := (D.ends hB.toFinset).filter (fun ω' => D.arcOf ω' = D.arcOf ω.val)
  have hcard : F.card = 2 := D.card_filter_arcOf_eq_two hB ω.property
  have hωF : ω.val ∈ F := by
    rw [Finset.mem_filter]
    exact ⟨ω.property, rfl⟩
  have hxF : ω' ∈ F := by
    rw [Finset.mem_filter]
    exact ⟨hω', harc⟩
  have hyF : (D.otherEnd hB ω).val ∈ F := by
    rw [Finset.mem_filter]
    exact ⟨(D.otherEnd hB ω).property, D.arcOf_otherEnd hB ω⟩
  have h1 : ω.val ≠ ω' := Ne.symm hne
  have h2 : ω.val ≠ (D.otherEnd hB ω).val := Ne.symm (D.otherEnd_ne hB ω)
  have := (Finset.two_lt_card (s := F)).2 ⟨_, hωF, _, hxF, _, hyF, h1, h2, hne'⟩
  rw [hcard] at this
  omega

private lemma otherEnd_involutive (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite) :
    Function.Involutive (D.otherEnd hB) := by
  intro ω
  apply Subtype.ext
  exact (D.eq_otherEnd_of_mem hB (ω := D.otherEnd hB ω) ω.property
    (D.arcOf_otherEnd hB ω).symm (D.otherEnd_ne hB ω).symm).symm

@[simp]
private lemma otherEnd_otherEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) : D.otherEnd hB (D.otherEnd hB ω) = ω :=
  D.otherEnd_involutive hB ω

private lemma otherEnd_bijective (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite) :
    Function.Bijective (D.otherEnd hB) :=
  (D.otherEnd_involutive hB).bijective

/-- The cyclic successor on the ends: move to the other end of the arc, then switch sides. -/
private noncomputable def nextEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) : D.Ends hB.toFinset :=
  D.flipEnds (D.otherEnd hB ω)

private lemma nextEnd_def (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) : D.nextEnd hB ω = D.flipEnds (D.otherEnd hB ω) := rfl

private lemma nextEnd_bijective (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite) :
    Function.Bijective (D.nextEnd hB) :=
  (D.flipEnds_bijective (B := hB.toFinset)).comp (D.otherEnd_bijective hB)

@[simp]
private lemma flipEnds_nextEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (x : D.Ends hB.toFinset) : D.flipEnds (D.nextEnd hB x) = D.otherEnd hB x := by
  rw [D.nextEnd_def, D.flipEnds_flipEnds]

@[simp]
private lemma nextEnd_otherEnd (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (x : D.Ends hB.toFinset) : D.nextEnd hB (D.otherEnd hB x) = D.flipEnds x := by
  rw [D.nextEnd_def, D.otherEnd_otherEnd]

/-- The closure of an arc is contained in the union of the arc and its two endpoints. -/
private lemma closure_arcOf_subset (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite)
    (ω : D.Ends hB.toFinset) :
    closure (D.arcOf ω.val) ⊆ D.arcOf ω.val ∪
      {endPoint ω.val, endPoint (D.nextEnd hB ω).val} := by
  obtain ⟨e, α, β, he⟩ := D.arc (D.base ω.val)
    (D.base_notMem (fun y hy => hB.mem_toFinset.1 hy) ω.property)
  have hKP : Disjoint (D.arcOf ω.val) D.P :=
    subset_compl_iff_disjoint_right.1 (D.arcOf_subset_compl_P ω.val)
  intro x hx
  by_cases hxK : x ∈ D.arcOf ω.val
  · exact Or.inl hxK
  · right
    obtain ⟨hxsrc, -, hxend⟩ := he.coord_of_mem_closure hx hxK
    rcases D.exists_of_endpoint he hxend with ⟨z, hzK, -, hzc⟩ | ⟨q, hqP, b, hqarc, hqcoord⟩
    · exfalso
      have hxeq : x = z :=
        injOn_coord hxsrc (he.mem z hzK).1 hzc.symm
      exact hxK (hxeq.symm ▸ hzK)
    · have hqend := D.inl_end he hKP hqP hqarc
      have hxq : x = q :=
        injOn_coord hxsrc hqend.2.1 (show (e x).val 0 = (e q).val 0 from hqcoord.symm)
      have hmem : (.inl (q, b) : M × Bool ⊕ M) ∈ D.ends hB.toFinset :=
        (D.inl_mem_ends_iff (B := hB.toFinset)).2 hqP
      by_cases hEq : (.inl (q, b) : M × Bool ⊕ M) = ω.val
      · left
        have h1 : endPoint ω.val = q := by rw [← hEq]; simp
        rw [hxq, ← h1]
      · right
        have hother : (.inl (q, b) : M × Bool ⊕ M) = (D.otherEnd hB ω).val :=
          D.eq_otherEnd_of_mem hB ω hmem hqarc hEq
        have h1 : q = endPoint (D.otherEnd hB ω).val := by rw [← hother]; simp
        have h2 : endPoint (D.otherEnd hB ω).val = endPoint (D.nextEnd hB ω).val := by
          rw [D.nextEnd_def, endPoint_flipEnds]
        rw [hxq, h1, h2]
        simp

omit [T2Space M] in
/-- The cut set of a compact connected one-manifold is nonempty. -/
private lemma nonempty_P (D : CutData M) [ConnectedSpace M] :
    D.P.Nonempty := by
  by_contra hne
  have hP : D.P = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
  let x : M := Classical.choice (inferInstance : Nonempty M)
  have hxP : x ∉ D.P := by rw [hP]; exact Set.notMem_empty x
  obtain ⟨e, α, β, h⟩ := D.arc x hxP
  have hcomp : connectedComponentIn D.Pᶜ x = univ := by
    have hc : D.Pᶜ = univ := by rw [hP]; simp
    rw [hc, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  rw [hcomp] at h
  obtain ⟨z, -, hzK, -⟩ := h.exists_mem_closure
    (c := sSup ((fun z ↦ (e z).val 0) '' univ)) (Or.inr rfl) h.sSup_notMem
  exact hzK (mem_univ z)

omit [T2Space M] in
/-- The cut data of a connected one-manifold has at least one end. -/
private lemma nonempty_ends (D : CutData M) (B : Finset M) [ConnectedSpace M] :
    Nonempty (D.Ends B) := by
  obtain ⟨p, hp⟩ := D.nonempty_P
  exact ⟨⟨.inl (p, true), (D.inl_mem_ends_iff (B := B)).2 hp⟩⟩

/-- The cyclic successor has a positive period. -/
private lemma minimalPeriod_nextEnd_pos (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite) (ω0 : D.Ends hB.toFinset) :
    0 < Function.minimalPeriod (D.nextEnd hB) ω0 :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((D.nextEnd_bijective hB).1.mem_periodicPts ω0)

/-- Applying `m` successor steps, flipping the side, and applying `m` more successor steps gives
the flip of the original end. -/
private lemma iterate_nextEnd_flipEnds_iterate_nextEnd (D : CutData M)
    (hB : ((𝓡∂ 1).boundary M).Finite) :
    ∀ (m : ℕ) (x : D.Ends hB.toFinset),
      (D.nextEnd hB)^[m] (D.flipEnds ((D.nextEnd hB)^[m] x)) = D.flipEnds x := by
  intro m
  induction m with
  | zero => intro x; simp
  | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have hstep : D.nextEnd hB (D.flipEnds (D.nextEnd hB ((D.nextEnd hB)^[m] x))) =
          D.flipEnds ((D.nextEnd hB)^[m] x) := by
        rw [D.flipEnds_nextEnd hB, D.nextEnd_otherEnd hB]
      rw [hstep]
      exact ih x

/-- The cyclic successor cannot consist of a single orbit on all ends. -/
private lemma not_single_orbit (D : CutData M) (hB : ((𝓡∂ 1).boundary M).Finite)
    (hbd : (𝓡∂ 1).boundary M = ∅) (ω0 : D.Ends hB.toFinset) :
    ¬ ∀ ω : D.Ends hB.toFinset, ∃ k : ℕ, (D.nextEnd hB)^[k] ω0 = ω := by
  have hBempty : hB.toFinset = ∅ := hB.toFinset_eq_empty.2 hbd
  intro hO
  let f := D.nextEnd hB
  let n := Function.minimalPeriod f ω0
  have hinj : Function.Injective f := (D.nextEnd_bijective hB).1
  have hτf : ∀ x, D.flipEnds (f x) = D.otherEnd hB x := D.flipEnds_nextEnd hB
  obtain ⟨c0, hc0⟩ := hO (D.flipEnds ω0)
  let c := c0 % n
  have hc : D.flipEnds ω0 = f^[c] ω0 := by
    rw [← hc0]
    exact (Function.iterate_mod_minimalPeriod_eq (f := f) (x := ω0) (n := c0)).symm
  have hiter : ∀ k, k ≤ c → D.flipEnds (f^[k] ω0) = f^[c - k] ω0 := by
    intro k hk
    apply hinj.iterate k
    rw [D.iterate_nextEnd_flipEnds_iterate_nextEnd hB k ω0,
      ← Function.iterate_add_apply, Nat.add_sub_cancel' hk]
    exact hc
  rcases Nat.even_or_odd c with hc_even | hc_odd
  · obtain ⟨r, hr⟩ := hc_even
    have hk : r ≤ c := by omega
    have hfix : D.flipEnds (f^[r] ω0) = f^[r] ω0 := by
      rw [hiter r hk]
      congr 1
      omega
    exact D.flipEnds_ne hBempty (f^[r] ω0) hfix
  · obtain ⟨r, hr⟩ := hc_odd
    have hfix : D.otherEnd hB (f^[r] ω0) = f^[r] ω0 := by
      rw [← hτf (f^[r] ω0)]
      rw [← Function.iterate_succ_apply' f r ω0]
      rw [hiter (r + 1) (by omega)]
      congr 1
      omega
    exact D.otherEnd_ne hB (f^[r] ω0) (congrArg Subtype.val hfix)

omit [T2Space M] in
/-- Two distinct ends with the same underlying point are exchanged by `flipEnds`. -/
private lemma flipEnds_eq_of_endPoint_eq (D : CutData M) {B : Finset M} (hB : B = ∅)
    {ω η : D.Ends B} (hp : endPoint ω.val = endPoint η.val) (hne : ω ≠ η) :
    D.flipEnds ω = η := by
  obtain ⟨c, hω, -⟩ := D.exists_side_of_end hB ω
  obtain ⟨d, hη, -⟩ := D.exists_side_of_end hB η
  have hcd : c ≠ d := by
    intro hcd
    apply hne
    apply Subtype.ext
    rw [hω, hη, hp, hcd]
  have hflip : (!c) = d := by
    cases c <;> cases d
    · exact (hcd rfl).elim
    · rfl
    · rfl
    · exact (hcd rfl).elim
  apply Subtype.ext
  rw [flipEnds_val, hω, flipEnd_inl, hη, ← hp, hflip]

end CutData

/-- A cyclic decomposition of a compact connected boundaryless one-dimensional manifold into
finitely many open arcs, the combinatorial input to the circle classification.

Each arc carries only its parametrization by the closed unit interval, `arcHomeo`, with the
starting cut point `p i` at `0` and the ending cut point `p (finRotate n i)` at `1`. No ambient
chart is stored, so the structure has no data beyond the closed-arc parametrizations and the
cut points; `CycleDecomposition.ext` identifies two decompositions with the same data. -/
@[ext]
structure CycleDecomposition (M : Type*) [TopologicalSpace M] where
  /-- Number of arcs in the cyclic decomposition. -/
  n : ℕ
  /-- There are at least two arcs, so cyclically adjacent cut points are distinct. -/
  two_le_n : 2 ≤ n
  /-- The cut points, indexed in cyclic order. -/
  p : Fin n → M
  /-- The open arcs of the decomposition. -/
  K : Fin n → Set M
  /-- Each arc is open. -/
  isOpen : ∀ i, IsOpen (K i)
  /-- The parametrization of the closure of each arc by the closed unit interval. -/
  arcHomeo : ∀ i, closure (K i) ≃ₜ unitInterval
  /-- The parametrization sends `0` to the starting cut point `p i`. -/
  arcHomeo_symm_zero : ∀ i, ((arcHomeo i).symm 0 : M) = p i
  /-- The parametrization sends `1` to the ending cut point `p (finRotate n i)`. -/
  arcHomeo_symm_one : ∀ i, ((arcHomeo i).symm 1 : M) = p (finRotate n i)
  /-- Distinct cut points. -/
  p_injective : Function.Injective p
  /-- No cut point lies in any open arc. -/
  p_notMem : ∀ i j, p j ∉ K i
  /-- The cut points and arcs cover the manifold. -/
  cover : ∀ x : M, ∃ i, x ∈ K i ∨ x = p i
  /-- Distinct arcs are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  /-- The closure of arc `i` adds only its endpoints `p i` and `p (finRotate n i)`. -/
  closure_subset : ∀ i, closure (K i) ⊆ K i ∪ {p i, p (finRotate n i)}
  /-- Around each cut point the two adjacent arcs and the point itself cover a neighbourhood. -/
  mem_nhds_p : ∀ i,
    (K ((finRotate n).symm i) ∪ K i ∪ {p i}) ∈ 𝓝 (p i)

/-- A cyclic decomposition has at least one arc. -/
lemma CycleDecomposition.n_pos {M : Type*} [TopologicalSpace M]
    (C : CycleDecomposition M) : 0 < C.n := by
  have := C.two_le_n
  omega

/-- The starting cut point of each arc lies in the closure of the arc. -/
lemma CycleDecomposition.p_mem_closure {M : Type*} [TopologicalSpace M]
    (C : CycleDecomposition M) (i : Fin C.n) : C.p i ∈ closure (C.K i) := by
  rw [← C.arcHomeo_symm_zero i]
  exact ((C.arcHomeo i).symm 0).property

/-- The ending cut point of each arc lies in the closure of the arc. -/
lemma CycleDecomposition.p_finRotate_mem_closure {M : Type*} [TopologicalSpace M]
    (C : CycleDecomposition M) (i : Fin C.n) :
    C.p (finRotate C.n i) ∈ closure (C.K i) := by
  rw [← C.arcHomeo_symm_one i]
  exact ((C.arcHomeo i).symm 1).property

/-- A set is homeomorphic to itself viewed as a subset of its closure. -/
private noncomputable def homeomorphSetClosure {M : Type*} [TopologicalSpace M] (K : Set M) :
    K ≃ₜ {x : closure K // (x : M) ∈ K} :=
  ((IsEmbedding.subtypeVal (p := fun x : M => x ∈ closure K)).homeomorphOfSubsetRange
    (s := K) (by rw [Subtype.range_coe]; exact subset_closure)).symm

private theorem homeomorphSetClosure_apply {M : Type*} [TopologicalSpace M] (K : Set M) (z : K) :
    homeomorphSetClosure K z =
      (⟨⟨z.val, subset_closure z.property⟩, z.property⟩ :
        {x : closure K // (x : M) ∈ K}) := by
  unfold homeomorphSetClosure
  rw [Homeomorph.symm_apply_eq]
  apply Subtype.ext
  rw [IsEmbedding.homeomorphOfSubsetRange_apply_coe]

/-- The open unit interval viewed as a subset of the unit interval is homeomorphic to `Ioo 0 1`. -/
private noncomputable def unitIntervalIooHomeomorph :
    {t : unitInterval // (t : ℝ) ∈ Ioo (0 : ℝ) 1} ≃ₜ Ioo (0 : ℝ) 1 :=
  (IsEmbedding.subtypeVal (p := fun x : ℝ => x ∈ unitInterval)).homeomorphOfSubsetRange
    (s := Ioo (0 : ℝ) 1) (by rw [Subtype.range_coe]; rintro x ⟨h1, h2⟩; exact ⟨h1.le, h2.le⟩)

private theorem unitIntervalIooHomeomorph_apply
    (t : {t : unitInterval // (t : ℝ) ∈ Ioo (0 : ℝ) 1}) :
    (unitIntervalIooHomeomorph t).val = (t.val : ℝ) := by
  unfold unitIntervalIooHomeomorph
  rw [IsEmbedding.homeomorphOfSubsetRange_apply_coe]

/-- On the closure of an arc, the closed-arc parametrization takes the open interval `(0, 1)`
exactly on the arc itself. -/
theorem CycleDecomposition.mem_K_iff {M : Type*} [TopologicalSpace M]
    (C : CycleDecomposition M) (i : Fin C.n) (x : closure (C.K i)) :
    (x : M) ∈ C.K i ↔ (C.arcHomeo i x).val ∈ Ioo (0 : ℝ) 1 := by
  have hp_mem : C.p i ∈ closure (C.K i) := C.p_mem_closure i
  have hq_mem : C.p (finRotate C.n i) ∈ closure (C.K i) := C.p_finRotate_mem_closure i
  have h0 : (C.arcHomeo i).symm 0 = (⟨C.p i, hp_mem⟩ : closure (C.K i)) :=
    Subtype.ext (C.arcHomeo_symm_zero i)
  have h1 : (C.arcHomeo i).symm 1 = (⟨C.p (finRotate C.n i), hq_mem⟩ : closure (C.K i)) :=
    Subtype.ext (C.arcHomeo_symm_one i)
  have hmem : (x : M) ∈ C.K i ↔
      x ≠ (⟨C.p i, hp_mem⟩ : closure (C.K i)) ∧
        x ≠ (⟨C.p (finRotate C.n i), hq_mem⟩ : closure (C.K i)) := by
    constructor
    · intro hx
      refine ⟨fun h => C.p_notMem i i ?_, fun h => C.p_notMem i (finRotate C.n i) ?_⟩
      · have hval : (x : M) = C.p i := congrArg Subtype.val h
        exact hval ▸ hx
      · have hval : (x : M) = C.p (finRotate C.n i) := congrArg Subtype.val h
        exact hval ▸ hx
    · rintro ⟨hne0, hne1⟩
      by_contra hxK
      rcases C.closure_subset i x.property with hx' | hx'
      · exact hxK hx'
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
        rcases hx' with hxp | hxq
        · exact hne0 (Subtype.ext hxp)
        · exact hne1 (Subtype.ext hxq)
  have hval : (C.arcHomeo i x).val ∈ Ioo (0 : ℝ) 1 ↔
      x ≠ (C.arcHomeo i).symm 0 ∧ x ≠ (C.arcHomeo i).symm 1 := by
    simp only [mem_Ioo, unitInterval.coe_pos, unitInterval.coe_lt_one,
      unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one, ne_eq,
      Homeomorph.eq_symm_apply]
  rw [hmem, hval, h0, h1]

/-- Each arc of a cyclic decomposition is homeomorphic to the open unit interval through its
closed-arc parametrization. -/
noncomputable def CycleDecomposition.homeomorphIoo {M : Type*} [TopologicalSpace M]
    (C : CycleDecomposition M) (i : Fin C.n) : C.K i ≃ₜ Ioo (0 : ℝ) 1 :=
  (homeomorphSetClosure (C.K i)).trans <|
    ((C.arcHomeo i).subtype (p := fun x : closure (C.K i) => (x : M) ∈ C.K i)
      (q := fun t : unitInterval => (t : ℝ) ∈ Ioo (0 : ℝ) 1)
      (fun x => C.mem_K_iff i x)).trans unitIntervalIooHomeomorph

@[simp]
theorem CycleDecomposition.homeomorphIoo_apply {M : Type*} [TopologicalSpace M]
    (C : CycleDecomposition M) (i : Fin C.n) (z : C.K i) :
    (C.homeomorphIoo i z).val = (C.arcHomeo i ⟨z.val, subset_closure z.property⟩).val := by
  simp only [CycleDecomposition.homeomorphIoo, Homeomorph.trans_apply,
    unitIntervalIooHomeomorph_apply, homeomorphSetClosure_apply, Homeomorph.subtype_apply_coe]

end

end TauCeti

end
