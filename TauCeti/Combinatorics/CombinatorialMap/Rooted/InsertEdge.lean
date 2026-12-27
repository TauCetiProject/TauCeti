/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.InsertEdge
public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Basic

/-!
# Inserting the root edge of a rooted map

Let `r` be the root of a combinatorial map with darts `D`. Insert a chord across the face of `r`
that starts at the corner of `r` and cuts off the first `k` darts of the face, and root the new map
at the first dart `inr true` of the chord. This is compatible with the relabellings that fix the
root, so it is an operation on rooted classes
(`TauCeti.CombinatorialMap.RootedClass.insertChord`).

For connected maps this operation is the inverse of the deletion of a root edge that lies between
two different faces, if another edge remains. In the map after the deletion, the root is the first
remaining dart after the deleted root around its vertex. Since `k` takes the values from `0` to the
degree `n` of the root face, each rooted planar map gives `n + 1` rooted planar maps with one edge
more, and their root faces have the degrees `n + 1, n, …, 1`.

## Main definitions

* `TauCeti.CombinatorialMap.RootedClass.insertChord`: insert a root edge into a rooted class.
* `TauCeti.CombinatorialMap.RootedClass.insertChordEquiv`: the equivalence for planar maps.

## Main statements

* `TauCeti.CombinatorialMap.RootedClass.insertChord_inj`,
  `TauCeti.CombinatorialMap.RootedClass.exists_insertChord_eq`: for finitely many darts, every
  rooted class of connected maps whose root edge lies between two different faces comes from exactly
  one rooted class and one number `k` at most the degree of its root face, for a property of maps
  that passes to the map without the chord.
* `TauCeti.CombinatorialMap.RootedClass.insertChord_isPlanar_bijective`: the same for planar maps.
* `TauCeti.CombinatorialMap.natCard_rootedClass_rootFaceDegree_eq_add_one`: the number of rooted
  planar maps whose root edge lies between two different faces, by the degree of the root face.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §4 (deletion of
  an edge).
* G. Miermont, *Aspects of random maps*, Saint-Flour lecture notes, draft of 9 October 2014, §2.1
  (deletion of the root edge of a rooted planar map).
-/

open Equiv Function Sum

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*}

namespace RootedClass

variable [DecidableEq D] {P : CombinatorialMap D → Prop} {Q : CombinatorialMap (D ⊕ Bool) → Prop}
  {r : D}

/-- The rooted class obtained by inserting a chord across the root face of a rooted class. The chord
starts at the corner of the root `r`, cuts off the first `k` darts of the root face, and its dart
`inr true` is the new root. The class does not depend on the choice of the map. -/
noncomputable def insertChord (hPQ : ∀ M k, P M → Q (M.insertChord r k)) (c : RootedClass P r)
    (k : ℕ) : RootedClass Q (inr true) :=
  c.lift (fun M ↦ mk (inr true) ⟨M.val.insertChord r k, hPQ _ k M.property⟩) fun M M' τ hr hτ ↦
    mk_eq_mk_iff.2 ⟨τ.sumCongr (Equiv.refl Bool), by simp, by
      simp only [← hτ, smul_eq_transport, ← insertChord_transport, hr]⟩

/-- Inserting a chord into the class of a map gives the class of the map with the chord. -/
@[simp]
theorem insertChord_mk (hPQ : ∀ M k, P M → Q (M.insertChord r k)) (M : {M // P M}) (k : ℕ) :
    (mk r M).insertChord hPQ k = mk (inr true) ⟨M.val.insertChord r k, hPQ _ k M.property⟩ := by
  rw [insertChord, lift_mk]

/-- The root face after the insertion of a chord consists of the new root and of the darts of the
root face that are not cut off. -/
@[simp]
theorem rootFaceDegree_insertChord (hPQ : ∀ M k, P M → Q (M.insertChord r k))
    (c : RootedClass P r) (k : ℕ) :
    (c.insertChord hPQ k).rootFaceDegree = c.rootFaceDegree - k + 1 := by
  obtain ⟨M, rfl⟩ := mk_surjective c
  simp

/-- The rooted class and the number of darts that are cut off, at most the degree of the root face,
are determined by the rooted class with the chord. -/
theorem insertChord_inj (hPQ : ∀ M k, P M → Q (M.insertChord r k)) {c c' : RootedClass P r}
    {k k' : ℕ} (hk : k ≤ c.rootFaceDegree) (hk' : k' ≤ c'.rootFaceDegree) :
    c.insertChord hPQ k = c'.insertChord hPQ k' ↔ c = c' ∧ k = k' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨M, rfl⟩ := mk_surjective c
  obtain ⟨M', rfl⟩ := mk_surjective c'
  rw [rootFaceDegree_mk] at hk hk'
  rw [insertChord_mk, insertChord_mk, mk_eq_mk_iff] at h
  obtain ⟨τ, hr, hτ⟩ := h
  -- The relabelling fixes both new darts, so it comes from a relabelling of the old darts.
  have hs : τ (inr false) = inr false := by
    have h := congrArg (fun N : CombinatorialMap (D ⊕ Bool) ↦ N.α (inr true)) hτ
    simpa [τ.symm_apply_eq.2 hr.symm] using h
  obtain ⟨ρ, rfl⟩ := Perm.exists_sumCongr_one_eq_iff.2 (Bool.forall_bool.2 ⟨hs, hr⟩)
  rw [smul_eq_transport, Perm.one_def, ← insertChord_transport,
    CombinatorialMap.insertChord_inj (by simpa using hk) hk'] at hτ
  exact ⟨mk_eq_mk_iff.2 ⟨ρ, hτ.2.1, hτ.1⟩, hτ.2.2⟩

/-- Let `D` be finite. Every rooted class of connected maps on `D ⊕ Bool` whose root edge lies
between two different faces is obtained by inserting a chord into a rooted class on `D`, cutting off
a number of darts that is at most the degree of the root face.

Here `Q` is the property of the maps with the chord. The hypothesis `hQP` says that it passes to the
map without the chord, for the maps with a chord up to a relabelling fixing the root. -/
theorem exists_insertChord_eq [Finite D] (hPQ : ∀ M k, P M → Q (M.insertChord r k))
    (hQ : ∀ N, Q N → N.IsConnected ∧ N.faceOf (inr true) ≠ N.faceOf (N.α (inr true)))
    (hQP : ∀ M k (τ : Perm (D ⊕ Bool)), τ (inr true) = inr true →
      Q (τ • M.insertChord r k) → P M) (c : RootedClass Q (inr true)) :
    ∃ (c' : RootedClass P r) (k : ℕ), k ≤ c'.rootFaceDegree ∧ c'.insertChord hPQ k = c := by
  obtain ⟨⟨N, hN⟩, rfl⟩ := mk_surjective c
  obtain ⟨hconn, hface⟩ := hQ N hN
  -- Give the dart opposite to the root the name `inr false`.
  obtain ⟨τ, hτ, hτs⟩ : ∃ τ : Perm (D ⊕ Bool),
      τ (inr true) = inr true ∧ τ (N.α (inr true)) = inr false :=
    ⟨swap (N.α (inr true)) (inr false),
      swap_apply_of_ne_of_ne (N.α_free _).symm (by simp), swap_apply_left _ _⟩
  have hτ' : τ.symm (inr true) = inr true := τ.symm_apply_eq.2 hτ.symm
  have hα : (N.transport τ).α (inr true) = inr false := by
    simp [hτ', hτs]
  have hne : Nonempty ({inr true, (N.transport τ).α (inr true)}ᶜ : Set (D ⊕ Bool)) :=
    ⟨inl r, by rw [hα]; simp⟩
  have hface' : (N.transport τ).faceOf (inr true) ≠ (N.transport τ).faceOf (inr false) := by
    simpa [hτ', ← hτs] using hface
  obtain ⟨⟨d, hd⟩, hv⟩ :=
    ((N.isConnected_transport_iff τ).2 hconn).exists_vertexOf_eq_of_faceOf_ne (hα ▸ hface')
  obtain ⟨d, rfl⟩ : ∃ d', d = inl d' := by
    rw [hα] at hd
    rcases d with d | _ | _ <;> simp at hd ⊢
  obtain ⟨M, a, k, hk, hM⟩ := CombinatorialMap.exists_insertChord_eq hα hface' ⟨d, hv⟩
  -- Give the dart of the chosen corner the name `r`.
  let ρ : Perm D := swap a r
  have hρ : ρ a = r := swap_apply_left _ _
  have hMρ : (M.transport ρ).insertChord r k =
      ((ρ.sumCongr (Equiv.refl Bool) : Perm (D ⊕ Bool)) * τ) • N := by
    rw [mul_smul, smul_eq_transport N, ← hM, smul_eq_transport, ← insertChord_transport, hρ]
  have hP : P (M.transport ρ) :=
    hQP _ k ((ρ.sumCongr (Equiv.refl Bool) : Perm (D ⊕ Bool)) * τ)⁻¹ (by
      rw [Perm.inv_eq_iff_eq]; simp [hτ]) (by rwa [hMρ, inv_smul_smul])
  refine ⟨mk r ⟨M.transport ρ, hP⟩, k, by simpa [← hρ] using hk, ?_⟩
  rw [insertChord_mk]
  exact (mk_eq_mk_iff.2 ⟨_, by simp [hτ], hMρ.symm⟩).symm

/-- **Inserting a root edge between two faces.** A rooted planar map with root edge between two
different faces is the same as a rooted planar map with one edge less, on a nonempty type of darts,
together with a number between `0` and the degree of the root face. -/
theorem insertChord_isPlanar_bijective [Finite D] (r : D) :
    Bijective fun x : Σ c : RootedClass (fun M : CombinatorialMap D ↦ M.IsPlanar) r,
        Fin (c.rootFaceDegree + 1) ↦
      x.1.insertChord (Q := fun N ↦ N.IsPlanar ∧ N.faceOf (inr true) ≠ N.faceOf (N.α (inr true)))
        (fun M k hM ↦ by simpa using ⟨hM, M.faceOf_insertChord_inr_true_ne r k⟩) x.2 := by
  refine ⟨fun ⟨c, k⟩ ⟨c', k'⟩ h ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨rfl, hk⟩ := (insertChord_inj _ (by omega) (by omega)).1 h
    obtain rfl : k = k' := Fin.ext hk
    rfl
  · obtain ⟨c', k, hk, h⟩ := exists_insertChord_eq
      (fun M k hM ↦ by simpa using ⟨hM, M.faceOf_insertChord_inr_true_ne r k⟩)
      (fun N hN ↦ ⟨hN.1.isConnected, hN.2⟩) (fun M k τ _ h ↦ by simpa using h.1) c
    exact ⟨⟨c', k, by omega⟩, h⟩

/-- The equivalence between the rooted planar maps with a number `k` from `0` to the degree of the
root face, and the rooted planar maps with one edge more whose root edge lies between two different
faces. It inserts a chord at the corner of the root that cuts off the first `k` darts of the root
face. -/
noncomputable def insertChordEquiv [Finite D] (r : D) :
    (Σ c : RootedClass (fun M : CombinatorialMap D ↦ M.IsPlanar) r, Fin (c.rootFaceDegree + 1)) ≃
      RootedClass (fun N : CombinatorialMap (D ⊕ Bool) ↦
        N.IsPlanar ∧ N.faceOf (inr true) ≠ N.faceOf (N.α (inr true))) (inr true) :=
  Equiv.ofBijective _ (insertChord_isPlanar_bijective r)

/-- The equivalence `insertChordEquiv` inserts a chord. -/
@[simp]
theorem insertChordEquiv_apply [Finite D]
    (x : Σ c : RootedClass (fun M : CombinatorialMap D ↦ M.IsPlanar) r,
      Fin (c.rootFaceDegree + 1)) :
    insertChordEquiv r x =
      x.1.insertChord (fun M k hM ↦ by simpa using ⟨hM, M.faceOf_insertChord_inr_true_ne r k⟩)
        x.2 := (rfl)

end RootedClass

/-- **The number of rooted planar maps with root edge between two faces.** The rooted planar maps
with darts `D'` whose root edge lies between two different faces, and whose root face has degree
`j + 1`, are as many as the rooted planar maps with one edge less whose root face has degree at
least `j`. Since the darts `D` contain the root `r`, this is a statement about maps with at least
two edges. -/
theorem natCard_rootedClass_rootFaceDegree_eq_add_one {D' : Type*} [Finite D] [Finite D']
    (hD : Nat.card D' = Nat.card D + 2) (r : D) (r' : D') (j : ℕ) :
    Nat.card {c : RootedClass (fun N : CombinatorialMap D' ↦
        N.IsPlanar ∧ N.faceOf r' ≠ N.faceOf (N.α r')) r' // c.rootFaceDegree = j + 1} =
      Nat.card {c : RootedClass (fun M : CombinatorialMap D ↦ M.IsPlanar) r //
        j ≤ c.rootFaceDegree} := by
  classical
  obtain ⟨e₀⟩ := (Finite.card_eq (α := D ⊕ Bool) (β := D')).1 (by simp [hD, Nat.card_sum])
  obtain ⟨e, rfl⟩ : ∃ e : D ⊕ Bool ≃ D', e (inr true) = r' :=
    ⟨e₀.setValue (inr true) r', e₀.setValue_eq _ _⟩
  -- Cut off all but `j` darts of the root face.
  let f : {c : RootedClass (fun M : CombinatorialMap D ↦ M.IsPlanar) r // j ≤ c.rootFaceDegree} ≃
      {x : Σ c : RootedClass (fun M : CombinatorialMap D ↦ M.IsPlanar) r,
        Fin (c.rootFaceDegree + 1) // x.1.rootFaceDegree - x.2 = j} :=
    { toFun c := ⟨⟨c.val, c.val.rootFaceDegree - j, by omega⟩, Nat.sub_sub_self c.property⟩
      invFun x := ⟨x.val.1, x.property.symm.trans_le (Nat.sub_le _ _)⟩
      left_inv c := rfl
      right_inv := by
        rintro ⟨⟨c, k⟩, rfl⟩
        exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.sub_sub_self k.is_le)))) }
  let g := (RootedClass.insertChordEquiv r).trans
    (RootedClass.transportEquiv (P' := fun N ↦ N.IsPlanar ∧
      N.faceOf (e (inr true)) ≠ N.faceOf (N.α (e (inr true)))) e (fun M ↦ by simp) (inr true))
  exact (Nat.card_congr (f.trans (g.subtypeEquiv fun x ↦ by simp [g]))).symm

end CombinatorialMap

end TauCeti
