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

Let `r` be the root of a combinatorial map with darts `D`, and let `k` be at most the degree of the
face of `r`. If this face is finite, insert a chord across it that starts at the corner of `r` and
cuts off the first `k` darts of the face, and root the new map at the first dart `inr true` of the
chord. If the face of `r` is infinite, then its degree is `0`, and for `k = 0` the chord is a loop
at the corner of `r` with nothing on the side of `inr true`. This is compatible with the
relabellings that fix the root, so it is an operation on rooted classes
(`TauCeti.CombinatorialMap.RootedClass.insertChord`).

For connected maps with finitely many darts this operation is the inverse of the deletion of a root
edge that lies between two different faces, if another edge remains. In the map after the deletion,
the root is the first remaining dart after the deleted root around its vertex. Since `k` takes the
values from `0` to the degree `n` of the root face, each such rooted planar map gives `n + 1` rooted
planar maps with one edge more, and their root faces have the degrees `n + 1, n, …, 1`.

## Main definitions

* `TauCeti.CombinatorialMap.RootedClass.insertChord`: insert a root edge into a rooted class.
* `TauCeti.CombinatorialMap.RootedClass.insertChordEquiv`: the equivalence for planar maps.

## Main statements

* `TauCeti.CombinatorialMap.RootedClass.insertChord_inj`,
  `TauCeti.CombinatorialMap.RootedClass.exists_insertChord_eq`: for finitely many darts, every
  rooted class whose root edge lies between two different faces, with a dart outside the root edge
  at the root vertex, comes from exactly one rooted class and one number `k` at most the degree of
  its root face, for a property of maps that passes to the map without the chord.
* `TauCeti.CombinatorialMap.RootedClass.insertChord_isPlanar_bijective`: the same for planar maps.
* `TauCeti.CombinatorialMap.natCard_rootedClass_faceOf_ne_rootFaceDegree_eq_add_one`: the number of
  rooted planar maps whose root edge lies between two different faces, by the degree of the root
  face.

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

/-- The rooted class obtained by inserting a chord across the root face of a rooted class, for `k`
at most the degree of the root face. The chord starts at the corner of the root `r`, and its dart
`inr true` is the new root. If the root face is finite, then the chord cuts off its first `k` darts.
If the root face is infinite, then its degree is `0`, and for `k = 0` the chord is a loop with
nothing on the side of `inr true`.

The property `P` of the maps has to give the property `Q` of the maps with the chord only for this
`k`. The class does not depend on the choice of the map; see
`TauCeti.CombinatorialMap.RootedClass.insertChord_mk`. -/
noncomputable def insertChord (c : RootedClass P r) (k : ℕ) (hk : k ≤ c.rootFaceDegree)
    (hPQ : ∀ M, P M → k ≤ M.faceDegree r → Q (M.insertChord r k)) : RootedClass Q (inr true) :=
  mk (inr true) ⟨c.out.val.insertChord r k,
    hPQ _ c.out.property (by rwa [faceDegree_out])⟩

/-- Inserting a chord into the class of a map gives the class of the map with the chord. -/
@[simp]
theorem insertChord_mk (M : {M // P M}) (k : ℕ) (hk : k ≤ (mk r M).rootFaceDegree)
    (hPQ : ∀ M, P M → k ≤ M.faceDegree r → Q (M.insertChord r k)) :
    (mk r M).insertChord k hk hPQ =
      mk (inr true) ⟨M.val.insertChord r k, hPQ _ M.property (rootFaceDegree_mk M ▸ hk)⟩ := by
  obtain ⟨τ, hr, hτ⟩ := mk_eq_mk_iff.1 (mk_out (mk r M))
  exact mk_eq_mk_iff.2 ⟨τ.sumCongr (Equiv.refl Bool), by simp, by
    simp only [← hτ, smul_eq_transport, ← insertChord_transport, hr]⟩

/-- The degree of the root face after the insertion of a chord. If the root face is finite, then the
new root face consists of the new root and of the darts of the root face that are not cut off. If it
is infinite, then its degree is `0`, and the new root face consists of the new root alone. -/
@[simp]
theorem rootFaceDegree_insertChord (c : RootedClass P r) (k : ℕ) (hk : k ≤ c.rootFaceDegree)
    (hPQ : ∀ M, P M → k ≤ M.faceDegree r → Q (M.insertChord r k)) :
    (c.insertChord k hk hPQ).rootFaceDegree = c.rootFaceDegree - k + 1 := by
  obtain ⟨M, rfl⟩ := mk_surjective c
  simp

/-- The rooted class and the parameter `k` of the insertion, at most the degree of the root face,
are determined by the rooted class with the chord. If the root face is infinite, then its degree is
`0`, so `k = 0`. -/
theorem insertChord_inj {c c' : RootedClass P r} {k k' : ℕ} (hk : k ≤ c.rootFaceDegree)
    (hk' : k' ≤ c'.rootFaceDegree) (hPQ : ∀ M, P M → k ≤ M.faceDegree r → Q (M.insertChord r k))
    (hPQ' : ∀ M, P M → k' ≤ M.faceDegree r → Q (M.insertChord r k')) :
    c.insertChord k hk hPQ = c'.insertChord k' hk' hPQ' ↔ c = c' ∧ k = k' := by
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
  exact ⟨mk_eq_mk_iff.2 ⟨ρ, hτ.2.1, by simpa only [smul_eq_transport] using hτ.1⟩, hτ.2.2⟩

/-- Let `D` be finite. Every rooted class of maps on `D ⊕ Bool` whose root edge lies between two
different faces, and in which a dart outside the root edge starts at the root vertex, is obtained by
inserting a chord into a rooted class on `D`, cutting off a number `k` of darts that is at most the
degree of the root face.

Here `Q` is the property of the maps with the chord, and `K` is a condition on `k`, for example that
`k` is odd for bipartite maps. The hypothesis `hQP` says that `Q` gives the property `P` of the map
without the chord and the condition `K k`, for the maps with a chord up to a relabelling fixing the
root. -/
theorem exists_insertChord_eq [Finite D] {K : ℕ → Prop}
    (hPQ : ∀ k, K k → ∀ M, P M → k ≤ M.faceDegree r → Q (M.insertChord r k))
    (hQ : ∀ N, Q N → N.faceOf (inr true) ≠ N.faceOf (N.α (inr true)) ∧
      ∃ d : ({inr true, N.α (inr true)}ᶜ : Set (D ⊕ Bool)), N.vertexOf d = N.vertexOf (inr true))
    (hQP : ∀ M k (τ : Perm (D ⊕ Bool)), τ (inr true) = inr true → k ≤ M.faceDegree r →
      Q (τ • M.insertChord r k) → P M ∧ K k) (c : RootedClass Q (inr true)) :
    ∃ (c' : RootedClass P r) (k : ℕ) (hk : k ≤ c'.rootFaceDegree) (hK : K k),
      c'.insertChord k hk (hPQ k hK) = c := by
  obtain ⟨⟨N, hN⟩, rfl⟩ := mk_surjective c
  obtain ⟨hface, ⟨d, hd⟩, hv⟩ := hQ N hN
  -- Give the dart opposite to the root the name `inr false`.
  obtain ⟨τ, hτ, hτs⟩ : ∃ τ : Perm (D ⊕ Bool),
      τ (inr true) = inr true ∧ τ (N.α (inr true)) = inr false :=
    ⟨swap (N.α (inr true)) (inr false),
      swap_apply_of_ne_of_ne (N.α_free _).symm (by simp), swap_apply_left _ _⟩
  have hτ' : τ.symm (inr true) = inr true := τ.symm_apply_eq.2 hτ.symm
  have hα : (N.transport τ).α (inr true) = inr false := by
    simp [hτ', hτs]
  have hface' : (N.transport τ).faceOf (inr true) ≠ (N.transport τ).faceOf (inr false) := by
    simpa [hτ', ← hτs] using hface
  obtain ⟨d', hd'⟩ : ∃ d', τ d = inl d' := by
    have h₁ : τ d ≠ inr true := fun h ↦ hd (Or.inl (τ.injective (h.trans hτ.symm)))
    have h₂ : τ d ≠ inr false := fun h ↦ hd (Or.inr (τ.injective (h.trans hτs.symm)))
    rcases h : τ d with d' | _ | _
    exacts [⟨d', rfl⟩, absurd h h₂, absurd h h₁]
  obtain ⟨M, a, k, hk, hM⟩ :=
    CombinatorialMap.exists_insertChord_eq hα hface' ⟨d', by simpa [← hd', hτ'] using hv⟩
  -- Give the dart of the chosen corner the name `r`.
  let ρ : Perm D := swap a r
  have hρ : ρ a = r := swap_apply_left _ _
  have hMρ : (M.transport ρ).insertChord r k =
      ((ρ.sumCongr (Equiv.refl Bool) : Perm (D ⊕ Bool)) * τ) • N := by
    rw [mul_smul, smul_eq_transport N, ← hM, smul_eq_transport, ← insertChord_transport, hρ]
  have hk' : k ≤ (M.transport ρ).faceDegree r := by simpa [← hρ] using hk
  obtain ⟨hP, hK⟩ : P (M.transport ρ) ∧ K k :=
    hQP _ k ((ρ.sumCongr (Equiv.refl Bool) : Perm (D ⊕ Bool)) * τ)⁻¹ (by
      rw [Perm.inv_eq_iff_eq]; simp [hτ]) hk' (by rwa [hMρ, inv_smul_smul])
  refine ⟨mk r ⟨M.transport ρ, hP⟩, k, by rwa [rootFaceDegree_mk], hK, ?_⟩
  rw [insertChord_mk]
  exact (mk_eq_mk_iff.2 ⟨_, by simp [hτ], hMρ.symm⟩).symm

/-- **Inserting a root edge between two faces.** For finitely many darts, a rooted planar map with
root edge between two different faces is the same as a rooted planar map with one edge less, on a
nonempty type of darts, together with a number between `0` and the degree of the root face. -/
theorem insertChord_isPlanar_bijective [Finite D] (r : D) :
    Bijective fun x : Σ c : RootedClass (fun M : CombinatorialMap D ↦ M.IsPlanar) r,
        Fin (c.rootFaceDegree + 1) ↦
      x.1.insertChord (Q := fun N ↦ N.IsPlanar ∧ N.faceOf (inr true) ≠ N.faceOf (N.α (inr true)))
        x.2 x.2.is_le (fun M hM _ ↦ by simpa using hM) := by
  refine ⟨fun ⟨c, k⟩ ⟨c', k'⟩ h ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨rfl, hk⟩ := (insertChord_inj k.is_le k'.is_le _ _).1 h
    obtain rfl : k = k' := Fin.ext hk
    rfl
  · have hne (N : CombinatorialMap (D ⊕ Bool)) :
        Nonempty ({inr true, N.α (inr true)}ᶜ : Set (D ⊕ Bool)) := by
      by_cases h : N.α (inr true) = inl r
      · exact ⟨inr false, by simp [h]⟩
      · exact ⟨inl r, by simp [Ne.symm h]⟩
    obtain ⟨c', k, hk, _, h⟩ := exists_insertChord_eq (K := fun _ ↦ True)
      (fun k _ M hM _ ↦ by simpa using hM)
      (fun N hN ↦ ⟨hN.2, hN.1.isConnected.exists_vertexOf_eq_of_faceOf_ne hN.2⟩)
      (fun M k τ _ _ h ↦ by simpa using h.1) c
    exact ⟨⟨c', k, by omega⟩, h⟩

/-- For finitely many darts, the equivalence between the rooted planar maps with a number `k` from
`0` to the degree of the root face, and the rooted planar maps with one edge more whose root edge
lies between two different faces. It inserts a chord at the corner of the root that cuts off the
first `k` darts of the root face. -/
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
      x.1.insertChord x.2 x.2.is_le (fun M hM _ ↦ by simpa using hM) := (rfl)

/-- The inverse of `insertChordEquiv` gives back the rooted class and the number `k` from which a
rooted class with a chord was obtained. -/
@[simp]
theorem insertChordEquiv_symm_insertChord [Finite D]
    (c : RootedClass (fun M : CombinatorialMap D ↦ M.IsPlanar) r) (k : ℕ)
    (hk : k ≤ c.rootFaceDegree)
    (hPQ : ∀ M : CombinatorialMap D, M.IsPlanar → k ≤ M.faceDegree r →
      (M.insertChord r k).IsPlanar ∧ (M.insertChord r k).faceOf (inr true) ≠
        (M.insertChord r k).faceOf ((M.insertChord r k).α (inr true))) :
    (insertChordEquiv r).symm (c.insertChord k hk hPQ) = ⟨c, k, Nat.lt_succ_of_le hk⟩ := by
  rw [Equiv.symm_apply_eq, insertChordEquiv_apply]

end RootedClass

/-- **The number of rooted planar maps with root edge between two faces.** Let `D` and `D'` be
finite. The rooted planar maps with darts `D'` whose root edge lies between two different faces, and
whose root face has degree `j + 1`, are as many as the rooted planar maps with one edge less whose
root face has degree at least `j`. Since the darts `D` contain the root `r`, this is a statement
about maps with at least two edges. -/
theorem natCard_rootedClass_faceOf_ne_rootFaceDegree_eq_add_one {D' : Type*} [Finite D] [Finite D']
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
