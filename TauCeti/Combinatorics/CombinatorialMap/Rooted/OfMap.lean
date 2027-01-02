/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocalTopology.Ball

/-!
# The finite rooted map of a map with a root

The finite rooted maps `TauCeti.RootedMap` are defined with the darts `Fin (2 * (n + 1))`. Let `M`
be a map on an arbitrary finite type of darts and let `a` be a root of `M`: a dart, if `M` is
connected, or `none`, if `M` has no dart. This file defines the finite rooted map of `M` and `a`,
which is the vertex map in the second case. Constructions on rooted maps can then be done on the
darts that are natural for them, with no separate case for the vertex map.

The condition on `M` and `a` is `TauCeti.CombinatorialMap.IsConnectedAt`.

## Main definitions

* `TauCeti.RootedMap.ofMap`: the finite rooted map of a map with a root.

## Main statements

* `TauCeti.RootedMap.ofMap_eq_ofMap_iff`: two maps with a root give the same finite rooted map iff
  there is an isomorphism between them that preserves the root.
* `TauCeti.RootedMap.ofMap_eq_vertexMap_iff`, `TauCeti.RootedMap.exists_ofMap_some_eq_ofClass`: the
  result is the vertex map if there is no root, and a rooted class if the root is a dart.
* `TauCeti.RootedMap.exists_ofMap_eq`: every finite rooted map is obtained in this way.
* `TauCeti.RootedMap.edgeCount_ofMap`, `TauCeti.RootedMap.rootFaceDegree_ofMap`,
  `TauCeti.RootedMap.isPlanar_ofMap_iff`, `TauCeti.RootedMap.vertexCount_ofMap`: the invariants.
-/

open Equiv Function Set Sum

public section

namespace TauCeti

namespace RootedMap

open CombinatorialMap

variable {D E : Type*} [Finite D] [Finite E] {M : CombinatorialMap D} {N : CombinatorialMap E}
  {a : Option D} {b : Option E}

/-- The finite rooted map of a map `M` with finitely many darts and a root `a`. If `a = some r`,
then `M` has to be connected, and the root is `r`. If `a = none`, then `M` has to be the map without
darts, and the rooted map is the vertex map. -/
noncomputable def ofMap (M : CombinatorialMap D) : (a : Option D) → M.IsConnectedAt a → RootedMap
  | none, _ => vertexMap
  | some r, h => (M.isSubmapOn_univ.exists_isRootedSubmap (isConnectedAt_some_iff.1 h) r).choose

/-- The map without darts gives the vertex map. -/
@[simp]
theorem ofMap_none (h : M.IsConnectedAt none) : ofMap M none h = vertexMap := (rfl)

/-- The finite rooted map of a connected map `M` with root `r` is the submap of `M` on all darts,
rooted at `r`. -/
theorem isRootedSubmap_ofMap {r : D} (h : M.IsConnectedAt (some r)) :
    M.IsRootedSubmap univ r (ofMap M (some r) h) :=
  (M.isSubmapOn_univ.exists_isRootedSubmap (isConnectedAt_some_iff.1 h) r).choose_spec

/-- The finite rooted map of a connected map with root `r` is the class `c` iff an isomorphism
carries the representative of `c` to this map and the root of `c` to `r`. -/
theorem ofMap_some_eq_ofClass_iff {r : D} (h : M.IsConnectedAt (some r)) {n : ℕ}
    {c : RootedClassOf n} : ofMap M (some r) h = ofClass c ↔
      ∃ e : Fin (2 * (n + 1)) ≃ D, c.rep.transport e = M ∧ e (rootDart n) = r := by
  have hM := isRootedSubmap_ofMap h
  constructor
  · intro hc
    obtain ⟨e, he, hr⟩ := isRootedSubmap_ofClass.1 (hc ▸ hM)
    refine ⟨.ofBijective e ⟨he.injective, range_eq_univ.1 he.range_eq⟩, ?_, hr⟩
    exact transport_eq_iff.2 fun x ↦ ⟨he.apply_σ_of_mem (mem_univ _), he.apply_α x⟩
  · rintro ⟨e, rfl, rfl⟩
    refine hM.unique (isRootedSubmap_ofClass.2 ⟨e, ?_, rfl⟩)
    rw [isSubmapOn_transport_iff, symm_comp_self, preimage_univ]
    exact c.rep.isSubmapOn_univ

/-- The finite rooted map of a connected map with a root dart is a rooted class, so that it is not
the vertex map. -/
theorem exists_ofMap_some_eq_ofClass {r : D} (h : M.IsConnectedAt (some r)) :
    ∃ (n : ℕ) (c : RootedClassOf n), ofMap M (some r) h = ofClass c := by
  have hM := isRootedSubmap_ofMap h
  rcases hb : ofMap M (some r) h with _ | @⟨n, c⟩
  · rw [hb, isRootedSubmap_vertexMap] at hM
    exact absurd (mem_univ r) (by simp [hM])
  · exact ⟨n, c, rfl⟩

/-- A map with a root gives the vertex map iff there is no root, that is, iff the map has no
dart. -/
@[simp]
theorem ofMap_eq_vertexMap_iff (h : M.IsConnectedAt a) : ofMap M a h = vertexMap ↔ a = none := by
  rcases a with _ | r
  · simp
  · obtain ⟨n, c, hc⟩ := exists_ofMap_some_eq_ofClass h
    simp [hc]

/-- **Two maps with a root give the same finite rooted map iff they are isomorphic**, by an
isomorphism that carries the root of the first to the root of the second. -/
theorem ofMap_eq_ofMap_iff (hM : M.IsConnectedAt a) (hN : N.IsConnectedAt b) :
    ofMap M a hM = ofMap N b hN ↔ ∃ e : D ≃ E, M.transport e = N ∧ a.map e = b := by
  rcases a with _ | r <;> rcases b with _ | s
  · have := isConnectedAt_none_iff.1 hM
    have := isConnectedAt_none_iff.1 hN
    simpa using ⟨equivOfIsEmpty D E, CombinatorialMap.ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)⟩
  · obtain ⟨n, c, hc⟩ := exists_ofMap_some_eq_ofClass hN
    simp [hc]
  · obtain ⟨n, c, hc⟩ := exists_ofMap_some_eq_ofClass hM
    simp [hc]
  · obtain ⟨n, c, hc⟩ := exists_ofMap_some_eq_ofClass hN
    obtain ⟨f, hf, hfs⟩ := (ofMap_some_eq_ofClass_iff hN).1 hc
    rw [hc, ofMap_some_eq_ofClass_iff]
    simp only [Option.map_some, Option.some_inj]
    constructor
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨e.symm.trans f, by simpa [← trans_assoc] using hf, by simpa using hfs⟩
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨f.trans e.symm, by rw [← transport_transport, hf]; simp, by simp [hfs]⟩

/-! ### The chosen map of a rooted map -/

private theorem exists_ofMap_eq_of_edgeCount_eq {b : RootedMap} {n : ℕ} (hb : b.edgeCount = n) :
    ∃ (M : CombinatorialMap (Fin (2 * n))) (a : Option (Fin (2 * n))) (h : M.IsConnectedAt a),
      ofMap M a h = b := by
  rcases b with _ | @⟨k, c⟩
  · obtain rfl : 0 = n := by simpa using hb
    exact ⟨⟨1, 1, fun d ↦ d.elim0, fun d ↦ d.elim0⟩, none, by simp, rfl⟩
  · obtain rfl : k + 1 = n := by simpa using hb
    exact ⟨c.rep, some (rootDart k), isConnectedAt_some_iff.2 c.isConnected_rep,
      (ofMap_some_eq_ofClass_iff _).2 ⟨Equiv.refl _, by simp, rfl⟩⟩

/-- A chosen map that represents a finite rooted map. Its root is `TauCeti.RootedMap.root`. -/
noncomputable def toMap (b : RootedMap) : CombinatorialMap (Fin (2 * b.edgeCount)) :=
  (exists_ofMap_eq_of_edgeCount_eq (b := b) rfl).choose

/-- The root of the chosen map `b.toMap`. It is `none` for the vertex map. -/
noncomputable def root (b : RootedMap) : Option (Fin (2 * b.edgeCount)) :=
  (exists_ofMap_eq_of_edgeCount_eq (b := b) rfl).choose_spec.choose

/-- The chosen map is connected with its root, or it has no dart and no root. -/
theorem isConnectedAt_toMap (b : RootedMap) : b.toMap.IsConnectedAt b.root :=
  (exists_ofMap_eq_of_edgeCount_eq (b := b) rfl).choose_spec.choose_spec.choose

/-- The chosen map of `b` with its root gives `b`. -/
@[simp]
theorem ofMap_toMap (b : RootedMap) : ofMap b.toMap b.root b.isConnectedAt_toMap = b :=
  (exists_ofMap_eq_of_edgeCount_eq (b := b) rfl).choose_spec.choose_spec.choose_spec

/-- The chosen map has no root iff the rooted map is the vertex map. -/
@[simp]
theorem root_eq_none_iff {b : RootedMap} : b.root = none ↔ b = vertexMap := by
  constructor
  · intro h
    have := isConnectedAt_none_iff.1 (h ▸ b.isConnectedAt_toMap)
    simpa [← edgeCount_eq_zero_iff] using b.toMap.two_mul_edgeCount
  · rintro rfl
    exact Option.eq_none_iff_forall_not_mem.2 fun d ↦ absurd d.isLt (by simp)

/-- Every finite rooted map is the rooted map of a map with a root. -/
theorem exists_ofMap_eq (b : RootedMap) :
    ∃ (n : ℕ) (M : CombinatorialMap (Fin (2 * n))) (a : Option (Fin (2 * n)))
      (h : M.IsConnectedAt a), ofMap M a h = b :=
  ⟨_, _, _, _, b.ofMap_toMap⟩

/-! ### Invariants -/

/-- The rooted map has the edges of the map. -/
@[simp]
theorem edgeCount_ofMap (h : M.IsConnectedAt a) : (ofMap M a h).edgeCount = M.edgeCount := by
  rcases a with _ | r
  · have := isConnectedAt_none_iff.1 h
    have := M.two_mul_edgeCount
    simp_all
  · obtain ⟨n, c, hc⟩ := exists_ofMap_some_eq_ofClass h
    obtain ⟨e, rfl, -⟩ := (ofMap_some_eq_ofClass_iff h).1 hc
    rw [hc, edgeCount_ofClass, edgeCount_transport, edgeCount_fin]

/-- The degree of the root face, which is `0` if there is no root. -/
@[simp]
theorem rootFaceDegree_ofMap (h : M.IsConnectedAt a) :
    (ofMap M a h).rootFaceDegree = a.elim 0 M.faceDegree := by
  rcases a with _ | r
  · simp
  · obtain ⟨n, c, hc⟩ := exists_ofMap_some_eq_ofClass h
    obtain ⟨e, rfl, rfl⟩ := (ofMap_some_eq_ofClass_iff h).1 hc
    rw [hc, rootFaceDegree_ofClass, ← RootedClass.faceDegree_out, ← RootedClassOf.rep_def]
    simp

/-- The rooted map is planar iff the map is planar. If there is no root, then it is the vertex map,
which is planar. -/
@[simp]
theorem isPlanar_ofMap_iff (h : M.IsConnectedAt a) :
    (ofMap M a h).IsPlanar ↔ ∀ r ∈ a, M.IsPlanar := by
  rcases a with _ | r
  · simp
  · obtain ⟨n, c, hc⟩ := exists_ofMap_some_eq_ofClass h
    obtain ⟨e, rfl, -⟩ := (ofMap_some_eq_ofClass_iff h).1 hc
    simp [hc]

/-- The rooted map has the vertices of the map. If there is no root, then the map has no dart, and
the rooted map has one vertex. -/
@[simp]
theorem vertexCount_ofMap (h : M.IsConnectedAt a) :
    (ofMap M a h).vertexCount = M.vertexCount + if a.isNone then 1 else 0 := by
  rcases a with _ | r
  · have := isConnectedAt_none_iff.1 h
    simp [vertexCount_def, orbitCount_def]
  · obtain ⟨n, c, hc⟩ := exists_ofMap_some_eq_ofClass h
    obtain ⟨e, rfl, -⟩ := (ofMap_some_eq_ofClass_iff h).1 hc
    simp [hc]

/-- A finite rooted map with `n + 1` edges is the rooted map of a map on `Fin (2 * n) ⊕ Bool` whose
root edge consists of the root `inr true` and of `inr false`. -/
theorem exists_ofMap_inr_true_eq {b : RootedMap} {n : ℕ} (hb : b.edgeCount = n + 1) :
    ∃ (X : CombinatorialMap (Fin (2 * n) ⊕ Bool)) (h : X.IsConnectedAt (some (inr true))),
      X.α (inr true) = inr false ∧ ofMap X _ h = b := by
  obtain ⟨m, M, a, h, rfl⟩ := b.exists_ofMap_eq
  obtain rfl : m = n + 1 := by simpa using hb
  rcases a with _ | r
  · simp at hb
  let x (i : Bool) : Fin (2 * (n + 1)) := if i then r else M.α r
  have hx : Injective x := by
    rintro (_ | _) (_ | _) <;> simp [x, M.α_free, (M.α_free _).symm]
  let e₀ : Fin (2 * (n + 1)) ≃ Fin (2 * n) ⊕ Bool :=
    Fintype.equivOfCardEq (by simp [mul_add])
  obtain ⟨f, hf⟩ := Perm.exists_extending_pair (e₀ ∘ x) inr (e₀.injective.comp hx) inr_injective
  let e := e₀.trans f
  have he (i : Bool) : e (x i) = inr i := hf i
  have hr : e r = inr true := by simpa [x] using he true
  have hs : e (M.α r) = inr false := by simpa [x] using he false
  have hX : (M.transport e).IsConnectedAt (some (inr true)) := by simpa using h
  refine ⟨M.transport e, hX, ?_, ?_⟩
  · simp [← hr, hs]
  · rw [ofMap_eq_ofMap_iff]
    exact ⟨e.symm, by simp, by simp [← hr]⟩

end RootedMap

end TauCeti
