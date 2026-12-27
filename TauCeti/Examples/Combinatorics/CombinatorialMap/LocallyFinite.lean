/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.LocallyFinite
public import TauCeti.Combinatorics.CombinatorialMap.SimpleBoundary
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps
import Mathlib.Logic.Equiv.Bool
import TauCeti.Examples.Combinatorics.CombinatorialMap.Bipartite

/-!
# Examples of locally finite maps

* The loop has two faces of degree `1`, both simple. No dart lies in the ball of radius `0`, and
  both darts lie in the ball of radius `1`.
* The bi-infinite path `TauCeti.Examples.LocallyFiniteMap.line`, the line `ℤ` drawn as a map. It has
  two faces, one on each side, both infinite. By convention their degree is `0`, so they are not
  simple faces of any degree, although each of them visits every vertex exactly once.

## References

* N. Curien, *Peeling random planar maps*, École d'Été de Probabilités de Saint-Flour XLIX (2019),
  Lecture Notes in Math. 2335, Springer, 2023, §2.1.2, p. 33 (the line `ℤ` has two infinite faces).
-/

public section

namespace TauCeti.Examples.LocallyFiniteMap

open Equiv Function TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

/-! ### The loop -/

-- The two darts start at the same vertex and lie in different faces, both simple of degree `1`.
example : loop.vertexOf 0 = loop.vertexOf 1 ∧ loop.faceOf 0 ≠ loop.faceOf 1 := by
  rw [Ne, vertexOf_eq_vertexOf_iff, faceOf_eq_faceOf_iff, facePerm_def, loop_σ, loop_α]
  decide

example (d : Fin 2) : loop.IsSimpleFace d 1 :=
  isSimpleFace_one_iff.2 (BipartiteMap.faceDegree_loop d)

example : loop.ballDarts 0 0 = ∅ := ballDarts_zero 0

example : loop.ballDarts 0 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun d ↦ mem_ballDarts_iff_rootDist_lt.2 (Or.inl ?_)
  rw [Nat.cast_one, Order.lt_one_iff, rootDist_eq_zero_iff, vertexOf_eq_vertexOf_iff, loop_σ]
  revert d
  decide

/-! ### The bi-infinite path -/

/-- The bi-infinite path: the vertices are the integers, the dart `(n, true)` goes from `n` to
`n + 1` and the dart `(n, false)` goes from `n` to `n - 1`. The rotation exchanges the two darts at
a vertex. -/
def line : LocallyFiniteMap (ℤ × Bool) where
  σ := (Equiv.refl ℤ).prodCongr boolNot
  α := Involutive.toPerm (fun x ↦ (cond x.2 (x.1 + 1) (x.1 - 1), !x.2))
    (by rintro ⟨n, _ | _⟩ <;> simp)
  α_involutive := by rintro ⟨n, _ | _⟩ <;> simp
  α_free := by rintro ⟨n, _ | _⟩ <;> simp
  σ_periodic d := mk_mem_periodicPts two_pos <| by
    have h : Involutive ((Equiv.refl ℤ).prodCongr boolNot) := by rintro ⟨n, _ | _⟩ <;> simp
    exact congrFun (h.iterate_even even_two) d

/-- The rotation of the line exchanges the two darts at a vertex. -/
@[simp]
theorem line_σ_apply (n : ℤ) (b : Bool) : line.σ (n, b) = (n, !b) := by
  simp [line]

/-- The opposite of the dart from `n` to `n + 1` is the dart from `n + 1` to `n`. -/
@[simp]
theorem line_α_true (n : ℤ) : line.α (n, true) = (n + 1, false) := (rfl)

/-- The opposite of the dart from `n` to `n - 1` is the dart from `n - 1` to `n`. -/
@[simp]
theorem line_α_false (n : ℤ) : line.α (n, false) = (n - 1, true) := (rfl)

/-- For every integer `k`, the `k`-th power of the face permutation adds `k` to the vertex of a
rightward dart and subtracts `k` from the vertex of a leftward dart. -/
theorem line_facePerm_zpow_apply (k n : ℤ) (b : Bool) :
    (line.facePerm ^ k) (n, b) = (cond b (n + k) (n - k), b) := by
  induction k with
  | zero => cases b <;> simp
  | succ k ih =>
    rw [add_comm, zpow_one_add, Perm.mul_apply, ih]
    cases b <;> simp <;> ring
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, ih, Perm.inv_eq_iff_eq]
    cases b <;> simp <;> ring

/-- Two darts of the line start at the same vertex iff they have the same first component. -/
theorem vertexOf_line_eq_iff {x y : ℤ × Bool} :
    line.vertexOf x = line.vertexOf y ↔ x.1 = y.1 := by
  have hσ : Involutive line.σ := fun ⟨n, b⟩ ↦ by simp
  obtain ⟨n, b⟩ := x
  obtain ⟨m, c⟩ := y
  rw [vertexOf_eq_vertexOf_iff, hσ.sameCycle_iff, line_σ_apply]
  cases b <;> cases c <;> simp

/-- Two darts of the line lie in the same face iff they have the same direction. -/
theorem faceOf_line_eq_iff {x y : ℤ × Bool} : line.faceOf x = line.faceOf y ↔ x.2 = y.2 := by
  obtain ⟨n, b⟩ := x
  obtain ⟨m, c⟩ := y
  rw [faceOf_eq_faceOf_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [line_facePerm_zpow_apply] at hk
    exact (Prod.mk.inj hk).2
  · rintro rfl
    exact ⟨cond b (m - n) (n - m), by rw [line_facePerm_zpow_apply]; cases b <;> simp⟩

/-- The line has two faces, that of the rightward darts and that of the leftward darts. -/
theorem faceCount_line : line.faceCount = 2 := by
  have h : Bijective fun b : Bool ↦ line.faceOf (0, b) := by
    refine ⟨fun b c h ↦ faceOf_line_eq_iff.1 h, fun f ↦ ?_⟩
    obtain ⟨⟨n, b⟩, rfl⟩ := line.faceOf_surjective f
    exact ⟨b, faceOf_line_eq_iff.2 rfl⟩
  rw [← line.natCard_face, ← Nat.card_eq_of_bijective _ h, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- Both faces of the line are infinite: their degree is `0` by convention. -/
theorem faceDegree_line (d : ℤ × Bool) : line.faceDegree d = 0 := by
  obtain ⟨n, b⟩ := d
  rw [faceDegree_def, minimalPeriod_eq_zero_iff_notMem_periodicPts]
  rintro ⟨k, hk, hkd⟩
  have h := line_facePerm_zpow_apply k n b
  rw [zpow_natCast, Perm.coe_pow, hkd.eq] at h
  cases b <;> simp at h <;> omega

-- No face of the line is simple in the sense of `IsSimpleFace`, although the darts of each face
-- start at distinct vertices.
example (d : ℤ × Bool) (p : ℕ) :
    ¬ line.IsSimpleFace d p ∧ line.HasSimpleBoundary (line.faceOf d) := by
  refine ⟨fun h ↦ h.pos.ne (by rw [← h.faceDegree_eq, faceDegree_line]), ?_⟩
  rw [hasSimpleBoundary_iff]
  exact fun x y hx hy hxy ↦
    Prod.ext (vertexOf_line_eq_iff.1 hxy) (faceOf_line_eq_iff.1 (hx.trans hy.symm))

end TauCeti.Examples.LocallyFiniteMap
