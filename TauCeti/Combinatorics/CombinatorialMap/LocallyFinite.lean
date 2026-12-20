/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.GroupTheory.Perm.FirstReturn
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Locally finite combinatorial maps and submaps

A combinatorial map on an arbitrary (possibly infinite) dart type `D` consists of a vertex rotation
`σ : Equiv.Perm D` whose cycles are all finite, together with a fixed-point-free edge involution
`α : Equiv.Perm D`. Faces are the cycles of the face permutation `φ = σ * α` and may be
infinite, in which case `faceDegree` takes the junk value `0` of `Function.minimalPeriod`.

This module provides the basic theory of combinatorial maps on possibly infinite dart sets with
finite vertex degrees—induced submaps and finite balls—used for local limits of planar maps:

* `TauCeti.LocallyFiniteMap`: maps on an arbitrary dart type with finite vertex cycles.
* `TauCeti.LocallyFiniteMap.submap` and `TauCeti.LocallyFiniteMap.IsSubmapOn`: the induced submap
  on an `α`-invariant set of darts, and its uniqueness up to isomorphism fixing the dart set.
* `TauCeti.LocallyFiniteMap.ballDarts` and `TauCeti.LocallyFiniteMap.finite_ballDarts`: the darts
  of edges with an endpoint at graph distance `< r` from a root dart, shown to be finite,
  `α`-invariant, monotone in `r`, and exhausting the darts at finite distance from the root.

## References

* N. Curien, *Peeling Random Planar Maps*, Lecture Notes in Mathematics 2335, Springer, 2023,
  §2.1.2.
-/

open Equiv Function

noncomputable section

public section

namespace TauCeti

universe u v w

/-! ### Locally finite combinatorial maps -/

/-- A combinatorial map on an arbitrary dart type `D`: a vertex rotation `σ`, a fixed-point-free
edge involution `α`, and finite vertex cycles (`σ_periodic`). Faces are the cycles of
`φ = σ * α` and may be infinite. -/
@[ext]
structure LocallyFiniteMap (D : Type u) where
  /-- The rotation around vertices. -/
  σ : Perm D
  /-- The edge involution. -/
  α : Perm D
  /-- `α` is an involution. -/
  α_involutive : Involutive α
  /-- `α` has no fixed point. -/
  α_free : ∀ d, α d ≠ d
  /-- Every vertex has finitely many darts. -/
  σ_periodic : ∀ d, ∃ k : ℕ, 0 < k ∧ (σ ^ k) d = d

namespace LocallyFiniteMap

variable {D : Type u} (M : LocallyFiniteMap D)

@[simp]
theorem α_α (d : D) : M.α (M.α d) = d := M.α_involutive d

/-- The face permutation `φ = σ * α` (with the face of a dart `d` on its left). -/
def facePerm : Perm D := M.σ * M.α

theorem facePerm_def : M.facePerm = M.σ * M.α := by rfl

@[simp]
theorem facePerm_apply (d : D) : M.facePerm d = M.σ (M.α d) := by rfl

/-- The vertices of `M`, defined as the cycles of `σ`. -/
abbrev Vertex : Type u := Quotient (Perm.SameCycle.setoid M.σ)

/-- The vertex at which the dart `d` starts. -/
def vertexOf (d : D) : M.Vertex := Quotient.mk _ d

theorem vertexOf_surjective : Surjective M.vertexOf := Quotient.mk_surjective

@[simp]
theorem mk_eq_vertexOf (d : D) : (Quotient.mk _ d : M.Vertex) = M.vertexOf d := by rfl

theorem vertexOf_eq_iff {d₁ d₂ : D} :
    M.vertexOf d₁ = M.vertexOf d₂ ↔ M.σ.SameCycle d₁ d₂ :=
  Quotient.eq

@[simp]
theorem vertexOf_σ (d : D) : M.vertexOf (M.σ d) = M.vertexOf d :=
  M.vertexOf_eq_iff.mpr ⟨-1, by simp⟩

/-- The degree of the face of `d`, taking the junk value `0` when the face is infinite. -/
def faceDegree (d : D) : ℕ := minimalPeriod M.facePerm d

theorem faceDegree_def (d : D) : M.faceDegree d = minimalPeriod M.facePerm d := by rfl

/-- The underlying simple graph on vertices (forgetting loops and multiple edges). -/
def graph : SimpleGraph M.Vertex :=
  SimpleGraph.fromRel fun x y ↦ ∃ d, M.vertexOf d = x ∧ M.vertexOf (M.α d) = y

theorem graph_adj {x y : M.Vertex} :
    M.graph.Adj x y ↔ x ≠ y ∧ ∃ d, M.vertexOf d = x ∧ M.vertexOf (M.α d) = y := by
  simp only [graph, SimpleGraph.fromRel_adj]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, Or.inl h⟩⟩
  rcases h with ⟨d, hdx, hdy⟩ | ⟨d, hdy, hdx⟩
  · exact ⟨d, hdx, hdy⟩
  · exact ⟨M.α d, hdx, by simpa using hdy⟩

/-- A locally finite map is connected if its underlying vertex graph is connected. -/
def IsConnected : Prop := M.graph.Connected

theorem isConnected_iff : M.IsConnected ↔ M.graph.Connected := Iff.rfl

/-- The extended graph distance from the vertex of `ρ` to the vertex of `d` (`⊤` when
unreachable). -/
def rootDist (ρ d : D) : ℕ∞ := M.graph.edist (M.vertexOf ρ) (M.vertexOf d)

theorem rootDist_def (ρ d : D) :
    M.rootDist ρ d = M.graph.edist (M.vertexOf ρ) (M.vertexOf d) := by
  rfl

@[simp]
theorem rootDist_self (ρ : D) : M.rootDist ρ ρ = 0 :=
  M.graph.edist_self

theorem rootDist_symm (ρ d : D) : M.rootDist ρ d = M.rootDist d ρ :=
  M.graph.edist_comm

theorem edist_vertexOf_α_le_one (d : D) :
    M.graph.edist (M.vertexOf d) (M.vertexOf (M.α d)) ≤ 1 :=
  SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
    (or_iff_not_imp_right.mpr fun h ↦ M.graph_adj.mpr ⟨h, d, rfl, rfl⟩)

theorem rootDist_α_le (ρ d : D) : M.rootDist ρ (M.α d) ≤ M.rootDist ρ d + 1 :=
  (M.graph.edist_triangle (u := M.vertexOf ρ) (v := M.vertexOf d)
    (w := M.vertexOf (M.α d))).trans (add_le_add_right (M.edist_vertexOf_α_le_one d) _)

/-- The distance from the vertices of the face of `ρ` to the vertex of `d`. The face is read via
`SameCycle` (integer iterates), so an infinite face counts in both directions. -/
def boundaryDist (ρ d : D) : ℕ∞ :=
  ⨅ (x : D) (_ : M.facePerm.SameCycle ρ x), M.rootDist x d

theorem boundaryDist_def (ρ d : D) :
    M.boundaryDist ρ d = ⨅ (x : D) (_ : M.facePerm.SameCycle ρ x), M.rootDist x d := by
  rfl

theorem boundaryDist_le {ρ x d : D} (h : M.facePerm.SameCycle ρ x) :
    M.boundaryDist ρ d ≤ M.rootDist x d :=
  iInf₂_le x h

theorem le_boundaryDist_iff {ρ d : D} {n : ℕ∞} :
    n ≤ M.boundaryDist ρ d ↔ ∀ x, M.facePerm.SameCycle ρ x → n ≤ M.rootDist x d := by
  simp [boundaryDist]

theorem boundaryDist_le_rootDist (ρ d : D) : M.boundaryDist ρ d ≤ M.rootDist ρ d :=
  M.boundaryDist_le (Perm.SameCycle.refl _ _)

theorem boundaryDist_eq_zero_of_sameCycle {ρ d : D} (h : M.facePerm.SameCycle ρ d) :
    M.boundaryDist ρ d = 0 :=
  le_antisymm ((M.boundaryDist_le h).trans (by simp)) zero_le

/-- The darts of the ball of radius `r` around `ρ`: both darts of every edge with an endpoint at
distance `< r` from the vertex of `ρ`. -/
def ballDarts (ρ : D) (r : ℕ) : Set D :=
  {d | M.rootDist ρ d < r ∨ M.rootDist ρ (M.α d) < r}

@[simp]
theorem mem_ballDarts_iff {ρ d : D} {r : ℕ} :
    d ∈ M.ballDarts ρ r ↔ M.rootDist ρ d < r ∨ M.rootDist ρ (M.α d) < r :=
  Iff.rfl

/-- The face of `d` is simple of degree `p`: finite of degree `p ≥ 1` with `p` distinct
vertices. -/
def IsSimpleFace (d : D) (p : ℕ) : Prop :=
  0 < p ∧ M.faceDegree d = p ∧ ∀ i j : ℕ, i < p → j < p →
    M.vertexOf ((M.facePerm ^ i) d) = M.vertexOf ((M.facePerm ^ j) d) → i = j

theorem isSimpleFace_iff {d : D} {p : ℕ} :
    M.IsSimpleFace d p ↔ 0 < p ∧ M.faceDegree d = p ∧ ∀ i j : ℕ, i < p → j < p →
      M.vertexOf ((M.facePerm ^ i) d) = M.vertexOf ((M.facePerm ^ j) d) → i = j :=
  Iff.rfl

/-- `e` presents `N` as the submap of `M` on the dart set `S`: `e` is a bijection onto `S`,
commutes with `α`, and carries the rotation of `N` to the first return of `σ` to `S`. -/
def IsSubmapOn (S : Set D) {E : Type v} (N : LocallyFiniteMap E) (e : E → D) : Prop :=
  Injective e ∧ Set.range e = S ∧
    ∀ x, e (N.α x) = M.α (e x) ∧ e (N.σ x) = M.σ.firstReturn S (e x)

theorem isSubmapOn_iff {S : Set D} {E : Type v} {N : LocallyFiniteMap E} {e : E → D} :
    M.IsSubmapOn S N e ↔ Injective e ∧ Set.range e = S ∧
      ∀ x, e (N.α x) = M.α (e x) ∧ e (N.σ x) = M.σ.firstReturn S (e x) :=
  Iff.rfl

/-! ### Induced submaps -/

/-- The induced locally finite submap on an `α`-invariant set of darts `S`, with vertex rotation
given by the first return of `M.σ` to `S`. -/
def submap (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) : LocallyFiniteMap S where
  σ := M.σ.firstReturnPerm S (fun d _ ↦ M.σ_periodic d)
  α :=
    { toFun := fun x ↦ ⟨M.α x.val, hS x.val x.property⟩
      invFun := fun x ↦ ⟨M.α x.val, hS x.val x.property⟩
      left_inv := fun x ↦ Subtype.ext (M.α_α x.val)
      right_inv := fun x ↦ Subtype.ext (M.α_α x.val) }
  α_involutive := fun x ↦ Subtype.ext (M.α_α x.val)
  α_free := fun x h ↦ M.α_free x.val (congrArg Subtype.val h)
  σ_periodic := M.σ.firstReturnPerm_periodic S (fun d _ ↦ M.σ_periodic d)

@[simp]
theorem submap_σ_apply (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) (x : S) :
    ((M.submap S hS).σ x : D) = M.σ.firstReturn S x :=
  M.σ.coe_firstReturnPerm_apply S (fun d _ ↦ M.σ_periodic d) x

@[simp]
theorem submap_α_apply (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) (x : S) :
    ((M.submap S hS).α x : D) = M.α x := by
  rfl

/-- The canonical inclusion `Subtype.val` presents `M.submap S hS` as the submap of `M` on `S`. -/
theorem isSubmapOn_submap (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) :
    M.IsSubmapOn S (M.submap S hS) Subtype.val :=
  ⟨Subtype.val_injective, Subtype.range_val, fun x ↦ ⟨rfl, M.submap_σ_apply S hS x⟩⟩

/-- Every `α`-invariant set of darts carries a locally finite submap presented by `IsSubmapOn`. -/
theorem exists_isSubmapOn (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) :
    ∃ N : LocallyFiniteMap S, M.IsSubmapOn S N Subtype.val :=
  ⟨M.submap S hS, M.isSubmapOn_submap S hS⟩

/-- Two presentations of the submap of `M` on `S` are uniquely isomorphic over `S`. -/
theorem IsSubmapOn.existsUnique_equiv {M : LocallyFiniteMap D} {S : Set D}
    {E₁ : Type v} {E₂ : Type w} {N₁ : LocallyFiniteMap E₁} {N₂ : LocallyFiniteMap E₂}
    {e₁ : E₁ → D} {e₂ : E₂ → D}
    (h₁ : M.IsSubmapOn S N₁ e₁) (h₂ : M.IsSubmapOn S N₂ e₂) :
    ∃! φ : E₁ ≃ E₂, (∀ x, e₂ (φ x) = e₁ x) ∧
      ∀ x, φ (N₁.σ x) = N₂.σ (φ x) ∧ φ (N₁.α x) = N₂.α (φ x) := by
  let φ : E₁ ≃ E₂ := (Equiv.ofInjective e₁ h₁.1).trans
    ((Equiv.subtypeEquivRight fun x ↦ by rw [h₁.2.1, h₂.2.1]).trans
      (Equiv.ofInjective e₂ h₂.1).symm)
  have hφe : ∀ x, e₂ (φ x) = e₁ x := fun x ↦ by
    simp [φ, Equiv.apply_ofInjective_symm]
  refine ⟨φ, ⟨hφe, fun x ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · apply h₂.1
    rw [hφe, (h₁.2.2 x).2, (h₂.2.2 (φ x)).2, hφe]
  · apply h₂.1
    rw [hφe, (h₁.2.2 x).1, (h₂.2.2 (φ x)).1, hφe]
  · intro ψ ⟨hψe, _⟩
    ext x
    exact h₂.1 ((hψe x).trans (hφe x).symm)

/-! ### Properties and finiteness of balls -/

@[simp]
theorem ballDarts_zero (ρ : D) : M.ballDarts ρ 0 = ∅ := by
  ext d
  simp

/-- The root dart lies in every ball of positive radius. -/
theorem mem_ballDarts_self (ρ : D) {r : ℕ} (hr : 1 ≤ r) : ρ ∈ M.ballDarts ρ r := by
  left
  rw [rootDist_self]
  exact_mod_cast hr

/-- Balls are monotone in the radius. -/
theorem ballDarts_mono (ρ : D) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    M.ballDarts ρ r₁ ⊆ M.ballDarts ρ r₂ := by
  intro d hd
  have h' : (r₁ : ℕ∞) ≤ (r₂ : ℕ∞) := Nat.cast_le.mpr h
  rcases hd with hd | hd
  · exact Or.inl (lt_of_lt_of_le hd h')
  · exact Or.inr (lt_of_lt_of_le hd h')

/-- Balls are closed under `α`. -/
theorem α_mem_ballDarts_iff {ρ d : D} {r : ℕ} :
    M.α d ∈ M.ballDarts ρ r ↔ d ∈ M.ballDarts ρ r := by
  simp [or_comm]

/-- The union of all balls around `ρ` is the set of darts at finite graph distance from `ρ`. -/
theorem iUnion_ballDarts (ρ : D) :
    (⋃ r : ℕ, M.ballDarts ρ r) = {d | M.rootDist ρ d ≠ ⊤} := by
  ext d
  simp only [Set.mem_iUnion, mem_ballDarts_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hd | hd⟩
    · exact ne_top_of_lt hd
    · have hle : M.rootDist ρ d ≤ M.rootDist ρ (M.α d) + 1 := by
        simpa using M.rootDist_α_le ρ (M.α d)
      exact ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨ne_top_of_lt hd, ENat.one_ne_top⟩) hle
  · intro hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    exact ⟨n + 1, Or.inl (by rw [← hn]; exact_mod_cast Nat.lt_succ_self n)⟩

/-- Every vertex has finitely many incident darts. -/
theorem finite_vertexOf_preimage (v : M.Vertex) : {d | M.vertexOf d = v}.Finite := by
  induction v using Quotient.inductionOn with
  | h d₀ =>
    obtain ⟨k, hk, hfk⟩ := M.σ_periodic d₀
    exact (M.σ.finite_sameCycle_of_pow_eq hk hfk).subset
      fun _ hd ↦ (M.vertexOf_eq_iff.mp hd).symm

/-- Every vertex has finitely many neighbors in the underlying simple graph. -/
theorem finite_neighborSet_graph (v : M.Vertex) : (M.graph.neighborSet v).Finite := by
  have hsub : M.graph.neighborSet v ⊆
      (fun d ↦ M.vertexOf (M.α d)) '' {d | M.vertexOf d = v} := by
    intro w hw
    obtain ⟨_, d, hdv, hdw⟩ := M.graph_adj.mp hw
    exact ⟨d, hdv, hdw⟩
  exact ((M.finite_vertexOf_preimage v).image _).subset hsub

/-- Every ball `M.ballDarts ρ r` is finite. -/
theorem finite_ballDarts (ρ : D) (r : ℕ) : (M.ballDarts ρ r).Finite := by
  have hhalf : (M.vertexOf ⁻¹' M.graph.ball (M.vertexOf ρ) r).Finite := by
    have heq : M.vertexOf ⁻¹' M.graph.ball (M.vertexOf ρ) r =
        ⋃ w ∈ M.graph.ball (M.vertexOf ρ) r, {d | M.vertexOf d = w} := by
      ext d
      simp
    rw [heq]
    exact (M.graph.finite_ball M.finite_neighborSet_graph (M.vertexOf ρ) r).biUnion
      fun w _ ↦ M.finite_vertexOf_preimage w
  have hball : M.ballDarts ρ r =
      (M.vertexOf ⁻¹' M.graph.ball (M.vertexOf ρ) r) ∪
        M.α '' (M.vertexOf ⁻¹' M.graph.ball (M.vertexOf ρ) r) := by
    ext d
    simp only [mem_ballDarts_iff, Set.mem_union, Set.mem_preimage, SimpleGraph.mem_ball,
      SimpleGraph.edist_comm, Set.mem_image, rootDist]
    constructor
    · rintro (hd | hd)
      · exact Or.inl hd
      · exact Or.inr ⟨M.α d, hd, M.α_α d⟩
    · rintro (hd | ⟨d', hd', rfl⟩)
      · exact Or.inl hd
      · exact Or.inr (by simpa using hd')
  rw [hball]
  exact hhalf.union (hhalf.image M.α)

/-! ### Examples of simple and infinite faces -/

/-- The single-edge loop map on two darts (`σ = α = swap 0 1`), with one vertex and two simple
faces of degree `1`. -/
def loopMap : LocallyFiniteMap (Fin 2) where
  σ := swap 0 1
  α := swap 0 1
  α_involutive := fun d ↦ swap_apply_self 0 1 d
  α_free := by decide
  σ_periodic d := ⟨2, by decide, by rw [pow_two, Perm.mul_apply, swap_apply_self]⟩

/-- The face of dart `0` in `loopMap` is simple of degree `1`. -/
theorem isSimpleFace_loopMap : loopMap.IsSimpleFace 0 1 := by
  have hφ : loopMap.facePerm = 1 := by
    ext d
    simp [facePerm, loopMap]
  refine ⟨by decide, ?_, fun i j hi hj _ ↦ by omega⟩
  rw [faceDegree_def, hφ]
  exact minimalPeriod_id

/-- The bi-infinite line map on `ℤ` with darts `ℤ × Bool`: each vertex `k` has a rightward dart
`(k, true)` and a leftward dart `(k, false)` swapped by `σ`, and `α` pairs `(k, true)` with
`(k + 1, false)`. Its face permutation shifts `(k, true) ↦ (k + 1, true)` and
`(k, false) ↦ (k - 1, false)`, giving two infinite faces. -/
def lineMap : LocallyFiniteMap (ℤ × Bool) where
  σ :=
    { toFun := fun p ↦ (p.1, !p.2)
      invFun := fun p ↦ (p.1, !p.2)
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl }
  α :=
    { toFun := fun p ↦ if p.2 then (p.1 + 1, false) else (p.1 - 1, true)
      invFun := fun p ↦ if p.2 then (p.1 + 1, false) else (p.1 - 1, true)
      left_inv := fun ⟨k, b⟩ ↦ by cases b <;> simp
      right_inv := fun ⟨k, b⟩ ↦ by cases b <;> simp }
  α_involutive := fun ⟨k, b⟩ ↦ by cases b <;> simp
  α_free := fun ⟨k, b⟩ ↦ by cases b <;> simp
  σ_periodic d := ⟨2, by decide, by
    rw [pow_two, Perm.mul_apply]
    rcases d with ⟨k, b⟩
    cases b <;> simp [Equiv.coe_fn_mk]⟩

/-- No face of `lineMap` is simple (no positive power of `facePerm` fixes any dart). -/
theorem not_isSimpleFace_lineMap (d : ℤ × Bool) (p : ℕ) : ¬ lineMap.IsSimpleFace d p := by
  have hpow : ∀ k : ℕ, (lineMap.facePerm ^ k) d =
      (if d.2 then d.1 + k else d.1 - k, d.2) := by
    intro k
    induction k with
    | zero => rcases d with ⟨n, b⟩; cases b <;> simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      rcases d with ⟨n, b⟩
      cases b <;> simp only [facePerm_apply, lineMap, Equiv.coe_fn_mk, Bool.false_eq_true,
        ↓reduceIte, Bool.not_true, Bool.not_false, Prod.mk.injEq, and_true] <;> omega
  rintro ⟨hp, hdp, _⟩
  have hfix : (lineMap.facePerm ^ p) d = d := by
    rw [← hdp, faceDegree_def, Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  rw [hpow] at hfix
  rcases d with ⟨n, b⟩
  cases b <;> simp at hfix <;> omega

/-- The two face orbits `(0, true)` and `(0, false)` of `lineMap` are distinct. -/
theorem not_sameCycle_lineMap_facePerm :
    ¬ lineMap.facePerm.SameCycle (0, true) (0, false) := by
  have hdir : ∀ (z : ℤ) (p : ℤ × Bool), ((lineMap.facePerm ^ z) p).2 = p.2 := by
    have h1 : ∀ p : ℤ × Bool, (lineMap.facePerm p).2 = p.2 := fun ⟨k, b⟩ ↦ by
      cases b <;> simp [facePerm_apply, lineMap]
    have hinv : ∀ p : ℤ × Bool, (lineMap.facePerm⁻¹ p).2 = p.2 := fun p ↦ by
      simpa using (h1 (lineMap.facePerm⁻¹ p)).symm
    intro z
    induction z using Int.induction_on with
    | zero => intro p; rfl
    | succ n ih => intro p; rw [zpow_add_one, Perm.mul_apply, ih, h1]
    | pred n ih => intro p; rw [zpow_sub_one, Perm.mul_apply, ih, hinv]
  rintro ⟨z, hz⟩
  have := congrArg Prod.snd hz
  rw [hdir z] at this
  exact Bool.noConfusion this

end LocallyFiniteMap

end TauCeti
