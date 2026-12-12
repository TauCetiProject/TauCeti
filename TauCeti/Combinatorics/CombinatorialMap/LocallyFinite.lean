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
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Locally finite combinatorial maps and submaps

A combinatorial map on an arbitrary (possibly infinite) dart type `D` consists of a vertex rotation
`σ : Equiv.Perm D` whose cycles are all finite, together with a fixed-point-free edge involution
`α : Equiv.Perm D`. Faces are the cycles of the face permutation `φ = σ * α` and may be
infinite, in which case `faceDegree` takes the junk value `0` of `Function.minimalPeriod`.

This module develops the Layer 1.1 foundations of locally finite maps for the
`UniformInfinitePlanarTriangulation` roadmap:

* `TauCeti.LocallyFiniteMap`: maps on an arbitrary dart type with finite vertex cycles.
* `TauCeti.firstReturn` and `TauCeti.firstReturnPerm`: the first-return map of a permutation to a
  subset `S`, which restricts to a permutation of `S` with finite cycles whenever every point of
  `S` has a finite orbit.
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

/-! ### First return of a permutation -/

/-- The first return of a permutation `f` to a set `S`: `(f ^ (k + 1)) d` for the least `k` with
`(f ^ (k + 1)) d ∈ S`, or `d` itself if no positive iterate lands in `S`. -/
def firstReturn {D : Type u} (f : Perm D) (S : Set D) (d : D) : D := by
  classical
  exact if h : ∃ k : ℕ, (f ^ (k + 1)) d ∈ S then (f ^ (Nat.find h + 1)) d else d

open Classical in
theorem firstReturn_of_exists {D : Type u} {f : Perm D} {S : Set D} {d : D}
    (h : ∃ k : ℕ, (f ^ (k + 1)) d ∈ S) :
    firstReturn f S d = (f ^ (Nat.find h + 1)) d := by
  simp [firstReturn, h]

theorem firstReturn_of_not_exists {D : Type u} {f : Perm D} {S : Set D} {d : D}
    (h : ¬ ∃ k : ℕ, (f ^ (k + 1)) d ∈ S) :
    firstReturn f S d = d := by
  classical
  simp [firstReturn, h]

theorem firstReturn_mem {D : Type u} {f : Perm D} {S : Set D} {d : D}
    (h : ∃ k : ℕ, (f ^ (k + 1)) d ∈ S) :
    firstReturn f S d ∈ S := by
  classical
  rw [firstReturn_of_exists h]
  exact Nat.find_spec h

theorem firstReturn_apply_of_mem {D : Type u} {f : Perm D} {S : Set D} {d : D}
    (hd : f d ∈ S) :
    firstReturn f S d = f d := by
  classical
  have h : ∃ k : ℕ, (f ^ (k + 1)) d ∈ S := ⟨0, by simpa using hd⟩
  have hfind : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h (by simpa using hd))
  rw [firstReturn_of_exists h, hfind]
  simp

theorem exists_pow_succ_mem_of_periodic {D : Type u} {f : Perm D} {S : Set D} {d : D}
    (hd : d ∈ S) (hper : ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) :
    ∃ k : ℕ, (f ^ (k + 1)) d ∈ S := by
  obtain ⟨k, hk, hfk⟩ := hper
  exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk, hfk]⟩

/-- The first-return map on a subset `S` is injective when every element of `S` returns to `S`. -/
theorem firstReturn_injOn {D : Type u} {f : Perm D} {S : Set D}
    (hret : ∀ d ∈ S, ∃ k : ℕ, (f ^ (k + 1)) d ∈ S) :
    S.InjOn (firstReturn f S) := by
  classical
  intro d₁ hd₁ d₂ hd₂ heq
  have h₁ := hret d₁ hd₁
  have h₂ := hret d₂ hd₂
  rw [firstReturn_of_exists h₁, firstReturn_of_exists h₂] at heq
  set n₁ := Nat.find h₁
  set n₂ := Nat.find h₂
  have hle : ∀ {a b : D} (ha : a ∈ S) (hb : ∃ k, (f ^ (k + 1)) b ∈ S) (na : ℕ),
      (f ^ (na + 1)) a = (f ^ (Nat.find hb + 1)) b → na < Nat.find hb → False := by
    intro a b ha hb na hab hlt
    have hstep : (f ^ (Nat.find hb - na)) b = a := by
      apply (f ^ (na + 1)).injective
      rw [← Perm.mul_apply, ← pow_add,
        show na + 1 + (Nat.find hb - na) = Nat.find hb + 1 by omega]
      exact hab.symm
    have hlt' : Nat.find hb - na - 1 < Nat.find hb := by omega
    have hmem : (f ^ ((Nat.find hb - na - 1) + 1)) b ∈ S := by
      rwa [show Nat.find hb - na - 1 + 1 = Nat.find hb - na by omega, hstep]
    exact Nat.find_min hb hlt' hmem
  have hne : n₁ = n₂ := by
    rcases lt_trichotomy n₁ n₂ with hlt | hEq | hgt
    · exact (hle hd₁ h₂ n₁ heq hlt).elim
    · exact hEq
    · exact (hle hd₂ h₁ n₂ heq.symm hgt).elim
  rw [hne] at heq
  exact (f ^ (n₂ + 1)).injective heq

/-- Every iterate of `firstReturn f S` starting from a point `d ∈ S` stays in `S`. -/
theorem firstReturn_iterate_mem {D : Type u} {f : Perm D} {S : Set D} {d : D}
    (hd : d ∈ S) (n : ℕ) :
    (firstReturn f S)^[n] d ∈ S := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : ∃ k : ℕ, (f ^ (k + 1)) ((firstReturn f S)^[n] d) ∈ S
    · exact firstReturn_mem h
    · rw [firstReturn_of_not_exists h]; exact ih

/-- Every iterate of `firstReturn f S` starting from a point `d` with finite `f`-orbit stays
inside the finite `f`-orbit of `d`. -/
theorem firstReturn_iterate_mem_range {D : Type u} {f : Perm D} {S : Set D} {d : D}
    {m : ℕ} (hm : 0 < m) (hfm : (f ^ m) d = d) (n : ℕ) :
    (firstReturn f S)^[n] d ∈ Set.range (fun j : Fin m ↦ (f ^ (j : ℕ)) d) := by
  have hpow : ∀ q : ℕ, (f ^ (m * q)) d = d := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hfm, ih]
  have hmod : ∀ t : ℕ, (f ^ t) d = (f ^ (t % m)) d := by
    intro t
    conv_lhs => rw [← Nat.div_add_mod t m, add_comm, pow_add, Perm.mul_apply, hpow]
  have hiter : ∀ n : ℕ, ∃ t : ℕ, (firstReturn f S)^[n] d = (f ^ t) d := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨t, hxt⟩ := ih
      rw [Function.iterate_succ_apply']
      classical
      by_cases hretx : ∃ k : ℕ, (f ^ (k + 1)) ((firstReturn f S)^[n] d) ∈ S
      · rw [firstReturn_of_exists hretx]
        set k := Nat.find hretx
        rw [hxt, ← Perm.mul_apply, ← pow_add]
        exact ⟨_, rfl⟩
      · rw [firstReturn_of_not_exists hretx]
        exact ⟨t, hxt⟩
  obtain ⟨t, ht⟩ := hiter n
  exact ⟨⟨t % m, Nat.mod_lt t hm⟩, by rw [ht, hmod]⟩

/-- When every element of `S` has a finite `f`-orbit, every element of `S` returns to itself
under a positive iterate of `firstReturn f S`. -/
theorem firstReturn_periodic {D : Type u} {f : Perm D} {S : Set D}
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) {d : D} (hd : d ∈ S) :
    ∃ k : ℕ, 0 < k ∧ (firstReturn f S)^[k] d = d := by
  have hret : ∀ x ∈ S, ∃ k : ℕ, (f ^ (k + 1)) x ∈ S :=
    fun x hx ↦ exists_pow_succ_mem_of_periodic hx (hper x hx)
  obtain ⟨m, hm, hfm⟩ := hper d hd
  have hfin : (Set.range (fun n : ℕ ↦ (firstReturn f S)^[n] d)).Finite :=
    (Set.finite_range _).subset (by
      rintro _ ⟨n, rfl⟩
      exact firstReturn_iterate_mem_range hm hfm n)
  have : Finite (Set.range (fun n : ℕ ↦ (firstReturn f S)^[n] d)) := hfin.to_subtype
  obtain ⟨a, b, hab, hgab⟩ :=
    Finite.exists_ne_map_eq_of_infinite (f := fun n : ℕ ↦
      (⟨(firstReturn f S)^[n] d, ⟨n, rfl⟩⟩ :
        Set.range (fun n : ℕ ↦ (firstReturn f S)^[n] d)))
  have hgab' : (firstReturn f S)^[a] d = (firstReturn f S)^[b] d := congrArg Subtype.val hgab
  clear hgab
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hgab'.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
  have hinj : ∀ n : ℕ, ∀ {x y : D}, x ∈ S → y ∈ S →
      (firstReturn f S)^[n] x = (firstReturn f S)^[n] y → x = y := by
    intro n
    induction n with
    | zero => intro _ _ _ _ h; exact h
    | succ n ih =>
      intro x y hx hy h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact ih hx hy (firstReturn_injOn hret (firstReturn_iterate_mem hx n)
        (firstReturn_iterate_mem hy n) h)
  apply hinj a (firstReturn_iterate_mem hd (b - a)) hd
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hgab']

/-- The first-return permutation on a subset `S` of a permutation `f` whose orbits starting in `S`
are finite. -/
def firstReturnPerm {D : Type u} (f : Perm D) (S : Set D)
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) : Perm S := by
  have hret : ∀ d ∈ S, ∃ k : ℕ, (f ^ (k + 1)) d ∈ S :=
    fun d hd ↦ exists_pow_succ_mem_of_periodic hd (hper d hd)
  let g : S → S := fun x ↦ ⟨firstReturn f S x.val, firstReturn_mem (hret x.val x.property)⟩
  have hginj : Injective g := fun x y hxy ↦
    Subtype.ext (firstReturn_injOn hret x.property y.property (congrArg Subtype.val hxy))
  have hgsurj : Surjective g := by
    intro x
    obtain ⟨k, hk, hgx⟩ := firstReturn_periodic hper x.property
    refine ⟨⟨(firstReturn f S)^[k - 1] x.val,
      firstReturn_iterate_mem x.property (k - 1)⟩, ?_⟩
    apply Subtype.ext
    dsimp only [g]
    rw [← Function.iterate_succ_apply' (firstReturn f S) (k - 1) x.val,
      show (k - 1).succ = k by omega, hgx]
  exact Equiv.ofBijective g ⟨hginj, hgsurj⟩

@[simp]
theorem coe_firstReturnPerm_apply {D : Type u} (f : Perm D) (S : Set D)
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) (x : S) :
    (firstReturnPerm f S hper x : D) = firstReturn f S x := by
  rfl

theorem firstReturnPerm_periodic {D : Type u} (f : Perm D) (S : Set D)
    (hper : ∀ d ∈ S, ∃ k : ℕ, 0 < k ∧ (f ^ k) d = d) (x : S) :
    ∃ k : ℕ, 0 < k ∧ (firstReturnPerm f S hper ^ k) x = x := by
  obtain ⟨k, hk, hkx⟩ := firstReturn_periodic hper x.property
  refine ⟨k, hk, Subtype.ext ?_⟩
  have hval : ∀ n : ℕ,
      ((firstReturnPerm f S hper ^ n) x : D) = (firstReturn f S)^[n] x.val := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, Function.iterate_succ_apply', coe_firstReturnPerm_apply, ih]
  rw [hval k, hkx]

/-! ### Locally finite combinatorial maps -/

/-- A combinatorial map on an arbitrary dart type `D`: a vertex rotation `σ`, a fixed-point-free
edge involution `α`, and finite vertex cycles (`σ_periodic`). Faces are the cycles of
`φ = σ * α` and may be infinite. -/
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

/-- The face permutation `φ = σ * α` (with the face of a dart `d` on its left). -/
def facePerm : Perm D := M.σ * M.α

theorem facePerm_def : M.facePerm = M.σ * M.α := by rfl

@[simp]
theorem facePerm_apply (d : D) : M.facePerm d = M.σ (M.α d) := by rfl

/-- The vertices of `M`, defined as the cycles of `σ`. -/
abbrev Vertex : Type u := Quotient (Perm.SameCycle.setoid M.σ)

/-- The vertex at which the dart `d` starts. -/
def vertexOf (d : D) : M.Vertex := Quotient.mk _ d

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
  · exact ⟨M.α d, hdx, by rwa [M.α_involutive d]⟩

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
    M.graph.edist (M.vertexOf d) (M.vertexOf (M.α d)) ≤ 1 := by
  by_cases h : M.vertexOf d = M.vertexOf (M.α d)
  · rw [h, M.graph.edist_self]; exact zero_le
  · have hadj : M.graph.Adj (M.vertexOf d) (M.vertexOf (M.α d)) :=
      M.graph_adj.mpr ⟨h, d, rfl, rfl⟩
    exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)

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

/-- The darts of the ball of radius `r` around `ρ`: both darts of every edge with an endpoint at
distance `< r` from the vertex of `ρ`. -/
def ballDarts (ρ : D) (r : ℕ) : Set D :=
  {d | M.rootDist ρ d < r ∨ M.rootDist ρ (M.α d) < r}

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

/-- A type I triangulation of the `p`-gon: the root face is simple of degree `p` and every other
face has degree `3`. -/
def IsTriangulationOfPolygon (ρ : D) (p : ℕ) : Prop :=
  M.IsSimpleFace ρ p ∧ ∀ d, ¬ M.facePerm.SameCycle ρ d → M.faceDegree d = 3

theorem isTriangulationOfPolygon_iff {ρ : D} {p : ℕ} :
    M.IsTriangulationOfPolygon ρ p ↔
      M.IsSimpleFace ρ p ∧ ∀ d, ¬ M.facePerm.SameCycle ρ d → M.faceDegree d = 3 :=
  Iff.rfl

/-- A triangulation with a root face of perimeter `p₀` and one hole of perimeter `p`: two distinct
simple faces and every other face of degree `3`. -/
def IsTriangulationWithHole (ρ η : D) (p₀ p : ℕ) : Prop :=
  M.IsSimpleFace ρ p₀ ∧ M.IsSimpleFace η p ∧ ¬ M.facePerm.SameCycle ρ η ∧
    ∀ d, ¬ M.facePerm.SameCycle ρ d → ¬ M.facePerm.SameCycle η d → M.faceDegree d = 3

theorem isTriangulationWithHole_iff {ρ η : D} {p₀ p : ℕ} :
    M.IsTriangulationWithHole ρ η p₀ p ↔
      M.IsSimpleFace ρ p₀ ∧ M.IsSimpleFace η p ∧ ¬ M.facePerm.SameCycle ρ η ∧
        ∀ d, ¬ M.facePerm.SameCycle ρ d → ¬ M.facePerm.SameCycle η d →
          M.faceDegree d = 3 :=
  Iff.rfl

/-- `e` presents `N` as the submap of `M` on the dart set `S`: `e` is a bijection onto `S`,
commutes with `α`, and carries the rotation of `N` to the first return of `σ` to `S`. -/
def IsSubmapOn (S : Set D) {E : Type v} (N : LocallyFiniteMap E) (e : E → D) : Prop :=
  Injective e ∧ Set.range e = S ∧
    ∀ x, e (N.α x) = M.α (e x) ∧ e (N.σ x) = firstReturn M.σ S (e x)

theorem isSubmapOn_iff {S : Set D} {E : Type v} {N : LocallyFiniteMap E} {e : E → D} :
    M.IsSubmapOn S N e ↔ Injective e ∧ Set.range e = S ∧
      ∀ x, e (N.α x) = M.α (e x) ∧ e (N.σ x) = firstReturn M.σ S (e x) :=
  Iff.rfl

/-- A root-preserving isomorphism between two rooted locally finite maps. -/
def IsRootedIso {D' : Type v} (ρ : D) (M' : LocallyFiniteMap D') (ρ' : D') : Prop :=
  ∃ e : D ≃ D', e ρ = ρ' ∧ ∀ d, e (M.σ d) = M'.σ (e d) ∧ e (M.α d) = M'.α (e d)

theorem isRootedIso_iff {D' : Type v} {ρ : D} {M' : LocallyFiniteMap D'} {ρ' : D'} :
    M.IsRootedIso ρ M' ρ' ↔
      ∃ e : D ≃ D', e ρ = ρ' ∧
        ∀ d, e (M.σ d) = M'.σ (e d) ∧ e (M.α d) = M'.α (e d) :=
  Iff.rfl

/-! ### Induced submaps -/

/-- The induced locally finite submap on an `α`-invariant set of darts `S`, with vertex rotation
given by the first return of `M.σ` to `S`. -/
def submap (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) : LocallyFiniteMap S where
  σ := firstReturnPerm M.σ S (fun d _ ↦ M.σ_periodic d)
  α :=
    { toFun := fun x ↦ ⟨M.α x.val, hS x.val x.property⟩
      invFun := fun x ↦ ⟨M.α x.val, hS x.val x.property⟩
      left_inv := fun x ↦ Subtype.ext (M.α_involutive x.val)
      right_inv := fun x ↦ Subtype.ext (M.α_involutive x.val) }
  α_involutive := fun x ↦ Subtype.ext (M.α_involutive x.val)
  α_free := fun x h ↦ M.α_free x.val (congrArg Subtype.val h)
  σ_periodic := firstReturnPerm_periodic M.σ S (fun d _ ↦ M.σ_periodic d)

@[simp]
theorem submap_σ_apply (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) (x : S) :
    ((M.submap S hS).σ x : D) = firstReturn M.σ S x := by
  rfl

@[simp]
theorem submap_α_apply (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) (x : S) :
    ((M.submap S hS).α x : D) = M.α x := by
  rfl

/-- The canonical inclusion `Subtype.val` presents `M.submap S hS` as the submap of `M` on `S`. -/
theorem isSubmapOn_submap (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) :
    M.IsSubmapOn S (M.submap S hS) Subtype.val :=
  ⟨Subtype.val_injective, Subtype.range_val, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Every `α`-invariant set of darts carries a locally finite submap presented by `IsSubmapOn`. -/
theorem exists_isSubmapOn (S : Set D) (hS : ∀ d ∈ S, M.α d ∈ S) :
    ∃ N : LocallyFiniteMap S, M.IsSubmapOn S N Subtype.val :=
  ⟨M.submap S hS, M.isSubmapOn_submap S hS⟩

/-- Two presentations of the submap of `M` on `S` are uniquely isomorphic over `S`. -/
theorem isSubmapOn_unique_equiv {S : Set D} {E₁ : Type v} {E₂ : Type w}
    {N₁ : LocallyFiniteMap E₁} {N₂ : LocallyFiniteMap E₂}
    {e₁ : E₁ → D} {e₂ : E₂ → D}
    (h₁ : M.IsSubmapOn S N₁ e₁) (h₂ : M.IsSubmapOn S N₂ e₂) :
    ∃! φ : E₁ ≃ E₂, (∀ x, e₂ (φ x) = e₁ x) ∧
      ∀ x, φ (N₁.σ x) = N₂.σ (φ x) ∧ φ (N₁.α x) = N₂.α (φ x) := by
  have hmem₁ : ∀ x : E₁, e₁ x ∈ Set.range e₂ := fun x ↦ by
    rw [h₂.2.1, ← h₁.2.1]; exact Set.mem_range_self x
  have hmem₂ : ∀ y : E₂, e₂ y ∈ Set.range e₁ := fun y ↦ by
    rw [h₁.2.1, ← h₂.2.1]; exact Set.mem_range_self y
  let φ : E₁ ≃ E₂ :=
    { toFun := fun x ↦ (hmem₁ x).choose
      invFun := fun y ↦ (hmem₂ y).choose
      left_inv := fun x ↦ h₁.1 ((hmem₂ _).choose_spec.trans (hmem₁ x).choose_spec)
      right_inv := fun y ↦ h₂.1 ((hmem₁ _).choose_spec.trans (hmem₂ y).choose_spec) }
  have hφe : ∀ x, e₂ (φ x) = e₁ x := fun x ↦ (hmem₁ x).choose_spec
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
  simp [ballDarts]

theorem mem_ballDarts_self (ρ : D) {r : ℕ} (hr : 1 ≤ r) : ρ ∈ M.ballDarts ρ r := by
  left
  rw [rootDist_self]
  exact_mod_cast hr

theorem ballDarts_mono (ρ : D) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    M.ballDarts ρ r₁ ⊆ M.ballDarts ρ r₂ := by
  intro d hd
  have h' : (r₁ : ℕ∞) ≤ (r₂ : ℕ∞) := Nat.cast_le.mpr h
  rcases hd with hd | hd
  · exact Or.inl (lt_of_lt_of_le hd h')
  · exact Or.inr (lt_of_lt_of_le hd h')

theorem α_mem_ballDarts {ρ d : D} {r : ℕ} (hd : d ∈ M.ballDarts ρ r) :
    M.α d ∈ M.ballDarts ρ r := by
  rcases hd with hd | hd
  · exact Or.inr (by rwa [M.α_involutive d])
  · exact Or.inl hd

/-- The union of all balls around `ρ` is the set of darts at finite graph distance from `ρ`. -/
theorem iUnion_ballDarts (ρ : D) :
    (⋃ r : ℕ, M.ballDarts ρ r) = {d | M.rootDist ρ d ≠ ⊤} := by
  ext d
  simp only [Set.mem_iUnion, mem_ballDarts_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hd | hd⟩
    · exact ne_top_of_lt hd
    · have hle : M.rootDist ρ d ≤ M.rootDist ρ (M.α d) + 1 := by
        simpa [M.α_involutive d] using M.rootDist_α_le ρ (M.α d)
      exact ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨ne_top_of_lt hd, ENat.one_ne_top⟩) hle
  · intro hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    exact ⟨n + 1, Or.inl (by rw [← hn]; exact_mod_cast Nat.lt_succ_self n)⟩

/-- Every vertex has finitely many incident darts. -/
theorem finite_vertexOf_preimage (v : M.Vertex) : {d | M.vertexOf d = v}.Finite := by
  induction v using Quotient.inductionOn with
  | h d₀ =>
    obtain ⟨k, hk, hfk⟩ := M.σ_periodic d₀
    have hfk_inv : (M.σ ^ (k : ℤ))⁻¹ d₀ = d₀ := by
      apply (M.σ ^ k).injective
      rw [← zpow_natCast, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, zpow_natCast, hfk]
    have hzpow : ∀ q : ℤ, (M.σ ^ ((k : ℤ) * q)) d₀ = d₀ := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [mul_add, mul_one, zpow_add, Perm.mul_apply, zpow_natCast, hfk, ih]
      | pred n ih =>
        rw [mul_sub, mul_one, zpow_sub, Perm.mul_apply, hfk_inv, ih]
    have hsub : {d | M.vertexOf d = M.vertexOf d₀} ⊆
        Set.range (fun j : Fin k ↦ (M.σ ^ (j : ℕ)) d₀) := by
      intro d hd
      obtain ⟨i, rfl⟩ := (M.vertexOf_eq_iff.mp hd).symm
      have hmod_nonneg : 0 ≤ i % (k : ℤ) := Int.emod_nonneg i (Int.natCast_ne_zero.mpr hk.ne')
      have hmod_lt : (i % (k : ℤ)).toNat < k := by
        have := Int.emod_lt_of_pos i (Int.natCast_pos.mpr hk)
        omega
      refine ⟨⟨(i % (k : ℤ)).toNat, hmod_lt⟩, ?_⟩
      dsimp only
      have hdiv : i % (k : ℤ) + (k : ℤ) * (i / (k : ℤ)) = i :=
        Int.emod_add_mul_ediv i (k : ℤ)
      conv_rhs => rw [← hdiv, zpow_add, Perm.mul_apply, hzpow]
      rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
    exact (Set.finite_range _).subset hsub

/-- Every vertex has finitely many neighbors in the underlying simple graph. -/
theorem finite_graph_neighbors (v : M.Vertex) : {w | M.graph.Adj v w}.Finite := by
  have hsub : {w | M.graph.Adj v w} ⊆
      (fun d ↦ M.vertexOf (M.α d)) '' {d | M.vertexOf d = v} := by
    intro w hw
    obtain ⟨_, d, hdv, hdw⟩ := M.graph_adj.mp hw
    exact ⟨d, hdv, hdw⟩
  exact ((M.finite_vertexOf_preimage v).image _).subset hsub

/-- Only finitely many vertices lie at graph distance `< r` from a given vertex. -/
theorem finite_vertices_edist_lt (v : M.Vertex) (r : ℕ) :
    {w | M.graph.edist v w < r}.Finite := by
  induction r with
  | zero =>
    have : {w | M.graph.edist v w < (0 : ℕ)} = ∅ := by ext; simp
    rw [this]
    exact Set.finite_empty
  | succ r ih =>
    have hsub : {w | M.graph.edist v w < ((r + 1 : ℕ) : ℕ∞)} ⊆
        {v} ∪ ⋃ u ∈ {u | M.graph.edist v u < r}, {w | M.graph.Adj u w} := by
      intro w hw
      have hw' : M.graph.edist v w < ((r + 1 : ℕ) : ℕ∞) := hw
      obtain ⟨p, hp⟩ := M.graph.exists_walk_of_edist_ne_top (ne_top_of_lt hw')
      have hplen : p.length < r + 1 := by
        rw [← hp] at hw'
        exact_mod_cast hw'
      cases hrev : p.reverse with
      | nil => exact Or.inl rfl
      | cons hadj' q' =>
        right
        have hqlen : q'.reverse.length + 1 = p.length := by
          rw [SimpleGraph.Walk.length_reverse, ← SimpleGraph.Walk.length_reverse p, hrev]
          rfl
        refine Set.mem_iUnion₂.mpr ⟨_, ?_, hadj'.symm⟩
        have hle : M.graph.edist v _ ≤ q'.reverse.length := SimpleGraph.edist_le q'.reverse
        have hqlt : (q'.reverse.length : ℕ∞) < (r : ℕ∞) := by
          exact_mod_cast (show q'.reverse.length < r by omega)
        exact lt_of_le_of_lt hle hqlt
    exact ((Set.finite_singleton v).union
      (ih.biUnion fun u _ ↦ M.finite_graph_neighbors u)).subset hsub

/-- Every ball `M.ballDarts ρ r` is finite. -/
theorem finite_ballDarts (ρ : D) (r : ℕ) : (M.ballDarts ρ r).Finite := by
  have hhalf : {d | M.rootDist ρ d < r}.Finite := by
    have heq : {d | M.rootDist ρ d < r} =
        ⋃ w ∈ {w | M.graph.edist (M.vertexOf ρ) w < r}, {d | M.vertexOf d = w} := by
      ext d
      simp [rootDist]
    rw [heq]
    exact (M.finite_vertices_edist_lt (M.vertexOf ρ) r).biUnion fun w _ ↦
      M.finite_vertexOf_preimage w
  have hball : M.ballDarts ρ r =
      {d | M.rootDist ρ d < r} ∪ M.α '' {d | M.rootDist ρ d < r} := by
    ext d
    simp only [mem_ballDarts_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro (hd | hd)
      · exact Or.inl hd
      · exact Or.inr ⟨M.α d, hd, M.α_involutive d⟩
    · rintro (hd | ⟨d', hd', rfl⟩)
      · exact Or.inl hd
      · exact Or.inr (by rwa [M.α_involutive d'])
  rw [hball]
  exact hhalf.union (hhalf.image M.α)

end LocallyFiniteMap

end TauCeti
