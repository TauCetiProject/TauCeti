/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Logic.Equiv.List
import TauCeti.Logic.Function.Iterate

/-!
# First-passage percolation: passage times

The lattice `ι → ℤ` (for `ι = Fin d`, the lattice `ℤ^d`) has an edge `(i, z)` joining `z` and
`z + eᵢ` for every direction `i : ι` and every site `z`. For edge weights
`τ : ι × (ι → ℤ) → ℝ≥0`, the *first-passage time* `T(x, y)` is the infimum of the total weights of
the lattice paths from `x` to `y`. This file defines lattice paths as lists of unit steps and the
passage time, and proves its deterministic properties: it vanishes on the diagonal, is symmetric,
satisfies the triangle inequality and is covariant under translations of the weights, under
reindexing of the coordinates and under their sign changes. The triangle inequality and the
covariance under translations make `n ↦ T(0, n e₀)` a subadditive process over the translation by
`e₀`; the covariance under the symmetries of the lattice makes the time constant invariant
under them.

## Main definitions

* `TauCeti.FirstPassage.translateWeights z`: the translation of the edge weights by `z`.
* `TauCeti.FirstPassage.stepVec i b`: the unit step `eᵢ` (for `b = true`) or `-eᵢ`.
* `TauCeti.FirstPassage.pathEnd x p`: the endpoint of the path from `x` with the steps `p`.
* `TauCeti.FirstPassage.stepEdge x s`: the edge crossed by the step `s` from `x`; as `s` varies,
  the `2 |ι|` edges at `x`.
* `TauCeti.FirstPassage.pathEdges x p`: the list of edges crossed by the path from `x` with the
  steps `p`.
* `TauCeti.FirstPassage.pathWeight τ x p`: the total weight of the edges that path crosses.
* `TauCeti.FirstPassage.reflectEdge s`: the reflection of the edges under the sign changes
  `s : ι → ℤˣ` of the coordinates.
* `TauCeti.FirstPassage.passageTime τ x y`: the infimum of the weights of the paths from `x` to
  `y`, and `0` if there is no path (which happens only for infinite `ι`).
* `TauCeti.FirstPassage.minIncidentWeight τ x`: the infimum of the incident edge weights
  at `x`, a minimum for a finite nonempty set of directions.

## Main results

* `TauCeti.FirstPassage.exists_pathEnd_eq_iff`: two sites are joined by a path exactly when they
  differ in finitely many coordinates; for finite `ι` this always holds
  (`TauCeti.FirstPassage.exists_pathEnd_eq`).
* `TauCeti.FirstPassage.passageTime_self`, `TauCeti.FirstPassage.passageTime_comm`: `T(x, x) = 0`
  and `T(x, y) = T(y, x)`.
* `TauCeti.FirstPassage.passageTime_le_add`: the triangle inequality
  `T(x, z) ≤ T(x, y) + T(y, z)`, for finite `ι`; for general `ι` it holds when `x` and `y` are
  joined by a path (`TauCeti.FirstPassage.passageTime_le_add_of_exists_pathEnd`).
* `TauCeti.FirstPassage.iInf_stepEdge_le_passageTime`: `T(x, y)` is at least the smallest weight
  of the edges at `y`, for distinct sites `x` and `y` joined by a path.
* `TauCeti.FirstPassage.passageTime_translate`: translating the weights by `z` translates the
  passage times by `z`.
* `TauCeti.FirstPassage.passageTime_comp_equiv`: covariance under coordinate equivalences.
* `TauCeti.FirstPassage.passageTime_smul`: covariance under sign changes of the coordinates.
* `TauCeti.FirstPassage.passageTime_const_zero_nsmul_single`: for constant weights `c`,
  `T(0, n eᵢ) = n c`.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Example 6.5.4, p. 302.
-/

public section

open scoped NNReal

namespace TauCeti.FirstPassage

variable {ι : Type*}

/-- The translation of edge weights by `z`: the weight of the edge `(i, x)` becomes that of the
edge `(i, x + z)`. -/
def translateWeights (z : ι → ℤ) (τ : ι × (ι → ℤ) → ℝ≥0) : ι × (ι → ℤ) → ℝ≥0 :=
  fun e ↦ τ (e.1, e.2 + z)

/-- Unfolding `translateWeights`. -/
@[simp]
theorem translateWeights_apply (z : ι → ℤ) (τ : ι × (ι → ℤ) → ℝ≥0) (e : ι × (ι → ℤ)) :
    translateWeights z τ e = τ (e.1, e.2 + z) :=
  (rfl)

/-- Translating the weights by `0` leaves them unchanged. -/
@[simp]
theorem translateWeights_zero : translateWeights (0 : ι → ℤ) = id := by
  funext τ e
  simp

/-- Translating the weights by `z` and then by `w` is translating them by `w + z`. -/
@[simp]
theorem translateWeights_translateWeights (z w : ι → ℤ) (τ : ι × (ι → ℤ) → ℝ≥0) :
    translateWeights w (translateWeights z τ) = translateWeights (w + z) τ := by
  funext e
  simp only [translateWeights_apply, add_assoc]

/-- The translations of the weights by the multiples of `v` are the iterates of the translation
by `v`. -/
@[simp]
theorem iterate_translateWeights (v : ι → ℤ) (m : ℕ) :
    (translateWeights v)^[m] = translateWeights (m • v) := by
  have h (w : ι → ℤ) : translateWeights w = fun τ ↦ τ ∘ Prod.map id (· + w) := rfl
  funext τ
  rw [h, h, Function.iterate_comp_right_apply, Prod.map_iterate, Function.iterate_id,
    add_right_iterate]

/-- A set of weights invariant under the translation by `v` is invariant under the translation by
every integer multiple of `v`. -/
theorem preimage_translateWeights_zsmul_eq {s : Set (ι × (ι → ℤ) → ℝ≥0)} {v : ι → ℤ}
    (h : translateWeights v ⁻¹' s = s) (k : ℤ) : translateWeights (k • v) ⁻¹' s = s := by
  have hnat (n : ℕ) : translateWeights ((n : ℤ) • v) ⁻¹' s = s := by
    rw [natCast_zsmul, ← iterate_translateWeights]
    exact Function.IsFixedPt.preimage_iterate h n
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact hnat n
  -- The translation by `-n v` undoes the translation by `n v`.
  conv_lhs => rw [← hnat n]
  rw [← Set.preimage_comp]
  convert Set.preimage_id (s := s)
  funext τ
  simp

variable [DecidableEq ι]

/-- The unit step in direction `i`, forward for `b = true` and backward for `b = false`. -/
def stepVec (i : ι) (b : Bool) : ι → ℤ :=
  if b then Pi.single i 1 else -Pi.single i 1

theorem stepVec_def (i : ι) (b : Bool) :
    stepVec i b = if b then Pi.single i 1 else -Pi.single i 1 := (rfl)

@[simp]
theorem stepVec_true (i : ι) : stepVec i true = Pi.single i 1 := (rfl)

@[simp]
theorem stepVec_false (i : ι) : stepVec i false = -Pi.single i 1 := (rfl)

/-- Reversing the direction of a step negates it. -/
@[simp]
theorem stepVec_not (i : ι) (b : Bool) : stepVec i (!b) = -stepVec i b := by
  cases b <;> simp

/-- A unit step is nonzero. -/
@[simp]
theorem stepVec_ne_zero (i : ι) (b : Bool) : stepVec i b ≠ 0 := fun h ↦ by
  have := congrFun h i
  cases b <;> simp at this

/-- A unit step determines its direction and its sign. -/
@[simp]
theorem stepVec_inj {i j : ι} {b c : Bool} : stepVec i b = stepVec j c ↔ i = j ∧ b = c := by
  refine ⟨fun h ↦ ?_, fun ⟨hij, hbc⟩ ↦ hij ▸ hbc ▸ rfl⟩
  have hi := congrFun h i
  by_cases hij : i = j
  · subst hij
    cases b <;> cases c <;> simp at hi ⊢
  · cases b <;> cases c <;> simp [Ne.symm hij] at hi

/-- Changing the signs of the coordinates by `s` keeps a unit step in direction `i` if `s i = 1`
and reverses it if `s i = -1`. -/
theorem smul_stepVec (s : ι → ℤˣ) (i : ι) (b : Bool) :
    s • stepVec i b = stepVec i (if s i = 1 then b else !b) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  funext j
  rcases Int.units_eq_one_or (s i) with h | h <;> cases b <;>
    by_cases hj : j = i <;> simp [stepVec_def, hj, h, h1, Units.smul_def]

/-- The endpoint of the lattice path from `x` with the given steps. -/
def pathEnd (x : ι → ℤ) (p : List (ι × Bool)) : ι → ℤ :=
  x + (p.map fun s ↦ stepVec s.1 s.2).sum

theorem pathEnd_def (x : ι → ℤ) (p : List (ι × Bool)) :
    pathEnd x p = x + (p.map fun s ↦ stepVec s.1 s.2).sum := (rfl)

@[simp]
theorem pathEnd_nil (x : ι → ℤ) : pathEnd x [] = x := by
  simp [pathEnd_def]

@[simp]
theorem pathEnd_cons (x : ι → ℤ) (s : ι × Bool) (p : List (ι × Bool)) :
    pathEnd x (s :: p) = pathEnd (x + stepVec s.1 s.2) p := by
  simp [pathEnd_def, add_assoc]

/-- The endpoint of a concatenation is the endpoint of the second path from the endpoint of the
first. -/
@[simp]
theorem pathEnd_append (x : ι → ℤ) (p q : List (ι × Bool)) :
    pathEnd x (p ++ q) = pathEnd (pathEnd x p) q := by
  simp [pathEnd_def, add_assoc]

/-- Translating the starting point translates the endpoint. -/
theorem pathEnd_add (x z : ι → ℤ) (p : List (ι × Bool)) :
    pathEnd (x + z) p = pathEnd x p + z := by
  simp only [pathEnd_def, add_right_comm]

/-- Following a path and then its reverse, with every step reversed, returns to the start. -/
@[simp]
theorem pathEnd_reverse (x : ι → ℤ) (p : List (ι × Bool)) :
    pathEnd (pathEnd x p) (p.map fun s ↦ (s.1, !s.2)).reverse = x := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih => simp [ih]

/-- A path from `x` to `y` moves each coordinate by at most its number of steps. -/
theorem natAbs_pathEnd_sub_le (x : ι → ℤ) (p : List (ι × Bool)) (i : ι) :
    (pathEnd x p i - x i).natAbs ≤ p.length := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih =>
    have h := ih (x + stepVec s.1 s.2)
    have hs : (stepVec s.1 s.2 i).natAbs ≤ 1 := by
      obtain ⟨j, b⟩ := s
      cases b <;> by_cases hji : j = i <;> simp [hji]
    rw [pathEnd_cons, List.length_cons]
    rw [Pi.add_apply] at h
    omega

/-- Two sites of the lattice are joined by a path if and only if they differ in only finitely many
coordinates. -/
theorem exists_pathEnd_eq_iff {x y : ι → ℤ} :
    (∃ p, pathEnd x p = y) ↔ (Function.support (y - x)).Finite := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [pathEnd_def, add_sub_cancel_left]
    refine List.sum_induction (p := fun v : ι → ℤ ↦ (Function.support v).Finite)
      (fun _ _ hv hw ↦ (hv.union hw).subset (Function.support_add _ _)) (by simp) fun v hv ↦ ?_
    obtain ⟨⟨i, b⟩, -, rfl⟩ := List.mem_map.1 hv
    cases b <;> simp
  · intro h
    suffices h : ∃ p : List (ι × Bool), (p.map fun s ↦ stepVec s.1 s.2).sum = y - x by
      obtain ⟨p, hp⟩ := h
      exact ⟨p, by rw [pathEnd_def, hp, add_sub_cancel]⟩
    have hsum : ∑ i ∈ h.toFinset, Pi.single i ((y - x) i) = y - x := by
      funext j
      simp +contextual [Finset.sum_apply, Pi.single_apply, eq_comm]
    rw [← hsum]
    refine Finset.sum_induction _ (fun v ↦ ∃ p : List (ι × Bool),
      (p.map fun s ↦ stepVec s.1 s.2).sum = v) ?_ ⟨[], rfl⟩ fun i _ ↦ ?_
    · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p ++ q, by rw [List.map_append, List.sum_append]⟩
    · obtain ⟨m, hm | hm⟩ := ((y - x) i).eq_nat_or_neg
      · refine ⟨List.replicate m (i, true), ?_⟩
        simp [hm, ← Pi.single_smul]
      · refine ⟨List.replicate m (i, false), ?_⟩
        simp [hm, ← Pi.single_smul, ← Pi.single_neg]

/-- A nonzero natural multiple is reachable from the origin exactly when the original
displacement is reachable. -/
theorem exists_pathEnd_zero_nsmul_iff {x : ι → ℤ} {n : ℕ} (hn : n ≠ 0) :
    (∃ p, pathEnd 0 p = n • x) ↔ ∃ p, pathEnd 0 p = x := by
  simp only [exists_pathEnd_eq_iff, sub_zero, Function.support_const_smul_of_ne_zero _ _ hn]

/-- For a finite index type, any two sites of the lattice are joined by a path. -/
theorem exists_pathEnd_eq [Finite ι] (x y : ι → ℤ) : ∃ p, pathEnd x p = y :=
  exists_pathEnd_eq_iff.2 (Set.toFinite _)

/-- The edge crossed by the step `s` from the site `x`: the edge `(i, x)` joining `x` and `x + eᵢ`
for `s = (i, true)`, and the edge `(i, x - eᵢ)` joining `x - eᵢ` and `x` for `s = (i, false)`. As
`s` ranges over `ι × Bool`, these are the `2 |ι|` edges at `x`. -/
def stepEdge (x : ι → ℤ) (s : ι × Bool) : ι × (ι → ℤ) :=
  (s.1, if s.2 then x else x - Pi.single s.1 1)

theorem stepEdge_def (x : ι → ℤ) (s : ι × Bool) :
    stepEdge x s = (s.1, if s.2 then x else x - Pi.single s.1 1) := (rfl)

@[simp]
theorem stepEdge_mk_true (x : ι → ℤ) (i : ι) : stepEdge x (i, true) = (i, x) := (rfl)

@[simp]
theorem stepEdge_mk_false (x : ι → ℤ) (i : ι) :
    stepEdge x (i, false) = (i, x - Pi.single i 1) := (rfl)

/-- Distinct steps from a site cross distinct edges. -/
theorem stepEdge_injective (x : ι → ℤ) : Function.Injective (stepEdge x) := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  simp only [stepEdge_def, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hi := congrFun h i
  -- The edges `(i, x)` and `(i, x - eᵢ)` differ in the `i`-th coordinate of their sites.
  cases b <;> cases b' <;> simp at hi ⊢
  omega

/-- A step and the reversed step back from its endpoint cross the same edge. -/
@[simp]
theorem stepEdge_add_stepVec_not (x : ι → ℤ) (i : ι) (b : Bool) :
    stepEdge (x + stepVec i b) (i, !b) = stepEdge x (i, b) := by
  cases b <;> simp [sub_eq_add_neg]

/-- Translating the starting site by `z` translates the edge crossed by `z`. -/
theorem stepEdge_add (x z : ι → ℤ) (s : ι × Bool) :
    stepEdge (x + z) s = ((stepEdge x s).1, (stepEdge x s).2 + z) := by
  obtain ⟨i, b⟩ := s
  cases b <;> simp [sub_add_eq_add_sub]

/-- The reflection of the edges under the sign changes `s` of the coordinates. The edge `(i, z)`
joins `z` and `z + eᵢ`; its image joins `s • z` and `s • z + s i • eᵢ`. This is the edge
`(i, s • z)` if `s i = 1` and the edge `(i, s • z - eᵢ)` if `s i = -1`. -/
def reflectEdge (s : ι → ℤˣ) (e : ι × (ι → ℤ)) : ι × (ι → ℤ) :=
  stepEdge (s • e.2) (e.1, decide (s e.1 = 1))

theorem reflectEdge_def (s : ι → ℤˣ) (e : ι × (ι → ℤ)) :
    reflectEdge s e = stepEdge (s • e.2) (e.1, decide (s e.1 = 1)) := (rfl)

/-- Reflecting the edges twice under the same sign changes gives back every edge. -/
@[simp]
theorem reflectEdge_reflectEdge (s : ι → ℤˣ) (e : ι × (ι → ℤ)) :
    reflectEdge s (reflectEdge s e) = e := by
  obtain ⟨i, z⟩ := e
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  have hss : s * s = 1 := funext fun j ↦ Int.units_mul_self (s j)
  rcases Int.units_eq_one_or (s i) with h | h
  · simp [reflectEdge_def, h, smul_smul, hss]
  · have hs := smul_stepVec s i true
    simp only [h, h1, ite_false, Bool.not_true, stepVec_true, stepVec_false] at hs
    simp [reflectEdge_def, h, h1, smul_smul, smul_sub, hs, hss]

/-- The reflection of the edges under sign changes is an involution. -/
theorem reflectEdge_involutive (s : ι → ℤˣ) : Function.Involutive (reflectEdge s) :=
  reflectEdge_reflectEdge s

/-- After the sign changes `s`, the step from `s • x` corresponding to the step `(i, b)` from `x`
crosses the reflection of the edge crossed by `(i, b)`. -/
theorem stepEdge_smul (s : ι → ℤˣ) (x : ι → ℤ) (i : ι) (b : Bool) :
    stepEdge (s • x) (i, if s i = 1 then b else !b) = reflectEdge s (stepEdge x (i, b)) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  have hs := smul_stepVec s i true
  rcases Int.units_eq_one_or (s i) with h | h <;>
    simp only [h, h1, ite_true, ite_false, Bool.not_true, stepVec_true, stepVec_false] at hs <;>
    cases b <;> simp [reflectEdge_def, h, h1, smul_sub, hs]

/-- The edges crossed by the lattice path from `x` with the given steps, in order. -/
def pathEdges : (ι → ℤ) → List (ι × Bool) → List (ι × (ι → ℤ))
  | _, [] => []
  | x, s :: p => stepEdge x s :: pathEdges (x + stepVec s.1 s.2) p

@[simp]
theorem pathEdges_nil (x : ι → ℤ) : pathEdges x [] = [] := (rfl)

@[simp]
theorem pathEdges_cons (x : ι → ℤ) (s : ι × Bool) (p : List (ι × Bool)) :
    pathEdges x (s :: p) = stepEdge x s :: pathEdges (x + stepVec s.1 s.2) p := (rfl)

/-- The edges crossed by a concatenation are those crossed by the first path, followed by those
crossed by the second path from the endpoint of the first. -/
@[simp]
theorem pathEdges_append (x : ι → ℤ) (p q : List (ι × Bool)) :
    pathEdges x (p ++ q) = pathEdges x p ++ pathEdges (pathEnd x p) q := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih => simp [ih]

/-- Translating the starting site by `z` translates the edges crossed by `z`. -/
theorem pathEdges_add (x z : ι → ℤ) (p : List (ι × Bool)) :
    pathEdges (x + z) p = (pathEdges x p).map fun e ↦ (e.1, e.2 + z) := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => simp [stepEdge_add, ← ih, add_right_comm]

/-- A path crosses one edge per step. -/
@[simp]
theorem length_pathEdges (x : ι → ℤ) (p : List (ι × Bool)) : (pathEdges x p).length = p.length := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => rw [pathEdges_cons, List.length_cons, List.length_cons, ih]

/-- The reverse of a path, with every step reversed, crosses the same edges in the opposite
order. -/
@[simp]
theorem pathEdges_reverse (x : ι → ℤ) (p : List (ι × Bool)) :
    pathEdges (pathEnd x p) (p.map fun s ↦ (s.1, !s.2)).reverse = (pathEdges x p).reverse := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih => simp [ih]

/-- The travel time of the lattice path from `x` with the given steps, for edge weights `τ`: the
sum of the weights of the edges crossed. The edge `(i, z)` joins `z` and `z + eᵢ`. -/
def pathWeight (τ : ι × (ι → ℤ) → ℝ≥0) : (ι → ℤ) → List (ι × Bool) → ℝ≥0
  | _, [] => 0
  | x, s :: p => τ (stepEdge x s) + pathWeight τ (x + stepVec s.1 s.2) p

variable (τ : ι × (ι → ℤ) → ℝ≥0)

@[simp]
theorem pathWeight_nil (x : ι → ℤ) : pathWeight τ x [] = 0 := (rfl)

@[simp]
theorem pathWeight_cons (x : ι → ℤ) (s : ι × Bool) (p : List (ι × Bool)) :
    pathWeight τ x (s :: p) = τ (stepEdge x s) + pathWeight τ (x + stepVec s.1 s.2) p := (rfl)

/-- The travel time of a path is the sum of the weights of the edges it crosses. -/
theorem pathWeight_eq_sum_pathEdges (x : ι → ℤ) (p : List (ι × Bool)) :
    pathWeight τ x p = ((pathEdges x p).map τ).sum := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => simp [ih]

variable {τ} in
/-- A path whose edges all have weight at most `t` has travel time at most `t` per step. -/
theorem pathWeight_le_length_mul {x : ι → ℤ} {p : List (ι × Bool)} {t : ℝ≥0}
    (h : ∀ e ∈ pathEdges x p, τ e ≤ t) : pathWeight τ x p ≤ p.length * t := by
  rw [pathWeight_eq_sum_pathEdges, ← length_pathEdges x p, ← nsmul_eq_mul]
  refine (List.sum_le_length_nsmul _ _ fun a ha ↦ ?_).trans_eq (by rw [List.length_map])
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  exact h e he

/-- The travel time of a nonempty path from `x` is at least the smallest weight of the edges at `x`,
since the first edge it crosses is one of them. -/
theorem iInf_stepEdge_le_pathWeight {x : ι → ℤ} {p : List (ι × Bool)} (hp : p ≠ []) :
    ⨅ s, τ (stepEdge x s) ≤ pathWeight τ x p := by
  obtain ⟨s, p, rfl⟩ := List.exists_cons_of_ne_nil hp
  rw [pathWeight_cons]
  exact (ciInf_le (OrderBot.bddBelow _) s).trans le_self_add

/-- The travel time of a concatenation is the sum of the travel times. -/
@[simp]
theorem pathWeight_append (x : ι → ℤ) (p q : List (ι × Bool)) :
    pathWeight τ x (p ++ q) = pathWeight τ x p + pathWeight τ (pathEnd x p) q := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih => simp [ih, add_assoc]

/-- The travel time of a path for the weights translated by `z` is the travel time of the
translated path. -/
theorem pathWeight_translate (z x : ι → ℤ) (p : List (ι × Bool)) :
    pathWeight (translateWeights z τ) x p = pathWeight τ (x + z) p := by
  simp only [pathWeight_eq_sum_pathEdges, pathEdges_add, List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun e _ ↦ translateWeights_apply z τ e)

/-- The reverse of a path, with every step reversed, has the same travel time. -/
@[simp]
theorem pathWeight_reverse (x : ι → ℤ) (p : List (ι × Bool)) :
    pathWeight τ (pathEnd x p) (p.map fun s ↦ (s.1, !s.2)).reverse = pathWeight τ x p := by
  simp [pathWeight_eq_sum_pathEdges]

/-- For constant weights `c` the travel time of a path is `c` times its number of steps. -/
@[simp]
theorem pathWeight_const (c : ℝ≥0) (x : ι → ℤ) (p : List (ι × Bool)) :
    pathWeight (fun _ ↦ c) x p = p.length * c := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih => simp [ih, add_one_mul, add_comm]

/-- The first-passage time from `x` to `y`: the infimum of the travel times of the lattice paths
from `x` to `y`. It is `0` if there is no such path, which can happen only for infinite `ι`. -/
noncomputable def passageTime (x y : ι → ℤ) : ℝ≥0 :=
  ⨅ p : {p : List (ι × Bool) // pathEnd x p = y}, pathWeight τ x p.val

theorem passageTime_def (x y : ι → ℤ) :
    passageTime τ x y = ⨅ p : {p : List (ι × Bool) // pathEnd x p = y}, pathWeight τ x p.val :=
  (rfl)

variable {τ} in
/-- The passage time is at most the travel time of every path. -/
theorem passageTime_le_pathWeight {x y : ι → ℤ} {p : List (ι × Bool)} (hp : pathEnd x p = y) :
    passageTime τ x y ≤ pathWeight τ x p :=
  ciInf_le (OrderBot.bddBelow _) (⟨p, hp⟩ : {p : List (ι × Bool) // pathEnd x p = y})

/-- The passage time across one edge is at most the weight of that edge. -/
theorem passageTime_le_apply (x : ι → ℤ) (i : ι) :
    passageTime τ x (x + Pi.single i 1) ≤ τ (i, x) :=
  (passageTime_le_pathWeight (p := [(i, true)]) (by simp)).trans_eq (by simp)

/-- A lower bound on every connecting path's travel time bounds the passage time from below,
provided a connecting path exists. -/
theorem le_passageTime {x y : ι → ℤ} {a : ℝ≥0} (hxy : ∃ p, pathEnd x p = y)
    (h : ∀ p, pathEnd x p = y → a ≤ pathWeight τ x p) : a ≤ passageTime τ x y := by
  have : Nonempty {p : List (ι × Bool) // pathEnd x p = y} := nonempty_subtype.2 hxy
  exact le_ciInf fun q ↦ h q.val q.property

/-- The passage time is `0` when no path connects the endpoints. -/
@[simp]
theorem passageTime_eq_zero_of_not_exists_pathEnd {x y : ι → ℤ}
    (hxy : ¬∃ p, pathEnd x p = y) : passageTime τ x y = 0 := by
  have : IsEmpty {p : List (ι × Bool) // pathEnd x p = y} :=
    ⟨fun p ↦ hxy ⟨p.val, p.property⟩⟩
  rw [passageTime_def, NNReal.iInf_empty]

/-- The passage time from a site to itself is `0`. -/
@[simp]
theorem passageTime_self (x : ι → ℤ) : passageTime τ x x = 0 :=
  nonpos_iff_eq_zero.1 (passageTime_le_pathWeight (pathEnd_nil x))

/-- One inequality of the symmetry of the passage time. -/
private theorem passageTime_comm_le (x y : ι → ℤ) : passageTime τ y x ≤ passageTime τ x y := by
  obtain h | h := isEmpty_or_nonempty {p : List (ι × Bool) // pathEnd x p = y}
  · have hyx : ¬∃ q, pathEnd y q = x := by
      rintro ⟨q, hq⟩
      exact h.elim ⟨_, by simpa only [hq] using pathEnd_reverse y q⟩
    exact (passageTime_eq_zero_of_not_exists_pathEnd τ hyx).trans_le zero_le
  · refine le_ciInf fun p ↦ ?_
    obtain ⟨p, rfl⟩ := p
    exact (passageTime_le_pathWeight (pathEnd_reverse x p)).trans_eq (pathWeight_reverse τ x p)

/-- The passage time is symmetric. -/
theorem passageTime_comm (x y : ι → ℤ) : passageTime τ x y = passageTime τ y x :=
  le_antisymm (passageTime_comm_le τ y x) (passageTime_comm_le τ x y)

/-- The passage time between distinct sites `x` and `y` joined by a path is at least the smallest
weight of the `2 |ι|` edges at `y`, since every path from `x` to `y` reaches `y` along one of
them. -/
theorem iInf_stepEdge_le_passageTime {x y : ι → ℤ} (hxy : ∃ p, pathEnd x p = y) (hne : x ≠ y) :
    ⨅ s, τ (stepEdge y s) ≤ passageTime τ x y := by
  obtain ⟨p, rfl⟩ := hxy
  rw [passageTime_comm]
  refine le_passageTime τ ⟨_, pathEnd_reverse x p⟩ fun q hq ↦ iInf_stepEdge_le_pathWeight τ ?_
  rintro rfl
  exact hne (by simpa using hq.symm)

/-- **The triangle inequality for passage times** through a site `y` that is joined to `x` by a
path. -/
theorem passageTime_le_add_of_exists_pathEnd {x y : ι → ℤ} (hxy : ∃ p, pathEnd x p = y)
    (z : ι → ℤ) : passageTime τ x z ≤ passageTime τ x y + passageTime τ y z := by
  by_cases hyz : ∃ q, pathEnd y q = z
  · have h₁ : Nonempty {p : List (ι × Bool) // pathEnd x p = y} := nonempty_subtype.2 hxy
    have h₂ : Nonempty {p : List (ι × Bool) // pathEnd y p = z} := nonempty_subtype.2 hyz
    refine NNReal.le_iInf_add_iInf fun p q ↦ ?_
    obtain ⟨p, rfl⟩ := p
    obtain ⟨q, rfl⟩ := q
    exact (passageTime_le_pathWeight (pathEnd_append x p q)).trans_eq (pathWeight_append τ x p q)
  · -- A path from `x` to `z` would give one from `y` to `z` through `x`.
    obtain ⟨p, rfl⟩ := hxy
    have hxz : ¬∃ q, pathEnd x q = z := by
      rintro ⟨q, hq⟩
      exact hyz ⟨(p.map fun s ↦ (s.1, !s.2)).reverse ++ q, by
        rw [pathEnd_append, pathEnd_reverse, hq]⟩
    exact (passageTime_eq_zero_of_not_exists_pathEnd τ hxz).trans_le zero_le

/-- **The triangle inequality for passage times**, on a lattice with finitely many directions. -/
theorem passageTime_le_add [Finite ι] (x y z : ι → ℤ) :
    passageTime τ x z ≤ passageTime τ x y + passageTime τ y z :=
  passageTime_le_add_of_exists_pathEnd τ (exists_pathEnd_eq x y) z

/-- **Translation covariance of passage times.** Translating the weights by `z` translates the
passage times by `z`. -/
theorem passageTime_translate (z x y : ι → ℤ) :
    passageTime (translateWeights z τ) x y = passageTime τ (x + z) (y + z) := by
  simp only [passageTime_def, pathWeight_translate]
  -- The paths from `x` to `y` are the paths from `x + z` to `y + z`: the same lists of steps.
  exact (Equiv.subtypeEquivRight fun p ↦ by rw [pathEnd_add, add_left_inj]).iInf_congr
    fun p ↦ rfl

/-- **Transport of passage times along a lattice symmetry.** Let `f` be an equivalence of steps and
`g` an injective map of lattices which sends the step `st` from `x` to the step `f st` from `g x`.
If the weights `τ` and `τ'` agree on the edges crossed by corresponding steps, then the passage
times of `τ` between points `g x` and `g y` are those of `τ'` between `x` and `y`. -/
private theorem passageTime_map {κ : Type*} [DecidableEq κ] {τ : κ × (κ → ℤ) → ℝ≥0}
    {τ' : ι × (ι → ℤ) → ℝ≥0} (f : ι × Bool ≃ κ × Bool) {g : (ι → ℤ) → κ → ℤ}
    (hg : Function.Injective g)
    (hstep : ∀ x st, g (x + stepVec st.1 st.2) = g x + stepVec (f st).1 (f st).2)
    (hedge : ∀ x st, τ (stepEdge (g x) (f st)) = τ' (stepEdge x st)) (x y : ι → ℤ) :
    passageTime τ (g x) (g y) = passageTime τ' x y := by
  have hend (x : ι → ℤ) (p : List (ι × Bool)) : pathEnd (g x) (p.map f) = g (pathEnd x p) := by
    induction p generalizing x with
    | nil => simp
    | cons st p ih => rw [List.map_cons, pathEnd_cons, pathEnd_cons, ← ih, hstep]
  have hweight (x : ι → ℤ) (p : List (ι × Bool)) :
      pathWeight τ (g x) (p.map f) = pathWeight τ' x p := by
    induction p generalizing x with
    | nil => simp
    | cons st p ih => rw [List.map_cons, pathWeight_cons, pathWeight_cons, ← ih, hstep, hedge]
  rw [passageTime_def, passageTime_def, eq_comm]
  -- The list equivalence acts by mapping the equivalence of steps.
  have hf (p : List (ι × Bool)) : f.listEquivOfEquiv p = p.map f := rfl
  refine (f.listEquivOfEquiv.subtypeEquiv fun p ↦ ?_).iInf_congr fun p ↦ hweight x p.val
  rw [hf, hend, hg.eq_iff]

/-- Reindexing the coordinates of both endpoints amounts to reindexing all edge weights.
The new axis of a step in direction `i` is `σ.symm i`. -/
theorem passageTime_comp_equiv {κ : Type*} [DecidableEq κ]
    (τ : κ × (κ → ℤ) → ℝ≥0) (σ : κ ≃ ι) (x y : ι → ℤ) :
    passageTime τ (x ∘ σ) (y ∘ σ) =
      passageTime (fun e ↦ τ (σ.symm e.1, e.2 ∘ σ)) x y := by
  refine passageTime_map (g := (· ∘ σ)) (σ.symm.prodCongr (Equiv.refl Bool))
    σ.surjective.injective_comp_right ?_ ?_ x y
  · rintro x ⟨i, _ | _⟩ <;> simp [Pi.add_comp, Pi.neg_comp, Pi.single_comp_equiv]
  · rintro x ⟨i, _ | _⟩ <;> simp [Pi.sub_comp, Pi.single_comp_equiv]

/-- **Passage times under sign changes of the coordinates.** Changing the signs of the coordinates
of both endpoints by `s : ι → ℤˣ` amounts to reflecting the edge weights by
`TauCeti.FirstPassage.reflectEdge s`. -/
theorem passageTime_smul (s : ι → ℤˣ) (x y : ι → ℤ) :
    passageTime τ (s • x) (s • y) = passageTime (τ ∘ reflectEdge s) x y := by
  -- The step `(i, b)` becomes `(i, b)` or `(i, !b)` according to the sign `s i`.
  let f : ι × Bool → ι × Bool := fun st ↦ (st.1, if s st.1 = 1 then st.2 else !st.2)
  have hf : Function.Involutive f := by
    rintro ⟨i, b⟩
    by_cases h : s i = 1 <;> simp [f, h]
  refine passageTime_map (hf.toPerm f) (MulAction.injective s) (fun x st ↦ ?_) (fun x st ↦ ?_) x y
  · rw [Function.Involutive.coe_toPerm, smul_add, smul_stepVec]
  · rw [Function.Involutive.coe_toPerm, stepEdge_smul, Function.comp_apply]

/-- The infimum of the weights of all edges incident to the lattice site `x`. -/
noncomputable def minIncidentWeight (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ) : ℝ≥0 :=
  ⨅ i : ι, min (τ (i, x)) (τ (i, x - Pi.single i 1))

/-- Unfolding `minIncidentWeight`. -/
theorem minIncidentWeight_def (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ) :
    minIncidentWeight τ x = ⨅ i : ι, min (τ (i, x)) (τ (i, x - Pi.single i 1)) :=
  (rfl)

/-- At the origin, the backward incident edges are `(i, -eᵢ)`. -/
@[simp]
theorem minIncidentWeight_zero (τ : ι × (ι → ℤ) → ℝ≥0) :
    minIncidentWeight τ 0 = ⨅ i : ι, min (τ (i, 0)) (τ (i, -Pi.single i 1)) := by
  simp only [minIncidentWeight_def, zero_sub]

/-- Translating the edge weights by `z` translates `minIncidentWeight` by `z`. -/
@[simp]
theorem minIncidentWeight_translate (τ : ι × (ι → ℤ) → ℝ≥0) (z x : ι → ℤ) :
    minIncidentWeight (translateWeights z τ) x = minIncidentWeight τ (x + z) := by
  simp only [minIncidentWeight_def, translateWeights_apply, sub_add_eq_add_sub]

/-- A lower bound for the incident weight is exactly a lower bound for every forward and
backward edge. The nonempty condition excludes the empty infimum in `ℝ≥0`. -/
@[simp]
theorem le_minIncidentWeight_iff [Nonempty ι] {x : ι → ℤ} {a : ℝ≥0} :
    a ≤ minIncidentWeight τ x ↔ ∀ i, a ≤ τ (i, x) ∧ a ≤ τ (i, x - Pi.single i 1) := by
  simp only [minIncidentWeight_def, le_ciInf_iff', le_min_iff]

/-- The minimal incident weight at `x` is at most the weight of any forward edge at `x`. -/
theorem minIncidentWeight_le_apply (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ) (i : ι) :
    minIncidentWeight τ x ≤ τ (i, x) :=
  (ciInf_le (OrderBot.bddBelow _) i).trans (min_le_left _ _)

/-- The minimal incident weight at `x` is at most the weight of any backward edge at `x`. -/
theorem minIncidentWeight_le_apply_sub (τ : ι × (ι → ℤ) → ℝ≥0) (x : ι → ℤ) (i : ι) :
    minIncidentWeight τ x ≤ τ (i, x - Pi.single i 1) :=
  (ciInf_le (OrderBot.bddBelow _) i).trans (min_le_right _ _)

/-- Every nonempty lattice path starting at `x` has travel time at least `minIncidentWeight τ x`. -/
theorem minIncidentWeight_le_pathWeight (τ : ι × (ι → ℤ) → ℝ≥0) {x : ι → ℤ} {s : ι × Bool}
    {p : List (ι × Bool)} : minIncidentWeight τ x ≤ pathWeight τ x (s :: p) := by
  obtain ⟨i, b⟩ := s
  rw [pathWeight_cons]
  refine (ciInf_le (OrderBot.bddBelow _) i).trans ?_
  cases b with
  | false => exact (min_le_right _ _).trans le_self_add
  | true => exact (min_le_left _ _).trans le_self_add

/-- Any two distinct sites connected by a lattice path have passage time at least the minimal
incident weight at the destination. -/
theorem minIncidentWeight_le_passageTime_of_exists_pathEnd (τ : ι × (ι → ℤ) → ℝ≥0) {x y : ι → ℤ}
    (hxy : x ≠ y) (hp : ∃ p, pathEnd x p = y) :
    minIncidentWeight τ y ≤ passageTime τ x y := by
  rw [passageTime_comm]
  obtain ⟨p, rfl⟩ := hp
  have hyx : ∃ q, pathEnd (pathEnd x p) q = x :=
    ⟨(p.map fun s ↦ (s.fst, !s.snd)).reverse, pathEnd_reverse x p⟩
  refine le_passageTime τ hyx fun q hq ↦ ?_
  cases q with
  | nil => exact absurd (by simpa only [pathEnd_nil] using hq) hxy.symm
  | cons s q => exact minIncidentWeight_le_pathWeight τ

/-- On a finite-dimensional lattice, the passage time between distinct sites is at least the
minimal incident weight at the destination. -/
theorem minIncidentWeight_le_passageTime [Finite ι] (τ : ι × (ι → ℤ) → ℝ≥0) {x y : ι → ℤ}
    (hxy : x ≠ y) : minIncidentWeight τ y ≤ passageTime τ x y :=
  minIncidentWeight_le_passageTime_of_exists_pathEnd τ hxy (exists_pathEnd_eq x y)

/-- The distinctness hypothesis `x ≠ y` in `minIncidentWeight_le_passageTime` is necessary:
for constant unit weights on `ℤ¹`, `minIncidentWeight = 1 > 0 = passageTime τ 0 0`. -/
example :
    ¬ minIncidentWeight (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ (1 : ℝ≥0)) 0 ≤
      passageTime (fun _ : Fin 1 × (Fin 1 → ℤ) ↦ (1 : ℝ≥0)) 0 0 := by
  simp [minIncidentWeight_def]

/-- For constant weights `c`, the passage time from `0` to `n eᵢ` is `n c`. -/
theorem passageTime_const_zero_nsmul_single (c : ℝ≥0) (i : ι) (n : ℕ) :
    passageTime (fun _ ↦ c) 0 (n • Pi.single i (1 : ℤ)) = n * c := by
  have hn : pathEnd 0 (List.replicate n (i, true)) = n • Pi.single i (1 : ℤ) := by
    simp [pathEnd_def]
  have : Nonempty {p : List (ι × Bool) // pathEnd 0 p = n • Pi.single i (1 : ℤ)} :=
    nonempty_subtype.2 ⟨_, hn⟩
  refine le_antisymm ((passageTime_le_pathWeight hn).trans_eq ?_) (le_ciInf fun p ↦ ?_)
  · rw [pathWeight_const, List.length_replicate]
  · have h := natAbs_pathEnd_sub_le 0 p.val i
    rw [p.property] at h
    rw [pathWeight_const]
    gcongr
    simpa using h

end TauCeti.FirstPassage
