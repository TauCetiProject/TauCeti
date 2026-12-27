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
satisfies the triangle inequality and is covariant under translations of the weights. These are
the properties that make `n ↦ T(0, n e₀)` a subadditive process over the translation by `e₀`.

## Main definitions

* `TauCeti.FirstPassage.translateWeights z`: the translation of the edge weights by `z`.
* `TauCeti.FirstPassage.stepVec i b`: the unit step `eᵢ` (for `b = true`) or `-eᵢ`.
* `TauCeti.FirstPassage.pathEnd x p`: the endpoint of the path from `x` with the steps `p`.
* `TauCeti.FirstPassage.pathWeight τ x p`: the total weight of the edges that path crosses.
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
* `TauCeti.FirstPassage.passageTime_translate`: translating the weights by `z` translates the
  passage times by `z`.
* `TauCeti.FirstPassage.passageTime_comp_equiv`: covariance under coordinate equivalences.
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

/-- The travel time of the lattice path from `x` with the given steps, for edge weights `τ`: the
sum of the weights of the edges crossed. The edge `(i, z)` joins `z` and `z + eᵢ`. -/
def pathWeight (τ : ι × (ι → ℤ) → ℝ≥0) : (ι → ℤ) → List (ι × Bool) → ℝ≥0
  | _, [] => 0
  | x, s :: p => τ (s.1, if s.2 then x else x - Pi.single s.1 1) +
      pathWeight τ (x + stepVec s.1 s.2) p

variable (τ : ι × (ι → ℤ) → ℝ≥0)

@[simp]
theorem pathWeight_nil (x : ι → ℤ) : pathWeight τ x [] = 0 := (rfl)

@[simp]
theorem pathWeight_cons (x : ι → ℤ) (s : ι × Bool) (p : List (ι × Bool)) :
    pathWeight τ x (s :: p) = τ (s.1, if s.2 then x else x - Pi.single s.1 1) +
      pathWeight τ (x + stepVec s.1 s.2) p := (rfl)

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
  induction p generalizing x with
  | nil => simp
  | cons s p ih =>
    obtain ⟨i, b⟩ := s
    cases b <;> simp [ih, add_right_comm, sub_add_eq_add_sub]

/-- The reverse of a path, with every step reversed, has the same travel time. -/
@[simp]
theorem pathWeight_reverse (x : ι → ℤ) (p : List (ι × Bool)) :
    pathWeight τ (pathEnd x p) (p.map fun s ↦ (s.1, !s.2)).reverse = pathWeight τ x p := by
  induction p generalizing x with
  | nil => simp
  | cons s p ih =>
    obtain ⟨i, b⟩ := s
    cases b <;> simp [ih, add_comm, sub_eq_add_neg]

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

/-- Reindexing the coordinates of both endpoints amounts to reindexing all edge weights.
The new axis of a step in direction `i` is `σ.symm i`. -/
theorem passageTime_comp_equiv {κ : Type*} [DecidableEq κ]
    (τ : κ × (κ → ℤ) → ℝ≥0) (σ : κ ≃ ι) (x y : ι → ℤ) :
    passageTime τ (x ∘ σ) (y ∘ σ) =
      passageTime (fun e ↦ τ (σ.symm e.1, e.2 ∘ σ)) x y := by
  let e := σ.symm.prodCongr (Equiv.refl Bool)
  have hstep (i : ι) (b : Bool) : stepVec i b ∘ σ = stepVec (σ.symm i) b := by
    cases b <;> simp only [stepVec_true, stepVec_false, Pi.neg_comp, Pi.single_comp_equiv]
  have hend (x : ι → ℤ) (p : List (ι × Bool)) :
      pathEnd (x ∘ σ) (p.map e) = pathEnd x p ∘ σ := by
    induction p generalizing x with
    | nil => simp
    | cons s p ih =>
      rw [List.map_cons, pathEnd_cons, pathEnd_cons]
      simpa only [Pi.add_comp, hstep, e, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        Equiv.refl_apply] using ih (x + stepVec s.1 s.2)
  have hweight (p : List (ι × Bool)) : pathWeight τ (x ∘ σ) (p.map e) =
      pathWeight (fun a ↦ τ (σ.symm a.1, a.2 ∘ σ)) x p := by
    induction p generalizing x with
    | nil => simp
    | cons s p ih =>
      have hr := ih (x + stepVec s.1 s.2)
      rw [Pi.add_comp, hstep] at hr
      rw [List.map_cons, pathWeight_cons, pathWeight_cons]
      refine congrArg₂ (· + ·) ?_ hr
      rcases s with ⟨i, _ | _⟩ <;>
        simp [e, Equiv.prodCongr_apply, Pi.sub_comp, Pi.single_comp_equiv]
  rw [passageTime_def, passageTime_def, eq_comm]
  -- The list equivalence acts by mapping the equivalence of steps.
  have he (p : List (ι × Bool)) : e.listEquivOfEquiv p = p.map e := rfl
  refine (e.listEquivOfEquiv.subtypeEquiv fun p ↦ ?_).iInf_congr fun p ↦ ?_
  · rw [he, hend, σ.surjective.injective_comp_right.eq_iff]
  · exact hweight p.val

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
