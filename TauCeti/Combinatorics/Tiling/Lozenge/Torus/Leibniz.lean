/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Kasteleyn
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Leibniz expansion of the twisted Kasteleyn determinant

For `n₁, n₂ ≥ 1` reduce `ℤ²` modulo `L = n₁ℤ × n₂ℤ` onto the fundamental domain
`Fin n₁ × Fin n₂` (`torusIndex`, an additive homomorphism with kernel `L`). A choice of direction
`f u ∈ Fin 3` at every white face `W(u)` of the fundamental domain gives the `L`-periodic set of
edges `choiceTiling f`, the edges whose white face `W(q)` has direction `f (q mod L)`. Every white
face contains exactly one of its edges. The black face across `W(u)` along direction `k` is
`B(u + δ_k)` with `δ = (−e₂, e₁, 0)`, whose class is the column `torusColumn u k` of the twisted
Kasteleyn matrix; every black face contains exactly one edge of `choiceTiling f` exactly when
`u ↦ torusColumn u (f u)` is a bijection. Hence `choiceTiling f` is a torus tiling iff this map
is bijective (`isTorusTiling_choiceTiling_iff`), and every torus tiling `M` is
`choiceTiling (torusChoice M)` for the directions `torusChoice M` of its edges at the white faces
of the fundamental domain.

Expanding every entry of `K_{ab}` into its edge contributions, each `±w` at the column
`torusColumn u k`, the Leibniz formula `det K_{ab} = Σ_σ sgn σ ∏_u K_{ab}(u, σ u)` becomes a sum
over choices `f` for which `u ↦ torusColumn u (f u)` is a permutation, that is over torus tilings:
`det K_{ab}` is the sum, over the torus tilings `M`, of the sign
`torusTilingSign n₁ n₂ a b M ∈ {±1}` times the product of `w` over the edges of `M` at the white
faces of the fundamental domain (`det_twistedKasteleyn_eq_sum`). For an `L`-periodic weight this
product is the product of `w` over the edges of `M` with initial vertex in the fundamental domain,
the summand of `torusPartitionFunction` (`prod_edge_torusChoice_eq_prod`).

## Main definitions

* `TauCeti.torusIndex n₁ n₂ p`: the class of `p ∈ ℤ²` in `Fin n₁ × Fin n₂`.
* `TauCeti.torusColumn u k`: the column of the black face across `W(u)` along direction `k`.
* `TauCeti.choiceTiling f`, `TauCeti.torusChoice M`: the periodic edge set of a choice of
  directions, and the directions of a set of edges at the white faces of the fundamental domain.
* `TauCeti.torusTwist a b u k`: the twist sign of the contribution of direction `k` at `W(u)`.
* `TauCeti.torusTilingSign n₁ n₂ a b M`: the sign of the term of the torus tiling `M` in
  `det K_{ab}`.

## Main statements

* `TauCeti.isTorusTiling_choiceTiling_iff`: `choiceTiling f` is a torus tiling iff
  `u ↦ torusColumn u (f u)` is bijective.
* `TauCeti.IsTorusTiling.choiceTiling_torusChoice`: every torus tiling is `choiceTiling` of its
  directions.
* `TauCeti.det_twistedKasteleyn_eq_sum`: **the Leibniz expansion**, `det K_{ab}` as a signed sum
  over torus tilings of their weights.
* `TauCeti.torusTilingSign_eq_one_or_neg_one`: the signs are `±1`.
* `TauCeti.prod_edge_torusChoice_eq_prod`, `TauCeti.det_twistedKasteleyn_eq_sum_of_periodic`: for
  `L`-periodic weights the weight of a torus tiling is the product over its edges with initial
  vertex in the fundamental domain, the summand of `torusPartitionFunction`.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Definition 3.9 and the proof of Theorem 3.10.
* R. Kenyon, *Local statistics of lattice dimers*, Ann. Inst. H. Poincaré Probab. Statist. 33
  (1997), Section 4.1.
-/

public section

open Pointwise Fin.CommRing

namespace TauCeti

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-! ### Reduction modulo `L` -/

variable (n₁ n₂) in
/-- The class of `p ∈ ℤ²` modulo `L = n₁ℤ × n₂ℤ`, in the fundamental domain
`Fin n₁ × Fin n₂`. -/
def torusIndex (p : ℤ × ℤ) : Fin n₁ × Fin n₂ :=
  ((p.1 : Fin n₁), (p.2 : Fin n₂))

theorem torusIndex_def (p : ℤ × ℤ) : torusIndex n₁ n₂ p = ((p.1 : Fin n₁), (p.2 : Fin n₂)) :=
  (rfl)

@[simp] theorem torusIndex_add (p q : ℤ × ℤ) :
    torusIndex n₁ n₂ (p + q) = torusIndex n₁ n₂ p + torusIndex n₁ n₂ q := by
  simp [torusIndex_def]

@[simp] theorem torusIndex_sub (p q : ℤ × ℤ) :
    torusIndex n₁ n₂ (p - q) = torusIndex n₁ n₂ p - torusIndex n₁ n₂ q := by
  simp [torusIndex_def]

@[simp] theorem torusIndex_torusPoint (u : Fin n₁ × Fin n₂) :
    torusIndex n₁ n₂ (torusPoint u) = u := by
  simp [torusIndex_def, torusPoint_def]

/-- `p` and `q` have the same class exactly when they differ by an element of `L`. -/
theorem torusIndex_eq_torusIndex_iff {p q : ℤ × ℤ} :
    torusIndex n₁ n₂ p = torusIndex n₁ n₂ q ↔ ∃ m₁ m₂ : ℤ, p = (m₁ * n₁, m₂ * n₂) + q := by
  rw [← sub_eq_zero, ← torusIndex_sub, torusIndex_def, Prod.mk_eq_zero,
    CharP.intCast_eq_zero_iff (Fin n₁) n₁, CharP.intCast_eq_zero_iff (Fin n₂) n₂]
  constructor
  · rintro ⟨⟨m₁, h₁⟩, ⟨m₂, h₂⟩⟩
    simp only [Prod.fst_sub, Prod.snd_sub] at h₁ h₂
    refine ⟨m₁, m₂, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add]
      linarith
    · simp only [Prod.snd_add]
      linarith
  · rintro ⟨m₁, m₂, rfl⟩
    exact ⟨Dvd.intro_left m₁ (by simp), Dvd.intro_left m₂ (by simp)⟩

@[simp] theorem torusIndex_zero : torusIndex n₁ n₂ 0 = 0 := by
  simp [torusIndex_def]

/-- Edges of a torus tiling at points with the same class are in it together. -/
theorem IsTorusTiling.mem_iff_of_torusIndex_eq {M : Set TriEdge} (h : IsTorusTiling n₁ n₂ M)
    {p q : ℤ × ℤ} (hpq : torusIndex n₁ n₂ p = torusIndex n₁ n₂ q) (k : Fin 3) :
    (⟨p, k⟩ : TriEdge) ∈ M ↔ (⟨q, k⟩ : TriEdge) ∈ M := by
  obtain ⟨m₁, m₂, rfl⟩ := torusIndex_eq_torusIndex_iff.1 hpq
  rw [← TriEdge.vadd_mk, h.vadd_mem_iff]

/-! ### Choice tilings -/

/-- The offsets `δ = (−e₂, e₁, 0)`: the black face across `W(p)` along direction `k` is
`B(p + δ_k)`. -/
def acrossOffset : Fin 3 → ℤ × ℤ :=
  ![(0, -1), (1, 0), (0, 0)]

theorem across_mk_true_eq (p : ℤ × ℤ) (k : Fin 3) :
    (⟨p, true⟩ : TriFace).across k = ⟨p + acrossOffset k, false⟩ := by
  fin_cases k <;> simp [acrossOffset, sub_eq_add_neg]

/-- The column `u + δ_k` of the black face across `W(u)` along direction `k`. -/
def torusColumn (u : Fin n₁ × Fin n₂) (k : Fin 3) : Fin n₁ × Fin n₂ :=
  u + torusIndex n₁ n₂ (acrossOffset k)

theorem torusColumn_def (u : Fin n₁ × Fin n₂) (k : Fin 3) :
    torusColumn u k = u + torusIndex n₁ n₂ (acrossOffset k) :=
  (rfl)

@[simp] theorem torusColumn_zero (u : Fin n₁ × Fin n₂) : torusColumn u 0 = (u.1, u.2 - 1) := by
  simp [torusColumn_def, acrossOffset, torusIndex_def, Prod.ext_iff, sub_eq_add_neg]

@[simp] theorem torusColumn_one (u : Fin n₁ × Fin n₂) : torusColumn u 1 = (u.1 + 1, u.2) := by
  simp [torusColumn_def, acrossOffset, torusIndex_def, Prod.ext_iff]

@[simp] theorem torusColumn_two (u : Fin n₁ × Fin n₂) : torusColumn u 2 = u := by
  simp [torusColumn_def, acrossOffset, torusIndex_def, Prod.ext_iff]

variable (n₁ n₂) in
/-- The `L`-periodic set of edges given by a choice of direction `f u` at every white face `W(u)`
of the fundamental domain: the edges whose white face `W(q)` has direction `f (q mod L)`. -/
def choiceTiling (f : Fin n₁ × Fin n₂ → Fin 3) : Set TriEdge :=
  {e | e.k = f (torusIndex n₁ n₂ e.whiteFace.v)}

theorem mem_choiceTiling {f : Fin n₁ × Fin n₂ → Fin 3} {e : TriEdge} :
    e ∈ choiceTiling n₁ n₂ f ↔ e.k = f (torusIndex n₁ n₂ e.whiteFace.v) :=
  Iff.rfl

/-- An edge of the white face `W(p)` is in `choiceTiling f` iff its direction is
`f (p mod L)`. -/
theorem edge_true_mem_choiceTiling {f : Fin n₁ × Fin n₂ → Fin 3} (p : ℤ × ℤ) (k : Fin 3) :
    (⟨p, true⟩ : TriFace).edge k ∈ choiceTiling n₁ n₂ f ↔ k = f (torusIndex n₁ n₂ p) := by
  rw [mem_choiceTiling]
  fin_cases k <;> simp

/-- An edge of the black face `B(p)` along direction `k` is in `choiceTiling f` iff `k` is the
direction chosen at the white face across it, of class `p − δ_k`. -/
theorem edge_false_mem_choiceTiling {f : Fin n₁ × Fin n₂ → Fin 3} (p : ℤ × ℤ) (k : Fin 3) :
    (⟨p, false⟩ : TriFace).edge k ∈ choiceTiling n₁ n₂ f ↔
      k = f (torusIndex n₁ n₂ p - torusIndex n₁ n₂ (acrossOffset k)) := by
  rw [mem_choiceTiling, ← torusIndex_sub]
  fin_cases k <;> simp [acrossOffset, sub_eq_add_neg, Prod.mk_zero_zero]

/-- `choiceTiling f` is invariant under `L`. -/
theorem vadd_choiceTiling (f : Fin n₁ × Fin n₂ → Fin 3) (m₁ m₂ : ℤ) :
    (m₁ * n₁, m₂ * n₂) +ᵥ choiceTiling n₁ n₂ f = choiceTiling n₁ n₂ f := by
  ext e
  have hL : torusIndex n₁ n₂ ((m₁ * n₁, m₂ * n₂) : ℤ × ℤ) = 0 :=
    (torusIndex_eq_torusIndex_iff.2 ⟨m₁, m₂, (add_zero _).symm⟩).trans (by simp [torusIndex_def])
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_choiceTiling, mem_choiceTiling,
    TriEdge.whiteFace_vadd, TriFace.vadd_v, torusIndex_add, torusIndex_neg_eq hL, zero_add]
  rfl
where
  torusIndex_neg_eq {x : ℤ × ℤ} (hx : torusIndex n₁ n₂ x = 0) : torusIndex n₁ n₂ (-x) = 0 := by
    rw [← zero_sub, torusIndex_sub, hx, sub_zero]
    simp [torusIndex_def]

/-- For a choice `f`, the black face `B(p)` contains exactly one edge of `choiceTiling f` iff
exactly one white face of the fundamental domain is matched to the class of `p`. -/
private theorem existsUnique_edge_false_iff (f : Fin n₁ × Fin n₂ → Fin 3) (p : ℤ × ℤ) :
    (∃! k : Fin 3, (⟨p, false⟩ : TriFace).edge k ∈ choiceTiling n₁ n₂ f) ↔
      ∃! u, torusColumn u (f u) = torusIndex n₁ n₂ p := by
  simp_rw [edge_false_mem_choiceTiling]
  set P := torusIndex n₁ n₂ p
  constructor
  · rintro ⟨k, hk, hu⟩
    refine ⟨P - torusIndex n₁ n₂ (acrossOffset k), ?_, fun u hu' => ?_⟩
    · dsimp only
      rw [torusColumn_def, ← hk, sub_add_cancel]
    · have hfu : f u = f (P - torusIndex n₁ n₂ (acrossOffset (f u))) := by
        rw [← hu', torusColumn_def, add_sub_cancel_right]
      rw [← hu (f u) hfu, ← hu', torusColumn_def, add_sub_cancel_right]
  · rintro ⟨u, hu, huniq⟩
    refine ⟨f u, ?_, fun k hk => ?_⟩
    · dsimp only
      rw [← hu, torusColumn_def, add_sub_cancel_right]
    · have := huniq (P - torusIndex n₁ n₂ (acrossOffset k)) (by
        dsimp only
        rw [torusColumn_def, ← hk, sub_add_cancel])
      rw [hk, this]

/-- **`choiceTiling f` is a torus tiling iff `u ↦ torusColumn u (f u)` is a bijection.** -/
theorem isTorusTiling_choiceTiling_iff (f : Fin n₁ × Fin n₂ → Fin 3) :
    IsTorusTiling n₁ n₂ (choiceTiling n₁ n₂ f) ↔
      Function.Bijective fun u => torusColumn u (f u) := by
  have hfst : ((n₁ : ℤ), (0 : ℤ)) +ᵥ choiceTiling n₁ n₂ f = choiceTiling n₁ n₂ f := by
    simpa using vadd_choiceTiling f 1 0
  have hsnd : ((0 : ℤ), (n₂ : ℤ)) +ᵥ choiceTiling n₁ n₂ f = choiceTiling n₁ n₂ f := by
    simpa using vadd_choiceTiling f 0 1
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h P
    rw [← torusIndex_torusPoint P, ← existsUnique_edge_false_iff]
    exact (TriFace.existsUnique_mem_edges_iff _ _).1 (h.isTiling.existsUnique (Set.mem_univ _))
  · intro h
    refine isTorusTiling_def.2
      ⟨isTiling_def.2 ⟨fun _ _ _ _ => Set.mem_univ _, fun F _ => ?_⟩, hfst, hsnd⟩
    rw [TriFace.existsUnique_mem_edges_iff]
    obtain ⟨p, c⟩ := F
    cases c
    · exact (existsUnique_edge_false_iff f p).2 (h _)
    · simp_rw [edge_true_mem_choiceTiling]
      exact existsUnique_eq

open Classical in
variable (n₁ n₂) in
/-- The directions of a set of edges `M` at the white faces of the fundamental domain: the first
`k` with the edge of `W(u)` of direction `k` in `M` (`2` if there is none). -/
noncomputable def torusChoice (M : Set TriEdge) (u : Fin n₁ × Fin n₂) : Fin 3 :=
  if (⟨torusPoint u, true⟩ : TriFace).edge 0 ∈ M then 0
  else if (⟨torusPoint u, true⟩ : TriFace).edge 1 ∈ M then 1 else 2

omit [NeZero n₁] [NeZero n₂] in
/-- For a plane tiling, `torusChoice` picks the edge of `W(u)` in `M`. -/
theorem IsTiling.edge_torusChoice_mem {M : Set TriEdge} (h : IsTiling Set.univ M)
    (u : Fin n₁ × Fin n₂) {k : Fin 3} :
    (⟨torusPoint u, true⟩ : TriFace).edge k ∈ M ↔ k = torusChoice n₁ n₂ M u := by
  obtain ⟨j, hj, hu⟩ := (TriFace.existsUnique_mem_edges_iff _ M).1
    (h.existsUnique (Set.mem_univ (⟨torusPoint u, true⟩ : TriFace)))
  have hc : torusChoice n₁ n₂ M u = j := by
    classical
    rw [torusChoice]
    split_ifs with h0 h1
    · exact hu 0 h0
    · exact hu 1 h1
    · have hj0 : j ≠ 0 := fun e => h0 (e ▸ hj)
      have hj1 : j ≠ 1 := fun e => h1 (e ▸ hj)
      revert hj0 hj1
      fin_cases j <;> simp
  rw [hc]
  exact ⟨fun hk => hu k hk, fun hk => hk ▸ hj⟩

theorem torusChoice_choiceTiling (f : Fin n₁ × Fin n₂ → Fin 3) :
    torusChoice n₁ n₂ (choiceTiling n₁ n₂ f) = f := by
  funext u
  classical
  have := fun k => edge_true_mem_choiceTiling (f := f) (torusPoint u) k
  simp only [torusIndex_torusPoint] at this
  rw [torusChoice]
  split_ifs with h0 h1
  · exact ((this 0).1 h0)
  · exact ((this 1).1 h1)
  · have h0' := mt (this 0).2 h0
    have h1' := mt (this 1).2 h1
    revert h0' h1'
    generalize f u = j
    fin_cases j <;> simp

/-- **Every torus tiling is the choice tiling of its directions.** -/
theorem IsTorusTiling.choiceTiling_torusChoice {M : Set TriEdge} (h : IsTorusTiling n₁ n₂ M) :
    choiceTiling n₁ n₂ (torusChoice n₁ n₂ M) = M := by
  ext e
  have he : (⟨e.whiteFace.v, true⟩ : TriFace).edge e.k = e := by
    rw [← TriFace.mem_edges_iff_edge_eq, TriFace.mem_edges_iff]
    exact Or.inl (TriFace.ext rfl (TriEdge.whiteFace_isWhite e).symm)
  rw [mem_choiceTiling, ← h.isTiling.edge_torusChoice_mem]
  conv_rhs => rw [← he]
  simp only [TriFace.edge_mk_true]
  split_ifs
  · exact h.mem_iff_of_torusIndex_eq (by simp) _
  · exact h.mem_iff_of_torusIndex_eq (by simp) _

/-- The direction choice of a torus tiling makes `u ↦ torusColumn u (torusChoice M u)`
bijective. -/
theorem IsTorusTiling.bijective_torusColumn_torusChoice {M : Set TriEdge}
    (h : IsTorusTiling n₁ n₂ M) :
    Function.Bijective fun u => torusColumn u (torusChoice n₁ n₂ M u) := by
  rw [← isTorusTiling_choiceTiling_iff, h.choiceTiling_torusChoice]
  exact h

/-! ### The Leibniz expansion -/

/-- The twist sign of the contribution of direction `k` at `W(u)` to `K_{ab}`: `(−1)^b` for the
type-1 lozenge of `W(u)` when `u` is in the first row (it crosses the horizontal seam), `(−1)^a`
for the type-2 lozenge when `u` is in the last column (it crosses the vertical seam), and `1`
otherwise. -/
def torusTwist (a b : Fin 2) (u : Fin n₁ × Fin n₂) (k : Fin 3) : ℝ :=
  if k = 0 then (if (u.2 : ℕ) = 0 then (-1) ^ (b : ℕ) else 1)
  else if k = 1 then (if (u.1 : ℕ) + 1 = n₁ then (-1) ^ (a : ℕ) else 1) else 1

omit [NeZero n₁] [NeZero n₂] in
theorem torusTwist_def (a b : Fin 2) (u : Fin n₁ × Fin n₂) (k : Fin 3) :
    torusTwist a b u k = if k = 0 then (if (u.2 : ℕ) = 0 then (-1) ^ (b : ℕ) else 1)
      else if k = 1 then (if (u.1 : ℕ) + 1 = n₁ then (-1) ^ (a : ℕ) else 1) else 1 :=
  (rfl)

omit [NeZero n₁] [NeZero n₂] in
/-- The twist signs are `±1`. -/
theorem torusTwist_eq_one_or_neg_one (a b : Fin 2) (u : Fin n₁ × Fin n₂) (k : Fin 3) :
    torusTwist a b u k = 1 ∨ torusTwist a b u k = -1 := by
  have hc : ∀ c : Fin 2, ((-1 : ℝ) ^ (c : ℕ) = 1 ∨ (-1 : ℝ) ^ (c : ℕ) = -1) := fun c => by
    fin_cases c <;> simp
  rw [torusTwist_def]
  split_ifs <;> simp [hc]

/-- **The entries of `K_{ab}` as sums of edge contributions**: the entry at `(W(u), B(c))` is the
sum, over the directions `k` with `torusColumn u k = c`, of the signed weight
`torusTwist a b u k * w(e)` of the edge `e` of `W(u)` of direction `k`. -/
theorem twistedKasteleyn_apply_eq_sum (w : TriEdge → ℝ) (a b : Fin 2) (u c : Fin n₁ × Fin n₂) :
    twistedKasteleyn n₁ n₂ w a b u c = ∑ k : Fin 3,
      if c = torusColumn u k then
        torusTwist a b u k * w ((⟨torusPoint u, true⟩ : TriFace).edge k) else 0 := by
  rw [twistedKasteleyn_apply, Fin.sum_univ_three]
  simp only [torusColumn_zero, torusColumn_one, torusColumn_two, torusTwist_def,
    TriFace.edge_mk_true]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, one_mul]
  ring

variable (n₁ n₂) in
/-- The sign of the term of `M` in `det K_{ab}`: the sign of the permutation
`u ↦ torusColumn u (torusChoice M u)` times the twist signs of the edges of `M` at the white faces
of the fundamental domain (and `0` if that map is not a bijection, which happens only when `M`
is not a torus tiling). -/
noncomputable def torusTilingSign (a b : Fin 2) (M : Set TriEdge) : ℝ :=
  if h : Function.Bijective (fun u => torusColumn u (torusChoice n₁ n₂ M u)) then
    ((Equiv.Perm.sign (Equiv.ofBijective _ h) : ℤ) : ℝ) *
      ∏ u, torusTwist a b u (torusChoice n₁ n₂ M u)
  else 0

/-- **The sign of a torus tiling is `±1`.** -/
theorem torusTilingSign_eq_one_or_neg_one (a b : Fin 2) {M : Set TriEdge}
    (h : IsTorusTiling n₁ n₂ M) :
    torusTilingSign n₁ n₂ a b M = 1 ∨ torusTilingSign n₁ n₂ a b M = -1 := by
  rw [torusTilingSign, dite_eq_left h.bijective_torusColumn_torusChoice]
  have hp : ∀ s : Finset (Fin n₁ × Fin n₂),
      (∏ u ∈ s, torusTwist a b u (torusChoice n₁ n₂ M u) = 1 ∨
        ∏ u ∈ s, torusTwist a b u (torusChoice n₁ n₂ M u) = -1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      rw [Finset.prod_cons]
      rcases torusTwist_eq_one_or_neg_one a b x (torusChoice n₁ n₂ M x) with h₁ | h₁ <;>
        rcases ih with h₂ | h₂ <;> simp [h₁, h₂]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective _
    h.bijective_torusColumn_torusChoice)) with hs | hs <;>
    rcases hp Finset.univ with hq | hq <;> simp [hs, hq]

/-- The Leibniz formula with the entries expanded into edge contributions: `det K_{ab}` is the sum,
over the choices `f` of a direction at every white face for which `u ↦ torusColumn u (f u)` is a
permutation, of its sign times the product of the signed weights. -/
private theorem det_twistedKasteleyn_eq_sum_choice (w : TriEdge → ℝ) (a b : Fin 2) :
    (twistedKasteleyn n₁ n₂ w a b).det = ∑ f : Fin n₁ × Fin n₂ → Fin 3,
      if h : Function.Bijective (fun u => torusColumn u (f u)) then
        ((Equiv.Perm.sign (Equiv.ofBijective _ h) : ℤ) : ℝ) *
          ∏ u, torusTwist a b u (f u) * w ((⟨torusPoint u, true⟩ : TriFace).edge (f u))
      else 0 := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, twistedKasteleyn_apply_eq_sum, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Fintype.prod_ite_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single (Equiv.ofBijective _ h)]
    · simp
    · intro σ _ hσ
      rw [ite_eq_right]
      · simp
      · intro hall
        exact hσ (Equiv.ext hall)
    · simp
  · refine Finset.sum_eq_zero fun σ _ => ?_
    rw [ite_eq_right, mul_zero]
    intro hall
    exact h (by
      have : (fun u => torusColumn u (f u)) = σ := funext fun u => (hall u).symm
      rw [this]
      exact σ.bijective)

/-- **The Leibniz expansion of the twisted Kasteleyn determinant.** Expanding every entry of
`K_{ab}` into its edge contributions, `det K_{ab}` is the sum, over the torus tilings `M`, of the
sign `torusTilingSign n₁ n₂ a b M = ±1` times the product of `w` over the edges of `M` at the white
faces of the fundamental domain. -/
theorem det_twistedKasteleyn_eq_sum (w : TriEdge → ℝ) (a b : Fin 2) :
    (twistedKasteleyn n₁ n₂ w a b).det =
      ∑ M ∈ (finite_setOf_isTorusTiling (NeZero.pos n₁) (NeZero.pos n₂)).toFinset,
        torusTilingSign n₁ n₂ a b M *
          ∏ u, w ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)) := by
  classical
  rw [det_twistedKasteleyn_eq_sum_choice, ← Finset.sum_filter_of_ne (p := fun f =>
    Function.Bijective (fun u => torusColumn u (f u))) (fun f _ hf => by
      by_contra h
      exact hf (dite_eq_right h))]
  refine Finset.sum_nbij' (choiceTiling n₁ n₂) (torusChoice n₁ n₂) (fun f hf => ?_)
    (fun M hM => ?_) (fun f _ => torusChoice_choiceTiling f) (fun M hM => ?_) (fun f hf => ?_)
  · simpa [isTorusTiling_choiceTiling_iff] using hf
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      IsTorusTiling.bijective_torusColumn_torusChoice ((Set.Finite.mem_toFinset _).1 hM)⟩
  · exact ((Set.Finite.mem_toFinset _).1 hM).choiceTiling_torusChoice
  · have hb := (Finset.mem_filter.1 hf).2
    rw [dite_eq_left hb, torusTilingSign, torusChoice_choiceTiling, dite_eq_left hb, mul_assoc,
      Finset.prod_mul_distrib]

/-! ### Periodic weights -/

/-- A point of the fundamental domain is the representative of its class. -/
theorem torusPoint_torusIndex_of_mem {p : ℤ × ℤ} (hp : p ∈ torusDomain n₁ n₂) :
    torusPoint (torusIndex n₁ n₂ p) = p := by
  obtain ⟨m₁, m₂, hm⟩ := torusIndex_eq_torusIndex_iff.1
    (torusIndex_torusPoint (torusIndex n₁ n₂ p)).symm
  have hq := torusPoint_mem_torusDomain (torusIndex n₁ n₂ p)
  set q := torusPoint (torusIndex n₁ n₂ p)
  rw [mem_torusDomain] at hp hq
  have h₁ : p.1 = m₁ * n₁ + q.1 := congrArg Prod.fst hm
  have h₂ : p.2 = m₂ * n₂ + q.2 := congrArg Prod.snd hm
  have e₁ : m₁ = 0 := by
    rcases lt_trichotomy m₁ 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  have e₂ : m₂ = 0 := by
    rcases lt_trichotomy m₂ 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  exact Prod.ext (by rw [h₁, e₁]; ring) (by rw [h₂, e₂]; ring)

/-- The representative in the fundamental domain of an edge: same direction, initial vertex
reduced modulo `L`. -/
private def torusRep (e : TriEdge) : TriEdge :=
  ⟨torusPoint (torusIndex n₁ n₂ e.v), e.k⟩

open Classical in
/-- **The weight of a torus tiling for a periodic weight.** For an `L`-periodic `w`, the product
of `w` over the edges of a torus tiling `M` at the white faces of the fundamental domain is the
product of `w` over the edges of `M` with initial vertex in the fundamental domain, the summand of
`torusPartitionFunction`. -/
theorem prod_edge_torusChoice_eq_prod {M : Set TriEdge} (h : IsTorusTiling n₁ n₂ M)
    {w : TriEdge → ℝ} (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) :
    ∏ u, w ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)) =
      ∏ e ∈ (finite_setOf_v_mem_torusDomain n₁ n₂).toFinset.filter (· ∈ M), w e := by
  classical
  have hrep : ∀ e : TriEdge, torusIndex n₁ n₂ (torusRep (n₁ := n₁) (n₂ := n₂) e).v =
      torusIndex n₁ n₂ e.v := fun e => torusIndex_torusPoint _
  refine Finset.prod_nbij' (fun u => torusRep (n₁ := n₁) (n₂ := n₂)
      ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)))
    (fun e => torusIndex n₁ n₂ e.whiteFace.v) (fun u _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun u _ => ?_) (fun e he => ?_) (fun u _ => ?_)
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨torusPoint_mem_torusDomain _, ?_⟩
    rw [torusRep, h.mem_iff_of_torusIndex_eq (torusIndex_torusPoint _)]
    exact (h.isTiling.edge_torusChoice_mem u).2 rfl
  · simp only [torusRep, TriFace.edge_mk_true, TriEdge.whiteFace_mk]
    split_ifs <;> simp
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at he
    have hk : e.k = torusChoice n₁ n₂ M (torusIndex n₁ n₂ e.whiteFace.v) := by
      have := he.2
      rw [← h.choiceTiling_torusChoice] at this
      exact this
    rw [← hk]
    obtain ⟨⟨x, y⟩, k⟩ := e
    simp only [torusRep, TriFace.edge_mk_true, TriEdge.whiteFace_mk]
    split_ifs with h₁
    · subst h₁
      simp only [sub_add_cancel, torusIndex_sub, torusIndex_add, torusIndex_torusPoint]
      rw [torusPoint_torusIndex_of_mem he.1]
    · simp only [torusIndex_torusPoint]
      rw [torusPoint_torusIndex_of_mem he.1]
  · obtain ⟨m₁, m₂, hm⟩ := torusIndex_eq_torusIndex_iff.1 (hrep
      ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)))
    have : torusRep (n₁ := n₁) (n₂ := n₂)
        ((⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u)) =
        (m₁ * n₁, m₂ * n₂) +ᵥ (⟨torusPoint u, true⟩ : TriFace).edge (torusChoice n₁ n₂ M u) :=
      TriEdge.ext hm rfl
    rw [this, hw]

open Classical in
/-- **The Leibniz expansion for periodic weights.** For an `L`-periodic weight `w`, `det K_{ab}`
is the sum, over the torus tilings `M`, of `torusTilingSign n₁ n₂ a b M = ±1` times the product of
`w` over the edges of `M` with initial vertex in the fundamental domain. -/
theorem det_twistedKasteleyn_eq_sum_of_periodic {w : TriEdge → ℝ}
    (hw : ∀ (m₁ m₂ : ℤ) (e : TriEdge), w ((m₁ * n₁, m₂ * n₂) +ᵥ e) = w e) (a b : Fin 2) :
    (twistedKasteleyn n₁ n₂ w a b).det =
      ∑ M ∈ (finite_setOf_isTorusTiling (NeZero.pos n₁) (NeZero.pos n₂)).toFinset,
        torusTilingSign n₁ n₂ a b M *
          ∏ e ∈ (finite_setOf_v_mem_torusDomain n₁ n₂).toFinset.filter (· ∈ M), w e := by
  classical
  rw [det_twistedKasteleyn_eq_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [prod_edge_torusChoice_eq_prod ((Set.Finite.mem_toFinset _).1 hM) hw]

end TauCeti
