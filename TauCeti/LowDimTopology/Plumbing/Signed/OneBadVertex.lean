/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Contraction.Linear.CompletedMatching
public import TauCeti.LowDimTopology.Plumbing.Cube.Weight.Recursion
public import TauCeti.LowDimTopology.Plumbing.Signed.Completed
public import TauCeti.LowDimTopology.Plumbing.Weight.OneBadVertex
import TauCeti.Data.Finset.Basic

/-!
# The reduction theorem for the lattice complex of a plumbing tree with at most one bad vertex

Let `P` be a plumbing tree and `b` a vertex, such that every other vertex has framing at most minus
its degree; that is, no vertex other than `b` is bad. The framing of `b` is arbitrary. This file
contracts the completed oriented lattice complex of `P` over `R[[U]]`, whose generators are all the
cubes `(y, E)` of the lattice `ℤ^V`, onto chains on a much smaller set of generators: the cubes
`(x(c), ∅)` and `(x(c), {b})`, for `c ∈ ℤ`, where `x(c)` is a lattice point with coordinate `c` at
`b`. This is the reduction theorem of László and Némethi for one bad vertex, at the level of chain
complexes and for every coefficient ring. In particular, the complex is homotopy equivalent to one
concentrated in degrees zero and one.

## The matching

The contraction comes from an acyclic matching of the cubes (`TauCeti.IsAcyclicMatching`), in which
partners have equal weight, so that the coefficient between them is a sign. Let `x(c)` be the
minimal points of the fibres `{y | y_b = c}` of
`TauCeti.PlumbingGraph.exists_forall_characteristicWeight_add_single_le`. Let `(y, E)` be a cube and
`c = y_b`.

* If `y ≱ x(c)`, the cube is *low*. There is a direction `v ≠ b`, depending only on `y`, with
  `χ_k(y + E_v) ≤ χ_k(y)`. The partner is obtained by adjoining `v` to `E` or removing it from `E`,
  with the base `y` unchanged.
* If `y ≥ x(c)`, let `t = y + ∑ E_u`, summed over the directions `u ≠ b` in `E`. If `t ≠ x(c)`,
  there is a direction `v ≠ b`, depending only on `t`, with `χ_k(t - E_v) ≤ χ_k(t)`, strictly if `v`
  is adjacent to `b`. The partner is obtained by adjoining `v` to `E` or removing it from `E`, with
  the vertex `t` unchanged.
* If `t = x(c)`, then `y = x(c)` and `E ⊆ {b}`, and the cube is critical.

To see that the matching is acyclic, pass from a cube to a coface and then to the partner of the
coface. Either `b` is a new direction, or the cube becomes low, or it is low before and after and
its base `y` decreases, or it is not low before or after and its vertex `t` increases. In the last
two cases the coordinate at `b` does not change, and the weights of `y` and `t` stay bounded; so
this can happen only finitely often, because the weight is proper on the fibres.

## Main results

* `TauCeti.PlumbingGraph.exists_linearSpecialContraction_completedSignedLatticeDifferential`: the
  contraction of the completed oriented lattice complex onto the chains on the critical cubes.

## References

* T. László and A. Némethi, *Reduction theorem for lattice cohomology*,
  [arXiv:1302.4716](https://arxiv.org/abs/1302.4716).
* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841).
-/

open Finset Polynomial

open scoped symmDiff

namespace TauCeti

namespace PlumbingGraph

/-! ### The matching of the cubes -/

section Flip

variable {V : Type*} [DecidableEq V]

/-- The vertex of a cube furthest from its base in the directions other than `b`. -/
private noncomputable def top (b : V) (C : PlumbingCube V) : V → ℤ :=
  cubeVertex C.base (C.directions.erase b)

private theorem top_apply (b : V) (C : PlumbingCube V) (i : V) :
    top b C i = C.base i + if i ≠ b ∧ i ∈ C.directions then 1 else 0 := by
  simp [top, cubeVertex_apply]

private theorem top_self (b : V) (C : PlumbingCube V) : top b C b = C.base b := by
  simp [top_apply]

/-- Adjoin or remove the direction `v`, keeping the base. -/
private def flipLower (v : V) (C : PlumbingCube V) : PlumbingCube V :=
  ⟨C.base, C.directions ∆ {v}⟩

/-- Adjoin or remove the direction `v`, keeping the vertex furthest from the base. -/
private def flipUpper (v : V) (C : PlumbingCube V) : PlumbingCube V :=
  ⟨if v ∈ C.directions then C.base + Pi.single v 1 else C.base - Pi.single v 1,
    C.directions ∆ {v}⟩

private theorem flipLower_flipLower (v : V) (C : PlumbingCube V) :
    flipLower v (flipLower v C) = C := by
  ext1 <;> simp [flipLower]

private theorem flipUpper_flipUpper (v : V) (C : PlumbingCube V) :
    flipUpper v (flipUpper v C) = C := by
  by_cases hv : v ∈ C.directions <;> ext1 <;> simp [flipUpper, hv, mem_symmDiff]

private theorem top_flipUpper {v b : V} (hvb : v ≠ b) (C : PlumbingCube V) :
    top b (flipUpper v C) = top b C := by
  ext i
  by_cases hv : v ∈ C.directions <;> by_cases hi : i = v <;> by_cases hib : i = b <;>
    simp_all [flipUpper, top_apply, mem_symmDiff]

private theorem base_le_top (C : PlumbingCube V) : C.base ≤ top b C := fun i ↦ by
  rw [top_apply]
  split_ifs <;> lia

private theorem card_symmDiff_singleton (E : Finset V) (v : V) :
    #(E ∆ {v}) = #E + 1 ∨ #E = #(E ∆ {v}) + 1 := by
  by_cases hv : v ∈ E
  · rw [symmDiff_singleton, ite_eq_left hv]
    exact .inr (card_erase_add_one hv).symm
  · rw [symmDiff_singleton, ite_eq_right hv]
    exact .inl (card_insert_of_notMem hv)

private theorem card_lt_card_symmDiff_singleton_iff {E : Finset V} {v : V} :
    #E < #(E ∆ {v}) ↔ v ∉ E := by
  by_cases hv : v ∈ E
  · simp [symmDiff_singleton, hv]
  · simp [symmDiff_singleton, hv]

private theorem card_symmDiff_singleton_lt_card_iff {E : Finset V} {v : V} :
    #(E ∆ {v}) < #E ↔ v ∈ E := by
  have h₁ := card_lt_card_symmDiff_singleton_iff (E := E) (v := v)
  have h₂ := card_symmDiff_singleton E v
  by_cases hv : v ∈ E <;> simp_all <;> lia

end Flip

section Matching

variable {V : Type*} [DecidableEq V] [Fintype V] {P : PlumbingGraph V}

/-- The choices behind the matching of the cubes: a lattice point `pt c` on each fibre `y_b = c`, a
direction `up y` along which the weight can be descended from a point `y` of the fibre not above
`pt c`, and a direction `-down t` along which it can be descended from a point `t` above `pt c`. -/
private structure Descent (P : PlumbingGraph V) (k : P.characteristicVectors) (b : V) where
  pt : ℤ → V → ℤ
  pt_apply : ∀ c, pt c b = c
  up : (V → ℤ) → V
  up_ne : ∀ y, ¬pt (y b) ≤ y → up y ≠ b
  up_le : ∀ y, ¬pt (y b) ≤ y →
    P.characteristicWeight k (y + Pi.single (up y) 1) ≤ P.characteristicWeight k y
  down : (V → ℤ) → V
  down_ne : ∀ t, pt (t b) ≤ t → pt (t b) ≠ t → down t ≠ b
  down_lt : ∀ t, pt (t b) ≤ t → pt (t b) ≠ t → pt (t b) (down t) < t (down t)
  down_le : ∀ t, pt (t b) ≤ t → pt (t b) ≠ t →
    P.characteristicWeight k (t - Pi.single (down t) 1) +
      (if P.toSimpleGraph.Adj b (down t) then 1 else 0) ≤ P.characteristicWeight k t

private theorem nonempty_descent (hT : P.toSimpleGraph.IsTree) {b : V}
    (hP : ∀ v ≠ b, P.weight v + P.toSimpleGraph.degree v ≤ 0) (k : P.characteristicVectors) :
    Nonempty (Descent P k b) := by
  choose pt hpt hlt hup using exists_forall_characteristicWeight_add_single_le hT hP k
  have hdown (t : V → ℤ) (h₁ : pt (t b) ≤ t) (h₂ : pt (t b) ≠ t) :=
    exists_characteristicWeight_sub_single_le hT hP k (hlt (t b)) h₁ (hpt _) h₂
  have : Nonempty V := ⟨b⟩
  refine ⟨⟨pt, hpt, fun y ↦ Classical.epsilon fun v ↦ v ≠ b ∧ y v < pt (y b) v ∧
      P.characteristicWeight k (y + Pi.single v 1) ≤ P.characteristicWeight k y, ?_, ?_,
    fun t ↦ Classical.epsilon fun v ↦ v ≠ b ∧ pt (t b) v < t v ∧
      P.characteristicWeight k (t - Pi.single v 1) +
        (if P.toSimpleGraph.Adj b v then 1 else 0) ≤ P.characteristicWeight k t, ?_, ?_, ?_⟩⟩
  · exact fun y hy ↦ (Classical.epsilon_spec (hup _ y rfl hy)).1
  · exact fun y hy ↦ (Classical.epsilon_spec (hup _ y rfl hy)).2.2
  · exact fun t h₁ h₂ ↦ (Classical.epsilon_spec (hdown t h₁ h₂)).1
  · exact fun t h₁ h₂ ↦ (Classical.epsilon_spec (hdown t h₁ h₂)).2.1
  · exact fun t h₁ h₂ ↦ (Classical.epsilon_spec (hdown t h₁ h₂)).2.2

variable {k : P.characteristicVectors} {b : V}

private theorem characteristicWeight_flipLower {v : V} {C : PlumbingCube V}
    (h : P.characteristicWeight k (C.base + Pi.single v 1) ≤ P.characteristicWeight k C.base) :
    PlumbingCube.characteristicWeight P k (flipLower v C) =
      PlumbingCube.characteristicWeight P k C := by
  obtain ⟨y, E⟩ := C
  simp only [flipLower, PlumbingCube.characteristicWeight_mk]
  by_cases hv : v ∈ E
  · rw [symmDiff_singleton, ite_eq_left hv, ← characteristicCubeWeight_insert_eq_of_le
      (notMem_erase v E) h, insert_erase hv]
  · rw [symmDiff_singleton, ite_eq_right hv, characteristicCubeWeight_insert_eq_of_le hv h]

private theorem characteristicWeight_flipUpper {v : V} (hvb : v ≠ b) {C : PlumbingCube V}
    (h : P.characteristicWeight k (top b C - Pi.single v 1) +
      (if P.toSimpleGraph.Adj b v then 1 else 0) ≤ P.characteristicWeight k (top b C)) :
    PlumbingCube.characteristicWeight P k (flipUpper v C) =
      PlumbingCube.characteristicWeight P k C := by
  have key {C : PlumbingCube V} (hv : v ∉ C.directions)
      (h : P.characteristicWeight k (top b C - Pi.single v 1) +
        (if P.toSimpleGraph.Adj b v then 1 else 0) ≤ P.characteristicWeight k (top b C)) :
      PlumbingCube.characteristicWeight P k (flipUpper v C) =
        PlumbingCube.characteristicWeight P k C := by
    obtain ⟨y, E⟩ := C
    simp only at hv
    simp only [flipUpper, PlumbingCube.characteristicWeight_mk, hv, ite_false,
      symmDiff_singleton]
    exact characteristicCubeWeight_sub_single_insert_eq_of_le hv hvb h
  by_cases hv : v ∈ C.directions
  · have h' := key (C := flipUpper v C) (by simp [flipUpper, hv, mem_symmDiff])
      (by rwa [top_flipUpper hvb])
    rw [← h', flipUpper_flipUpper]
  · exact key hv h

namespace Descent

variable (A : Descent P k b)

/-- A cube is low when its base is not above the chosen point of its fibre. -/
private def IsLow (C : PlumbingCube V) : Prop := ¬A.pt (C.base b) ≤ C.base

open scoped Classical in
/-- The partner of a cube. A low cube is flipped with its base fixed; any other cube is flipped with
its vertex furthest from the base fixed, unless this vertex is the chosen point of its fibre. -/
private noncomputable def partner (C : PlumbingCube V) : PlumbingCube V :=
  if A.IsLow C then flipLower (A.up C.base) C
  else if A.pt (C.base b) = top b C then C
  else flipUpper (A.down (top b C)) C

private theorem partner_of_isLow {C : PlumbingCube V} (hC : A.IsLow C) :
    A.partner C = flipLower (A.up C.base) C := by
  rw [partner, ite_eq_left hC]

private theorem partner_of_eq {C : PlumbingCube V} (hC : ¬A.IsLow C)
    (h : A.pt (C.base b) = top b C) : A.partner C = C := by
  rw [partner, ite_eq_right hC, ite_eq_left h]

private theorem partner_of_ne {C : PlumbingCube V} (hC : ¬A.IsLow C)
    (h : A.pt (C.base b) ≠ top b C) : A.partner C = flipUpper (A.down (top b C)) C := by
  rw [partner, ite_eq_right hC, ite_eq_right h]

variable {A} in
private theorem pt_le_top {C : PlumbingCube V} (hC : ¬A.IsLow C) :
    A.pt (top b C b) ≤ top b C := by
  rw [top_self]
  exact (not_not.1 hC).trans (base_le_top C)

private theorem down_ne_top {C : PlumbingCube V} (hC : ¬A.IsLow C)
    (h : A.pt (C.base b) ≠ top b C) : A.down (top b C) ≠ b :=
  A.down_ne _ (pt_le_top hC) (by rwa [top_self])

/-- Flipping a cube which is not low with its furthest vertex fixed keeps it from being low. -/
private theorem not_isLow_flipUpper {C : PlumbingCube V} (hC : ¬A.IsLow C)
    (h : A.pt (C.base b) ≠ top b C) : ¬A.IsLow (flipUpper (A.down (top b C)) C) := by
  have hvb := A.down_ne_top hC h
  have hlt := A.down_lt _ (pt_le_top hC) (by rwa [top_self])
  rw [top_self] at hlt
  have hle := not_not.1 hC
  rw [IsLow, not_not, ← top_self, top_flipUpper hvb, top_self]
  intro i
  have hi := hle i
  rw [top_apply] at hlt
  by_cases hv : A.down (top b C) ∈ C.directions <;> by_cases hiv : i = A.down (top b C) <;>
    simp_all [flipUpper] <;> lia

private theorem isLow_partner_iff (C : PlumbingCube V) : A.IsLow (A.partner C) ↔ A.IsLow C := by
  by_cases hC : A.IsLow C
  · rw [A.partner_of_isLow hC]
    exact Iff.rfl
  · by_cases h : A.pt (C.base b) = top b C
    · rw [A.partner_of_eq hC h]
    · rw [A.partner_of_ne hC h]
      exact iff_of_false (A.not_isLow_flipUpper hC h) hC

private theorem base_partner {C : PlumbingCube V} (hC : A.IsLow C) :
    (A.partner C).base = C.base := by
  rw [A.partner_of_isLow hC, flipLower]

private theorem top_partner {C : PlumbingCube V} (hC : ¬A.IsLow C) :
    top b (A.partner C) = top b C := by
  by_cases h : A.pt (C.base b) = top b C
  · rw [A.partner_of_eq hC h]
  · rw [A.partner_of_ne hC h, top_flipUpper (A.down_ne_top hC h)]

private theorem base_partner_apply (C : PlumbingCube V) : (A.partner C).base b = C.base b := by
  by_cases hC : A.IsLow C
  · rw [A.base_partner hC]
  · rw [← top_self, A.top_partner hC, top_self]

private theorem mem_directions_partner (C : PlumbingCube V) :
    b ∈ (A.partner C).directions ↔ b ∈ C.directions := by
  by_cases hC : A.IsLow C
  · rw [A.partner_of_isLow hC]
    simp [flipLower, mem_symmDiff, (A.up_ne _ hC).symm]
  · by_cases h : A.pt (C.base b) = top b C
    · rw [A.partner_of_eq hC h]
    · rw [A.partner_of_ne hC h]
      simp [flipUpper, mem_symmDiff, (A.down_ne_top hC h).symm]

private theorem characteristicWeight_partner (C : PlumbingCube V) :
    PlumbingCube.characteristicWeight P k (A.partner C) =
      PlumbingCube.characteristicWeight P k C := by
  by_cases hC : A.IsLow C
  · rw [A.partner_of_isLow hC, characteristicWeight_flipLower (A.up_le _ hC)]
  · by_cases h : A.pt (C.base b) = top b C
    · rw [A.partner_of_eq hC h]
    · rw [A.partner_of_ne hC h, characteristicWeight_flipUpper (A.down_ne_top hC h)
        (A.down_le _ (pt_le_top hC) (by rwa [top_self]))]

private theorem partner_partner (C : PlumbingCube V) : A.partner (A.partner C) = C := by
  by_cases hC : A.IsLow C
  · rw [A.partner_of_isLow ((A.isLow_partner_iff C).2 hC), A.base_partner hC,
      A.partner_of_isLow hC, flipLower_flipLower]
  · by_cases h : A.pt (C.base b) = top b C
    · rw [A.partner_of_eq hC h, A.partner_of_eq hC h]
    · rw [A.partner_of_ne (by rwa [A.isLow_partner_iff])
        (by rwa [A.base_partner_apply, A.top_partner hC]), A.top_partner hC,
        A.partner_of_ne hC h, flipUpper_flipUpper]

private theorem card_directions_partner {C : PlumbingCube V} (h₀ : A.partner C ≠ C) :
    #(A.partner C).directions = #C.directions + 1 ∨
      #C.directions = #(A.partner C).directions + 1 := by
  by_cases hC : A.IsLow C
  · rw [A.partner_of_isLow hC]
    exact card_symmDiff_singleton _ _
  · by_cases h : A.pt (C.base b) = top b C
    · exact absurd (A.partner_of_eq hC h) h₀
    · rw [A.partner_of_ne hC h]
      exact card_symmDiff_singleton _ _

/-- The cubes which are their own partners are the cubes `(pt c, ∅)` and `(pt c, {b})`. -/
private theorem partner_eq_self_iff {C : PlumbingCube V} :
    A.partner C = C ↔ C.base = A.pt (C.base b) ∧ C.directions ⊆ {b} := by
  have hself (E : Finset V) (v : V) : E ∆ {v} ≠ E := by simp [symmDiff_eq_left]
  have hC₀ : A.partner C = C ↔ ¬A.IsLow C ∧ A.pt (C.base b) = top b C := by
    refine ⟨fun h₀ ↦ ?_, fun h ↦ A.partner_of_eq h.1 h.2⟩
    by_cases hC : A.IsLow C
    · rw [A.partner_of_isLow hC] at h₀
      exact absurd (congrArg PlumbingCube.directions h₀) (hself _ _)
    · refine ⟨hC, by_contra fun h ↦ ?_⟩
      rw [A.partner_of_ne hC h] at h₀
      exact absurd (congrArg PlumbingCube.directions h₀) (hself _ _)
  rw [hC₀]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₃ : C.base = top b C := le_antisymm (base_le_top C) (h₂ ▸ not_not.1 h₁)
    refine ⟨h₃.trans h₂.symm, fun i hi ↦ ?_⟩
    have := congrFun h₃ i
    rw [top_apply] at this
    simp_all
  · rintro ⟨h₁, h₂⟩
    refine ⟨not_not.2 h₁.ge, h₁.symm.trans ?_⟩
    rw [top, (erase_eq_empty_iff _ _).2 (subset_singleton_iff.1 h₂), cubeVertex_empty]

/-! ### The ranking of the coefficients -/

open scoped Classical in
/-- The ranking which shows that the matching is acyclic. It is lexicographic: first, whether `b` is
a direction of the cube; second, whether the cube is low; third, the number of points of the fibre
of bounded weight which lie below the base of a low cube, respectively above the vertex of any other
cube furthest from its base. -/
private noncomputable def rank (C : PlumbingCube V) (n : ℕ) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (if b ∈ C.directions then 0 else 1, toLex (if A.IsLow C then 0 else 1,
    {z : V → ℤ | (z b = C.base b ∧
        P.characteristicWeight k z ≤ n + PlumbingCube.characteristicWeight P k C) ∧
      if A.IsLow C then z < C.base else top b C < z}.ncard))

private theorem characteristicWeight_base_le (C : PlumbingCube V) :
    P.characteristicWeight k C.base ≤ PlumbingCube.characteristicWeight P k C := by
  obtain ⟨y, E⟩ := C
  rw [PlumbingCube.characteristicWeight_mk]
  exact P.characteristicWeight_le_characteristicCubeWeight_base k y E

private theorem characteristicWeight_top_le (C : PlumbingCube V) :
    P.characteristicWeight k (top b C) ≤ PlumbingCube.characteristicWeight P k C := by
  obtain ⟨y, E⟩ := C
  rw [PlumbingCube.characteristicWeight_mk]
  exact P.characteristicWeight_cubeVertex_le_characteristicCubeWeight k (erase_subset b E) y

private theorem rank_lt_of_mem {C D : PlumbingCube V} (hC : b ∈ C.directions)
    (hD : b ∉ D.directions) (m n : ℕ) : A.rank C m < A.rank D n := by
  rw [rank, rank, Prod.Lex.toLex_lt_toLex]
  simp [hC, hD]

private theorem rank_lt_of_isLow_of_not_isLow {C D : PlumbingCube V}
    (hmem : b ∈ C.directions ↔ b ∈ D.directions) (hC : A.IsLow C) (hD : ¬A.IsLow D) (m n : ℕ) :
    A.rank C m < A.rank D n := by
  rw [rank, rank, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  simp [hmem, hC, hD]

section Count

variable (hfin : ∀ c N : ℤ, {x : V → ℤ | x b = c ∧ P.characteristicWeight k x ≤ N}.Finite)
  {C D : PlumbingCube V} (hmem : b ∈ C.directions ↔ b ∈ D.directions)
  (hb : C.base b = D.base b) {m n : ℕ}
  (hN : m + PlumbingCube.characteristicWeight P k C = n + PlumbingCube.characteristicWeight P k D)
include hfin hmem hb hN

private theorem rank_lt_of_base_lt (hC : A.IsLow C) (hD : A.IsLow D) (hlt : C.base < D.base) :
    A.rank C m < A.rank D n := by
  rw [rank, rank, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  simp only [hmem, hC, hD, ite_true, lt_irrefl, true_and, false_or, hb, hN]
  refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨fun z hz ↦ ⟨hz.1, hz.2.trans hlt⟩,
    C.base, ⟨⟨hb, ?_⟩, hlt⟩, fun h ↦ lt_irrefl _ h.2⟩) ((hfin (D.base b) _).subset fun z hz ↦ hz.1)
  have := characteristicWeight_base_le (P := P) (k := k) C
  lia

private theorem rank_lt_of_top_lt (hC : ¬A.IsLow C) (hD : ¬A.IsLow D) (hlt : top b D < top b C) :
    A.rank C m < A.rank D n := by
  rw [rank, rank, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  simp only [hmem, hC, hD, ite_false, lt_irrefl, true_and, false_or, hb, hN]
  refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.2 ⟨fun z hz ↦ ⟨hz.1, hlt.trans hz.2⟩,
    top b C, ⟨⟨(top_self b C).trans hb, ?_⟩, hlt⟩, fun h ↦ lt_irrefl _ h.2⟩)
    ((hfin (D.base b) _).subset fun z hz ↦ hz.1)
  have := characteristicWeight_top_le (P := P) (k := k) (b := b) C
  lia

end Count

section Coface

variable {C D : PlumbingCube V} {u : V}
  (hC : C = ⟨D.base, insert u D.directions⟩ ∨ C = ⟨D.base - Pi.single u 1, insert u D.directions⟩)
  (hD : #D.directions < #(A.partner D).directions)
  (hC' : #(A.partner C).directions < #C.directions) (hne : C ≠ A.partner D)
include hC hD hC' hne

/-- A coface of a low cube which is matched downwards, other than the partner of the cube, has a
smaller base. -/
private theorem base_lt_of_coface (hDl : A.IsLow D) (hCl : A.IsLow C) : C.base < D.base := by
  have hdir : C.directions = insert u D.directions := by rcases hC with rfl | rfl <;> rfl
  have hbase : C.base ≤ D.base := by
    rcases hC with rfl | rfl
    · rfl
    · exact sub_le_self _ (Pi.single_nonneg.2 zero_le_one)
  rw [A.partner_of_isLow hDl, flipLower, card_lt_card_symmDiff_singleton_iff] at hD
  rw [A.partner_of_isLow hCl, flipLower, card_symmDiff_singleton_lt_card_iff, hdir,
    mem_insert] at hC'
  refine lt_of_le_of_ne hbase fun h ↦ hne ?_
  rw [h] at hC'
  obtain rfl := hC'.resolve_right hD
  rw [A.partner_of_isLow hDl, flipLower, symmDiff_singleton, ite_eq_right hD]
  exact PlumbingCube.ext h hdir

/-- A coface of a cube which is not low, in a direction other than `b`, which is matched downwards
and is neither low nor the partner of the cube, has a larger vertex furthest from its base. -/
private theorem top_lt_of_coface (hu : u ∉ D.directions) (hub : u ≠ b) (hDl : ¬A.IsLow D)
    (hCl : ¬A.IsLow C) : top b D < top b C := by
  have hdir : C.directions = insert u D.directions := by rcases hC with rfl | rfl <;> rfl
  have hpD : A.pt (D.base b) ≠ top b D := fun h ↦ by
    rw [A.partner_of_eq hDl h] at hD
    exact lt_irrefl _ hD
  have hpC : A.pt (C.base b) ≠ top b C := fun h ↦ by
    rw [A.partner_of_eq hCl h] at hC'
    exact lt_irrefl _ hC'
  rw [A.partner_of_ne hDl hpD, flipUpper, card_lt_card_symmDiff_singleton_iff] at hD
  rw [A.partner_of_ne hCl hpC, flipUpper, card_symmDiff_singleton_lt_card_iff, hdir,
    mem_insert] at hC'
  rcases hC with rfl | rfl
  · refine lt_of_le_of_ne (fun j ↦ ?_) fun h ↦ ?_
    · by_cases hj : j ∈ D.directions <;> by_cases hju : j = u <;> by_cases hjb : j = b <;>
        simp_all [top_apply]
    · have := congrFun h u
      simp [top_apply, hu, hub] at this
  · have htop : top b ⟨D.base - Pi.single u 1, insert u D.directions⟩ = top b D := by
      ext j
      by_cases hju : j = u <;> simp_all [top_apply]
    rw [htop] at hC'
    obtain rfl := hC'.resolve_right hD
    refine absurd ?_ hne
    rw [A.partner_of_ne hDl hpD, flipUpper, symmDiff_singleton, ite_eq_right hD, ite_eq_right hD]

/-- Passing from a cube `D` to a coface `C` and then to the partner of `C` lowers the ranking, when
`D` and the partner of `C` are the smaller cubes of their pairs, except if `C` is the partner of
`D`. -/
private theorem rank_partner_lt
    (hfin : ∀ c N : ℤ, {x : V → ℤ | x b = c ∧ P.characteristicWeight k x ≤ N}.Finite)
    (hu : u ∉ D.directions) {i n : ℕ} (hin : i ≤ n)
    (hi : PlumbingCube.characteristicWeight P k C =
      PlumbingCube.characteristicWeight P k D + i) :
    A.rank (A.partner C) (n - i) < A.rank D n := by
  have hdir : C.directions = insert u D.directions := by rcases hC with rfl | rfl <;> rfl
  rcases eq_or_ne u b with rfl | hub
  · exact A.rank_lt_of_mem ((A.mem_directions_partner C).2 (by simp [hdir])) hu _ _
  have hmem : b ∈ (A.partner C).directions ↔ b ∈ D.directions := by
    simp [A.mem_directions_partner, hdir, hub.symm]
  have hb : (A.partner C).base b = D.base b := by
    rw [A.base_partner_apply]
    rcases hC with rfl | rfl <;> simp [hub.symm]
  have hN : ((n - i : ℕ) : ℤ) + PlumbingCube.characteristicWeight P k (A.partner C) =
      n + PlumbingCube.characteristicWeight P k D := by
    rw [A.characteristicWeight_partner, hi]
    lia
  have hl := A.isLow_partner_iff C
  by_cases hDl : A.IsLow D <;> by_cases hCl : A.IsLow C
  · exact A.rank_lt_of_base_lt hfin hmem hb hN (hl.2 hCl) hDl
      (A.base_partner hCl ▸ A.base_lt_of_coface hC hD hC' hne hDl hCl)
  · have hb' : C.base b = D.base b := (A.base_partner_apply C).symm.trans hb
    have hle : C.base ≤ D.base := by
      rcases hC with rfl | rfl
      · rfl
      · exact sub_le_self _ (Pi.single_nonneg.2 zero_le_one)
    exact absurd ((hb' ▸ not_not.1 hCl).trans hle) hDl
  · exact A.rank_lt_of_isLow_of_not_isLow hmem (hl.2 hCl) hDl _ _
  · exact A.rank_lt_of_top_lt hfin hmem hb hN (mt hl.1 hCl) hDl
      (A.top_partner hCl ▸ A.top_lt_of_coface hC hD hC' hne hu hub hDl hCl)

end Coface

end Descent

end Matching

/-! ### The coefficients of the boundary -/

section Coefficients

variable {V : Type*} [LinearOrder V] [Finite V] {R : Type*} [CommRing R]
  {w : PlumbingCube V → ℤ} {C D : PlumbingCube V}

/-- The boundary of a cube `C` only involves the cubes `D` of which it is a coface, each with a
single power of `U`. -/
private theorem exists_of_coeff_signedWeightedBoundaryOnGenerator_ne_zero {i : ℕ}
    (h : (PlumbingCube.signedWeightedBoundaryOnGenerator R w C D).coeff i ≠ 0) :
    ∃ u ∉ D.directions, (C = ⟨D.base, insert u D.directions⟩ ∨
      C = ⟨D.base - Pi.single u 1, insert u D.directions⟩) ∧ i = (w C - w D).toNat := by
  classical
  have := Fintype.ofFinite V
  rw [PlumbingCube.signedWeightedBoundaryOnGenerator_apply_eq_sum, finsetSum_coeff] at h
  obtain ⟨u, hu, h⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨u, mem_compl.1 hu, ?_⟩
  by_contra! hne
  refine h ?_
  have hterm (p : Prop) [Decidable p] (hp : p → C = ⟨D.base, insert u D.directions⟩ ∨
      C = ⟨D.base - Pi.single u 1, insert u D.directions⟩) :
      (if p then X ^ (w C - w D).toNat else 0 : R[X]).coeff i = 0 := by
    split_ifs with h₀
    · rw [coeff_X_pow, ite_eq_right (hne (hp h₀))]
    · exact coeff_zero i
  rcases neg_one_pow_eq_or R[X] (C.directionIndex u) with hs | hs <;>
    rw [hs] <;> simp only [one_mul, neg_mul, coeff_neg, coeff_sub, hterm _ .inl, hterm _ .inr,
      sub_zero, neg_zero]

/-- The coefficient of `D` in the boundary of a coface `C` of the same weight is a sign. -/
private theorem isUnit_coeff_signedWeightedBoundaryOnGenerator {u : V} (hu : u ∉ D.directions)
    (hC : C = ⟨D.base, insert u D.directions⟩ ∨
      C = ⟨D.base - Pi.single u 1, insert u D.directions⟩) (hw : w C = w D) :
    IsUnit ((PlumbingCube.signedWeightedBoundaryOnGenerator R w C D).coeff 0) := by
  classical
  have := Fintype.ofFinite V
  have hdir : C.directions = insert u D.directions := by rcases hC with rfl | rfl <;> rfl
  have hne : (⟨D.base, insert u D.directions⟩ : PlumbingCube V) ≠
      ⟨D.base - Pi.single u 1, insert u D.directions⟩ := fun h ↦ by
    have := congrFun (congrArg PlumbingCube.base h) u
    simp only [Pi.sub_apply, Pi.single_eq_same] at this
    lia
  rw [PlumbingCube.signedWeightedBoundaryOnGenerator_apply_eq_sum,
    sum_eq_single_of_mem u (mem_compl.2 hu) fun v hv hvu ↦ ?_]
  · rw [hw, sub_self, Int.toNat_zero, pow_zero]
    rcases hC with hC | hC
    · rw [ite_eq_left hC, ite_eq_right (hC ▸ hne)]
      rcases neg_one_pow_eq_or R[X] (C.directionIndex u) with hs | hs <;> simp [hs]
    · rw [ite_eq_left hC, ite_eq_right (hC ▸ hne.symm)]
      rcases neg_one_pow_eq_or R[X] (C.directionIndex u) with hs | hs <;> simp [hs]
  · have hv' : insert v D.directions ≠ C.directions := fun h ↦ by
      have := h ▸ mem_insert_self v D.directions
      simp_all
    rw [ite_eq_right fun h ↦ hv' (by rw [h]), ite_eq_right fun h ↦ hv' (by rw [h]), sub_zero,
      mul_zero]

end Coefficients

section Reduction

variable {V : Type*} [LinearOrder V] [Fintype V] {P : PlumbingGraph V} {b : V}
  {k : P.characteristicVectors}

private theorem Descent.partner_eq_coface (A : Descent P k b) {D : PlumbingCube V}
    (hD : #D.directions < #(A.partner D).directions) : ∃ u ∉ D.directions,
      A.partner D = ⟨D.base, insert u D.directions⟩ ∨
        A.partner D = ⟨D.base - Pi.single u 1, insert u D.directions⟩ := by
  by_cases hDl : A.IsLow D
  · rw [A.partner_of_isLow hDl, flipLower, card_lt_card_symmDiff_singleton_iff] at hD
    rw [A.partner_of_isLow hDl, flipLower, symmDiff_singleton, ite_eq_right hD]
    exact ⟨_, hD, .inl rfl⟩
  · have hpD : A.pt (D.base b) ≠ top b D := fun h ↦ by
      rw [A.partner_of_eq hDl h] at hD
      exact lt_irrefl _ hD
    rw [A.partner_of_ne hDl hpD, flipUpper, card_lt_card_symmDiff_singleton_iff] at hD
    rw [A.partner_of_ne hDl hpD, flipUpper, symmDiff_singleton, ite_eq_right hD, ite_eq_right hD]
    exact ⟨_, hD, .inr rfl⟩

/-- The matching of the cubes is acyclic for the boundary of the lattice complex. -/
private theorem Descent.isAcyclicMatching (A : Descent P k b) (R : Type*) [CommRing R]
    (hfin : ∀ c N : ℤ, {x : V → ℤ | x b = c ∧ P.characteristicWeight k x ≤ N}.Finite) :
    IsAcyclicMatching (PlumbingCube.signedWeightedBoundaryOnGenerator R
      (PlumbingCube.characteristicWeight P k)) (fun C ↦ #C.directions) A.partner A.rank where
  involutive := A.partner_partner
  degree_eq C D h := by
    obtain ⟨i, hi⟩ := not_forall.1 fun h' ↦ h (by ext i; exact h' i)
    rw [coeff_zero] at hi
    obtain ⟨u, hu, rfl | rfl, -⟩ := exists_of_coeff_signedWeightedBoundaryOnGenerator_ne_zero hi <;>
      exact card_insert_of_notMem hu
  degree_partner C h := A.card_directions_partner h
  isUnit_coeff D hD := by
    obtain ⟨u, hu, h⟩ := A.partner_eq_coface hD
    exact isUnit_coeff_signedWeightedBoundaryOnGenerator hu h (A.characteristicWeight_partner D)
  rank_lt C D i n hD hC hin hi hne := by
    obtain ⟨u, hu, h, rfl⟩ := exists_of_coeff_signedWeightedBoundaryOnGenerator_ne_zero hi
    refine A.rank_partner_lt h hD hC (fun h ↦ hne h ?_) hfin hu hin ?_
    · rw [h, A.characteristicWeight_partner, sub_self, Int.toNat_zero]
    · have hw := (PlumbingCube.isFaceMonotone_iff _).1
        (P.isFaceMonotone_plumbingCube_characteristicWeight k) C u (by
          rcases h with rfl | rfl <;> exact mem_insert_self _ _)
      have hw : PlumbingCube.characteristicWeight P k D ≤
          PlumbingCube.characteristicWeight P k C := by
        rcases h with rfl | rfl
        · replace hw := hw.1
          rwa [PlumbingCube.lowerFace_mk, erase_insert hu] at hw
        · replace hw := hw.2
          rwa [PlumbingCube.upperFace_mk, erase_insert hu, sub_add_cancel] at hw
      lia

/-- **The reduction theorem for a plumbing tree with at most one bad vertex.** Let `P` be a plumbing
tree in which every vertex other than `b` has framing at most minus its degree. Then there are
lattice points `x c`, one for each value `c` of the coordinate at `b`, such that the completed
oriented lattice complex over `R[[U]]` contracts onto the chains on the cubes based at the points
`x c` whose only possible direction is `b`. The contracting homotopy raises the dimension of the
cubes by at most one, and the inclusion takes values in the chains on cubes of dimension at most
one. -/
public theorem exists_linearSpecialContraction_completedSignedLatticeDifferential
    (R : Type*) [CommRing R] (hT : P.toSimpleGraph.IsTree)
    (hP : ∀ v ≠ b, P.weight v + P.toSimpleGraph.degree v ≤ 0) (k : P.characteristicVectors) :
    ∃ x : ℤ → V → ℤ, (∀ c, x c b = c) ∧
      ∃ (dN : Module.End (PowerSeries R)
          ({C : PlumbingCube V | C.base = x (C.base b) ∧ C.directions ⊆ {b}} → PowerSeries R))
        (c : LinearSpecialContraction (P.completedSignedLatticeDifferential R k) dN),
        (∀ (q : ℕ) (f : PlumbingCube V → PowerSeries R), (∀ C, q ≤ #C.directions → f C = 0) →
          ∀ C, q + 1 ≤ #C.directions → c.homotopy f C = 0) ∧
        ∀ f C, 2 ≤ #C.directions → c.incl f C = 0 := by
  obtain ⟨A⟩ := nonempty_descent hT hP k
  have h := A.isAcyclicMatching R
    (finite_setOf_apply_eq_and_characteristicWeight_le hT.connected.preconnected hP k)
  have hg := PlumbingCube.finite_setOf_signedWeightedBoundaryOnGenerator_apply_ne_zero R
    (PlumbingCube.characteristicWeight P k)
  have hcrit : {C : PlumbingCube V | C.base = A.pt (C.base b) ∧ C.directions ⊆ {b}} =
      {C | A.partner C = C} := Set.ext fun C ↦ A.partner_eq_self_iff.symm
  have hd := P.completedSignedLatticeDifferential_comp_self (R := R) k
  rw [completedSignedLatticeDifferential_eq_completedSignedWeightedBoundary,
    PlumbingCube.completedSignedWeightedBoundary_eq_completedLinearCombination] at hd ⊢
  refine ⟨A.pt, A.pt_apply, ?_⟩
  rw [hcrit]
  refine ⟨_, h.contraction hg hd, fun q f hf C hC ↦ ?_, fun f C hC ↦ ?_⟩
  · rw [h.contraction_homotopy]
    exact h.homotopy_apply_eq_zero hg hf hC
  · refine h.contraction_incl_apply_eq_zero hg hd (fun C hC ↦ ?_) f hC
    exact Nat.lt_succ_iff.2 ((card_le_card (A.partner_eq_self_iff.1 hC).2).trans_eq
      (card_singleton b))

end Reduction

end PlumbingGraph

end TauCeti
