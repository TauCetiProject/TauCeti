/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.PositiveSteps
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Thurston's tileability criterion

The oriented distance `ρ_R(u, v)` (`TauCeti.orientedDist R u v`) is the least number of positive
steps (`TauCeti.positiveSteps`) of a walk from `u` to `v` in the edge graph of a region `R`. A
height function on `R` rises by at most `ρ_R(u, v)` from `u` to any `v` reachable from `u` in the
edge graph of `R` (`TauCeti.IsHeightFunctionOn.sub_le_orientedDist`).

Let `R` be finite, and let `h` be a boundary height of `R` (its increment along every
boundary edge is the neutral one) with `h(v) − h(u) ≤ ρ_R(u, v)` for all boundary vertices `u`,
`v`. Then `H(v) = min_{u ∈ ∂R} (h(u) + ρ_R(u, v))` (`TauCeti.thurstonHeight R h`; the minimum
exists as `R` is finite, and `H = 0` if `∂R` is empty) is a height function on `R`: along an edge
from `v` to `v + e_k`, appending the edge to a walk adds one positive step, and appending its
reverse adds none, so `H(v) ≤ H(v + e_k) ≤ H(v) + 1`. It agrees with `h` on `∂R`, hence is a
boundary height, so its free tiling is a tiling of `R`, whose height cochain has the primitive `H`
on `R`. Conversely, if `R` is connected, the height function of a tiling with exact height cochain
gives such an `h`. For a simply connected region every tiling has an exact height cochain, so `R`
is tileable if and only if such an `h` exists.

## Main definitions

* `TauCeti.orientedDist R u v`: the oriented distance `ρ_R(u, v)`.
* `TauCeti.thurstonHeight R h`: the height `v ↦ min_{u ∈ ∂R} (h(u) + ρ_R(u, v))` when `R` is
  finite with a boundary vertex (a junk value otherwise).

## Main statements

* `TauCeti.IsHeightFunctionOn.sub_le_orientedDist`: `H(v) − H(u) ≤ ρ_R(u, v)` for a height
  function `H` on `R` and `v` reachable from `u` in the edge graph of `R`.
* `TauCeti.isHeightFunctionOn_thurstonHeight`, `TauCeti.thurstonHeight_eqOn`,
  `TauCeti.isTiling_tilingOfHeightOn_thurstonHeight`: the construction.
* `TauCeti.IsHeightFunctionOn.le_thurstonHeight`: on a finite connected region, every height
  function agreeing with `h` on the boundary vertices lies below Thurston's height of `h` at
  every vertex of `R`; with `TauCeti.thurstonHeight_eqOn`, it is the greatest such when `h`
  satisfies the inequalities.
* `TauCeti.exists_isTiling_isExactCochainOn_iff`: a finite connected region has a tiling with
  exact height cochain if and only if it has a boundary height satisfying the inequalities.
* `TauCeti.thurston_tileable_iff`: **Thurston's criterion**, a finite simply connected region is
  tileable if and only if it has such a boundary height.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Theorem 1.4 and Corollary 1.5. Gorin states the criterion for the height `x + y − 3H` and the
  oriented distance along `(1,0)`, `(0,1)`, `(−1,−1)`.
* W. P. Thurston, *Conway's tiling groups*, Amer. Math. Monthly 97 (1990), 757–773.
-/

public section

noncomputable section

namespace TauCeti

variable {R : Set TriFace} {u v w : ℤ × ℤ}

/-! ### The oriented distance -/

/-- The oriented distance `ρ_R(u, v)`: the least number of positive steps of a walk from `u` to `v`
in the edge graph of `R`, and `0` if there is none. -/
def orientedDist (R : Set TriFace) (u v : ℤ × ℤ) : ℕ :=
  sInf (Set.range fun p : (regionGraph R).Walk u v => positiveSteps p)

theorem orientedDist_def (R : Set TriFace) (u v : ℤ × ℤ) :
    orientedDist R u v = sInf (Set.range fun p : (regionGraph R).Walk u v => positiveSteps p) :=
  (rfl)

/-- The oriented distance is at most the number of positive steps of any walk. -/
theorem orientedDist_le_positiveSteps (p : (regionGraph R).Walk u v) :
    orientedDist R u v ≤ positiveSteps p :=
  Nat.sInf_le ⟨p, rfl⟩

/-- Between joined vertices, the oriented distance is the number of positive steps of some walk. -/
theorem exists_positiveSteps_eq_orientedDist (h : (regionGraph R).Reachable u v) :
    ∃ p : (regionGraph R).Walk u v, positiveSteps p = orientedDist R u v := by
  obtain ⟨p⟩ := h
  exact Nat.sInf_mem (s := Set.range fun q : (regionGraph R).Walk u v => positiveSteps q)
    ⟨_, p, rfl⟩

@[simp] theorem orientedDist_self : orientedDist R u u = 0 :=
  Nat.eq_zero_of_le_zero ((orientedDist_le_positiveSteps .nil).trans_eq positiveSteps_nil)

/-- Without a walk from `u` to `v`, the oriented distance is `0`. -/
theorem orientedDist_eq_zero_of_not_reachable (h : ¬ (regionGraph R).Reachable u v) :
    orientedDist R u v = 0 := by
  rw [orientedDist_def, Set.range_eq_empty_iff.2 (not_nonempty_iff.1 h), Nat.sInf_empty]

/-- Along a dart `v → w`, the oriented distance from `u` grows by at most one if the dart is
positive and does not grow otherwise. -/
theorem orientedDist_le_add_of_adj (h : (regionGraph R).Adj v w) :
    orientedDist R u w ≤ orientedDist R u v + if IsPositiveStep v w then 1 else 0 := by
  by_cases hr : (regionGraph R).Reachable u v
  swap
  · rw [orientedDist_eq_zero_of_not_reachable fun h' => hr (h'.trans h.symm.reachable)]
    exact Nat.zero_le _
  obtain ⟨p, hp⟩ := exists_positiveSteps_eq_orientedDist hr
  rw [← hp, ← positiveSteps_concat p h]
  exact orientedDist_le_positiveSteps _

/-- **Heights and the oriented distance.** A height function on `R` rises by at most `ρ_R(u, v)`
from `u` to any `v` reachable from `u` in the edge graph of `R`. -/
theorem IsHeightFunctionOn.sub_le_orientedDist {H : ℤ × ℤ → ℤ} (hH : IsHeightFunctionOn R H)
    (hr : (regionGraph R).Reachable u v) : H v - H u ≤ orientedDist R u v := by
  obtain ⟨p, hp⟩ := exists_positiveSteps_eq_orientedDist hr
  rw [← hp]
  exact hH.sub_le_positiveSteps p

/-! ### Thurston's height -/

/-- Thurston's height of a function `h` on the boundary of `R`: the infimum of
`h(u) + ρ_R(u, v)` over `u ∈ ∂R`. When `R` is finite and has a boundary vertex, this is the minimum
`v ↦ min_{u ∈ ∂R} (h(u) + ρ_R(u, v))`; otherwise it is a junk value (`0` if `R` has no boundary
vertex). -/
def thurstonHeight (R : Set TriFace) (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) : ℤ :=
  sInf ((fun u => h u + orientedDist R u v) '' boundaryVertices R)

theorem thurstonHeight_def (R : Set TriFace) (h : ℤ × ℤ → ℤ) (v : ℤ × ℤ) :
    thurstonHeight R h v = sInf ((fun u => h u + orientedDist R u v) '' boundaryVertices R) :=
  (rfl)

variable {h : ℤ × ℤ → ℤ}

theorem thurstonHeight_eq_zero_of_boundaryVertices_eq_empty (hb : boundaryVertices R = ∅)
    (v : ℤ × ℤ) : thurstonHeight R h v = 0 := by
  rw [thurstonHeight_def, hb, Set.image_empty, Int.csInf_empty]

theorem thurstonHeight_le (hR : R.Finite) (hu : u ∈ boundaryVertices R) (v : ℤ × ℤ) :
    thurstonHeight R h v ≤ h u + orientedDist R u v :=
  csInf_le (((hR.regionVertices.subset boundaryVertices_subset_regionVertices).image _).bddBelow)
    ⟨u, hu, rfl⟩

theorem exists_thurstonHeight_eq (hR : R.Finite) (hb : (boundaryVertices R).Nonempty)
    (v : ℤ × ℤ) : ∃ u ∈ boundaryVertices R, thurstonHeight R h v = h u + orientedDist R u v := by
  obtain ⟨u, hu, hu'⟩ := Int.csInf_mem (hb.image fun u => h u + orientedDist R u v)
    ((hR.regionVertices.subset boundaryVertices_subset_regionVertices).image _).bddBelow
  exact ⟨u, hu, hu'.symm⟩

/-- **Thurston's height is a height function** on a finite region. -/
theorem isHeightFunctionOn_thurstonHeight (hR : R.Finite) (h : ℤ × ℤ → ℤ) :
    IsHeightFunctionOn R (thurstonHeight R h) := by
  refine isHeightFunctionOn_def.2 fun e he => ?_
  rcases (boundaryVertices R).eq_empty_or_nonempty with hb | hb
  · simp [thurstonHeight_eq_zero_of_boundaryVertices_eq_empty hb]
  have hadj := adj_of_mem_regionEdges he
  have hpos : IsPositiveStep e.v e.target := by
    cases e
    simp
  obtain ⟨u, hu, hHu⟩ := exists_thurstonHeight_eq (h := h) hR hb e.v
  obtain ⟨u', hu', hHu'⟩ := exists_thurstonHeight_eq (h := h) hR hb e.target
  have h₁ := thurstonHeight_le (h := h) hR hu e.target
  have h₂ := thurstonHeight_le (h := h) hR hu' e.v
  have h₃ := orientedDist_le_add_of_adj (u := u) hadj
  have h₄ := orientedDist_le_add_of_adj (u := u') hadj.symm
  simp only [hpos, hpos.asymm, ite_true, ite_false, add_zero] at h₃ h₄
  omega

/-- **Thurston's height is the greatest.** On a finite connected region, every height function
agreeing with `h` on the boundary vertices lies below Thurston's height of `h` at every vertex of
`R`. -/
theorem IsHeightFunctionOn.le_thurstonHeight {H : ℤ × ℤ → ℤ} (hH : IsHeightFunctionOn R H)
    (hR : R.Finite) (hc : IsConnectedRegion R) (heq : Set.EqOn H h (boundaryVertices R))
    (hv : v ∈ regionVertices R) : H v ≤ thurstonHeight R h v := by
  obtain ⟨u, hu, hHu⟩ := exists_thurstonHeight_eq (h := h) hR (hR.boundaryVertices_nonempty hv) v
  have := hH.sub_le_orientedDist
    (isConnectedRegion_def.1 hc u (boundaryVertices_subset_regionVertices hu) v hv)
  rw [heq hu] at this
  omega

/-- **Thurston's height extends `h`**: if `h(v) − h(u) ≤ ρ_R(u, v)` for all boundary vertices `u`,
`v`, then Thurston's height agrees with `h` on the boundary vertices. -/
theorem thurstonHeight_eqOn (hR : R.Finite)
    (hineq : ∀ u ∈ boundaryVertices R, ∀ v ∈ boundaryVertices R,
      h v - h u ≤ orientedDist R u v) :
    Set.EqOn (thurstonHeight R h) h (boundaryVertices R) := by
  intro v hv
  obtain ⟨u, hu, hHu⟩ := exists_thurstonHeight_eq (h := h) hR ⟨v, hv⟩ v
  have h₁ := thurstonHeight_le (h := h) hR hv v
  have h₂ := hineq u hu v hv
  rw [orientedDist_self, Nat.cast_zero, add_zero] at h₁
  omega

/-- **The tiling of Thurston's height.** For a finite region `R` and a boundary height `h` with
`h(v) − h(u) ≤ ρ_R(u, v)` on the boundary, the free tiling of Thurston's height is a tiling of
`R`. -/
theorem isTiling_tilingOfHeightOn_thurstonHeight (hR : R.Finite) (hb : IsBoundaryHeight R h)
    (hineq : ∀ u ∈ boundaryVertices R, ∀ v ∈ boundaryVertices R,
      h v - h u ≤ orientedDist R u v) :
    IsTiling R (tilingOfHeightOn R (thurstonHeight R h)) :=
  (isHeightFunctionOn_thurstonHeight hR h).isTiling_tilingOfHeightOn_iff.2
    (hb.congr (thurstonHeight_eqOn hR hineq).symm)

/-- **Thurston's criterion on connected regions.** A finite connected region has a tiling whose
height cochain is exact on it if and only if it has a boundary height `h` with
`h(v) − h(u) ≤ ρ_R(u, v)` for all boundary vertices `u`, `v`. -/
theorem exists_isTiling_isExactCochainOn_iff (hR : R.Finite) (hc : IsConnectedRegion R) :
    (∃ M, IsTiling R M ∧ IsExactCochainOn R (heightCochain M)) ↔
      ∃ h : ℤ × ℤ → ℤ, IsBoundaryHeight R h ∧ ∀ u ∈ boundaryVertices R,
        ∀ v ∈ boundaryVertices R, h v - h u ≤ orientedDist R u v := by
  constructor
  · rintro ⟨M, hM, hex⟩
    obtain ⟨g, hg⟩ := isExactCochainOn_def.1 hex
    have hgH := hg.isHeightFunctionOn
    have hgM := hM.isFreeTiling.tilingOfHeightOn_eq_of_isCochainPrimitiveOn hg
    refine ⟨g, hgH.isTiling_tilingOfHeightOn_iff.1 (hgM ▸ hM), fun u hu v hv => ?_⟩
    exact hgH.sub_le_orientedDist (isConnectedRegion_def.1 hc u
      (boundaryVertices_subset_regionVertices hu) v (boundaryVertices_subset_regionVertices hv))
  · rintro ⟨h, hb, hineq⟩
    exact ⟨_, isTiling_tilingOfHeightOn_thurstonHeight hR hb hineq, isExactCochainOn_def.2
      ⟨_, (isHeightFunctionOn_thurstonHeight hR h).isCochainPrimitiveOn⟩⟩

/-- **Thurston's criterion.** A finite simply connected region is tileable if and only if it has a
boundary height `h` with `h(v) − h(u) ≤ ρ_R(u, v)` for all boundary vertices `u`, `v`. -/
theorem thurston_tileable_iff (hR : R.Finite) (hsc : IsSimplyConnectedRegion R) :
    (∃ M, IsTiling R M) ↔
      ∃ h : ℤ × ℤ → ℤ, IsBoundaryHeight R h ∧ ∀ u ∈ boundaryVertices R,
        ∀ v ∈ boundaryVertices R, h v - h u ≤ orientedDist R u v := by
  rw [← exists_isTiling_isExactCochainOn_iff hR hsc.isConnectedRegion]
  exact ⟨fun ⟨M, hM⟩ => ⟨M, hM, hsc.isExactCochainOn_of_isClosedCochainOn _
    hM.isFreeTiling.isClosedCochainOn_heightCochain⟩, fun ⟨M, hM, _⟩ => ⟨M, hM⟩⟩

end TauCeti
