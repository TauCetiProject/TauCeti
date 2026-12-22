/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.FiniteChange

/-!
# Frozen lozenge tilings

A frozen tiling (`TauCeti.IsFrozenTiling`) is a plane tiling equal to every plane tiling differing
from it on finitely many edges. A finite change preserves the absence of edges of a direction
(`TauCeti.IsTiling.eq_false_of_finite_of_forall_eq_false`), so the tilings by a single type of
lozenge are frozen (`TauCeti.isFrozenTiling_decide_k_eq`). A plane tiling containing every edge of
a direction `k` is the tiling by lozenges of that single type
(`TauCeti.IsTiling.eq_decide_k_eq_of_forall`).

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Exercise 13.
* S. Sheffield, *Random surfaces*, Astérisque 304 (2005), Theorem 9.5.1.
-/

public section

open Set

namespace TauCeti

/-- A configuration is a **frozen tiling** when it is a plane tiling and every plane tiling
differing from it on finitely many edges is equal to it. -/
structure IsFrozenTiling (ω : TriEdge → Bool) : Prop where
  /-- A frozen tiling is a plane tiling. -/
  isTiling : IsTiling univ {e | ω e = true}
  /-- A plane tiling differing from a frozen tiling on finitely many edges is equal to it. -/
  eq_of_finite :
    ∀ ω' : TriEdge → Bool, IsTiling univ {e | ω' e = true} → {e | ω e ≠ ω' e}.Finite → ω' = ω

theorem isFrozenTiling_iff {ω : TriEdge → Bool} :
    IsFrozenTiling ω ↔ IsTiling univ {e | ω e = true} ∧
      ∀ ω' : TriEdge → Bool, IsTiling univ {e | ω' e = true} → {e | ω e ≠ ω' e}.Finite →
        ω' = ω :=
  ⟨fun h => ⟨h.isTiling, h.eq_of_finite⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **The tilings by a single type of lozenge are frozen**: the edges of a single direction `k`.
-/
theorem isFrozenTiling_decide_k_eq (k : Fin 3) : IsFrozenTiling fun e => decide (e.k = k) := by
  have ht : IsTiling univ {e : TriEdge | decide (e.k = k) = true} := by
    have : {e : TriEdge | decide (e.k = k) = true} = edgesOfDir k := by
      ext e
      simp
    rw [this]
    exact isTiling_edgesOfDir k
  refine ⟨ht, fun ω' hω' hfin => ?_⟩
  have hoff : ∀ e : TriEdge, e.k ≠ k → ω' e = false := fun ⟨v, j⟩ hj =>
    ht.eq_false_of_finite_of_forall_eq_false hω' hfin (fun u => by simpa using hj) v
  funext e
  by_cases he : e.k = k
  · -- The edge of `ω'` in the white face of `e` has direction `k`, so it is `e`.
    obtain ⟨e', ⟨he'ω, he'f⟩, -⟩ := isTiling_univ_iff.1 hω' e.whiteFace
    have hk : e'.k = k := by
      by_contra hk
      simp [hoff e' hk] at he'ω
    have : e' = e := by
      have h1 := TriFace.mem_edges_iff_edge_eq.1 he'f
      have h2 := TriFace.mem_edges_iff_edge_eq.1 e.mem_whiteFace_edges
      rw [hk] at h1
      rw [he] at h2
      exact h1.symm.trans h2
    subst this
    simpa [he] using he'ω
  · simp [he, hoff e he]

/-- The three tilings by a single type of lozenge are distinct. -/
theorem decide_k_eq_injective :
    Function.Injective fun (k : Fin 3) (e : TriEdge) => decide (e.k = k) := by
  intro k j h
  simpa using congrFun h ⟨0, k⟩

/-- A plane tiling containing every edge of direction `k` is the tiling by lozenges of the single
type with edges of direction `k`: every other edge shares its white face with an edge of direction
`k`. -/
theorem IsTiling.eq_decide_k_eq_of_forall {ω : TriEdge → Bool}
    (hω : IsTiling univ {e | ω e = true}) {k : Fin 3} (hk : ∀ v, ω ⟨v, k⟩ = true) :
    ω = fun e => decide (e.k = k) := by
  funext e
  by_cases he : e.k = k
  · obtain ⟨v, j⟩ := e
    simp only at he
    subst he
    simp [hk v]
  · rw [decide_eq_false he]
    by_contra h
    obtain ⟨e', -, huniq⟩ := isTiling_univ_iff.1 hω e.whiteFace
    have h1 : e = e' := huniq e ⟨by simpa using h, e.mem_whiteFace_edges⟩
    have hedge : ω (e.whiteFace.edge k) = true := by
      have := hk (e.whiteFace.edge k).v
      rwa [show (⟨(e.whiteFace.edge k).v, k⟩ : TriEdge) = e.whiteFace.edge k from
        TriEdge.ext rfl (TriFace.edge_k _ _).symm] at this
    have h2 : e.whiteFace.edge k = e' := huniq _ ⟨hedge, TriFace.edge_mem_edges _ _⟩
    exact he (by rw [h1, ← h2, TriFace.edge_k])

end TauCeti
