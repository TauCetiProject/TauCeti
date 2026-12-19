/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.MinCost.Integrality
public import TauCeti.Combinatorics.Network.MinCost.ReducedCost

/-!
# Duality for minimum-cost flows in potential form

For bounds `lo` and `hi`, costs `c` and a prescribed excess `b`, the dual value
`dualValue lo hi c b p` of a function `p` on the vertices is at most the cost of every feasible
assignment of excess `b` (weak duality, `TauCeti.dualValue_le_flowCost`). This file proves that
the bound is attained: when a feasible assignment exists, the least cost of a feasible assignment
equals the greatest dual value, and when the costs take values in an additive subgroup `H`, a
function `p` with values in `H` attains it.

The proof follows the reduced-cost optimality criterion. A minimum-cost assignment `f` exists by
`TauCeti.exists_isMinCost_mem`. Its residual costs are conservative on its residual network
(`TauCeti.isMinCost_iff_isConservative`), and they take values in `H` together with the costs, so
some potential `p` for them takes values in `H`
(`TauCeti.IsConservative.exists_isPotential_mem`). Then every arrow of positive reduced cost
`c e + p x - p y` sits at its lower bound and every arrow of negative reduced cost at its upper
bound, which is complementary slackness: the cost of `f` is the dual value of `p`
(`TauCeti.flowCost_eq_dualValue_excessAt`).

## Main results

* `TauCeti.IsMinCost.exists_dualValue_eq_flowCost_mem`: a minimum-cost assignment costs the dual
  value of some function on the vertices with values in any additive subgroup containing the
  costs.
* `TauCeti.isMinCost_iff_exists_dualValue_eq`: a feasible assignment has minimum cost if and only
  if its cost is some dual value.
* `TauCeti.isLeast_flowCost_isGreatest_dualValue`: strong duality, the least cost of a feasible
  assignment is the greatest dual value, attained by a function with values in any additive
  subgroup containing the costs.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI/UvA, version of
  March 23, 2017, §4.6, pp. 70–73 (minimum-cost flows).
* R. K. Ahuja, T. L. Magnanti, J. B. Orlin, *Network Flows: Theory, Algorithms, and
  Applications*, Prentice Hall, 1993, §9.4 (minimum-cost flow duality).
-/

public section

namespace TauCeti

variable {V : Type*} [Fintype V] {Q : V → V → Type*} [∀ x y, Fintype (Q x y)]
variable {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
variable {lo hi c : Assignment Q K} {b : V → K}

/-- **Complementary slackness for a minimum-cost assignment.** If `f` has minimum cost and the
costs take values in an additive subgroup `H`, then some function `p` on the vertices with values
in `H` has dual value equal to the cost of `f`. -/
theorem IsMinCost.exists_dualValue_eq_flowCost_mem {f : ExcessFlow lo hi b} (hf : IsMinCost c f)
    (H : AddSubgroup K) (hc : ∀ ⦃x y⦄ (e : Q x y), c e ∈ H) :
    ∃ p : V → K, (∀ v, p v ∈ H) ∧ dualValue lo hi c b p = flowCost c f.val := by
  have hcH (x y : V) (a : PositiveHom (residualCapacity lo hi f.val) x y) :
      residualCost c a.val ∈ H := by
    rcases a with ⟨e | e, -⟩
    · simpa using hc e
    · simpa using hc e
  obtain ⟨p, hp, hpH⟩ :=
    ((isMinCost_iff_isConservative c f).1 hf).exists_isPotential_mem H hcH
  refine ⟨p, hpH, ?_⟩
  rw [flowCost_eq_dualValue_excessAt (f.mem_Icc.1.trans f.mem_Icc.2)
    (fun _ _ e h ↦ hp.eq_lo_of_reweight_pos f.mem_Icc.1 e h)
    (fun _ _ e h ↦ hp.eq_hi_of_reweight_neg f.mem_Icc.2 e h), f.property.2]

/-- A feasible assignment of prescribed excess has minimum cost if and only if its cost is the
dual value of some function on the vertices. -/
theorem isMinCost_iff_exists_dualValue_eq {f : ExcessFlow lo hi b} :
    IsMinCost c f ↔ ∃ p : V → K, dualValue lo hi c b p = flowCost c f.val := by
  refine ⟨fun hf ↦ ?_, fun ⟨p, hp⟩ ↦ isMinCost_of_flowCost_le_dualValue hp.ge⟩
  obtain ⟨p, -, hp⟩ := hf.exists_dualValue_eq_flowCost_mem ⊤ fun _ _ _ ↦ AddSubgroup.mem_top _
  exact ⟨p, hp⟩

/-- **Strong duality for minimum-cost flows.** If some assignment between `lo` and `hi` has
excess `b`, then some `m` is both the least cost of such an assignment and the greatest dual value
of a function on the vertices; and if the costs take values in an additive subgroup `H`, a
function with values in `H` has dual value `m`. -/
theorem isLeast_flowCost_isGreatest_dualValue (c : Assignment Q K) (H : AddSubgroup K)
    (hc : ∀ ⦃x y⦄ (e : Q x y), c e ∈ H) (hne : Nonempty (ExcessFlow lo hi b)) :
    ∃ m : K, IsLeast (Set.range fun g : ExcessFlow lo hi b ↦ flowCost c g.val) m ∧
      IsGreatest (Set.range (dualValue lo hi c b)) m ∧
      ∃ p : V → K, (∀ v, p v ∈ H) ∧ dualValue lo hi c b p = m := by
  obtain ⟨f, hf, -⟩ := exists_isMinCost_mem c ⊤ (fun _ _ _ ↦ AddSubgroup.mem_top _)
    (fun _ _ _ ↦ AddSubgroup.mem_top _) (fun _ ↦ AddSubgroup.mem_top _) hne
  obtain ⟨p, hpH, hp⟩ := hf.exists_dualValue_eq_flowCost_mem H hc
  refine ⟨flowCost c f.val, ⟨⟨f, rfl⟩, ?_⟩, ⟨⟨p, hp⟩, ?_⟩, p, hpH, hp⟩
  · rintro _ ⟨g, rfl⟩
    exact isMinCost_def.1 hf g
  · rintro _ ⟨q, rfl⟩
    exact dualValue_le_flowCost f q

end TauCeti
