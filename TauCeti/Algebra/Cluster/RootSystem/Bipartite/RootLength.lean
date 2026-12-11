/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.Orbit
import TauCeti.GroupTheory.GroupAction.Closure

/-!
# Root lengths along bipartite orbits

The bipartite reflections `τ_x` on the almost-positive roots of a base `b` preserve the canonical
root form `P.RootForm` on each root, so the root length is constant along every
`⟨τ_true, τ_false⟩`-orbit.

## Main results

* `RootPairing.Base.rootForm_self_almostPosNegativeSimple`: `-α_i` has the length of `α_i`.
* `RootPairing.Base.rootForm_self_bipartiteAlmostPosReflection`: `τ_x` preserves root lengths.
* `RootPairing.Base.rootForm_self_mem_closure`: every element of `⟨τ_true, τ_false⟩` preserves
  root lengths.
-/

public noncomputable section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Fintype ι] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)

omit [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
/-- A negative simple root has the root length of the corresponding simple root. -/
theorem rootForm_self_almostPosNegativeSimple (i : b.support) :
    P.RootForm (P.root (b.almostPosNegativeSimple i : ι))
        (P.root (b.almostPosNegativeSimple i : ι)) =
      P.RootForm (P.root (i : ι)) (P.root (i : ι)) := by
  rw [coe_almostPosNegativeSimple, P.root_reflectionPerm, P.reflection_apply_self, map_neg,
    map_neg, LinearMap.neg_apply, neg_neg]

variable [DecidableEq ι]

/-- Each bipartite reflection `τ_x` preserves the root length of an almost-positive root. -/
@[simp]
theorem rootForm_self_bipartiteAlmostPosReflection
    (c : (TauCeti.coxeterMatrixOfBase P b).graph.Coloring Bool) (x : Bool) (γ : b.almostPosRoots) :
    P.RootForm (P.root (b.bipartiteAlmostPosReflection c x γ : ι))
        (P.root (b.bipartiteAlmostPosReflection c x γ : ι)) =
      P.RootForm (P.root (γ : ι)) (P.root (γ : ι)) := by
  rcases b.mem_almostPosRoots.mp γ.property with hpos | ⟨i, hi⟩
  · rw [b.coe_bipartiteAlmostPosReflection_of_isPos c x γ hpos, ← P.weylGroup_apply_root]
    exact InvariantForm.apply_weylGroup_smul P (B := P.toInvariantForm)
      ((TauCeti.weylCoxeterSystem P b).colorClassProd c x) (P.root (γ : ι)) (P.root (γ : ι))
  · have hγ : γ = b.almostPosNegativeSimple i :=
      Subtype.ext (hi.symm.trans (b.coe_almostPosNegativeSimple i).symm)
    subst hγ
    by_cases hci : c i = x
    · rw [b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_eq c hci,
        rootForm_self_almostPosNegativeSimple, coe_almostPosSimple]
    · rw [b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne c hci]

/-- Every element of `⟨τ_true, τ_false⟩` preserves the root length of an almost-positive root. -/
theorem rootForm_self_mem_closure
    (c : (TauCeti.coxeterMatrixOfBase P b).graph.Coloring Bool) {g : Equiv.Perm b.almostPosRoots}
    (hg : g ∈ Subgroup.closure
      ({b.bipartiteAlmostPosReflection c true, b.bipartiteAlmostPosReflection c false} :
        Set (Equiv.Perm b.almostPosRoots)))
    (γ : b.almostPosRoots) :
    P.RootForm (P.root (g γ : ι)) (P.root (g γ : ι)) =
      P.RootForm (P.root (γ : ι)) (P.root (γ : ι)) := by
  refine TauCeti.apply_eq_of_mem_closure
    (f := fun a : b.almostPosRoots ↦ P.RootForm (P.root (a : ι)) (P.root (a : ι)))
    (fun t ht a ↦ ?_) hg γ
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact b.rootForm_self_bipartiteAlmostPosReflection c true a
  · rw [Set.mem_singleton_iff.mp ht]
    exact b.rootForm_self_bipartiteAlmostPosReflection c false a

end RootPairing.Base
