/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Basic
public import TauCeti.Topology.Order.NeighborhoodBasis

/-!
# Topology of definable sets

In the product of the order topology, `OMinimalStructure.Definable.closure` and
`OMinimalStructure.Definable.interior` show that definability is preserved by closure and interior
in every finite power. The closure proof uses `mem_closure_iff_forall_box_meets` to quantify over
open boxes using only coordinates in the original order.
-/

open Filter Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
variable {S : OMinimalStructure R} {n : ℕ}

/-- The closure of a definable set in a finite power of an order topology is definable. -/
public theorem Definable.closure {s : Set (Fin n → R)} (hs : S.Definable n s) :
    S.Definable n (closure s) := by
  classical
  let X : Fin n → Fin (n + (n + n)) := Fin.castAdd (n + n)
  let A : Fin n → Fin (n + (n + n)) := Fin.natAdd n ∘ Fin.castAdd n
  let B : Fin n → Fin (n + (n + n)) := Fin.natAdd n ∘ Fin.natAdd n
  let L : Fin (n + (n + n)) → Fin ((n + (n + n)) + n) := Fin.castAdd n
  let Y : Fin n → Fin ((n + (n + n)) + n) := Fin.natAdd (n + (n + n))
  let meets (z : Fin (n + (n + n)) → R) :=
    ∃ y ∈ s, y ∈ orderBox (z ∘ X) (fun i => (z (A i), z (B i)))
  have hrel : S.Definable ((n + (n + n)) + n) {w | w ∈ (fun w => w ∘ Y) ⁻¹' s ∧
      (w ∘ Y) ∈ orderBox (fun i => w (L (X i))) (fun i => (w (L (A i)), w (L (B i))))} := by
    rw [ofPred_and, ofPred_mem_eq]
    refine (hs.preimage_comp Y).inter ?_
    simp only [orderBox_apply, ofPred_forall, Function.comp_apply]
    refine Definable.iInter fun i => ?_
    simp only [ofPred_and, imp_iff_not_or, ofPred_or, ← Set.compl_ofPred]
    exact ((S.definable_setOf_lt _ _).compl.union (S.definable_setOf_lt _ _)).inter
      ((S.definable_setOf_lt _ _).compl.union (S.definable_setOf_lt _ _))
  have hmeet : S.Definable (n + (n + n)) {z | meets z} := by
    simpa only [meets, Set.mem_preimage, Function.comp_def, L, Y,
      Fin.append_left, Fin.append_right] using
      hrel.exists_append
  have hnot : S.Definable (n + (n + n)) {z | ¬ meets z} := by
    rw [← Set.compl_ofPred]
    exact hmeet.compl
  have hgood : S.Definable n {x | ¬ ∃ v : Fin (n + n) → R, ¬ meets (Fin.append x v)} := by
    rw [← Set.compl_ofPred]
    exact (Definable.exists_append (p := fun z => ¬ meets z) hnot).compl
  have hclosure : _root_.closure s = {x | ¬ ∃ v : Fin (n + n) → R, ¬ meets (Fin.append x v)} := by
    ext x
    simp only [mem_closure_iff_forall_box_meets, mem_ofPred_eq, not_exists, not_not]
    simp only [meets, X, A, B, Function.comp_def, Fin.append_left, Fin.append_right]
    constructor
    · intro h v
      exact h (fun i => (v (Fin.castAdd n i), v (Fin.natAdd n i)))
    · intro h p
      simpa only [Fin.append_left, Fin.append_right] using
        h (Fin.append (fun i => (p i).1) (fun i => (p i).2))
  exact hclosure ▸ hgood

/-- The interior of a definable set in a finite power of an order topology is definable. -/
public theorem Definable.interior {s : Set (Fin n → R)} (hs : S.Definable n s) :
    S.Definable n (interior s) := by
  rw [interior_eq_compl_closure_compl]
  exact hs.compl.closure.compl

end TauCeti.OMinimalStructure
