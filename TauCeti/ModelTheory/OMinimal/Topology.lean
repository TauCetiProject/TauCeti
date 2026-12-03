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
in every finite power. The closure proof uses `nhds_basis_Ioo_imp` to quantify over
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
  let meets (z : Fin (n + (n + n)) → R) := ∃ y ∈ s, ∀ i,
    (z (A i) < z (X i) → z (A i) < y i) ∧ (z (X i) < z (B i) → y i < z (B i))
  have hrel : S.Definable ((n + (n + n)) + n) {w | (w ∘ Y) ∈ s ∧ ∀ i,
      (w (L (A i)) < w (L (X i)) → w (L (A i)) < w (Y i)) ∧
      (w (L (X i)) < w (L (B i)) → w (Y i) < w (L (B i)))} := by
    rw [ofPred_and]
    refine (hs.preimage_comp Y).inter ?_
    rw [ofPred_forall]
    refine Definable.iInter fun i => ?_
    simp only [ofPred_and, imp_iff_not_or, ofPred_or]
    exact ((S.definable_setOf_lt _ _).compl.union (S.definable_setOf_lt _ _)).inter
      ((S.definable_setOf_lt _ _).compl.union (S.definable_setOf_lt _ _))
  have hmeet : S.Definable (n + (n + n)) {z | meets z} := by
    simpa only [meets, Function.comp_def, L, Y, Fin.append_left, Fin.append_right] using
      hrel.exists_append
  have hgood : S.Definable n {x | ¬ ∃ v : Fin (n + n) → R, ¬ meets (Fin.append x v)} :=
    (Definable.exists_append (p := fun z => ¬ meets z) hmeet.compl).compl
  have hclosure : _root_.closure s = {x | ¬ ∃ v : Fin (n + n) → R, ¬ meets (Fin.append x v)} := by
    ext x
    have hb := Filter.HasBasis.iInf_of_finite fun i : Fin n =>
      (nhds_basis_Ioo_imp (x i)).comap (fun y : Fin n → R => y i)
    rw [← Filter.pi, ← nhds_pi] at hb
    simp only [mem_closure_iff_nhds_basis hb, forall_const, mem_ofPred_eq, not_exists,
      not_forall_not, mem_iInter, mem_preimage, meets, X, A, B, Function.comp_apply,
      Fin.append_left, Fin.append_right]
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
