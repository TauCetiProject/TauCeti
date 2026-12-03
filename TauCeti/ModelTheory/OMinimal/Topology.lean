/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Basic
public import Mathlib.Topology.Order.WithTop

/-!
# Topology of one-dimensional definable sets

In the order topology, `OMinimalStructure.Definable.closure` and
`OMinimalStructure.Definable.interior` show that definability is preserved by closure and interior
in `Fin 1 → R`. The closure proof uses `OMinimalStructure.definable_one_iff`: closing a finite
union of points and open intervals can only add interval endpoints.
-/

open Set

namespace TauCeti.OMinimalStructure

/-- Evaluation at zero determines a function on `Fin 1`. -/
private theorem eval_zero_injective {α : Type*} : Function.Injective (fun x : Fin 1 → α => x 0) :=
  fun _ _ h => funext (Fin.forall_fin_one.mpr h)

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
variable {S : OMinimalStructure R}

/-- The single-interval case of definable closure, using the endpoint presentation in
`definable_one_iff`. -/
private theorem definable_closure_interval (a : WithBot R) (b : WithTop R) :
    S.Definable 1 (closure {x : Fin 1 → R | a < (x 0 : WithBot R) ∧ (x 0 : WithTop R) < b}) := by
  classical
  let I : Set (Fin 1 → R) := {x | a < (x 0 : WithBot R) ∧ (x 0 : WithTop R) < b}
  have hI : S.Definable 1 I :=
    S.definable_one_iff.mpr ⟨∅, {(a, b)}, by
      ext x
      simp [I]⟩
  let f : (Fin 1 → R) → WithBot R := fun x => x 0
  let g : (Fin 1 → R) → WithTop R := fun x => x 0
  have hf : Continuous f := WithBot.continuous_coe.comp (continuous_apply 0)
  have hg : Continuous g := WithTop.continuous_coe.comp (continuous_apply 0)
  have hle : closure I ⊆ {x | a ≤ f x ∧ g x ≤ b} :=
    closure_minimal (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const hf).inter (isClosed_le hg continuous_const))
  have hends : (f ⁻¹' {a} ∪ g ⁻¹' {b}).Finite :=
    ((finite_singleton a).preimage (WithBot.coe_injective.comp eval_zero_injective).injOn).union
      ((finite_singleton b).preimage (WithTop.coe_injective.comp eval_zero_injective).injOn)
  have hdiff : (closure I \ I).Finite := hends.subset <| by
    intro x hx
    obtain ⟨ha, hb⟩ := hle hx.1
    rcases lt_or_eq_of_le ha with ha | ha
    · exact (lt_or_eq_of_le hb).elim (fun hb => (hx.2 ⟨ha, hb⟩).elim) fun hb => .inr hb
    · exact .inl ha.symm
  rw [← union_sdiff_cancel (subset_closure : I ⊆ closure I)]
  exact hI.union (S.definable_of_finite hdiff)

/-- The closure of a one-dimensional definable set in the product of the order topology on `R`
is definable. -/
public theorem Definable.closure {s : Set (Fin 1 → R)} (hs : S.Definable 1 s) :
    S.Definable 1 (closure s) := by
  rcases S.definable_one_iff.mp hs with ⟨F, J, h⟩
  let P : Set (Fin 1 → R) := {x | x 0 ∈ F}
  let I (p : WithBot R × WithTop R) : Set (Fin 1 → R) :=
    {x | p.1 < (x 0 : WithBot R) ∧ (x 0 : WithTop R) < p.2}
  have hP : P.Finite :=
    F.finite_toSet.preimage eval_zero_injective.injOn
  have hs' : s = P ∪ ⋃ p ∈ (J : Set (WithBot R × WithTop R)), I p := by
    rw [h]
    ext x
    simp only [P, I, mem_ofPred_eq, mem_union, mem_iUnion, Finset.mem_coe, exists_prop]
  rw [hs', closure_union, hP.isClosed.closure_eq, J.finite_toSet.closure_biUnion]
  exact (S.definable_of_finite hP).union <|
    Definable.biUnion J.finite_toSet fun p _ => definable_closure_interval p.1 p.2

/-- The interior of a one-dimensional definable set in the product of the order topology on `R`
is definable. -/
public theorem Definable.interior {s : Set (Fin 1 → R)} (hs : S.Definable 1 s) :
    S.Definable 1 (interior s) := by
  rw [interior_eq_compl_closure_compl]
  exact hs.compl.closure.compl

end TauCeti.OMinimalStructure
