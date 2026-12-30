/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TauCeti.GroupTheory.GroupAction.Orbit.PrimeOrder
import Mathlib.GroupTheory.GroupAction.SubMulAction
import TauCeti.Algebra.Group.Action.End

/-!
# The action on tuples with a given sum

Let a group `G` act on a finite type `ι`, and let `A` be an additive commutative monoid. Then `G`
permutes the entries of the tuples `p : ι → A`, by `(g • p) i = p (g⁻¹ • i)`, and preserves their
sum. So it acts on the tuples with sum `n`. If the entries are the degrees of the factors of a
tensor power of a graded module, these are the multidegrees of total degree `n`.

## Main definitions

* `MulAction.fixedSumAction G ι n`: the action of `G` on `{p : ι → A // ∑ i, p i = n}`.

## Main results

* `MulAction.fixedSumAction_smul_apply`: `(g • p) i = p (g⁻¹ • i)`.
* `MulAction.stabilizer_fixedSumAction_eq_bot_of_prime_card`: if `G` has prime order and acts
  transitively on `ι`, then the nonconstant tuples have trivial stabilizer.
-/

public section

namespace MulAction

variable (G ι : Type*) {A : Type*} [Group G] [MulAction G ι] [Fintype ι] [AddCommMonoid A] (n : A)

-- The tuples with sum `n`, as a stable subset of `ι → A` under `arrowAction`.
private def fixedSumSubMulAction :
    letI := arrowAction (G := G) (A := ι) (B := A)
    SubMulAction G (ι → A) :=
  letI := arrowAction (G := G) (A := ι) (B := A)
  { carrier := {p | ∑ i, p i = n}
    smul_mem' := fun g p hp ↦ by
      rw [Set.mem_ofPred_eq] at hp ⊢
      simp only [TauCeti.arrowAction_smul_apply, ← toPerm_apply]
      rw [Equiv.sum_comp, hp] }

/-- A group `G` acting on `ι` acts on the tuples `p : ι → A` with sum `n` by
`(g • p) i = p (g⁻¹ • i)`. This is not an instance, like `arrowAction`, of which it is the
restriction. -/
@[instance_reducible]
def fixedSumAction : MulAction G {p : ι → A // ∑ i, p i = n} :=
  letI := arrowAction (G := G) (A := ι) (B := A)
  -- The index type is the coercion of `fixedSumSubMulAction` to a type, written out.
  inferInstanceAs (MulAction G (fixedSumSubMulAction G ι n))

/-- A group element permutes the entries of a tuple with sum `n`. -/
@[simp]
theorem fixedSumAction_smul_apply (g : G) (p : {p : ι → A // ∑ i, p i = n}) (i : ι) :
    letI := fixedSumAction G ι n
    (g • p).val i = p.val (g⁻¹ • i) := by
  let := arrowAction (G := G) (A := ι) (B := A)
  -- By definition, `fixedSumAction` is the action on the stable subset `fixedSumSubMulAction`.
  exact (congrFun (SubMulAction.val_smul (p := fixedSumSubMulAction G ι n) g p) i).trans
    (TauCeti.arrowAction_smul_apply g p.val i)

/-- If `G` has prime order and acts transitively on `ι`, then the nonconstant tuples with sum `n`
have trivial stabilizer. -/
theorem stabilizer_fixedSumAction_eq_bot_of_prime_card [IsPretransitive G ι]
    (hG : (Nat.card G).Prime) {p : {p : ι → A // ∑ i, p i = n}}
    (hp : p.val ∉ Set.range (Function.const ι)) :
    letI := fixedSumAction G ι n
    stabilizer G p = ⊥ := by
  -- If `ι` is empty, the only tuple is constant.
  have : Nonempty ι := not_isEmpty_iff.1 fun _ ↦ hp ⟨0, Subsingleton.elim _ _⟩
  let := arrowAction (G := G) (A := ι) (B := A)
  -- By definition, `fixedSumAction` is the action on the stable subset `fixedSumSubMulAction`.
  exact (SubMulAction.stabilizer_of_subMul (p := fixedSumSubMulAction G ι n) p).trans
    (stabilizer_arrowAction_eq_bot_of_prime_card hG hp)

end MulAction
