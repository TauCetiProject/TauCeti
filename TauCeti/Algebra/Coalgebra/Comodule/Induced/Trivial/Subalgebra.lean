/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike

/-!
# The algebra of functions on a quotient

Let `f : C → D` be a morphism of bialgebras, the restriction of functions from `G` to a subgroup
`H`. The comodule `O(G/H)` induced from the trivial comodule consists of the tensors `1 ⊗ c` with
`c` invariant under translation by `H`. Products of invariant functions are invariant, so `O(G/H)`
is a subalgebra of `R ⊗ C`.

## Main definitions

* `TauCeti.Comodule.inducedTrivialSubalgebra`: the comodule `TauCeti.Comodule.inducedTrivial` as a
  subalgebra of `R ⊗ C`.

## Main results

* `TauCeti.Comodule.one_tmul_mem_inducedTrivial_iff_mem_leftWeightSubcomodule`: the elements of the
  induced comodule are the functions of trivial left weight.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3 and I.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

noncomputable section

variable {R C D : Type*} [CommRing R] [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- The tensor `1 ⊗ c` lies in the comodule induced from the trivial comodule exactly when `c` has
the trivial left weight, that is, the weight of the group-like element `1`. -/
theorem one_tmul_mem_inducedTrivial_iff_mem_leftWeightSubcomodule {c : C} :
    (1 : R) ⊗ₜ[R] c ∈ inducedTrivial f ↔
      c ∈ (1 : GroupLike R D).leftWeightSubcomodule f.toCoalgHom :=
  -- The trivial coaction is by definition the one attached to the group-like element `1`.
  one_tmul_mem_induced_groupLike_iff f.toCoalgHom (1 : GroupLike R D)

/-- The comodule induced from the trivial comodule along a morphism `f : C → D` of bialgebras, as a
subalgebra of `R ⊗ C`. -/
def inducedTrivialSubalgebra : Subalgebra R (R ⊗[R] C) :=
  have mem_iff (c : C) := one_tmul_mem_inducedTrivial_iff_mem_leftWeightSubcomodule f (c := c)
  have surj : Function.Surjective (TensorProduct.mk R R C 1) :=
    TensorProduct.mk_surjective R C R Function.surjective_id
  have one_mem : (1 : R ⊗[R] C) ∈ inducedTrivial f :=
    (mem_iff 1).mpr (GroupLike.one_mem_leftWeightSubcomodule f)
  { carrier := {t | t ∈ inducedTrivial f}
    add_mem' := fun hs ht ↦ add_mem hs ht
    mul_mem' := fun {s t} hs ht ↦ by
      obtain ⟨c, rfl⟩ := surj s
      obtain ⟨d, rfl⟩ := surj t
      have h := GroupLike.mul_mem_leftWeightSubcomodule ((mem_iff c).mp hs) ((mem_iff d).mp ht)
      rw [one_mul] at h
      rw [Set.mem_ofPred_eq, TensorProduct.mk_apply, TensorProduct.mk_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      exact (mem_iff _).mpr h
    algebraMap_mem' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one]
      exact SMulMemClass.smul_mem r one_mem }

/-- The subalgebra has the same elements as the induced comodule. -/
@[simp]
theorem mem_inducedTrivialSubalgebra {t : R ⊗[R] C} :
    t ∈ inducedTrivialSubalgebra f ↔ t ∈ inducedTrivial f :=
  -- The carrier of the subalgebra is this set by definition.
  .rfl

end

end TauCeti.Comodule
