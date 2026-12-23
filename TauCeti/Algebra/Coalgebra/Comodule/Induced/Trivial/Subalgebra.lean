/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Trivial

/-!
# The algebra of functions on a quotient

Let `f : C → D` be a morphism of bialgebras, the restriction of functions from `G` to a subgroup
`H`. The comodule `O(G/H)` induced from the trivial comodule consists of the tensors `1 ⊗ c` with
`c` invariant under translation by `H`. Products of invariant functions are invariant, so `O(G/H)`
is a subalgebra of `R ⊗ C`.

## Main definitions

* `TauCeti.Comodule.inducedTrivialSubalgebra`: the comodule `TauCeti.Comodule.inducedTrivial` as a
  subalgebra of `R ⊗ C`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.3 and I.5.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

noncomputable section

variable {R C D : Type*} [CommRing R] [Semiring C] [Bialgebra R C] [Module.Flat R C]
variable [Semiring D] [Bialgebra R D] (f : C →ₐc[R] D)

/-- The comodule induced from the trivial comodule along a morphism `f : C → D` of bialgebras, as a
subalgebra of `R ⊗ C`. -/
def inducedTrivialSubalgebra : Subalgebra R (R ⊗[R] C) :=
  let φ : C →ₐ[R] D ⊗[R] C := (Algebra.TensorProduct.map (f : C →ₐ[R] D) (AlgHom.id R C)).comp
    (Bialgebra.comulAlgHom R C)
  have mem_iff (c : C) : (1 : R) ⊗ₜ[R] c ∈ inducedTrivial f ↔ φ c = 1 ⊗ₜ[R] c :=
    one_tmul_mem_inducedTrivial_iff f
  have eq_tmul (t : R ⊗[R] C) : ∃ c : C, t = 1 ⊗ₜ[R] c :=
    ⟨TensorProduct.lid R C t, by
      rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]⟩
  have one_mem : (1 : R ⊗[R] C) ∈ inducedTrivial f := by
    rw [Algebra.TensorProduct.one_def, mem_iff, map_one, Algebra.TensorProduct.one_def]
  { carrier := {t | t ∈ inducedTrivial f}
    add_mem' := fun hs ht ↦ add_mem hs ht
    mul_mem' := fun {s t} hs ht ↦ by
      obtain ⟨c, rfl⟩ := eq_tmul s
      obtain ⟨d, rfl⟩ := eq_tmul t
      rw [Set.mem_ofPred_eq, mem_iff] at hs ht
      rw [Set.mem_ofPred_eq, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mem_iff, map_mul, hs, ht,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    algebraMap_mem' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one]
      exact SMulMemClass.smul_mem r one_mem }

/-- The subalgebra has the same elements as the induced comodule. -/
@[simp]
theorem mem_inducedTrivialSubalgebra {t : R ⊗[R] C} :
    t ∈ inducedTrivialSubalgebra f ↔ t ∈ inducedTrivial f :=
  .rfl

end

end TauCeti.Comodule
