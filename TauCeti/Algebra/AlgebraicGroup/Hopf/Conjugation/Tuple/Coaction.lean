/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction

/-!
# Simultaneous conjugation as a coaction

Let `H = Spec C` be an affine group over a commutative semiring `O`, and let `ι` be a finite type.
The group `H` acts on `H^ι` by simultaneous conjugation. This file describes the action as a
comodule algebra structure on the tensor power of `C`, so that the general results on affine
quotients apply to the algebra `TauCeti.HopfAlgebra.tupleInvariants` of invariant functions on
tuples.

## Main definitions

* `TauCeti.HopfAlgebra.tupleConjugationAction`: the right action of `H` on `H^ι` by simultaneous
  conjugation.

## Main results

* `TauCeti.HopfAlgebra.coinvariants_tupleConjugationAction`: its coinvariants are the invariant
  functions on tuples.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>, Definition 3.1.
-/

public section

noncomputable section

open PiTensorProduct TensorProduct WithConv TauCeti.ComoduleAlgebra

namespace TauCeti.HopfAlgebra

universe u v w

variable {O : Type u} {C : Type v} {ι : Type w} [CommSemiring O] [CommSemiring C] [HopfAlgebra O C]
  [Fintype ι] [DecidableEq ι]

variable (O C ι) in
/-- The right action of an affine group `H = Spec C` on `H^ι` by simultaneous conjugation. The point
`g` sends the tuple `x` to `g⁻¹ * x * g`. -/
def tupleConjugationAction : NaturalAction O C (⨂[O] _ : ι, C) where
  act p g := tupleEval fun i ↦
    g⁻¹ * toConv (p.comp (singleAlgHom (R := O) (A := fun _ : ι ↦ C) i)) * g
  act_one p := by simp [AlgHom.tupleEval_toConv_comp_singleAlgHom]
  act_mul p g h := by simp [mul_assoc]
  comp_act φ p g := by
    have h (i : ι) :
        AlgHom.mapValue φ (toConv (p.comp (singleAlgHom (R := O) (A := fun _ : ι ↦ C) i))) =
          toConv ((φ.comp p).comp (singleAlgHom i)) := by
      rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc]
    simp only [comp_tupleEval, map_mul, map_inv, h]

/-- The action on the point of `H^ι` that a tuple defines. -/
@[simp]
theorem tupleConjugationAction_act_tupleEval {S : Type max v u w} [CommSemiring S] [Algebra O S]
    (x : ι → WithConv (C →ₐ[O] S)) (g : WithConv (C →ₐ[O] S)) :
    (tupleConjugationAction O C ι).act (tupleEval x) g = tupleEval fun i ↦ g⁻¹ * x i * g := by
  simp [tupleConjugationAction]

variable (O C ι) in
/-- The functions on `H^ι` that are invariant under simultaneous conjugation are the coinvariants of
the conjugation action. -/
theorem coinvariants_tupleConjugationAction :
    letI := (tupleConjugationAction O C ι).toComoduleAlgebra
    coinvariants O C (⨂[O] _ : ι, C) = tupleInvariants O C ι := by
  let := (tupleConjugationAction O C ι).toComoduleAlgebra
  ext f
  rw [mem_coinvariants_iff_forall_pointAct, mem_tupleInvariants_iff]
  refine ⟨fun h S _ _ g x ↦ ?_, fun h S _ _ p g ↦ ?_⟩
  · have := h S (tupleEval x) g⁻¹
    rwa [NaturalAction.pointAct_toComoduleAlgebra, tupleConjugationAction_act_tupleEval,
      inv_inv] at this
  · have := h S g⁻¹ fun i ↦ toConv (p.comp (singleAlgHom (R := O) (A := fun _ : ι ↦ C) i))
    rwa [inv_inv, ← tupleConjugationAction_act_tupleEval,
      AlgHom.tupleEval_toConv_comp_singleAlgHom, ← NaturalAction.pointAct_toComoduleAlgebra] at this

end TauCeti.HopfAlgebra
