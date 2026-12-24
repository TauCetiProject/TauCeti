/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Deformation.Regular

/-!
# Checks for completed étale lifts along a regular principal ideal

For `B = ℤ`, `f = 2` and `D = ℤ ⧸ (2)`, the completed étale lift of `D` is the ring `ℤ₂` of `2`-adic
integers. The `ℤ`-algebra `ℤ ⧸ (2)` is derived `(2)`-complete and has the same ordinary reduction,
but it is not isomorphic to `ℤ₂`: the hypothesis in `TauCeti.EtaleDeformation.completionEquiv` that
`f` acts injectively cannot be dropped.
-/

public section

open scoped TensorProduct nonZeroDivisors

namespace TauCeti.Examples.EtaleDeformationRegular

-- `ℤ ⧸ (2)` is derived `(2)`-complete with the same reduction as the completed lift of `ℤ ⧸ (2)`,
-- but `2` acts on it by zero and it is not isomorphic to the completed lift.
example (L : EtaleDeformation (Ideal.span {(2 : ℤ)}) (ℤ ⧸ Ideal.span {(2 : ℤ)})) :
    IsDerivedComplete (Ideal.span {(2 : ℤ)}) (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧
      Nonempty ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})
        ≃ₐ[ℤ ⧸ Ideal.span {(2 : ℤ)}] ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧
      IsEmpty (L.completion ≃ₐ[ℤ] ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  have h2 : (2 : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 := by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self (2 : ℤ))
  refine ⟨isDerivedComplete_span_singleton_iff.2 ?_, ⟨AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (AlgHom.id _ _) (AlgHom.id ℤ _) fun _ _ ↦ .all _ _)
    (Algebra.ofId _ _) (Subsingleton.elim _ _)
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      (Ideal.Quotient.algHom_ext _ (Subsingleton.elim _ _)))⟩, ⟨fun e ↦ ?_⟩⟩
  · convert Function.bijective_id using 1
    funext x n
    rw [telescope_apply, Algebra.smul_def, map_ofNat, h2, zero_mul, sub_zero, id]
  · have h10 : (1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 := by
      rw [← e.symm.map_eq_zero_iff]
      refine L.isSMulRegular_completion (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
        (e.injective ?_)
      dsimp only
      rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, map_mul, map_mul, map_ofNat e, h2,
        zero_mul, zero_mul]
    have : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h10)
    have := Ideal.mem_span_singleton.1 this
    omega

end TauCeti.Examples.EtaleDeformationRegular
