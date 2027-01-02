/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Length
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Quotient
import TauCeti.LinearAlgebra.Quotient.Nilpotent

/-!
# Unipotent points and simple representations

Let `H` be a Hopf algebra over a field `k`, such as the coordinate ring of an affine group, and let
`g` be a point of `H` with values in a commutative `k`-algebra `K`. It is unipotent if and only if
it acts unipotently on the scalar extension to `K` of every simple finite-dimensional
representation.

## Main declarations

* `TauCeti.HopfAlgebra.isUnipotentPoint_iff_forall_isSimpleOrder`: the criterion.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v w

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
  {K : Type w} [CommRing K] [Algebra k K]

/-- A point of a Hopf algebra over a field `k`, with values in a commutative `k`-algebra `K`, is
unipotent if and only if it acts unipotently on the scalar extension to `K` of every simple
finite-dimensional representation. -/
theorem isUnipotentPoint_iff_forall_isSimpleOrder (g : WithConv (H →ₐ[k] K)) :
    IsUnipotentPoint g ↔ ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V]
      [Module.Finite k V] [IsSimpleOrder (Subcomodule k H V)],
      IsNilpotent (Comodule.endOfPoint V g.ofConv - 1) := by
  refine ⟨fun hg V _ _ _ _ _ ↦ hg.isNilpotent_endOfPoint_sub_one V, fun hg ↦ ?_⟩
  have key (n : ℕ∞) : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]
      [Module.Finite k M], Module.length k M = n →
        IsNilpotent (Comodule.endOfPoint M g.ofConv - 1) := by
    induction n using WellFoundedLT.induction with
    | _ n ih =>
      rintro M _ _ _ _ rfl
      obtain hM | hM := subsingleton_or_nontrivial M
      · exact isNilpotent_of_subsingleton
      have := (Subcomodule.nontrivial_iff (R := k) (C := H)).mpr hM
      obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Subcomodule k H M)
      have := S.isSimpleOrder_of_isAtom hS
      have := Subcomodule.finite_of_isAtom hS
      have hexact : Function.Exact (S.subtype.toLinearMap.baseChange K)
          (S.mkQ.toLinearMap.baseChange K) := by
        rw [Subcomodule.subtype_toLinearMap, Subcomodule.mkQ_toLinearMap,
          LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
        -- By definition `S` and `S.toSubmodule` have the same elements and the same inclusion.
        exact lTensor_exact K (LinearMap.exact_subtype_mkQ S.toSubmodule)
          S.toSubmodule.mkQ_surjective
      have hsub := Comodule.baseChange_comp_endOfPoint S.subtype g.ofConv
      have hquot := Comodule.baseChange_comp_endOfPoint S.mkQ g.ofConv
      exact Module.End.isNilpotent_of_exact hexact
        (by simpa using Module.End.sub_algebraMap_comp_eq_comp_sub_algebraMap hsub.symm 1)
        (by simpa using (Module.End.sub_algebraMap_comp_eq_comp_sub_algebraMap hquot.symm 1).symm)
        (hg S)
        (ih _ (S.toSubmodule.length_quotient_lt (mt Subcomodule.toSubmodule_eq_bot.mp hS.1))
          (M ⧸ S.toSubmodule) rfl)
  exact (isUnipotentPoint_iff_forall_isNilpotent_endOfPoint_sub_one g).mpr fun M ↦ key _ M rfl

end TauCeti.HopfAlgebra
