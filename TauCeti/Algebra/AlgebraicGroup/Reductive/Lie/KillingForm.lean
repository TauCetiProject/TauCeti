/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.KillingForm
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# The Killing form of a reductive group on opposite weight spaces

Let `G` be a reductive group over a field of characteristic zero, and let `D(A) → G` be a
homomorphism from a diagonalizable group, for instance a cocharacter or the inclusion of a split
torus. The Killing form of `Lie G` pairs the weight spaces of `α` and `-α` without kernel, for every
character `α` of infinite order. Indeed all other weight spaces are orthogonal to that of `α`, so
the kernel is contained in the radical of the Killing form. This radical is the centre of `Lie G`,
on which `D(A)` has no weight of infinite order. This needs no maximal torus and no algebraic
closure.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.separatingLeft_domRestrict₁₂_killingForm`: no nonzero
  vector of a weight `α` of infinite order is orthogonal to the vectors of weight `-α` for the
  Killing form.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §8.1.
-/

public section

open Module

namespace TauCeti

universe u

/-- **Opposite weight spaces pair without kernel.** In a reductive group over a field of
characteristic zero, let `x` be a tangent vector of weight `α` for a homomorphism from a
diagonalizable group, where `α` has infinite order. If `x` is orthogonal to all vectors of weight
`-α` for the Killing form, then `x = 0`. This applies to all nonzero weights of split tori and of
cocharacters, as their character groups are torsion-free. -/
theorem reductiveCommHopfAlgProperty.separatingLeft_domRestrict₁₂_killingForm
    {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    {A : Type*} [AddCommGroup A] (π : H →ₐc[k] MonoidAlgebra k (Multiplicative A)) {α : A}
    (hα : ¬IsOfFinAddOrder α) :
    ((killingForm k (Dual k (Bialgebra.CotangentSpace k H))).domRestrict₁₂
      (Derivation.adjointWeightSpace π (Multiplicative.ofAdd α))
      (Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-α)))).SeparatingLeft := by
  rintro ⟨x, hx⟩ hxy
  have := hH.hasCentralRadical_dual_cotangentSpace
  -- `x` is orthogonal to all weight spaces, so it is in the radical of the Killing form, which is
  -- the centre.
  have hxc : x ∈ LieAlgebra.center k (Dual k (Bialgebra.CotangentSpace k H)) := by
    rw [← killingCompl_top_eq_center, LieIdeal.mem_killingCompl]
    intro z _
    rw [LieModule.traceForm_comm]
    have hz : z ∈ ⨆ χ, Derivation.adjointWeightSpace π χ := by
      -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
      let _ : DecidableEq (Multiplicative A) := Classical.decEq _
      rw [(Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine (iSup_le fun χ y hy ↦ ?_ : _ ≤ LinearMap.ker (killingForm k _ x)) hz
    rw [LinearMap.mem_ker]
    by_cases hχ : Multiplicative.ofAdd α * χ = 1
    · rw [← inv_eq_iff_mul_eq_one, ← ofAdd_neg] at hχ
      exact hxy ⟨y, hχ ▸ hy⟩
    · exact Derivation.killingForm_eq_zero_of_mem_adjointWeightSpace hχ hx hy
  -- Some vector acts on the weight space of `α` as the identity, but it commutes with `x`.
  obtain ⟨c, t, hc, ht⟩ := Derivation.exists_apply_eq_and_forall_lie_eq_apply_smul π hα 1
  have htx := ht α x hx
  rw [hc, one_smul] at htx
  exact Subtype.ext (htx.symm.trans ((LieModule.mem_maxTrivSubmodule _ _ _ x).mp hxc t))

end TauCeti
