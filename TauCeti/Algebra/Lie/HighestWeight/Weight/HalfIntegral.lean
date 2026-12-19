/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.Submodule.Atom
public import Mathlib.Basic.Real.Basic

/-!
# The highest-weight test for half-integral weights

Let `M` be an irreducible highest-weight module with highest weight `lam`, relative to a
splitting Cartan subalgebra `H` of a finite-dimensional Killing Lie algebra. If an additive
functional `ν : Module.Dual K H →+ ℝ` takes half-integral values on the simple roots, then it
takes half-integral values on every weight of `M` if and only if it does on `lam`.
Neither finite dimensionality of `M`, algebraic closure of `K`, nor dominance of `ν` is needed.

This file specializes `TauCeti.IsHighestWeightVector.map_mem_iff_of_lieSpan_eq_top` from
`TauCeti/Algebra/Lie/HighestWeight/Module.lean`. That theorem states the general form: for any
additive map to an additive group and any additive subgroup containing the images of the simple
roots, membership of the image of a weight in that subgroup is equivalent to membership of the
image of the highest weight. It holds whenever a highest weight vector generates `M`, including
reducible highest-weight modules, and rests on the weight-cone theorem of the same file: every
weight differs from `lam` by a sum of simple roots.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §6.12, Lemma 6.30.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}

/-- In an irreducible highest-weight module, every weight has half-integral image under an
additive real functional if and only if the highest weight does, provided the simple roots have
half-integral images. This includes infinite-dimensional modules. -/
theorem forall_weight_halfIntegral_iff_highestWeight [LieModule.IsIrreducible K L M]
    (hv : IsHighestWeightVector b lam v) (ν : Dual K H →+ ℝ)
    (hν : ∀ i ∈ b.support, ∃ n : ℤ, 2 * ν ((IsKilling.rootSystem H).root i) = n) :
    (∀ μ : Dual K H, genWeightSpace M (μ : H → K) ≠ ⊥ →
      ∃ n : ℤ, 2 * ν μ = n) ↔ ∃ n : ℤ, 2 * ν lam = n := by
  let ψ : Dual K H →+ ℝ := 2 • ν
  let S : AddSubgroup ℝ := (Int.castAddHom ℝ).range
  have hmem (μ : Dual K H) : ψ μ ∈ S ↔ ∃ n : ℤ, 2 * ν μ = n := by
    simp only [S, ψ, AddMonoidHom.mem_range, Int.coe_castAddHom, AddMonoidHom.add_apply,
      two_nsmul, two_mul, eq_comm]
  have hroot : ∀ i ∈ b.support, ψ ((IsKilling.rootSystem H).root i) ∈ S :=
    fun i hi ↦ (hmem _).2 (hν i hi)
  refine ⟨fun h ↦ h lam hv.genWeightSpace_ne_bot, fun h μ hμ ↦ ?_⟩
  exact (hmem μ).1 ((hv.map_mem_iff_of_lieSpan_eq_top
    (lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero) ψ S hroot hμ).2 ((hmem lam).2 h))

end TauCeti
