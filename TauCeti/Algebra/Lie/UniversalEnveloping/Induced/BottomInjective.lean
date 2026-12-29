/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.RightFree
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Injectivity of the bottom map of Lie induction

Let `B` be a Lie subalgebra of a Lie algebra `L` over a commutative ring `R` that has a module
complement `A` in `L`, with `A` and `B` free over `R`; `A` need not be a Lie subalgebra. For every
left `U(B)`-module `W`, the bottom map `w ↦ 1 ⊗ w` of the induced module `U(L) ⊗_{U(B)} W` is
injective. The right PBW basis of `U(L)` over `U(B)` contains the unit as the empty complement
monomial, and the balanced tensor coordinate at that basis vector is a left inverse of the bottom
map. This left inverse is additive, but in general not `U(B)`-linear, so it does not split the
bottom map as a map of left `U(B)`-modules. Over a field every Lie subalgebra has such a
complement, so the bottom map is injective for every Lie subalgebra.

For a complement that is itself a Lie subalgebra, the injectivity is
`LieSubalgebra.balancedExtension_one_tmul_injective`. An embedding of `W` into the restriction of a
Lie `L`-module gives injectivity by Frobenius reciprocity, without any complement
(`LieSubalgebra.balancedExtension_one_tmul_injective_of_embedding`).

This is a modified port of `VOA/Maintained/Foundations/Foundations/PBWTheorem/Induced.lean`
from `jcguu95/Lean_VOA` at commit `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.
It uses Tau Ceti's balanced tensor product and relative PBW basis.

## Main results

* `LieSubalgebra.balancedExtension_one_tmul_injective_of_isCompl`: the bottom map is injective
  if `B` and a module complement of `B` are free over `R`.
* `LieSubalgebra.balancedExtension_one_tmul_injective_of_field`: over a field, the bottom map is
  injective for every Lie subalgebra.

## References

* F. K. Popov and L. Rastelli, *Vertex Operator Algebras in Lean*, v1.1,
  Theorem 3.17, pp. 130–131.
-/

public section

open TauCeti

namespace LieSubalgebra

section IsCompl

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (B : LieSubalgebra R L)

local notation "Φ" => RingHomClass.toRingHom (TauCeti.UniversalEnvelopingAlgebra.map R B.incl)

/-- If a Lie subalgebra `B` and a module complement of `B` are free over `R`, the bottom map
`w ↦ 1 ⊗ w` of the module induced from any left `U(B)`-module is injective. The complement need
not be a Lie subalgebra. -/
theorem balancedExtension_one_tmul_injective_of_isCompl {A : Submodule R L}
    (hA : IsCompl A (B : Submodule R L)) [Module.Free R A] [Module.Free R B]
    {W : Type*} [AddCommGroup W] [Module (_root_.UniversalEnvelopingAlgebra R B) W] :
    Function.Injective (BalancedExtension.tmul Φ 1 : W → BalancedExtension Φ W) := by
  obtain ⟨_, b, i, hi⟩ := B.exists_basis_scalars_of_isCompl hA
  refine Function.LeftInverse.injective
    (g := fun z ↦ b.balancedTensorProductEquiv (k := ℤ) (N := W) z i) fun w ↦ ?_
  simp [BalancedExtension.tmul_def, ← hi]

end IsCompl

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (B : LieSubalgebra K L)

local notation "Φ" => RingHomClass.toRingHom (TauCeti.UniversalEnvelopingAlgebra.map K B.incl)

/-- Over a field, the bottom map of the module induced from any Lie subalgebra is injective. -/
theorem balancedExtension_one_tmul_injective_of_field
    {W : Type*} [AddCommGroup W] [Module (_root_.UniversalEnvelopingAlgebra K B) W] :
    Function.Injective (BalancedExtension.tmul Φ 1 : W → BalancedExtension Φ W) :=
  have ⟨_, hA⟩ := Submodule.exists_isCompl (B : Submodule K L)
  B.balancedExtension_one_tmul_injective_of_isCompl hA.symm

end LieSubalgebra
