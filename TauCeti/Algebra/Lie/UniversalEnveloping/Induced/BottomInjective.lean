/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.FrobeniusReciprocity
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.RightFree
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Injectivity of the bottom map of Lie induction

For any Lie subalgebra `B` of a Lie algebra `L` over a field, a left `U(B)`-module `W`
embeds in the induced module `U(L) ⊗_{U(B)} W` by `w ↦ 1 ⊗ w`. The empty monomial in
the right PBW basis of `U(L)` provides a coordinate projection that splits this map.
An embedding of `W` into the restriction of a Lie `L`-module also proves injectivity
by Frobenius reciprocity, over any commutative base ring.

This is a modified port of `VOA/Maintained/Foundations/Foundations/PBWTheorem/Induced.lean`
from `jcguu95/Lean_VOA` at commit `72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`.
It uses Tau Ceti's balanced tensor product and relative PBW basis.

## References

* F. K. Popov and L. Rastelli, *Vertex Operator Algebras in Lean*, v1.1,
  Theorem 3.17, pp. 130–131.
-/

public section

open Module MulOpposite TauCeti
open scoped BalancedExtension.LieAction

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (B : LieSubalgebra R L)

local notation "Φ" => RingHomClass.toRingHom (TauCeti.UniversalEnvelopingAlgebra.map R B.incl)

variable {W : Type*} [AddCommGroup W] [Module (_root_.UniversalEnvelopingAlgebra R B) W]

/-- An injective homomorphism from `W` to the restriction of a Lie `L`-module makes
the bottom map of the induced module injective. -/
theorem balancedExtension_one_tmul_injective_of_embedding
    [Module R W] [LieRingModule B W] [IsScalarTower R (_root_.UniversalEnvelopingAlgebra R B) W]
    {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (hW : ∀ (y : B) (w : W), _root_.UniversalEnvelopingAlgebra.ι R y • w = ⁅y, w⁆)
    (j : W →ₗ⁅R,B⁆ M) (hj : Function.Injective j) :
    Function.Injective (BalancedExtension.tmul Φ 1 : W → BalancedExtension Φ W) := by
  intro x y hxy
  apply hj
  simpa using congrArg ((B.balancedExtensionLieHomEquiv hW).symm j) hxy

end LieSubalgebra

namespace LieSubalgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (B : LieSubalgebra K L)

local notation "UB" => _root_.UniversalEnvelopingAlgebra K B
local notation "Φ" => RingHomClass.toRingHom (TauCeti.UniversalEnvelopingAlgebra.map K B.incl)

/-- Over a field, the bottom map of the module induced from any Lie subalgebra is injective. -/
theorem balancedExtension_one_tmul_injective_of_field
    {W : Type*} [AddCommGroup W] [Module UB W] :
    Function.Injective (BalancedExtension.tmul Φ 1 : W → BalancedExtension Φ W) := by
  obtain ⟨A, hA⟩ := Submodule.exists_isCompl (B : Submodule K L)
  obtain ⟨_, b, i, hi⟩ := B.exists_basis_scalars_of_isCompl hA.symm
  let p : BalancedExtension.Scalars Φ →ₗ[UBᵐᵒᵖ] UB :=
    { toAddHom := MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp (b.coord i).toAddMonoidHom
      map_smul' := fun r x ↦ by simp [MulOpposite.smul_eq_mul_unop] }
  have hp : p (BalancedExtension.Scalars.of Φ 1) = 1 := by
    rw [← hi]
    change unop (b.coord i (b i)) = 1
    simp
  apply Function.LeftInverse.injective (g := fun z ↦
    BalancedTensorProduct.lid ℤ UB W (BalancedTensorProduct.rTensor ℤ W p z))
  intro w
  simp [BalancedExtension.tmul_def, hp]

end LieSubalgebra
