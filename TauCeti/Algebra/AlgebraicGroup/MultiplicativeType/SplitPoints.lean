/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.RepresentationTheory.Cyclic.CharacterGroup

/-!
# Points of a group of multiplicative type over a splitting field

Let `H` be a Hopf algebra over a commutative semiring `k`, and let `L` be a commutative `k`-algebra
without zero divisors, for instance a field, such that `L ⊗[k] H` is torsion-free over `L` and
spanned by its group-like elements. For the affine group `T = Spec H` this says that `T` becomes
diagonalizable over `L`. Let `X` be the group of group-like elements of `L ⊗[k] H`, that is the
group of characters of `T` over `L`. A point of `T` with values in an `L`-algebra `A` is then the
same as a homomorphism `X →* Aˣ`.

An automorphism `σ` of `L` over `k` acts on `T(L)` and on `X`. Under the identification of `T(L)`
with `X →* Lˣ` it acts by `b ↦ σ ∘ b ∘ σ⁻¹`.

## Main definitions

* `TauCeti.MultiplicativeType.CharacterGroup`, `TauCeti.MultiplicativeType.CocharacterGroup`,
  `TauCeti.MultiplicativeType.RationalCocharacterGroup`: the groups `X`, `Hom(X, ℤ)` and
  `Hom(X, ℤ) ⊗ ℚ` of characters, cocharacters and rational cocharacters over `L`.
* `TauCeti.MultiplicativeType.SplitsOver`: the condition that the group-like elements span
  `L ⊗[k] H`.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv`: the isomorphism from the group of points
  `H →ₐ[k] A` to the group of homomorphisms `X →* Aˣ`.

## Main results

* `TauCeti.MultiplicativeType.val_splitPointsMulEquiv_apply`: the homomorphism attached to a point
  sends a character to its value at the point.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_comp_mapValue`: the isomorphism carries the action
  of `σ` on `T(L)` to `MonoidHom.conjComp`.
-/

public section

open TensorProduct WithConv

namespace TauCeti.MultiplicativeType

section Defs

variable (k L H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

/-- The group of characters over `L` of the affine group `Spec H` over `k`: the group-like elements
of `L ⊗[k] H`. -/
abbrev CharacterGroup : Type _ :=
  GroupLike L (L ⊗[k] H)

/-- The group `Hom(X, ℤ)`, for the group `X` of characters over `L` of the affine group `Spec H`
over `k`. If `Spec H` is a torus which splits over `L`, this is its group of cocharacters
over `L`. -/
abbrev CocharacterGroup : Type _ :=
  Module.Dual ℤ (Additive (CharacterGroup k L H))

/-- The group `Hom(X, ℤ) ⊗ ℚ`, for the group `X` of characters over `L` of the affine group `Spec H`
over `k`. If `Spec H` is a torus which splits over `L`, this is its group of rational cocharacters
over `L`. -/
abbrev RationalCocharacterGroup : Type _ :=
  CocharacterGroup k L H ⊗[ℤ] ℚ

/-- The affine group `Spec H` over `k` **splits over** `L`: the group-like elements span
`L ⊗[k] H`. If `L` has no zero divisors and `L ⊗[k] H` is torsion-free over `L`, for instance if `L`
is a field, this says that `Spec H` becomes diagonalizable over `L`. -/
abbrev SplitsOver : Prop :=
  Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤

end Defs

section Points

variable {k L H : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  (A : Type*) [CommSemiring A] [Algebra L A] [Algebra k A] [IsScalarTower k L A]
  (hsplit : SplitsOver k L H)

/-- **Points of a group which is diagonalizable over `L`.** Suppose that `L` has no zero divisors
and that `L ⊗[k] H` is torsion-free over `L`. If `Spec H` splits over `L`, its group of points with
values in an `L`-algebra `A` is isomorphic to the group of homomorphisms from its characters over
`L` to `Aˣ`. -/
noncomputable def splitPointsMulEquiv :
    WithConv (H →ₐ[k] A) ≃* (CharacterGroup k L H →* Aˣ) :=
  (AlgHom.baseChangePointsMulEquiv (K := L)).trans <|
    (GroupLike.evaluationBialgEquiv L (L ⊗[k] H) hsplit).mapDomainMulEquiv.trans
      DiagonalizableGroup.pointsMulEquiv

/-- The homomorphism attached to a point sends a character to its value at the point. -/
@[simp]
theorem val_splitPointsMulEquiv_apply (b : WithConv (H →ₐ[k] A)) (χ : CharacterGroup k L H) :
    (splitPointsMulEquiv A hsplit b χ : A) = AlgHom.liftEquiv k L H A b.ofConv χ.val := by
  simp [splitPointsMulEquiv]

/-- The point attached to a homomorphism `f` takes the value `f χ` at the character `χ`. -/
@[simp]
theorem liftEquiv_splitPointsMulEquiv_symm_apply (f : CharacterGroup k L H →* Aˣ)
    (χ : CharacterGroup k L H) :
    AlgHom.liftEquiv k L H A ((splitPointsMulEquiv A hsplit).symm f).ofConv χ.val = f χ := by
  rw [← val_splitPointsMulEquiv_apply A hsplit, MulEquiv.apply_symm_apply]

end Points

section Frobenius

variable {k L H : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  (hsplit : SplitsOver k L H)

/-- An automorphism `σ` of `L` over `k` acts on the points of `H` in `L`, viewed as homomorphisms
from the characters to `Lˣ`, by `b ↦ σ ∘ b ∘ σ⁻¹`. -/
theorem splitPointsMulEquiv_comp_mapValue (σ : L ≃ₐ[k] L) :
    ((splitPointsMulEquiv L hsplit : WithConv (H →ₐ[k] L) →* _)).comp
        (AlgHom.mapValue (σ : L →ₐ[k] L)) =
      (MonoidHom.conjComp (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ)
        (Units.map (σ : L →* L))).comp (splitPointsMulEquiv L hsplit) := by
  refine MonoidHom.ext fun b ↦ MonoidHom.ext fun χ ↦ Units.ext ?_
  have hσ (x : L ⊗[k] H) : AlgHom.liftEquiv k L H L ((σ : L →ₐ[k] L).comp b.ofConv) (σ • x) =
      σ (AlgHom.liftEquiv k L H L b.ofConv x) := by
    induction x with
    | add x y hx hy => rw [ScalarAut.smul_add_tensor, map_add, map_add, map_add, hx, hy]
    | tmul a h => simp
  have h := hσ (σ⁻¹ • χ).val
  rw [← ScalarAut.val_smul, smul_inv_smul] at h
  simpa using h

end Frobenius

end TauCeti.MultiplicativeType
