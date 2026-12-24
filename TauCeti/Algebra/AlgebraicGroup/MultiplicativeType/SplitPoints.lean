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
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.RationalCocharacter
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

* `TauCeti.MultiplicativeType.SplitsOver`: the condition that the group-like elements span
  `L ⊗[k] H`.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv`: the isomorphism from the group of points
  `H →ₐ[k] A` to the group of homomorphisms `X →* Aˣ`.

## Main results

* `TauCeti.MultiplicativeType.val_splitPointsMulEquiv_apply`: the homomorphism attached to a point
  sends a character to its value at the point.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue`,
  `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapDomain`: the isomorphism is natural in the
  `L`-algebra and in the group.
* `TauCeti.MultiplicativeType.splitPointsMulEquiv_comp_mapValue_algEquiv`,
  `TauCeti.MultiplicativeType.splitPointsMulEquiv_mapValue_algEquiv`: the isomorphism carries the
  action of `σ` on `T(L)` to `MonoidHom.conjComp`.
-/

public section

open TensorProduct WithConv

namespace TauCeti.MultiplicativeType

section Defs

variable (k L H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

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

variable {A} in
/-- **Naturality in the algebra.** Let `f : A →ₐ[L] B` be a homomorphism of `L`-algebras. The
homomorphism attached to the image `f ∘ b` of a point `b` with values in `A` is the composite of the
homomorphism attached to `b` with the map `Aˣ → Bˣ` induced by `f`. -/
theorem splitPointsMulEquiv_mapValue {B : Type*} [CommSemiring B] [Algebra L B] [Algebra k B]
    [IsScalarTower k L B] (f : A →ₐ[L] B) (b : WithConv (H →ₐ[k] A)) :
    splitPointsMulEquiv B hsplit (AlgHom.mapValue (f.restrictScalars k) b) =
      (Units.map (f : A →* B)).comp (splitPointsMulEquiv A hsplit b) := by
  refine MonoidHom.ext fun χ ↦ Units.ext ?_
  have h (x : L ⊗[k] H) : AlgHom.liftEquiv k L H B ((f.restrictScalars k).comp b.ofConv) x =
      f (AlgHom.liftEquiv k L H A b.ofConv x) := by
    induction x with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a h => simp
  rw [val_splitPointsMulEquiv_apply, AlgHom.mapValue_apply, h, MonoidHom.comp_apply, Units.coe_map,
    MonoidHom.coe_ofClass, val_splitPointsMulEquiv_apply]

/-- **Naturality in the group.** Let `φ : H →ₐc[k] H'` be a morphism of coordinate rings. The
homomorphism attached to the image `b ∘ φ` of a point `b` of `Spec H'` is the composite of the map
on characters induced by `φ` with the homomorphism attached to `b`. -/
theorem splitPointsMulEquiv_mapDomain {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')
    (b : WithConv (H' →ₐ[k] A)) :
    splitPointsMulEquiv A hsplit (BialgHom.mapDomain φ b) =
      (splitPointsMulEquiv A hsplit' b).comp (characterMap L φ) := by
  refine MonoidHom.ext fun χ ↦ Units.ext ?_
  have h (x : L ⊗[k] H) : AlgHom.liftEquiv k L H A (b.ofConv.comp (φ : H →ₐ[k] H')) x =
      AlgHom.liftEquiv k L H' A b.ofConv (Bialgebra.TensorProduct.map (BialgHom.id L L) φ x) := by
    induction x with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a h => simp
  rw [val_splitPointsMulEquiv_apply, MonoidHom.comp_apply, val_splitPointsMulEquiv_apply,
    BialgHom.mapDomain_apply, h, val_characterMap_apply]

end Points

section Frobenius

variable {k L H : Type*} [CommSemiring k] [CommRing L] [NoZeroDivisors L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  (hsplit : SplitsOver k L H)

/-- An automorphism `σ` of `L` over `k` acts on the points of `H` in `L`, viewed as homomorphisms
from the characters to `Lˣ`, by `b ↦ σ ∘ b ∘ σ⁻¹`. -/
theorem splitPointsMulEquiv_comp_mapValue_algEquiv (σ : L ≃ₐ[k] L) :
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
  simpa only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, AlgHom.mapValue_apply,
    val_splitPointsMulEquiv_apply, MonoidHom.conjComp_apply_apply,
    MulDistribMulAction.toMulEquiv_symm_apply, Units.coe_map, ScalarAut.val_smul] using h

/-- The homomorphism attached to the image `σ(b)` of a point `b` is `σ ∘ b ∘ σ⁻¹`. -/
theorem splitPointsMulEquiv_mapValue_algEquiv (σ : L ≃ₐ[k] L) (b : WithConv (H →ₐ[k] L)) :
    splitPointsMulEquiv L hsplit (AlgHom.mapValue (σ : L →ₐ[k] L) b) =
      MonoidHom.conjComp (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ)
        (Units.map (σ : L →* L)) (splitPointsMulEquiv L hsplit b) := by
  simpa only [MonoidHom.comp_apply, MonoidHom.coe_ofClass] using
    DFunLike.congr_fun (splitPointsMulEquiv_comp_mapValue_algEquiv hsplit σ) b

end Frobenius

end TauCeti.MultiplicativeType
