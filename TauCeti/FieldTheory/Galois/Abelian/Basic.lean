/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Abelianization.Defs
import TauCeti.FieldTheory.Galois.PrimeDegree
import TauCeti.FieldTheory.Galois.SimpleComposita
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Commutativity of Galois groups

Commutativity of the automorphism group of a normal extension passes to every subextension. The
theorem `TauCeti.commute_of_tower` expresses this with an explicit commutativity hypothesis, and
`TauCeti.algEquiv_commute_of_isAbelianGalois` reads an `IsAbelianGalois` instance as such an
explicit hypothesis.

The file also extends Mathlib's `IsAbelianGalois.sup` from two subextensions to an arbitrary
family: a compositum of normal subextensions with commutative automorphism groups has commutative
automorphism group (`IntermediateField.isMulCommutative_iSup`), and in particular a compositum of
abelian Galois subextensions is abelian Galois (`IntermediateField.isAbelianGalois_iSup`).

A separable quadratic extension is abelian, its Galois group being cyclic of order two:
`Algebra.IsQuadraticExtension.isAbelianGalois`. More generally, a Galois extension of prime degree
is abelian, `IsAbelianGalois.of_prime_finrank`, since its automorphism group is cyclic by
`TauCeti.isCyclic_aut_of_prime_finrank` from `TauCeti.FieldTheory.Galois.PrimeDegree`.

For a finite subgroup `H` of `Gal(L/K)` whose fixed field is normal over `K` with commutative
automorphism group, the restriction of `σ ∈ Gal(L/K)` to that fixed field has trivial image in the
abelianization exactly when `σ ∈ H`.

## Main results

* `TauCeti.commute_of_tower`
* `TauCeti.algEquiv_commute_of_isAbelianGalois`
* `Subgroup.abelianization_of_restrictNormalHom_fixedField_eq_one_iff`
* `IntermediateField.isMulCommutative_iSup`
* `IntermediateField.isAbelianGalois_iSup`
* `Algebra.IsQuadraticExtension.isAbelianGalois`
* `IsAbelianGalois.of_prime_finrank`
-/

public section

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Commutativity of the automorphism group passes down a field tower.** For any normal
extension `L/K` whose automorphism group is commutative and any field `M` in a tower `K ⊆ M ⊆ L`,
every two `K`-automorphisms of `M` commute. -/
theorem commute_of_tower [Normal K L] {M : Type*} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (σ τ : M ≃ₐ[K] M) :
    Commute σ τ := by
  -- lift both automorphisms to the normal extension `L`, where they commute
  refine AlgEquiv.ext fun x ↦ (algebraMap M L).injective ?_
  simpa only [AlgEquiv.mul_apply, AlgEquiv.liftNormal_commutes] using
    DFunLike.congr_fun (hab (σ.liftNormal L) (τ.liftNormal L)).eq (algebraMap M L x)

open scoped IsMulCommutative in
/-- **The automorphisms of an abelian Galois extension commute.** This is the explicit
commutativity hypothesis taken by constructions on a general Galois group, such as the
ideal-theoretic Artin map, obtained from an `IsAbelianGalois` instance. -/
theorem algEquiv_commute_of_isAbelianGalois [IsAbelianGalois K L] :
    ∀ σ τ : L ≃ₐ[K] L, Commute σ τ :=
  Commute.all

end TauCeti

namespace Subgroup

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Trivial abelianized restriction to a fixed field.** Let `H` be a finite subgroup of `Gal(L/K)`
whose fixed field is normal over `K` with commutative automorphism group. The restriction of
`σ ∈ Gal(L/K)` to the fixed field of `H` has trivial image in the abelianization exactly when
`σ ∈ H`. -/
theorem abelianization_of_restrictNormalHom_fixedField_eq_one_iff
    (H : Subgroup Gal(L/K)) [Finite H]
    [_root_.Normal K (IntermediateField.fixedField H)]
    [IsMulCommutative Gal(IntermediateField.fixedField H/K)] (σ : Gal(L/K)) :
    Group.Abelianization.of (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) σ) = 1 ↔
      σ ∈ H := by
  rw [← map_one Group.Abelianization.of, Group.Abelianization.of_injective.eq_iff,
    ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
    IntermediateField.fixingSubgroup_fixedField_of_finite]

end Subgroup

namespace IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- **The compositum of normal subextensions with commutative automorphism groups has commutative
automorphism group.** -/
instance isMulCommutative_iSup {ι : Type*} (E : ι → IntermediateField K Ω)
    [∀ i, Normal K (E i)] [∀ i, IsMulCommutative Gal(E i/K)] :
    IsMulCommutative Gal(↥(⨆ i, E i)/K) :=
  .of_comm fun a b ↦ restrictNormalHomISupPi_injective E <| by
    rw [map_mul, map_mul, mul_comm']

/-- **The compositum of abelian Galois subextensions is abelian Galois.** This extends
`IsAbelianGalois.sup` from two subextensions to an arbitrary family. -/
instance isAbelianGalois_iSup {ι : Type*} (E : ι → IntermediateField K Ω)
    [∀ i, IsAbelianGalois K (E i)] : IsAbelianGalois K ↥(⨆ i, E i) where

end IntermediateField

/-- **A separable quadratic extension is abelian.** -/
instance Algebra.IsQuadraticExtension.isAbelianGalois (F K : Type*) [Field F] [Field K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] [Algebra.IsSeparable F K] :
    IsAbelianGalois F K :=
  .of_isCyclic F K

/-- **A Galois extension of prime degree is abelian**, its Galois group being cyclic of prime
order. -/
theorem IsAbelianGalois.of_prime_finrank {F K : Type*} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (hp : (Module.finrank F K).Prime) : IsAbelianGalois F K :=
  have := TauCeti.isCyclic_aut_of_prime_finrank hp
  .of_isCyclic F K
