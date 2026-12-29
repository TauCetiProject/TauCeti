/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.FieldTheory.IsSepClosed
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
* `TauCeti.abelianization_of_restrictNormalHom_fixedField_eq_one_iff`
* `IntermediateField.isMulCommutative_iSup`
* `IntermediateField.isAbelianGalois_iSup`
* `Algebra.IsQuadraticExtension.isAbelianGalois`
* `IsAbelianGalois.of_prime_finrank`
-/

public section

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

open scoped IsMulCommutative in
/-- **Commutativity of the automorphism group passes down a field tower.** For any normal
extension `L/K` whose automorphism group is commutative and any field `M` in a tower `K ⊆ M ⊆ L`,
every two `K`-automorphisms of `M` commute. -/
theorem commute_of_tower [Normal K L] {M : Type*} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (σ τ : M ≃ₐ[K] M) :
    Commute σ τ := by
  have : IsMulCommutative Gal(L/K) := .of_comm fun σ τ ↦ (hab σ τ).eq
  have : IsMulCommutative Gal(separableClosure K L/K) :=
    (AlgEquiv.restrictNormalHom_surjective L).isMulCommutative
  have : IsAbelianGalois K (separableClosure K L) := {}
  let g : separableClosure K M →ₐ[K] L :=
    (IsScalarTower.toAlgHom K M L).comp (separableClosure K M).val
  have hle : g.fieldRange ≤ separableClosure K L := by
    rintro _ ⟨x, rfl⟩
    exact (map_mem_separableClosure_iff (IsScalarTower.toAlgHom K M L)).mpr x.property
  have : IsAbelianGalois K (separableClosure K M) :=
    .of_algHom ((IntermediateField.inclusion hle).comp g.equivFieldRange.toAlgHom)
  have : Algebra.IsAlgebraic K M := .tower_bot K M L
  have hinj : Function.Injective
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) (separableClosure K M)) := fun a b h ↦ by
    have hring : a.toRingHom.comp (algebraMap (separableClosure K M) M) =
        b.toRingHom.comp (algebraMap (separableClosure K M) M) := RingHom.ext fun x ↦ by
      simpa [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormal_commutes] using
        congrArg (fun ρ : Gal(separableClosure K M/K) ↦ (ρ x : M)) h
    exact AlgEquiv.ext (RingHom.congr_fun
      (IsPurelyInseparable.injective_comp_algebraMap (separableClosure K M) M M hring))
  have : IsMulCommutative Gal(M/K) :=
    .of_comm fun a b ↦ hinj (by rw [map_mul, map_mul, mul_comm'])
  exact Commute.all σ τ

open scoped IsMulCommutative in
/-- **The automorphisms of an abelian Galois extension commute.** This is the explicit
commutativity hypothesis taken by constructions on a general Galois group, such as the
ideal-theoretic Artin map, obtained from an `IsAbelianGalois` instance. -/
theorem algEquiv_commute_of_isAbelianGalois [IsAbelianGalois K L] :
    ∀ σ τ : L ≃ₐ[K] L, Commute σ τ :=
  Commute.all

/-- **Trivial abelianized restriction to a fixed field.** Let `H` be a finite subgroup of `Gal(L/K)`
whose fixed field is normal over `K` with commutative automorphism group. The restriction of
`σ ∈ Gal(L/K)` to the fixed field of `H` has trivial image in the abelianization exactly when
`σ ∈ H`. -/
theorem abelianization_of_restrictNormalHom_fixedField_eq_one_iff
    (H : Subgroup Gal(L/K)) [Finite H] [Normal K (IntermediateField.fixedField H)]
    [IsMulCommutative Gal(IntermediateField.fixedField H/K)] (σ : Gal(L/K)) :
    Group.Abelianization.of (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) σ) = 1 ↔
      σ ∈ H := by
  rw [← map_one Group.Abelianization.of, Group.Abelianization.of_injective.eq_iff,
    ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
    IntermediateField.fixingSubgroup_fixedField_of_finite]

end TauCeti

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
