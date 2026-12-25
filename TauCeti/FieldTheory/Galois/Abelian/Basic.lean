/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Abelianization.Defs
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Commutativity of Galois groups

Commutativity of the Galois group of a Galois extension passes to every subextension. The theorem
`TauCeti.commute_of_tower` expresses this with an explicit commutativity hypothesis, using
Mathlib's `IsAbelianGalois.tower_bot`, and `TauCeti.algEquiv_commute_of_isAbelianGalois` reads an
`IsAbelianGalois` instance as such an explicit hypothesis.

The file also extends Mathlib's `IsAbelianGalois.sup` from two subextensions to an arbitrary
family: a compositum of abelian Galois subextensions is abelian Galois.

A separable quadratic extension is abelian, its Galois group being cyclic of order two:
`Algebra.IsQuadraticExtension.isAbelianGalois`. More generally, an extension of prime degree has
cyclic automorphism group, `TauCeti.isCyclic_aut_of_prime_finrank`, so a Galois extension of prime
degree is abelian: `IsAbelianGalois.of_prime_finrank`.

For a subgroup `H` of `Gal(L/K)` whose fixed field is abelian over `K`, the restriction of
`σ ∈ Gal(L/K)` to that fixed field has trivial image in the abelianization exactly when `σ ∈ H`.

## Main results

* `TauCeti.commute_of_tower`
* `TauCeti.algEquiv_commute_of_isAbelianGalois`
* `TauCeti.abelianization_of_restrictNormalHom_fixedField_eq_one_iff`
* `IntermediateField.isAbelianGalois_iSup`
* `Algebra.IsQuadraticExtension.isAbelianGalois`
* `TauCeti.isCyclic_aut_of_prime_finrank`
* `IsAbelianGalois.of_prime_finrank`
-/

public section

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

open scoped IsMulCommutative in
/-- **Commutativity of the Galois group passes down a field tower.** Every subextension of an
abelian extension is abelian, so a proof that `Gal(L/K)` is commutative is already a proof that
`Gal(M/K)` is for every field `M` in a tower under `L`. -/
theorem commute_of_tower {M : Type*} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (σ τ : M ≃ₐ[K] M) :
    Commute σ τ := by
  have : IsMulCommutative (L ≃ₐ[K] L) := .of_comm fun σ τ ↦ (hab σ τ).eq
  have : IsAbelianGalois K L := {}
  have : IsAbelianGalois K M := .tower_bot K M L
  exact Commute.all σ τ

omit [IsGalois K L] in
open scoped IsMulCommutative in
/-- **The automorphisms of an abelian Galois extension commute.** This is the explicit
commutativity hypothesis taken by constructions on a general Galois group, such as the
ideal-theoretic Artin map, obtained from an `IsAbelianGalois` instance. -/
theorem algEquiv_commute_of_isAbelianGalois [IsAbelianGalois K L] :
    ∀ σ τ : L ≃ₐ[K] L, Commute σ τ :=
  Commute.all

omit [IsGalois K L] in
/-- **Trivial abelianized restriction to a fixed field.** Let `L/K` be finite and `H` a subgroup
of `Gal(L/K)` whose fixed field is abelian over `K`. The restriction of `σ ∈ Gal(L/K)` to the
fixed field of `H` has trivial image in the abelianization exactly when `σ ∈ H`. -/
theorem abelianization_of_restrictNormalHom_fixedField_eq_one_iff [FiniteDimensional K L]
    (H : Subgroup Gal(L/K)) [IsAbelianGalois K (IntermediateField.fixedField H)]
    (σ : Gal(L/K)) :
    Group.Abelianization.of (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) σ) = 1 ↔
      σ ∈ H := by
  rw [← map_one Group.Abelianization.of, Group.Abelianization.of_injective.eq_iff, ←
      MonoidHom.mem_ker,
    IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]

section iSup

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Two automorphisms of a compositum of abelian Galois subextensions commute on each of them. -/
private theorem mul_apply_eq_mul_apply_of_isAbelianGalois {ι : Type*}
    (E : ι → IntermediateField K Ω) [∀ i, IsAbelianGalois K (E i)] (σ τ : Gal(↥(⨆ i, E i)/K))
    (i : ι) (x : Ω) (hx : x ∈ E i) :
    ((σ * τ) ⟨x, le_iSup E i hx⟩ : Ω) = ((τ * σ) ⟨x, le_iSup E i hx⟩ : Ω) := by
  -- An automorphism of the compositum maps `E i` into itself, and its restriction there is the
  -- restriction of automorphisms of `E i`, whose Galois group is commutative.
  -- Read `E i` as an intermediate field of the compositum.
  let E' : IntermediateField K ↥(⨆ i, E i) := IntermediateField.restrict (le_iSup E i)
  have : IsAbelianGalois K E' :=
    .of_algHom (IntermediateField.restrictAlgEquiv (le_iSup E i)).symm.toAlgHom
  have hcomm : AlgEquiv.restrictNormalHom E' (σ * τ) = AlgEquiv.restrictNormalHom E' (τ * σ) := by
    rw [map_mul, map_mul, mul_comm']
  have hx' : (⟨x, le_iSup E i hx⟩ : ↥(⨆ i, E i)) ∈ E' := (mem_restrict _ _).mpr hx
  have h := congrArg (fun ρ : Gal(E'/K) ↦ ((ρ ⟨_, hx'⟩ : ↥(⨆ i, E i)) : Ω)) hcomm
  simpa only [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormal_commutes] using h

/-- **The compositum of abelian Galois subextensions is abelian Galois.** This extends
`IsAbelianGalois.sup` from two subextensions to an arbitrary family. -/
instance _root_.IntermediateField.isAbelianGalois_iSup {ι : Type*} (E : ι → IntermediateField K Ω)
    [∀ i, IsAbelianGalois K (E i)] : IsAbelianGalois K ↥(⨆ i, E i) := by
  -- It is Galois as a compositum of Galois extensions, and two automorphisms of it commute
  -- because they commute on each `E i`, and those generate it.
  have : IsGalois K ↥(⨆ i, E i) := ⟨⟩
  refine { is_comm := ⟨fun σ τ ↦ ?_⟩ }
  -- Two automorphisms of the compositum agree once they agree on a generating set, here the
  -- union of the `E i`.
  have h := algHom_ext_of_eq_adjoin K (S := ⨆ i, E i) (s := ⋃ i, (E i : Set Ω))
    (by rw [iSup_eq_adjoin])
    (φ₁ := (⨆ i, E i).val.comp (σ * τ).toAlgHom)
    (φ₂ := (⨆ i, E i).val.comp (τ * σ).toAlgHom) (fun x hx ↦ by
      obtain ⟨i, hxE⟩ := Set.mem_iUnion.mp hx
      exact mul_apply_eq_mul_apply_of_isAbelianGalois E σ τ i x hxE)
  exact AlgEquiv.ext fun x ↦ Subtype.ext (AlgHom.congr_fun h x)

end iSup

end TauCeti

/-- **A separable quadratic extension is abelian.** -/
instance Algebra.IsQuadraticExtension.isAbelianGalois (F K : Type*) [Field F] [Field K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] [Algebra.IsSeparable F K] :
    IsAbelianGalois F K :=
  .of_isCyclic F K

/-- The automorphism group of a field extension of prime degree is cyclic: its order
`[K : K^{Aut(K/F)}]` divides the prime `[K : F]`. No Galois hypothesis is needed. -/
theorem TauCeti.isCyclic_aut_of_prime_finrank {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hp : (Module.finrank F K).Prime) : IsCyclic Gal(K/F) := by
  have : FiniteDimensional F K := Module.finite_of_finrank_pos hp.pos
  have hdvd : Nat.card Gal(K/F) ∣ Module.finrank F K := by
    rw [← Module.finrank_mul_finrank F (IntermediateField.fixedField (⊤ : Subgroup Gal(K/F))) K,
      IntermediateField.finrank_fixedField_eq_card, Subgroup.card_top]
    exact dvd_mul_left _ _
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · have := (Nat.card_eq_one_iff_unique.mp h).1
    infer_instance
  · have : Fact (Module.finrank F K).Prime := ⟨hp⟩
    exact isCyclic_of_prime_card h

/-- **A Galois extension of prime degree is abelian**, its Galois group being cyclic of prime
order. -/
theorem IsAbelianGalois.of_prime_finrank {F K : Type*} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (hp : (Module.finrank F K).Prime) : IsAbelianGalois F K :=
  have := TauCeti.isCyclic_aut_of_prime_finrank hp
  .of_isCyclic F K
