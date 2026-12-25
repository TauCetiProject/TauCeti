/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LinearDisjoint

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental

/-!
# Linearly disjoint subalgebras and the range of an algebra map

Let `φ : A → B` be a map of algebras over a commutative semiring `R`, and let `S` and `T` be
subalgebras of `A` with `S · T = A`, whose images in `B` are linearly disjoint. Multiplication in
`B` is then an isomorphism `φ(S) ⊗ φ(T) ≃ φ(A)`. No algebra is assumed to be commutative.

The second part of the file descends linear disjointness from a subalgebra `K[a]`, with `a`
transcendental over `K`, to `R[a]`, for a commutative ring `K` over `R`. The map `R → K` need not be
injective.

## Main definitions and results

* `Subalgebra.LinearDisjoint.mulMapRange`: the isomorphism `φ(S) ⊗ φ(T) ≃ φ(A)`.
* `Subalgebra.LinearDisjoint.adjoin_singleton_right`,
  `Subalgebra.LinearDisjoint.adjoin_singleton_left`: if `S'` and `K[a]` are linearly disjoint over
  `K`, then so are `S` and `R[a]` over `R`, for every `R`-subalgebra `S` contained in `S'`.
-/

public section

open TensorProduct

namespace Subalgebra.LinearDisjoint

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {S T : Subalgebra R A} {S' T' : Subalgebra R B} {φ : A →ₐ[R] B}

/-- Multiplication `S' ⊗ T' ≃ φ(A)`, where `S'` and `T'` are the images under a map `φ : A → B` of
subalgebras `S` and `T` with `S · T = A`, if these images are linearly disjoint. -/
noncomputable def mulMapRange (hd : (S.map φ).LinearDisjoint (T.map φ))
    (hS : S' = S.map φ) (hT : T' = T.map φ)
    (ht : Subalgebra.toSubmodule S * Subalgebra.toSubmodule T = ⊤) :
    S' ⊗[R] T' ≃ₗ[R] φ.range :=
  have hd' : S'.LinearDisjoint T' := hS ▸ hT ▸ hd
  have ht' : Subalgebra.toSubmodule S' * Subalgebra.toSubmodule T' =
      Subalgebra.toSubmodule φ.range := by
    rw [hS, hT, Subalgebra.map_toSubmodule, Subalgebra.map_toSubmodule, ← Submodule.map_mul, ht,
      ← Algebra.map_top, Subalgebra.map_toSubmodule, Algebra.top_toSubmodule]
  (TensorProduct.congr (Subalgebra.toSubmoduleEquiv S').symm
    (Subalgebra.toSubmoduleEquiv T').symm).trans
      (Submodule.LinearDisjoint.mulMap hd' |>.trans
        ((LinearEquiv.ofEq _ _ ht').trans (Subalgebra.toSubmoduleEquiv _)))

@[simp]
theorem coe_mulMapRange_tmul (hd : (S.map φ).LinearDisjoint (T.map φ))
    (hS : S' = S.map φ) (hT : T' = T.map φ)
    (ht : Subalgebra.toSubmodule S * Subalgebra.toSubmodule T = ⊤) (x : S') (y : T') :
    (hd.mulMapRange hS hT ht (x ⊗ₜ y) : B) = x * y := (rfl)

section Tower

variable {R K A : Type*} [CommRing R] [CommRing K] [Algebra R K] [Ring A] [Algebra R A]
  [Algebra K A] [IsScalarTower R K A] {S : Subalgebra R A} {S' : Subalgebra K A} {a : A}

variable (R a) in
/-- The powers of `a` in `R[a]`. -/
private def powAdjoin (n : ℕ) : Subalgebra.toSubmodule (Algebra.adjoin R {a}) :=
  ⟨a ^ n, pow_mem (Algebra.self_mem_adjoin_singleton R a) n⟩

variable (R a) in
/-- The powers of `a` span `R[a]`. -/
private theorem linearCombination_powAdjoin_surjective :
    Function.Surjective (Finsupp.linearCombination R (powAdjoin R a)) := by
  rintro ⟨x, hx⟩
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  refine ⟨∑ n ∈ Finset.range (p.natDegree + 1), Finsupp.single n (p.coeff n), Subtype.ext ?_⟩
  simp [powAdjoin, Polynomial.aeval_eq_sum_range]

/-- The powers of a transcendental element `a` are the values of a basis of `K[a]`. -/
private theorem exists_basis_eq_powAdjoin (ha : Transcendental K a) :
    ∃ b : Module.Basis ℕ K (Subalgebra.toSubmodule (Algebra.adjoin K {a})), ⇑b = powAdjoin K a := by
  refine ⟨(Polynomial.basisMonomials K).map
    (Polynomial.algEquivOfTranscendental K a ha).toLinearEquiv, funext fun n => Subtype.ext ?_⟩
  simp [powAdjoin]

/-- Let `S'` be a `K`-subalgebra which is linearly disjoint from `K[a]`, with `a` transcendental
over `K`. If `K` is an algebra over `R`, then every `R`-subalgebra contained in `S'` is linearly
disjoint from `R[a]` over `R`. -/
theorem adjoin_singleton_right (h : S'.LinearDisjoint (Algebra.adjoin K {a}))
    (ha : Transcendental K a) (hS : S ≤ S'.restrictScalars R) :
    S.LinearDisjoint (Algebra.adjoin R {a}) := by
  obtain ⟨b, hb⟩ := exists_basis_eq_powAdjoin ha
  have hK : Function.Injective
      (Submodule.mulRightMap (Subalgebra.toSubmodule S') (powAdjoin K a)) := by
    classical
    rw [Submodule.mulRightMap_eq_mulMap_comp, ← hb, ← Module.Basis.coe_repr_symm,
      ← LinearEquiv.coe_lTensor, LinearEquiv.comp_coe, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, EquivLike.injective_comp]
    exact h.injective
  let j : (ℕ →₀ Subalgebra.toSubmodule S) → ℕ →₀ Subalgebra.toSubmodule S' :=
    Finsupp.mapRange (fun s => ⟨s, hS s.property⟩) rfl
  have hj : Function.Injective j :=
    Finsupp.mapRange_injective _ _ fun s t hst => Subtype.ext (Subtype.mk.inj hst)
  have hR : Function.Injective
      (Submodule.mulRightMap (Subalgebra.toSubmodule S) (powAdjoin R a)) := by
    refine .of_comp (f := id) fun c d hcd => hj (hK ?_)
    simpa [j, Submodule.mulRightMap_apply, Finsupp.sum_mapRange_index, powAdjoin] using hcd
  classical
  rw [Submodule.mulRightMap_eq_mulMap_comp, LinearMap.coe_comp] at hR
  exact ⟨hR.of_comp_right <| (LinearMap.lTensor_surjective _
    (linearCombination_powAdjoin_surjective R a)).comp (LinearEquiv.surjective _)⟩

/-- Let `S'` be a `K`-subalgebra such that `K[a]` is linearly disjoint from it, with `a`
transcendental over `K`. If `K` is an algebra over `R`, then `R[a]` is linearly disjoint over `R`
from every `R`-subalgebra contained in `S'`. -/
theorem adjoin_singleton_left (h : (Algebra.adjoin K {a}).LinearDisjoint S')
    (ha : Transcendental K a) (hS : S ≤ S'.restrictScalars R) :
    (Algebra.adjoin R {a}).LinearDisjoint S := by
  obtain ⟨b, hb⟩ := exists_basis_eq_powAdjoin ha
  have hK : Function.Injective
      (Submodule.mulLeftMap (Subalgebra.toSubmodule S') (powAdjoin K a)) := by
    classical
    rw [Submodule.mulLeftMap_eq_mulMap_comp, ← hb, ← Module.Basis.coe_repr_symm,
      ← LinearEquiv.coe_rTensor, LinearEquiv.comp_coe, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, EquivLike.injective_comp]
    exact h.injective
  let j : (ℕ →₀ Subalgebra.toSubmodule S) → ℕ →₀ Subalgebra.toSubmodule S' :=
    Finsupp.mapRange (fun s => ⟨s, hS s.property⟩) rfl
  have hj : Function.Injective j :=
    Finsupp.mapRange_injective _ _ fun s t hst => Subtype.ext (Subtype.mk.inj hst)
  have hR : Function.Injective
      (Submodule.mulLeftMap (Subalgebra.toSubmodule S) (powAdjoin R a)) := by
    refine .of_comp (f := id) fun c d hcd => hj (hK ?_)
    simpa [j, Submodule.mulLeftMap_apply, Finsupp.sum_mapRange_index, powAdjoin] using hcd
  classical
  rw [Submodule.mulLeftMap_eq_mulMap_comp, LinearMap.coe_comp] at hR
  exact ⟨hR.of_comp_right <| (LinearMap.rTensor_surjective _
    (linearCombination_powAdjoin_surjective R a)).comp (LinearEquiv.surjective _)⟩

end Tower

end Subalgebra.LinearDisjoint
