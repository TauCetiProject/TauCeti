/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LinearDisjoint

import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.Algebra.Subalgebra.MulOpposite
import TauCeti.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.RingTheory.Adjoin.Polynomial.Transcendental

/-!
# Linearly disjoint subalgebras and the range of an algebra map

Let `φ : A → B` be a map of algebras over a commutative semiring `R`, and let `S` and `T` be
subalgebras of `A` with `S · T = A`, whose images in `B` are linearly disjoint. Multiplication in
`B` is then an isomorphism `φ(S) ⊗ φ(T) ≃ φ(A)`. No algebra is assumed to be commutative.

The second part of the file descends linear disjointness from a subalgebra `K[a]`, with `a`
transcendental over `K`, to `R[a]`, for a commutative ring `K` over `R`. Here `R` may be a semiring,
and the map `R → K` need not be injective.

## Main definitions and results

* `Subalgebra.LinearDisjoint.mulMapRange`: the isomorphism `φ(S) ⊗ φ(T) ≃ φ(A)`.
* `Subalgebra.linearDisjoint_op`: linear disjointness of the opposite subalgebras.
* `Subalgebra.LinearDisjoint.adjoin_singleton_right`,
  `Subalgebra.LinearDisjoint.adjoin_singleton_left`: if `S'` and `K[a]` are linearly disjoint over
  `K`, then so are `S` and `R[a]` over `R`, for every `R`-subalgebra `S` contained in `S'`.
-/

public section

open TensorProduct

/-- Subalgebras `S` and `T` are linearly disjoint if and only if their opposites are, in the reverse
order. -/
theorem Subalgebra.linearDisjoint_op {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S T : Subalgebra R A} : S.LinearDisjoint T ↔ T.op.LinearDisjoint S.op :=
  Submodule.linearDisjoint_op

namespace Subalgebra.LinearDisjoint

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {S T : Subalgebra R A} {S' T' P : Subalgebra R B} {φ : A →ₐ[R] B}

/-- Multiplication `S' ⊗ T' ≃ P`, where `P` is the range of a map `φ : A → B`, and `S'` and `T'`
are the images under `φ` of subalgebras `S` and `T` with `S · T = A`, if these images are linearly
disjoint. -/
noncomputable def mulMapRange (hd : (S.map φ).LinearDisjoint (T.map φ))
    (hS : S' = S.map φ) (hT : T' = T.map φ) (hP : φ.range = P)
    (ht : Subalgebra.toSubmodule S * Subalgebra.toSubmodule T = ⊤) :
    S' ⊗[R] T' ≃ₗ[R] P :=
  have hd' : S'.LinearDisjoint T' := hS ▸ hT ▸ hd
  have ht' : Subalgebra.toSubmodule S' * Subalgebra.toSubmodule T' =
      Subalgebra.toSubmodule P := by
    rw [← hP, hS, hT, Subalgebra.map_toSubmodule, Subalgebra.map_toSubmodule,
      ← Submodule.map_mul, ht, ← Algebra.map_top, Subalgebra.map_toSubmodule,
      Algebra.top_toSubmodule]
  (TensorProduct.congr (Subalgebra.toSubmoduleEquiv S').symm
    (Subalgebra.toSubmoduleEquiv T').symm).trans
      (Submodule.LinearDisjoint.mulMap hd' |>.trans
        ((LinearEquiv.ofEq _ _ ht').trans (Subalgebra.toSubmoduleEquiv _)))

@[simp]
theorem coe_mulMapRange_tmul (hd : (S.map φ).LinearDisjoint (T.map φ))
    (hS : S' = S.map φ) (hT : T' = T.map φ) (hP : φ.range = P)
    (ht : Subalgebra.toSubmodule S * Subalgebra.toSubmodule T = ⊤) (x : S') (y : T') :
    (hd.mulMapRange hS hT hP ht (x ⊗ₜ y) : B) = x * y := (rfl)

section Tower

variable {R K A : Type*} [CommSemiring R] [CommRing K] [Algebra R K] [Ring A] [Algebra R A]
  [Algebra K A] [IsScalarTower R K A] {S : Subalgebra R A} {S' : Subalgebra K A} {a : A}

/-- Let `S'` be a `K`-subalgebra which is linearly disjoint from `K[a]`, with `a` transcendental
over `K`. If `K` is an algebra over `R`, then every `R`-subalgebra contained in `S'` is linearly
disjoint from `R[a]` over `R`. -/
theorem adjoin_singleton_right (h : S'.LinearDisjoint (Algebra.adjoin K {a}))
    (ha : Transcendental K a) (hS : S ≤ S'.restrictScalars R) :
    S.LinearDisjoint (Algebra.adjoin R {a}) := by
  let b : Module.Basis ℕ K (Subalgebra.toSubmodule (Algebra.adjoin K {a})) := ha.basisAdjoin
  have hb (n : ℕ) : (b n : A) = a ^ n := ha.coe_basisAdjoin n
  -- The powers of `a` in `R[a]`.
  let p (n : ℕ) : Subalgebra.toSubmodule (Algebra.adjoin R {a}) :=
    (⟨a, Algebra.self_mem_adjoin_singleton R a⟩ : Algebra.adjoin R {a}) ^ n
  have hp : Function.Surjective (Finsupp.linearCombination R p) := by
    have hs := TauCeti.Algebra.span_powers_eq_top_of_adjoin_singleton_eq_top
      (Algebra.adjoin_singleton_subtype_mk_eq_top (R := R) a)
    rw [Submonoid.coe_powers] at hs
    exact (span_range_eq_top_iff_surjective_finsuppLinearCombination R).1 hs
  have hK : Function.Injective (Submodule.mulRightMap (Subalgebra.toSubmodule S') b) := by
    classical
    rw [Submodule.mulRightMap_eq_mulMap_comp, ← Module.Basis.coe_repr_symm,
      ← LinearEquiv.coe_lTensor, LinearEquiv.comp_coe, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, EquivLike.injective_comp]
    exact h.injective
  let j : (ℕ →₀ Subalgebra.toSubmodule S) → ℕ →₀ Subalgebra.toSubmodule S' :=
    Finsupp.mapRange (fun s => ⟨s, hS s.property⟩) rfl
  have hj : Function.Injective j :=
    Finsupp.mapRange_injective _ _ fun s t hst => Subtype.ext (Subtype.mk.inj hst)
  have hR : Function.Injective (Submodule.mulRightMap (Subalgebra.toSubmodule S) p) := by
    refine .of_comp (f := id) fun c d hcd => hj (hK ?_)
    simpa [j, Submodule.mulRightMap_apply, Finsupp.sum_mapRange_index, hb, p] using hcd
  classical
  rw [Submodule.mulRightMap_eq_mulMap_comp, LinearMap.coe_comp] at hR
  exact ⟨hR.of_comp_right <| (LinearMap.lTensor_surjective _ hp).comp (LinearEquiv.surjective _)⟩

/-- Let `S'` be a `K`-subalgebra such that `K[a]` is linearly disjoint from it, with `a`
transcendental over `K`. If `K` is an algebra over `R`, then `R[a]` is linearly disjoint over `R`
from every `R`-subalgebra contained in `S'`. -/
theorem adjoin_singleton_left (h : (Algebra.adjoin K {a}).LinearDisjoint S')
    (ha : Transcendental K a) (hS : S ≤ S'.restrictScalars R) :
    (Algebra.adjoin R {a}).LinearDisjoint S := by
  have ha' : Transcendental K (MulOpposite.op a) := transcendental_iff_injective.2 fun p q hpq =>
    transcendental_iff_injective.1 ha <| MulOpposite.op_injective <| by
      simpa only [Polynomial.aeval_op_apply] using hpq
  rw [linearDisjoint_op, op_adjoin_singleton] at h ⊢
  exact h.adjoin_singleton_right ha' fun x hx => hS hx

end Tower

end Subalgebra.LinearDisjoint
