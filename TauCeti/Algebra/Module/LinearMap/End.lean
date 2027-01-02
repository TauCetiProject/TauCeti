/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Ring.Units
import TauCeti.LinearAlgebra.End.Restrict

/-!
# Module endomorphisms

Supplements to `Mathlib.Algebra.Module.LinearMap.End`.

## Main results

* `DistribSMul.coe_toLinearMap`: the linear map `DistribSMul.toLinearMap R M s` is, as a
  function, multiplication by `s`.
* `DistribSMul.toLinearMap_prod`: the scalar action on `M × N` is the product of the scalar
  actions on `M` and `N`.
* `DistribSMul.toLinearMap_pow_apply`: the `n`-th power of `DistribSMul.toLinearMap R M s` is
  multiplication by `s ^ n`.
* `SMulCommClass.of_compatibleSMul`: a distributive action commuting with the `S`-scalars
  commutes with any action that commutes with every `S`-linear endomorphism.
* `LinearEquiv.isUnit_apply_one`: a linear automorphism of the free module `A` of rank one sends
  `1` to a unit.
* `Module.End.isUnit_natCast_of_isUnit`: a natural number that is a scalar unit is a unit
  in the endomorphism semiring.
* `Module.End.sub_one_bijective_of_pow_sub_one_bijective`: bijectivity of `T ^ n - 1`
  implies bijectivity of `T - 1`.
* `LinearMap.isUnit_one_sub_comp_comm`: `1 - g ∘ₗ f` is invertible exactly when `1 - f ∘ₗ g` is.
* `Module.range_toModuleEnd_le_iSup_range_of_mem_span`: an element of the right ideal generated
  by a family `u` acts with image inside the sum of the images of the `u i`;
  `Module.range_toModuleEnd_le_range_of_mem_span_singleton` is the case of the right ideal `e S`.
-/

public section

namespace DistribSMul

variable (R M : Type*) {S : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DistribSMul S M] [SMulCommClass S R M]

/-- As a function, `DistribSMul.toLinearMap R M s` is multiplication by `s`. This is the
unapplied form of `DistribSMul.toLinearMap_apply`. -/
theorem coe_toLinearMap (s : S) : ⇑(toLinearMap R M s) = fun m : M ↦ s • m :=
  funext (toLinearMap_apply R M s)

/-- The scalar action on a product is the product of the scalar actions on the factors. -/
theorem toLinearMap_prod {N : Type*} [AddCommMonoid N] [Module R N] [DistribSMul S N]
    [SMulCommClass S R N] (s : S) :
    toLinearMap R (M × N) s = (toLinearMap R M s).prodMap (toLinearMap R N s) :=
  LinearMap.ext fun _ ↦ Prod.smul_def _ _

/-- The `n`-th power of the endomorphism `DistribSMul.toLinearMap R M s` is multiplication by
`s ^ n`. -/
@[simp]
theorem toLinearMap_pow_apply {R M S : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Monoid S] [DistribMulAction S M] [SMulCommClass S R M] (s : S) (n : ℕ) (x : M) :
    (toLinearMap R M s ^ n) x = s ^ n • x := by
  rw [← DistribMulAction.toModuleEnd_apply, ← map_pow, DistribMulAction.toModuleEnd_apply,
    toLinearMap_apply]

end DistribSMul

/-- If every `S`-linear endomorphism of `M` commutes with the action of `R`, then any
distributive action on `M` commuting with the `S`-scalars also commutes with `R`. -/
theorem SMulCommClass.of_compatibleSMul {A R : Type*} (S : Type*) {M : Type*}
    [Semiring S] [AddCommMonoid M] [Module S M] [DistribSMul A M] [SMulCommClass A S M]
    [SMul R M] [LinearMap.CompatibleSMul M M R S] : SMulCommClass A R M where
  smul_comm a r m := by
    simpa only [DistribSMul.toLinearMap_apply] using
      (DistribSMul.toLinearMap S M a).map_smul_of_tower r m

namespace LinearEquiv

variable {A : Type*} [Semiring A]

/-- A linear automorphism of the free module `A` of rank one sends `1` to a unit. -/
theorem isUnit_apply_one (φ : A ≃ₗ[A] A) : IsUnit (φ 1) :=
  -- `Module.End A A ≃+* Aᵐᵒᵖ` sends an endomorphism to its value at `1`.
  (((Module.End.isUnit_iff φ.toLinearMap).2 φ.bijective).map (RingEquiv.moduleEndSelf A).symm).unop

end LinearEquiv

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- If the natural number `n` is a unit in the scalar semiring `R`, then it is a unit in
the endomorphism semiring of any `R`-module `M`. -/
theorem isUnit_natCast_of_isUnit {n : ℕ} (hn : IsUnit (n : R)) :
    IsUnit (n : End R M) := by
  have h : ⇑(n : End R M) = ((n : R) • ·) := by
    funext x
    rw [natCast_apply_eq_smul, Nat.cast_smul_eq_nsmul]
  exact (Module.End.isUnit_iff _).2 (h ▸ hn.smul_bijective)

end Module.End

namespace LinearMap

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The rectangular Jacobson identity: for linear maps `f : M → N` and `g : N → M`,
`1 - g ∘ₗ f` is invertible exactly when `1 - f ∘ₗ g` is. This is `TauCeti.isUnit_one_sub_mul_comm`
in the endomorphism ring of `M × N`. The version for continuous linear maps is
`ContinuousLinearMap.isUnit_one_sub_comp_comm`. -/
theorem isUnit_one_sub_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    IsUnit (1 - g ∘ₗ f : Module.End R M) ↔ IsUnit (1 - f ∘ₗ g : Module.End R N) := by
  -- On `M × N`, the product `a * b` is `g ∘ₗ f` on `M` and `0` on `N`, and `b * a` is `0` on `M`
  -- and `f ∘ₗ g` on `N`.
  let a : Module.End R (M × N) := inl R M N ∘ₗ g ∘ₗ snd R M N
  let b : Module.End R (M × N) := inr R M N ∘ₗ f ∘ₗ fst R M N
  have hab : 1 - a * b = (1 - g ∘ₗ f).prodMap 1 := by ext <;> simp [a, b]
  have hba : 1 - b * a = prodMap 1 (1 - f ∘ₗ g) := by ext <;> simp [a, b]
  have h := TauCeti.isUnit_one_sub_mul_comm (a := a) (b := b)
  rw [hab, hba] at h
  simpa [Module.End.isUnit_iff, coe_prodMap, Prod.map_bijective, Function.bijective_id] using h

end LinearMap

/-- If subtracting the identity from a power of an endomorphism gives a bijection, then
subtracting the identity from the endomorphism also gives a bijection. -/
theorem Module.End.sub_one_bijective_of_pow_sub_one_bijective
    {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (T : Module.End R V) {r : ℕ} (h : Function.Bijective ⇑(T ^ r - 1)) :
    Function.Bijective ⇑(T - 1) := by
  constructor
  · intro x y hxy
    apply h.1
    rw [← geom_sum_mul T r, mul_apply_eq_comp, mul_apply_eq_comp, hxy]
  · intro y
    obtain ⟨x, hx⟩ := h.2 y
    rw [← mul_geom_sum T r, mul_apply_eq_comp] at hx
    exact ⟨(∑ i ∈ Finset.range r, T ^ i) x, hx⟩

namespace Module.End

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (T : Module.End R M)
  {S : Submodule R M}

/-- If a power of an endomorphism minus the identity is bijective on an invariant
submodule, then so is the endomorphism minus the identity. -/
theorem bijOn_sub_one_of_pow_sub_one (hS : ∀ x ∈ S, T x ∈ S) {r : ℕ}
    (h : Set.BijOn ⇑(T ^ r - 1) (S : Set M) S) :
    Set.BijOn ⇑(T - 1) (S : Set M) S := by
  have hm : ∀ x ∈ S, (T - 1) x ∈ S := fun x hx ↦ S.sub_mem (hS x hx) hx
  have hS' := pow_apply_mem_of_forall_mem r hS
  have hm' : ∀ x ∈ S, (T ^ r - 1) x ∈ S := fun x hx ↦ S.sub_mem (hS' x hx) hx
  have h₁ := LinearMap.restrict_eq_one_of_forall_apply_eq
    (F := (1 : Module.End R M)) (D := S) (fun _ _ ↦ rfl)
  have hsub {U : Module.End R M} (hU : ∀ x ∈ S, U x ∈ S) (hU' : ∀ x ∈ S, (U - 1) x ∈ S) :
      (U - 1).restrict hU' = (U.restrict hU : Module.End R S) - 1 := by
    rw [← h₁, LinearMap.restrict_sub (f := U) (g := (1 : Module.End R M))
      (p := S) (q := S) hU (fun _ hx ↦ hx) hU']
  refine (LinearMap.bijective_restrict_iff (f := T - 1) (p := S) (q := S) hm).mp ?_
  rw [hsub hS hm]
  apply sub_one_bijective_of_pow_sub_one_bijective _ (r := r)
  rw [pow_restrict, ← hsub hS' hm']
  exact (LinearMap.bijective_restrict_iff (f := T ^ r - 1) (p := S) (q := S) hm').mpr h

end Module.End

namespace Module

variable (R M : Type*) {S : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
  [Module S M] [SMulCommClass S R M]

/-- An element `y` of the right ideal generated by a family `u` of elements of `S` maps `M` into
the sum of the images of the `u i`. -/
theorem range_toModuleEnd_le_iSup_range_of_mem_span {ι : Type*} {u : ι → S} {y : S}
    (hy : y ∈ Submodule.span Sᵐᵒᵖ (Set.range u)) :
    LinearMap.range (toModuleEnd R M y) ≤ ⨆ i, LinearMap.range (toModuleEnd R M (u i)) := by
  induction hy using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i, rfl⟩ := ht
    exact le_iSup (fun i ↦ LinearMap.range (toModuleEnd R M (u i))) i
  | zero =>
    rw [map_zero, LinearMap.range_zero]
    exact bot_le
  | add y z _ _ hy hz =>
    rw [map_add]
    exact (LinearMap.range_add_le _ _).trans (sup_le hy hz)
  | smul a y _ hy =>
    rw [MulOpposite.smul_eq_mul_unop, map_mul, End.mul_eq_comp]
    exact (LinearMap.range_comp_le_range _ _).trans hy

/-- An element of the right ideal `e S` maps `M` into the image of `e`. -/
theorem range_toModuleEnd_le_range_of_mem_span_singleton {e y : S}
    (hy : y ∈ Submodule.span Sᵐᵒᵖ {e}) :
    LinearMap.range (toModuleEnd R M y) ≤ LinearMap.range (toModuleEnd R M e) := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [MulOpposite.smul_eq_mul_unop, map_mul, End.mul_eq_comp]
  exact LinearMap.range_comp_le_range _ _

end Module
