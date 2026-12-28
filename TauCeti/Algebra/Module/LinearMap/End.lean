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

/-!
# Module endomorphisms

Supplements to `Mathlib.Algebra.Module.LinearMap.End`.

## Main results

* `DistribSMul.coe_toLinearMap`: the linear map `DistribSMul.toLinearMap R M s` is, as a
  function, multiplication by `s`.
* `DistribSMul.toLinearMap_prod`: the scalar action on `M × N` is the product of the scalar
  actions on `M` and `N`.
* `SMulCommClass.of_compatibleSMul`: a distributive action commuting with the `S`-scalars
  commutes with any action that commutes with every `S`-linear endomorphism.
* `LinearEquiv.isUnit_apply_one`: a linear automorphism of the free module `A` of rank one sends
  `1` to a unit.
* `Module.End.sub_one_bijective_of_pow_sub_one_bijective`: bijectivity of `T ^ n - 1`
  implies bijectivity of `T - 1`.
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

/-- If a power of an endomorphism minus the identity is bijective on an invariant
submodule, then so is the endomorphism minus the identity. -/
theorem Module.End.bijOn_sub_one_of_pow_sub_one
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (T : Module.End R M)
    {S : Submodule R M} (hS : ∀ x ∈ S, T x ∈ S) {r : ℕ}
    (h : Set.BijOn ⇑(T ^ r - 1) (S : Set M) S) :
    Set.BijOn ⇑(T - 1) (S : Set M) S := by
  have he (U : Module.End R M) (hu : ∀ x ∈ S, U x ∈ S)
      (hm : Set.MapsTo ⇑(U - 1) (S : Set M) S) :
      hm.restrict _ _ _ = ⇑((U.restrict hu : Module.End R S) - 1) := by
    have h₁ : (1 : Module.End R M).restrict (p := S) (q := S) (fun _ hx ↦ hx) =
        (1 : Module.End R S) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rw [LinearMap.coe_restrict_apply, one_apply_eq_self, one_apply_eq_self]
    have hsub := LinearMap.restrict_sub (f := U) (g := (1 : Module.End R M))
      (p := S) (q := S) hu (fun _ hx ↦ hx) hm
    rw [h₁] at hsub
    rw [hsub]
    funext x
    apply Subtype.ext
    exact (hm.val_restrict_apply x).trans
      (LinearMap.coe_restrict_apply (f := U - 1) (p := S) (q := S) hm x).symm
  have hr : Function.Bijective ⇑((T.restrict hS : Module.End R S) ^ r - 1) := by
    rw [Module.End.pow_restrict, ← he _ _ h.mapsTo]
    exact h.bijective
  have hm : Set.MapsTo ⇑(T - 1) (S : Set M) S := fun x hx ↦ S.sub_mem (hS x hx) hx
  have hb := Module.End.sub_one_bijective_of_pow_sub_one_bijective (T.restrict hS) hr
  rw [← he T hS hm] at hb
  exact ⟨hm, hm.restrict_inj.mp hb.1, hm.restrict_surjective_iff.mp hb.2⟩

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
