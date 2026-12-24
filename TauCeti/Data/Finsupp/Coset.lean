/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.Coset.Defs

/-!
# Pushing a finitely supported function forward to the cosets of a subgroup

For a finitely supported function `f` on a group `G` and a subgroup `U`, the value of the
push-forward of `f` along `G → G ⧸ U` at the class of `g` is the sum of `f` over the coset `g U`
(`Finsupp.mapDomain_quotientGroupMk_apply`). The sum is finite, since `f` has finite support on each
coset (`Finsupp.finite_support_comp_mul_subtype`).
-/

public section

namespace Finsupp

/-- A finitely supported function on a group has finite support on each left coset `g U`, as a
function on the subgroup `U`. -/
@[to_additive /-- A finitely supported function on an additive group has finite support on each left
coset `g + U`, as a function on the subgroup `U`. -/]
theorem finite_support_comp_mul_subtype {G A : Type*} [Group G] [Zero A] (U : Subgroup G)
    (f : G →₀ A) (g : G) : (Function.support fun u : U ↦ f (g * u)).Finite :=
  f.hasFiniteSupport.preimage ((mul_right_injective g).comp Subtype.val_injective).injOn

/-- The push-forward of `f` to the left cosets of `U`, at the class of `g`, is the sum of the values
of `f` on the coset `g U`. -/
@[to_additive /-- The push-forward of `f` to the left cosets of `U`, at the class of `g`, is the sum
of the values of `f` on the coset `g + U`. -/]
theorem mapDomain_quotientGroupMk_apply {G A : Type*} [Group G] [AddCommMonoid A] (U : Subgroup G)
    (f : G →₀ A) (g : G) :
    mapDomain (QuotientGroup.mk : G → G ⧸ U) f (g : G ⧸ U) = ∑ᶠ u : U, f (g * u) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [mapDomain_add, add_apply, h₁, h₂,
      finsum_add_distrib (finite_support_comp_mul_subtype U f₁ g)
        (finite_support_comp_mul_subtype U f₂ g)]
  | single x a =>
    simp only [mapDomain_single, single_apply]
    split_ifs with h
    · rw [finsum_eq_single _ (⟨g⁻¹ * x, QuotientGroup.eq.mp h⟩ : U) fun u hu ↦
        ite_eq_right fun hx : g * u = x ↦ hu (Subtype.ext (eq_inv_mul_of_mul_eq hx))]
      simp
    · symm
      refine finsum_eq_zero_of_forall_eq_zero fun u ↦
        ite_eq_right fun hx ↦ h (QuotientGroup.eq.mpr ?_)
      rw [inv_mul_eq_of_eq_mul hx.symm]
      exact u.property

end Finsupp
