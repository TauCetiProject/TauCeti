/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.LinearAlgebra.Dual.Opposite.Actions

/-!
# Restricting maps on a direct sum of bimodules

For a family of `(E,D)`-bimodules, restriction to the summands identifies the `E`-linear maps
out of their direct sum with a product of spaces of maps. The right actions on the summands
give both sides a left `D`-action by precomposition, via `OppositeDual.homModule`.

The resulting `D`-linear equivalence also transports `D`-linear families of maps.
This lets one restrict a curried map one summand at a time while preserving the pointwise
action of any semiring `k` commuting with `E` on the target.
-/

public noncomputable section

namespace TauCeti.OppositeDual

open _root_.DirectSum MulOpposite

attribute [local instance 100] homModule homModule_smulCommClass

variable (D E : Type*) [Semiring D] [Semiring E] {ι : Type*} (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module E (M i)] [∀ i, Module Dᵐᵒᵖ (M i)]
  [∀ i, SMulCommClass E Dᵐᵒᵖ (M i)] (Y : Type*) [AddCommMonoid Y] [Module E Y]

open scoped Classical in
/-- Restriction to each summand is a linear equivalence for the action by precomposition. -/
def restrictSummands :
    ((⨁ i, M i) →ₗ[E] Y) ≃ₗ[D] (∀ i, M i →ₗ[E] Y) where
  toFun f i := f.comp (lof E ι M i)
  __ := (DFinsupp.lsum (M := M) (N := Y) (R := E) ℕ).symm.toAddEquiv
  map_smul' d f := funext fun i ↦ LinearMap.ext fun m ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, homModule_smul_apply, LinearMap.comp_apply,
      lof_eq_of, of_smul]

/-- The restriction to a summand evaluates the original map on the included element. -/
@[simp]
theorem restrictSummands_apply [DecidableEq ι] (f : (⨁ i, M i) →ₗ[E] Y) (i : ι) (m : M i) :
    restrictSummands D E M Y f i m = f (DirectSum.of M i m) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) (inferInstance : DecidableEq ι)
  classical
  exact congrArg f (lof_eq_of E ι M i m)

/-- The map assembled from a family agrees with its component on each summand. -/
@[simp]
theorem restrictSummands_symm_of [DecidableEq ι] (g : ∀ i, M i →ₗ[E] Y) (i : ι) (m : M i) :
    (restrictSummands D E M Y).symm g (DirectSum.of M i m) = g i m := by
  rw [← restrictSummands_apply D E, LinearEquiv.apply_symm_apply]

variable (k X : Type*) [Semiring k] [Module k Y] [SMulCommClass E k Y]
  [AddCommMonoid X] [Module D X]

/-- Restrict a `D`-linear family of maps to each summand, linearly for the pointwise
`k`-action on the values in `Y`. -/
def restrictCurried :
    (X →ₗ[D] (⨁ i, M i) →ₗ[E] Y) ≃ₗ[k] (X →ₗ[D] ∀ i, M i →ₗ[E] Y) where
  toFun f := (restrictSummands D E M Y).toLinearMap.comp f
  __ := LinearEquiv.arrowCongrAddEquiv (LinearEquiv.refl D X) (restrictSummands D E M Y)
  map_smul' r f := LinearMap.ext fun x ↦ funext fun i ↦ LinearMap.ext fun m ↦ by
    classical
    simp only [RingHom.id_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.smul_apply, Pi.smul_apply, restrictSummands_apply]

/-- Evaluating a restricted family amounts to restricting the map at that parameter. -/
@[simp]
theorem restrictCurried_apply (f : X →ₗ[D] (⨁ i, M i) →ₗ[E] Y) (x : X) :
    restrictCurried D E M Y k X f x = restrictSummands D E M Y (f x) := (rfl)

/-- Evaluating the inverse at `x` assembles the component maps `g x`. -/
@[simp]
theorem restrictCurried_symm_apply (g : X →ₗ[D] ∀ i, M i →ₗ[E] Y) (x : X) :
    (restrictCurried D E M Y k X).symm g x = (restrictSummands D E M Y).symm (g x) := by
  apply (restrictSummands D E M Y).injective
  rw [← restrictCurried_apply D E M Y k X, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end TauCeti.OppositeDual
