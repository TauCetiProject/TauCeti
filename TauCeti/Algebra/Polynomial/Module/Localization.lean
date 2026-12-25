/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Module.AEval
public import TauCeti.Algebra.Module.LocalizedModule.Projection
public import TauCeti.Algebra.Module.LocalizedModule.Coprime
import TauCeti.Algebra.Polynomial.RingDivision

/-!
# Localizing polynomial modules at separated evaluation points

Let a finite family of maps from an `R[X]`-module to evaluation modules jointly detect
equality. At a chosen point, denominators must evaluate to units, and each other point
must be killed by a denominator. The projection to the chosen module, when surjective,
is then a localization map. Its kernel is the image of multiplication by the corresponding
linear polynomial. Away from all the points, the localized module vanishes.

These criteria apply to finite quotients of lattices with a diagonal coordinate action.
Over a field, localization at a rational point selects its summand. Over a general base
ring, unit differences suffice even in the presence of nilpotents.
-/

public section

open Polynomial
open scoped Pointwise

namespace Module.AEval

section Semiring

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R[X] M]
  {D : ι → Type*} [∀ i, AddCommMonoid (D i)] [∀ i, Module R (D i)]
  {a : ι → R} (f : ∀ i, M →ₗ[R[X]] AEval R (D i) (a i))
  (hf : Function.Injective (LinearMap.pi f)) (S : Submonoid R[X])

private theorem bijective_smul_of_isUnit_eval {V : Type*} [AddCommMonoid V] [Module R V]
    {r : R} {p : R[X]} (h : IsUnit (p.eval r)) :
    Function.Bijective fun y : AEval R V r ↦ p • y := by
  simp only [smul_eq_eval_smul]
  exact h.smul_bijective

private theorem smul_eq_zero_of_eval_eq_zero {V : Type*} [AddCommMonoid V] [Module R V]
    {r : R} {p : R[X]} (h : p.eval r = 0) (y : AEval R V r) : p • y = 0 := by
  rw [smul_eq_eval_smul, h, zero_smul]

include hf in
/-- A polynomial that vanishes on the other components clears the kernel of a surjective
projection. The projection therefore realizes localization at any system containing that
polynomial whose elements act by units at the chosen point. -/
theorem isLocalizedModule_of_eval_eq_zero (j : ι) (hs : Function.Surjective (f j))
    (hu : ∀ p ∈ S, IsUnit (p.eval (a j))) {p : R[X]} (hp : p ∈ S)
    (hz : ∀ i, i ≠ j → p.eval (a i) = 0) : IsLocalizedModule S (f j) :=
  IsLocalizedModule.of_injective_pi_of_smul_eq_zero f hf S j hs
    (fun p h ↦ bijective_smul_of_isUnit_eval (hu p h)) hp
    (fun i hi ↦ smul_eq_zero_of_eval_eq_zero (hz i hi))

include hf in
/-- If one denominator vanishes at all evaluation points, the localization is zero. -/
theorem subsingleton_localizedModule_of_eval_eq_zero {p : R[X]} (hp : p ∈ S)
    (hz : ∀ i, p.eval (a i) = 0) : Subsingleton (LocalizedModule S M) :=
  IsLocalizedModule.subsingleton_of_injective_pi_of_smul_eq_zero f hf S hp
    (fun i ↦ smul_eq_zero_of_eval_eq_zero (hz i))

end Semiring

section Ring

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]
  {D : ι → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]
  {a : ι → R} (f : ∀ i, M →ₗ[R[X]] AEval R (D i) (a i))
  (hf : Function.Injective (LinearMap.pi f)) (S : Submonoid R[X])

include hf in
/-- For finitely many components it suffices to invert the linear factors at the other
points and require all denominators to evaluate to units at the selected point. -/
theorem isLocalizedModule_of_X_sub_C_mem [Finite ι] (j : ι) (hs : Function.Surjective (f j))
    (hu : ∀ p ∈ S, IsUnit (p.eval (a j))) (hz : ∀ i, i ≠ j → X - C (a i) ∈ S) :
    IsLocalizedModule S (f j) :=
  IsLocalizedModule.of_injective_pi_of_exists_smul_eq_zero f hf S j hs
    (fun p h ↦ bijective_smul_of_isUnit_eval (hu p h))
    (fun i hi ↦ ⟨_, hz i hi, smul_eq_zero_of_eval_eq_zero (by simp)⟩)

include hf in
/-- If the denominators contain the linear factor at each of the finitely many
evaluation points, the localization is zero. -/
theorem subsingleton_localizedModule_of_X_sub_C_mem [Finite ι] (hz : ∀ i, X - C (a i) ∈ S) :
    Subsingleton (LocalizedModule S M) :=
  IsLocalizedModule.subsingleton_of_injective_pi_of_exists_smul_eq_zero f hf S
    (fun i ↦ ⟨_, hz i, smul_eq_zero_of_eval_eq_zero (by simp)⟩)

/-- If all denominators evaluate to units at `r`, the kernel of localization into an
evaluation module at `r` consists exactly of the multiples of `X - C r`. -/
theorem ker_eq_X_sub_C_smul_top {V : Type*} [AddCommGroup V] [Module R V] {r : R}
    (g : M →ₗ[R[X]] AEval R V r) [IsLocalizedModule S g]
    (hu : ∀ p ∈ S, IsUnit (p.eval r)) :
    LinearMap.ker g = (X - C r) • (⊤ : Submodule R[X] M) := by
  refine IsLocalizedModule.ker_eq_smul_top_of_isCoprime S g
    (fun p hp ↦ ((Polynomial.isCoprime_X_sub_C_iff_isUnit_eval p).mpr (hu p hp)).symm)
    ?_
  intro y
  rw [smul_eq_eval_smul, eval_sub, eval_X, eval_C, sub_self, zero_smul]

end Ring

end Module.AEval
