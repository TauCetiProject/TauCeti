/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import TauCeti.Algebra.Module.LocalizedModule.Coprime
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Algebra.Polynomial.RingDivision

/-!
# Localizing polynomial modules at separated evaluation points

Let a finite family of maps from an `R[X]`-module to evaluation modules jointly detect
equality. At a chosen point, denominators must evaluate to units, and each other point
must be killed by a denominator. The projection to the chosen module, when surjective,
is then a localization map. Its kernel is the image of multiplication by the corresponding
linear polynomial. Away from all the points, the localized module vanishes.

For a higher order jet, a product annihilator criterion identifies the localization with
the quotient by a power of the linear factor, without assuming a diagonal action.

These criteria apply to finite quotients of lattices with a diagonal coordinate action.
Over a field, localization at a rational point selects its summand. Over a general base
ring, unit differences suffice even in the presence of nilpotents.
-/

public section

open Polynomial
open scoped Pointwise

namespace Polynomial

variable {R : Type*} [CommRing R] {r : R} {p : R[X]}

/-- If denominators evaluate to units at `r`, reduction to the order-`n` jet realizes
localization precisely when every vector is killed by the product of the jet factor
and some denominator. This allows nilpotent action of `X - C r` on the localized module. -/
theorem isLocalizedModule_mkQ_X_sub_C_pow_smul_top_iff
    {M : Type*} [AddCommGroup M] [Module R[X] M] (S : Submonoid R[X])
    (hu : ∀ p ∈ S, IsUnit (p.eval r)) (n : ℕ) :
    IsLocalizedModule S ((X - C r) ^ n • (⊤ : Submodule R[X] M)).mkQ ↔
      ∀ x : M, ∃ s ∈ S, (s * (X - C r) ^ n) • x = 0 :=
  IsLocalizedModule.mkQ_smul_top_iff_of_isCoprime S fun _ hs ↦
    ((isCoprime_X_sub_C_iff_isUnit_eval _).mpr (hu _ hs)).symm.pow_right

end Polynomial


namespace Module.AEval

section Semiring

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R[X] M]
  {D : ι → Type*} [∀ i, AddCommMonoid (D i)] [∀ i, Module R (D i)]
  {a : ι → R} (f : ∀ i, M →ₗ[R[X]] AEval R (D i) (a i))
  (hf : Function.Injective (LinearMap.pi f)) (S : Submonoid R[X])

/-- Polynomial scalars act on the evaluation module through their values. -/
theorem smul_eq_eval_smul {V : Type*} [AddCommMonoid V] [Module R V]
    {r : R} (p : R[X]) (x : AEval R V r) : p • x = p.eval r • x := by
  apply (of R V r).symm.injective
  rw [of_symm_smul, coe_aeval_eq_eval, map_smul]

include hf in
/-- If a denominator vanishes at every point where two vectors have distinct components,
it makes the vectors equal. -/
theorem smul_eq_of_eval_eq_zero {p : R[X]} {x y : M}
    (h : ∀ i, f i x ≠ f i y → p.eval (a i) = 0) : p • x = p • y := by
  apply hf
  funext i
  rw [LinearMap.pi_apply, LinearMap.pi_apply, map_smul, map_smul]
  by_cases he : f i x = f i y
  · rw [he]
  rw [smul_eq_eval_smul, smul_eq_eval_smul p (f i y), h i he, zero_smul, zero_smul]

include hf in
/-- A polynomial that vanishes on the other components clears the kernel of a surjective
projection. The projection therefore realizes localization at any system containing that
polynomial whose elements act by units at the chosen point. -/
theorem isLocalizedModule_of_eval_eq_zero (j : ι) (hs : Function.Surjective (f j))
    (hu : ∀ p ∈ S, IsUnit (p.eval (a j))) {p : R[X]} (hp : p ∈ S)
    (hz : ∀ i, i ≠ j → p.eval (a i) = 0) : IsLocalizedModule S (f j) where
  map_units s := by
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun x : AEval R (D j) (a j) ↦ s.val • x)
    simp only [smul_eq_eval_smul]
    exact (hu s s.property).smul_bijective
  surj y := by
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨⟨x,1⟩, one_smul _ _⟩
  exists_of_eq := by
    intro x y he
    exact ⟨⟨p,hp⟩, smul_eq_of_eval_eq_zero f hf fun i hi ↦
      hz i (fun h ↦ hi (h.symm ▸ he))⟩

end Semiring

section Ring

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R[X] M]
  {D : ι → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]
  {a : ι → R} (f : ∀ i, M →ₗ[R[X]] AEval R (D i) (a i))
  (hf : Function.Injective (LinearMap.pi f)) (S : Submonoid R[X])

include hf in
/-- A common denominator vanishing on all components kills the localization. -/
theorem subsingleton_localizedModule_of_eval_eq_zero {p : R[X]} (hp : p ∈ S)
    (hz : ∀ i, p.eval (a i) = 0) : Subsingleton (LocalizedModule S M) := by
  refine LocalizedModule.subsingleton_iff.mpr fun x ↦ ⟨p, hp, ?_⟩
  exact (smul_eq_of_eval_eq_zero f hf (x := x) (y := 0) (p := p)
    (fun i _ ↦ hz i)).trans (smul_zero _)

private theorem exists_denominator (t : Finset ι) (h : ∀ i ∈ t, X - C (a i) ∈ S) :
    ∃ p ∈ S, ∀ i ∈ t, p.eval (a i) = 0 := by
  refine ⟨∏ i ∈ t, (X - C (a i)), S.prod_mem h, ?_⟩
  intro i hi
  rw [eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

include hf in
/-- For finitely many components it suffices to invert the linear factors at the other
points and require all denominators to evaluate to units at the selected point. -/
theorem isLocalizedModule_of_X_sub_C_mem [Finite ι] (j : ι) (hs : Function.Surjective (f j))
    (hu : ∀ p ∈ S, IsUnit (p.eval (a j))) (hz : ∀ i, i ≠ j → X - C (a i) ∈ S) :
    IsLocalizedModule S (f j) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨p, hp, he⟩ := exists_denominator (a := a) S (Finset.univ.erase j)
    fun i hi ↦ hz i (Finset.mem_erase.mp hi).1
  exact isLocalizedModule_of_eval_eq_zero f hf S j hs hu hp fun i hi ↦
    he i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)

include hf in
/-- Inverting every linear factor leaves no support. -/
theorem subsingleton_localizedModule_of_X_sub_C_mem [Finite ι] (hz : ∀ i, X - C (a i) ∈ S) :
    Subsingleton (LocalizedModule S M) := by
  let := Fintype.ofFinite ι
  obtain ⟨p, hp, he⟩ := exists_denominator (a := a) S Finset.univ fun i _ ↦ hz i
  exact subsingleton_localizedModule_of_eval_eq_zero f hf S hp fun i ↦ he i (Finset.mem_univ _)

/-- The kernel of a localization into an evaluation module is generated by the linear
factor if all denominators evaluate to units. -/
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
