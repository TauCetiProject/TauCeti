/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# Scalar tensor zero-divisors in module categories

For a nonzero nonunit scalar, the identity of the quotient by its principal ideal
witnesses tensor vanishing. For instance, multiplication by a prime on the integers
annihilates the identity of the residue field under tensor product.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti

universe u

/-- A scalar endomorphism of the tensor unit in the category of modules is a tensor
zero-divisor exactly when the scalar is nonzero and fails to be a unit. -/
theorem ModuleCat.isTensorZeroDivisorHom_smul_id_iff {R : Type u} [CommRing R] (r : R) :
    IsTensorZeroDivisorHom (r • 𝟙 (𝟙_ (ModuleCat.{u} R))) ↔ r ≠ 0 ∧ ¬ IsUnit r := by
  rw [isTensorZeroDivisorHom_iff]
  constructor
  · rintro ⟨hne, X, Y, f, hf, h⟩
    refine ⟨fun hr => hne (by rw [hr, zero_smul]), fun hu => hf ?_⟩
    exact hu.smul_eq_zero.mp ((smul_id_tensorUnit_tensorHom_eq_zero_iff r f).mp h)
  · rintro ⟨hr, hu⟩
    let I := Ideal.span ({r} : Set R)
    let M := ModuleCat.of R (R ⧸ I)
    have hM : Nontrivial (R ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp hu)
    refine ⟨?_, M, M, 𝟙 M, ?_, (smul_id_tensorUnit_tensorHom_eq_zero_iff r _).mpr ?_⟩
    · intro h
      apply hr
      have e : r * 1 = 0 := congrArg (fun f => f.hom (1 : R)) h
      simpa using e
    · rw [Ne, ← IsZero.iff_id_eq_zero, ModuleCat.isZero_iff_subsingleton]
      exact not_subsingleton (R ⧸ I)
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      change ∀ x : R ⧸ I, r • x = 0
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk I (r * a) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right r a))
