/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorZeroDivisor.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.RingTheory.Ideal.Quotient.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# Scalar tensor zero-divisors in module categories

For a nonzero nonunit scalar, the identity of the quotient by its principal ideal
witnesses tensor vanishing. For instance, multiplication by a prime on the integers
annihilates the identity of the residue field under tensor product.

For an algebra inverting a nonunit, tensoring with the algebra does not reflect isomorphisms
(`IsUnit.not_reflectsIsomorphisms_tensorLeft`).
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
      -- The tensor unit in ModuleCat is the regular module R.
      have e := congrArg (fun f => f.hom (1 : R)) h
      simpa only [ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.zero_apply, smul_eq_mul, mul_one] using e
    · rw [Ne, ← IsZero.iff_id_eq_zero, ModuleCat.isZero_iff_subsingleton]
      exact not_subsingleton (R ⧸ I)
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      simpa only [ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_zero,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply] using
        Module.isTorsionBy_quotient_span_singleton r (x := x)

namespace IsUnit

/-- Tensoring with an algebra inverting a nonunit does not reflect isomorphisms of modules.
In particular this applies to localization away from that nonunit. -/
theorem not_reflectsIsomorphisms_tensorLeft {R : Type u} [CommRing R] {f : R}
    (A : Type u) [Ring A] [Algebra R A] (hu : IsUnit (algebraMap R A f)) (hf : ¬ IsUnit f) :
    ¬ (tensorLeft (ModuleCat.of R A)).ReflectsIsomorphisms := by
  intro h
  let X := ModuleCat.of R (R ⧸ Ideal.span {f})
  let F := tensorLeft (ModuleCat.of R A)
  have : F.ReflectsIsomorphisms := h
  have hF : JointlyReflectIsomorphisms (fun _ : Unit ↦ F) :=
    ⟨fun f hf ↦ (isIso_iff_of_reflects_iso f F).mp (hf ())⟩
  have hz : IsZero (F.obj X) := ModuleCat.isZero_iff_subsingleton.mpr
    hu.subsingleton_tensorProduct_quotient_span_singleton
  have hX : IsZero X := hF.isZero_iff.mpr (fun _ ↦ hz)
  have : Nontrivial (R ⧸ Ideal.span {f}) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hf)
  exact not_subsingleton (R ⧸ Ideal.span {f}) (ModuleCat.isZero_iff_subsingleton.mp hX)

end IsUnit
