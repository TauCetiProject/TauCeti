/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.Algebra.HopfAlgebra.Form.BaseChange
import TauCeti.Algebra.MonoidAlgebra.Localization
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.PrincipalIdealRing

/-!
# Base change of forms over the integral Laurent polynomials

Let `K` be the field of fractions of `ℤ[T;T⁻¹]`, let `H` be a `K`-algebra, and let `A` be a
`ℤ[T;T⁻¹]`-subalgebra of `H` that spans `H` over `K`. This file proves the condition
`Subalgebra.IsTensorSeparated K A S` for every `ℚ`-algebra `S`, without assuming that `A` is flat.
The map `ℤ[T;T⁻¹] → S` factors through the principal ideal domain `ℚ[T;T⁻¹]`, over which the
torsion-free module `A` becomes flat.

## Main results

* `Subalgebra.IsTensorSeparated.of_rat_algebra`: the condition over `ℚ`-algebras.
-/

public section

open LaurentPolynomial
open scoped nonZeroDivisors

namespace Subalgebra

open scoped AlgebraMonoidAlgebra in
/-- Let `K` be the field of fractions of `ℤ[T;T⁻¹]`. A `ℤ[T;T⁻¹]`-subalgebra `A` of a `K`-algebra
`H` that spans `H` over `K` satisfies the condition `IsTensorSeparated K A S` for every `ℚ`-algebra
`S`. -/
theorem IsTensorSeparated.of_rat_algebra {K H : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]
    [IsFractionRing ℤ[T;T⁻¹] K] [Ring H] [Algebra K H] [Algebra ℤ[T;T⁻¹] H]
    [IsScalarTower ℤ[T;T⁻¹] K H] {A : Subalgebra ℤ[T;T⁻¹] H}
    (hspan : Submodule.span K (A : Set H) = ⊤) (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S]
    [Algebra ℚ S] : IsTensorSeparated K A S := by
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid ℤ[T;T⁻¹] ℤ⁰) ℚ[T;T⁻¹] :=
    AddMonoidAlgebra.isLocalization_coefficients ℤ ℤ⁰
  have hunit (y : Algebra.algebraMapSubmonoid ℤ[T;T⁻¹] ℤ⁰) :
      IsUnit (algebraMap ℤ[T;T⁻¹] S y) := by
    obtain ⟨_, n, hn, rfl⟩ := y
    have : algebraMap ℤ[T;T⁻¹] S (algebraMap ℤ ℤ[T;T⁻¹] n) = algebraMap ℚ S n := by simp
    simp only [this]
    exact (IsUnit.mk0 _ (by simpa using nonZeroDivisors.ne_zero hn)).map _
  let _ : Algebra ℚ[T;T⁻¹] S := (IsLocalization.lift hunit).toAlgebra
  have : IsScalarTower ℤ[T;T⁻¹] ℚ[T;T⁻¹] S :=
    .of_algebraMap_eq fun x => (IsLocalization.lift_eq hunit x).symm
  have : Module.IsTorsionFree ℤ[T;T⁻¹] H := .trans_faithfulSMul _ K _
  have : IsTensorSeparated K A ℚ[T;T⁻¹] := .of_isDedekindDomain ℤ[T;T⁻¹]⁰ le_rfl hspan
    (Algebra.algebraMapSubmonoid ℤ[T;T⁻¹] ℤ⁰)
  exact .of_isScalarTower (S := ℚ[T;T⁻¹]) S

end Subalgebra
