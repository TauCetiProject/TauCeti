/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localizations are epimorphisms, and bilinear maps on epimorphic algebras

A commutative `R`-algebra `A` is epi (`Algebra.IsEpi R A`) when the multiplication map
`A ⊗[R] A → A` is injective. Every localization of `R` is epi (`IsLocalization.isEpi`), which
extends Mathlib's instance for fraction rings. On an epi algebra, every `R`-bilinear map
`Φ : A → A → M` factors through the multiplication of `A`: `Φ x y = Φ 1 (x * y)`
(`Algebra.IsEpi.linearMap_apply_apply_eq`). For a localization `A = S⁻¹R` this says that
`Hom_R(S⁻¹R, Hom_R(S⁻¹R, M)) = Hom_R(S⁻¹R, M)`.
-/

public section

open TensorProduct

namespace IsLocalization

variable {R : Type*} [CommSemiring R] (M : Submonoid R) (T : Type*) [CommSemiring T]
  [Algebra R T] [IsLocalization M T]

include M in
/-- A localization of `R` is an epimorphism of commutative rings: the multiplication map
`T ⊗[R] T → T` is injective. -/
theorem isEpi : Algebra.IsEpi R T :=
  ⟨(bijective_linearMap_mul' M T).injective⟩

end IsLocalization

/-- The localization of `R` at `M` is an epimorphism of commutative rings. -/
instance Localization.isEpi {R : Type*} [CommSemiring R] (M : Submonoid R) :
    Algebra.IsEpi R (Localization M) :=
  IsLocalization.isEpi M _

namespace Algebra.IsEpi

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Algebra.IsEpi R A]
  [AddCommMonoid M] [Module R M]

/-- On an epi algebra `A`, an `R`-bilinear map `Φ : A → A → M` factors through the multiplication
of `A`: `Φ x y = Φ 1 (x * y)`. -/
theorem linearMap_apply_apply_eq (Φ : A →ₗ[R] A →ₗ[R] M) (x y : A) : Φ x y = Φ 1 (x * y) := by
  have h : x ⊗ₜ[R] y = 1 ⊗ₜ[R] (x * y) :=
    calc x ⊗ₜ[R] y = (x ⊗ₜ[R] 1) * (1 ⊗ₜ[R] y) := by simp
      _ = (1 ⊗ₜ[R] x) * (1 ⊗ₜ[R] y) := by rw [(isEpi_iff_forall_one_tmul_eq R A).1 ‹_› x]
      _ = 1 ⊗ₜ[R] (x * y) := by simp
  simpa using congr(_root_.TensorProduct.lift Φ $h)

end Algebra.IsEpi
