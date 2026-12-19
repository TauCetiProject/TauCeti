/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Epi algebras: localizations, the ring-hom criterion and bilinear maps

A commutative `R`-algebra `A` is epi (`Algebra.IsEpi R A`) when the multiplication map
`A ⊗[R] A → A` is injective. Every localization of `R` is epi (`IsLocalization.isEpi`), which
extends Mathlib's instance for fraction rings. On an epi algebra, every `R`-bilinear map
`Φ : A → A → M` factors through the multiplication of `A`: `Φ x y = Φ 1 (x * y)`
(`Algebra.IsEpi.linearMap_apply_apply_eq`). For a localization `A = S⁻¹R` this says that
`Hom_R(S⁻¹R, Hom_R(S⁻¹R, M)) = Hom_R(S⁻¹R, M)`.

Epi algebras are the epimorphisms of commutative semirings: ring homomorphisms out of an epi
algebra into a commutative semiring are determined by their restriction along the structure map
(`Algebra.IsEpi.ringHom_ext`), and for a commutative algebra this characterises being epi
(`Algebra.isEpi_iff_ringHom_ext`). Equivalently, the codiagonal `A ⊗[R] A → A` is bijective
(`Algebra.isEpi_iff_bijective_lift_mul`). Epi algebras are stable under composition
(`Algebra.IsEpi.trans`) and base change (`Algebra.IsEpi.baseChange`). None of this needs additive
inverses. Epi algebras need not be surjective: `ℕ → ℤ`, `ℕ → ℚ≥0` and `ℕ → ℤ[1/2]` are epi
(`Int.isEpi_nat`, `NNRat.isEpi_nat`, `Localization.Away.isEpi_nat_two`) and not surjective.

The argument of `Algebra.IsEpi.ringHom_ext` is that of Mathlib's `CommRingCat.epi_iff_epi`.
-/

public section

open TensorProduct

universe v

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

namespace Algebra

/-- The codiagonal `A ⊗[R] A → A` is always surjective, so `A` is epi over `R` exactly when it is
bijective. -/
theorem isEpi_iff_bijective_lift_mul (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    Algebra.IsEpi R A ↔ Function.Bijective (lift (LinearMap.mul R A)) :=
  ⟨fun h ↦ ⟨h.injective_lift_mul, fun a ↦ ⟨a ⊗ₜ 1, by simp⟩⟩, fun h ↦ ⟨h.injective⟩⟩

/-- Two ring homomorphisms from an epi `R`-algebra `A` to a commutative semiring are equal as soon
as they agree on the image of `R`. -/
theorem IsEpi.ringHom_ext {R A T : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Algebra.IsEpi R A] [CommSemiring T] {f g : A →+* T}
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R A)) : f = g := by
  let : Algebra R T := (f.comp (algebraMap R A)).toAlgebra
  let f' : A →ₐ[R] T := { f with commutes' := fun _ ↦ rfl }
  let g' : A →ₐ[R] T := { g with commutes' := fun r ↦ (RingHom.congr_fun h r).symm }
  ext a
  have := congr(Algebra.TensorProduct.lift f' g' (fun _ _ ↦ .all _ _)
    $((isEpi_iff_forall_one_tmul_eq R A).mp ‹_› a))
  simpa [f', g'] using this.symm

/-- A commutative `R`-algebra `A` is epi exactly when ring homomorphisms from `A` to commutative
semirings are determined by their restriction to `R`. It suffices to test commutative semirings
in the universe of `A`. -/
theorem isEpi_iff_ringHom_ext (R : Type*) (A : Type v) [CommSemiring R] [CommSemiring A]
    [Algebra R A] :
    Algebra.IsEpi R A ↔ ∀ (T : Type v) [CommSemiring T] (f g : A →+* T),
      f.comp (algebraMap R A) = g.comp (algebraMap R A) → f = g := by
  refine ⟨fun _ _ _ _ _ h ↦ IsEpi.ringHom_ext h, fun H ↦ ?_⟩
  refine (isEpi_iff_forall_one_tmul_eq R A).mpr fun a ↦ ?_
  have := H (A ⊗[R] A) Algebra.TensorProduct.includeRight.toRingHom
    Algebra.TensorProduct.includeLeftRingHom <| by
      ext r
      exact (Algebra.TensorProduct.includeRight.commutes (R := R) r).trans
        (Algebra.TensorProduct.includeLeft.commutes (R := R) r).symm
  exact RingHom.congr_fun this a

/-- Epi algebras are stable under composition. -/
theorem IsEpi.trans (R A B : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.IsEpi R A]
    [Algebra.IsEpi A B] : Algebra.IsEpi R B :=
  (isEpi_iff_ringHom_ext R B).mpr fun _ _ _ _ h ↦ IsEpi.ringHom_ext (R := A) <|
    IsEpi.ringHom_ext (R := R) <| by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, h]

/-- Epi algebras are stable under base change: if `A` is epi over `R`, then `B ⊗[R] A` is epi over
`B`. -/
instance IsEpi.baseChange (R A B : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] [Algebra.IsEpi R A] : Algebra.IsEpi B (B ⊗[R] A) := by
  refine (isEpi_iff_ringHom_ext B _).mpr fun _ _ f g h ↦ ?_
  have h₁ : f.comp TensorProduct.includeLeftRingHom = g.comp TensorProduct.includeLeftRingHom := h
  refine Algebra.TensorProduct.ringHom_ext h₁ (IsEpi.ringHom_ext (R := R) ?_)
  ext r
  have e : TensorProduct.includeRight (R := R) (A := B) (algebraMap R A r) =
      TensorProduct.includeLeftRingHom (algebraMap R B r) :=
    (TensorProduct.includeRight.commutes r).trans (TensorProduct.includeLeft.commutes r).symm
  exact (congrArg f e).trans ((RingHom.congr_fun h₁ _).trans (congrArg g e).symm)

end Algebra

/-! ### Epi algebras that are not surjective -/

/-- `ℕ → ℤ` is an epimorphism of commutative semirings: a semiring map out of `ℤ` is determined by
the additive inverse it assigns to `1`. -/
instance Int.isEpi_nat : Algebra.IsEpi ℕ ℤ :=
  (Algebra.isEpi_iff_ringHom_ext ℕ ℤ).mpr fun _ _ f g _ ↦ RingHom.ext_int f g

/-- `ℕ → ℚ≥0` is an epimorphism of commutative semirings: a semiring map out of `ℚ≥0` is
determined by its values on `ℕ`, since it sends `1 / n` to the inverse of the image of `n`. -/
instance NNRat.isEpi_nat : Algebra.IsEpi ℕ ℚ≥0 :=
  (Algebra.isEpi_iff_ringHom_ext ℕ ℚ≥0).mpr fun _ _ f g _ ↦ Subsingleton.elim f g

/-- `ℕ → ℤ[1/2]` is an epimorphism of commutative semirings, as the composite of the
epimorphisms `ℕ → ℤ` and `ℤ → ℤ[1/2]`. -/
theorem Localization.Away.isEpi_nat_two : Algebra.IsEpi ℕ (Localization.Away (2 : ℤ)) :=
  Algebra.IsEpi.trans ℕ ℤ _

/-- The epimorphism `ℕ → ℤ` is not surjective. -/
theorem Int.not_surjective_algebraMap_nat : ¬ Function.Surjective (algebraMap ℕ ℤ) :=
  fun h ↦ by
    obtain ⟨n, hn⟩ := h (-1)
    simp only [eq_natCast] at hn
    omega

/-- The epimorphism `ℕ → ℚ≥0` is not surjective. -/
theorem NNRat.not_surjective_algebraMap_nat : ¬ Function.Surjective (algebraMap ℕ ℚ≥0) :=
  fun h ↦ by
    obtain ⟨n, hn⟩ := h 2⁻¹
    simp only [eq_natCast] at hn
    have : ((2 * n : ℕ) : ℚ≥0) = 1 := by
      rw [Nat.cast_mul, hn]
      norm_num
    have : 2 * n = 1 := by exact_mod_cast this
    omega

/-- The epimorphism `ℕ → ℤ[1/2]` is not surjective. -/
theorem Localization.Away.not_surjective_algebraMap_nat_two :
    ¬ Function.Surjective (algebraMap ℕ (Localization.Away (2 : ℤ))) :=
  fun h ↦ by
    obtain ⟨n, hn⟩ := h (-1)
    have hinj := IsLocalization.injective (Localization.Away (2 : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (two_ne_zero (α := ℤ)))
    have : (n : ℤ) = -1 := hinj (by simpa using hn)
    omega
