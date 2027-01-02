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
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Epi algebras: localizations, the ring-hom criterion and bilinear maps

A commutative `R`-algebra `A` is epi (`Algebra.IsEpi R A`) when the multiplication map
`A ⊗[R] A → A` is injective. Every localization of `R` is epi (`IsLocalization.isEpi`), which
extends Mathlib's instance for fraction rings. On an epi algebra, every `R`-bilinear map
`Φ : A → A → M` factors through the multiplication of `A`: `Φ x y = Φ 1 (x * y)`
(`Algebra.IsEpi.linearMap_apply_apply_eq`). For a localization `A = S⁻¹R` this says that
`Hom_R(S⁻¹R, Hom_R(S⁻¹R, M)) = Hom_R(S⁻¹R, M)`. In particular an `R`-linear map between `A`-modules
is `A`-linear (`Algebra.IsEpi.linearMap_map_smul`). Hence over a field `k` an epi algebra is a
quotient of `k`, so it is `k` or zero (`Algebra.IsEpi.surjective_algebraMap_of_field`). Scalars from
`A` also move across tensor products over `R` of `A`-modules
(`Algebra.IsEpi.tensorProduct_compatibleSMul`).

Epi algebras are the epimorphisms of commutative semirings: ring homomorphisms out of an epi
algebra into a commutative semiring are determined by their restriction along the structure map
(`Algebra.IsEpi.ringHom_ext`), and for a commutative algebra this characterises being epi
(`Algebra.isEpi_iff_ringHom_ext`). Equivalently, the codiagonal `A ⊗[R] A → A` is bijective
(`Algebra.isEpi_iff_bijective_lift_mul`). Epi algebras are stable under composition
(`Algebra.IsEpi.trans`) and base change (`Algebra.IsEpi.baseChange`), and an algebra that is epi
over `R` is epi over every `R`-algebra below it (`Algebra.IsEpi.tower_top`). Apart from the
statement over a field, none of this needs additive inverses. Epi algebras need not be surjective:
`ℕ → ℤ`, `ℕ → ℚ≥0` and `ℕ → ℤ[1/2]` are epi (`Int.isEpi_nat`, `NNRat.isEpi_nat`,
`Localization.Away.isEpi_nat_two`) and not surjective.

`AlgHom.comp_left_injective_of_isEpi` is the cancellation law for algebra maps over a smaller base.
Their target can be noncommutative.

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

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Algebra.IsEpi R A]
  [AddCommMonoid M] [Module R M]

/-- On an epi algebra `A`, an `R`-bilinear map `Φ : A → A → M` factors through the multiplication
of `A`: `Φ x y = Φ 1 (x * y)`. -/
theorem linearMap_apply_apply_eq (Φ : A →ₗ[R] A →ₗ[R] M) (x y : A) : Φ x y = Φ 1 (x * y) := by
  have h : x ⊗ₜ[R] y = 1 ⊗ₜ[R] (x * y) :=
    calc x ⊗ₜ[R] y = (x ⊗ₜ[R] 1) * (1 ⊗ₜ[R] y) := by simp
      _ = (1 ⊗ₜ[R] x) * (1 ⊗ₜ[R] y) := by rw [(isEpi_iff_forall_one_tmul_eq R A).1 ‹_› x]
      _ = 1 ⊗ₜ[R] (x * y) := by simp
  simpa using congr(_root_.TensorProduct.lift Φ $h)

/-- An `R`-linear map between modules over an epi `R`-algebra `A` is `A`-linear. -/
theorem linearMap_map_smul {N P : Type*} [AddCommMonoid N] [AddCommMonoid P] [Module R N]
    [Module R P] [Module A N] [Module A P] [IsScalarTower R A N] [IsScalarTower R A P]
    (f : N →ₗ[R] P) (a : A) (x : N) : f (a • x) = a • f x := by
  let Φ : A →ₗ[R] A →ₗ[R] P := LinearMap.mk₂ R (fun b c ↦ b • f (c • x))
    (by simp [add_smul]) (by simp) (by simp [add_smul]) (fun r b c ↦ by
      rw [smul_assoc, map_smul, smul_comm])
  simpa [Φ] using (linearMap_apply_apply_eq Φ a 1).symm

variable (R A) in
/-- Scalars from an epi `R`-algebra `A` move across tensor products over `R` of `A`-modules. -/
theorem tensorProduct_compatibleSMul (N P : Type*) [AddCommMonoid N] [AddCommMonoid P] [Module R N]
    [Module R P] [Module A N] [Module A P] [IsScalarTower R A N] [IsScalarTower R A P] :
    CompatibleSMul R A N P where
  smul_tmul a n p := by
    let Φ : A →ₗ[R] A →ₗ[R] N ⊗[R] P := LinearMap.mk₂ R (fun b c ↦ (b • n) ⊗ₜ (c • p))
      (by simp [add_smul, add_tmul]) (by simp [smul_tmul']) (by simp [add_smul, tmul_add])
      (by simp)
    have h (b c : A) : Φ b c = (b • n) ⊗ₜ (c • p) := LinearMap.mk₂_apply ..
    simpa [h] using linearMap_apply_apply_eq Φ a 1

/-- Let `A` be an epi `R`-algebra and `b` a basis of an `A`-module `N`. For every `A`-module `P`,
each element of the tensor product `N ⊗[R] P` over `R` is a combination `∑ i, b i ⊗ₜ c i`. -/
theorem eq_repr_basis_left {A N P ι : Type*} [CommSemiring A] [Algebra R A] [Algebra.IsEpi R A]
    [AddCommMonoid N] [AddCommMonoid P] [Module R N] [Module R P] [Module A N] [Module A P]
    [IsScalarTower R A N] [IsScalarTower R A P] (b : Module.Basis ι A N) (x : N ⊗[R] P) :
    ∃ c : ι →₀ P, c.sum (fun i p ↦ b i ⊗ₜ p) = x := by
  have := tensorProduct_compatibleSMul R A N P
  obtain ⟨t, rfl⟩ := mapOfCompatibleSMul_surjective R A R N P x
  obtain ⟨c, rfl⟩ := _root_.TensorProduct.eq_repr_basis_left b t
  exact ⟨c, by simp [Finsupp.sum]⟩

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

/-- If `A` is epi over `ℤ`, for instance a localization of `ℤ`, any two ring homomorphisms from an
`A`-algebra to a commutative ring agree on the image of `A`. -/
theorem IsEpi.ringHom_apply_algebraMap_eq {A R T : Type*} [CommRing A] [Ring R] [Algebra A R]
    [CommRing T] [Algebra.IsEpi ℤ A] (f g : R →+* T) (a : A) :
    f (algebraMap A R a) = g (algebraMap A R a) :=
  RingHom.congr_fun (IsEpi.ringHom_ext (R := ℤ) (A := A) (f := f.comp (algebraMap A R))
    (g := g.comp (algebraMap A R)) (Subsingleton.elim _ _)) a

/-- Let `φ : H → C` be a map of commutative algebras over `R` that makes `C` epi over `H`. Then an
algebra map from `H` to an algebra `A`, which can be noncommutative, factors through `φ` in at most
one way. -/
theorem _root_.AlgHom.comp_left_injective_of_isEpi {R H C : Type*} [CommSemiring R] [CommSemiring H]
    [CommSemiring C] [Algebra R H] [Algebra R C] (φ : H →ₐ[R] C)
    (hφ : letI := φ.toRingHom.toAlgebra; Algebra.IsEpi H C)
    (A : Type*) [Semiring A] [Algebra R A] :
    Function.Injective fun c : C →ₐ[R] A ↦ c.comp φ := by
  let := φ.toRingHom.toAlgebra
  intro c c' (h : c.comp φ = c'.comp φ)
  -- `C` acts on `A` through `c`, and `H` through `φ`. Since `c'` agrees with `c` on the image of
  -- `H`, it is linear over `H`, and so over the epi algebra `C`. The map `f` is `c'` as a function,
  -- and `y` in `H` acts as multiplication by `φ y` on `C` and by `c (φ y)` on `A`.
  let : Module C A := .compHom A c.toRingHom
  let : Module H A := .compHom A (algebraMap H C)
  have : IsScalarTower H C A := .of_compHom H C A
  have hsmul (x : C) (a : A) : x • a = c x * a := rfl
  let f : C →ₗ[H] A :=
    { c' with
      map_smul' y x := calc
        c' (y • x) = c' (φ y) * c' x := map_mul c' (φ y) x
        _ = c (φ y) * c' x := congr($(AlgHom.congr_fun h.symm y) * c' x) }
  ext x
  have hx : c' (x • 1) = x • c' 1 := IsEpi.linearMap_map_smul f x 1
  simpa [hsmul] using hx.symm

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
    Algebra.TensorProduct.includeLeftRingHom
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm
  exact RingHom.congr_fun this a

/-- Epi algebras are stable under composition. -/
theorem IsEpi.trans (R A B : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.IsEpi R A]
    [Algebra.IsEpi A B] : Algebra.IsEpi R B :=
  (isEpi_iff_ringHom_ext R B).mpr fun _ _ _ _ h ↦ IsEpi.ringHom_ext (R := A) <|
    IsEpi.ringHom_ext (R := R) <| by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, h]

/-- If `B` is epi over `R`, then it is epi over every `R`-algebra `A` between `R` and `B`. -/
theorem IsEpi.tower_top (R A B : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.IsEpi R B] :
    Algebra.IsEpi A B :=
  (isEpi_iff_ringHom_ext A B).mpr fun _ _ _ _ h ↦ IsEpi.ringHom_ext (R := R) <| by
    rw [IsScalarTower.algebraMap_eq R A B, ← RingHom.comp_assoc, h, RingHom.comp_assoc]

/-- A commutative semiring is epi over itself. -/
instance IsEpi.self (R : Type*) [CommSemiring R] : Algebra.IsEpi R R :=
  isEpi_of_surjective_algebraMap R R Function.surjective_id

/-- An epi algebra over a field `k` is a quotient of `k`, so it is `k` or the zero ring. -/
theorem IsEpi.surjective_algebraMap_of_field (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.IsEpi k A] : Function.Surjective (algebraMap k A) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact fun a ↦ ⟨0, Subsingleton.elim _ _⟩
  -- A linear retraction `l` of `k → A` is `A`-linear, so `a = a • 1` is the image of `l a`.
  obtain ⟨l, hl⟩ := (Algebra.linearMap k A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k A).injective)
  have h1 : l 1 = 1 := by simpa using congr($hl 1)
  exact fun a ↦ ⟨l a, by
    simpa [h1] using IsEpi.linearMap_map_smul (Algebra.linearMap k A ∘ₗ l) a 1⟩

/-- Epi algebras are stable under base change: if `A` is epi over `R`, then `B ⊗[R] A` is epi over
`B`. -/
instance IsEpi.baseChange (R A B : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] [Algebra.IsEpi R A] : Algebra.IsEpi B (B ⊗[R] A) := by
  refine (isEpi_iff_ringHom_ext B _).mpr fun _ _ f g h ↦ ?_
  rw [TensorProduct.algebraMap_def, algebraMap_self, RingHom.comp_id] at h
  refine Algebra.TensorProduct.ringHom_ext h (IsEpi.ringHom_ext (R := R) ?_)
  rw [RingHom.comp_assoc, RingHom.comp_assoc, ← TensorProduct.includeLeftRingHom_comp_algebraMap,
    ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]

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
