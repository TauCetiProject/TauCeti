/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.RamificationInertia.InfiniteGalois
import Mathlib.Algebra.Field.Shrink
import TauCeti.FieldTheory.Galois.Abelian.Equiv
import TauCeti.FieldTheory.IntermediateField.FieldRange
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.AlgEquiv

/-!
# Finiteness of abelian extensions unramified at the finite primes

The narrow Hilbert class field bounds all finite subextensions simultaneously, even when
real places ramify. Thus an infinite abelian extension must have nontrivial finite inertia.

## References

* R. Sharifi, *Iwasawa theory*, Proposition 3.1.9.
* The finiteness argument was motivated by
  `acmepjz/lean-iwasawa` (commit `07c82683ec20b663a8dfabe59a0c64450c289a32`),
  `NumberField.finiteDimensional_of_hilbertClassFieldUpperBound`. Here we use the narrow
  Hilbert class field directly and allow ramification at infinity.
-/

public section

open NumberField IsDedekindDomain IntermediateField

namespace TauCeti.ClassFieldTheory

/-- An abelian Galois extension of a number field with trivial inertia at every finite prime
is finite, even if real places become complex. -/
theorem finiteDimensional_of_forall_inertia_eq_bot {K L : Type*} [Field K] [NumberField K]
    [Field L] [Algebra K L] [IsAbelianGalois K L]
    (h : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia Gal(L/K) = ⊥) :
    FiniteDimensional K L := by
  -- Class field theory uses a small base. Keep the primes in the original tower and
  -- transport unramifiedness only after passing to a finite subextension.
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let F := Shrink.{0} K
  let e : F ≃+* K := Shrink.ringEquiv K
  have : NumberField F := .of_ringEquiv K F e.symm
  let : Algebra F L := ((algebraMap K L).comp e.toRingHom).toAlgebra
  have : IsAbelianGalois F L := .of_equiv_equiv e.symm (RingEquiv.refl L)
    (by ext; simp [RingHom.algebraMap_toAlgebra])
  suffices FiniteDimensional F L from Module.Finite.of_equiv_equiv e (RingEquiv.refl L) rfl
  let ι : L →ₐ[F] SeparableClosure F := IsSepClosed.lift
  apply ι.finiteDimensional_of_fieldRange_le (E := narrowHilbertClassField F)
  -- It suffices to put each simple subextension inside this one finite field.
  rintro _ ⟨x, rfl⟩
  let E := K⟮x⟯
  have : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField E := .of_module_finite K E
  have hE : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
    intro w
    obtain ⟨Q, hQ, hQw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
      (S := 𝓞 L) w.asIdeal
    simpa only [← Ideal.over_def Q w.asIdeal] using
      Q.isUnramifiedAt_under_of_inertia_eq_bot (h Q hQ) E
  let : Algebra F E := ((algebraMap K E).comp e.toRingHom).toAlgebra
  have : IsScalarTower F E L := .of_algebraMap_eq fun y ↦
    IsScalarTower.algebraMap_apply K E L (e y)
  let j := ι.comp (IsScalarTower.toAlgHom F E L)
  let g := j.equivFieldRange
  have : NumberField j.fieldRange := .of_ringEquiv E _ g.toRingEquiv
  have hcomp : (algebraMap F j.fieldRange).comp e.symm.toRingHom =
      g.toRingEquiv.toRingHom.comp (algebraMap K E) := by
    ext y
    rw [RingHom.comp_apply, RingHom.comp_apply, ← g.commutes, RingHom.algebraMap_toAlgebra]
    simp
  have : IsAbelianGalois F j.fieldRange := .of_equiv_equiv e.symm g.toRingEquiv hcomp
  have hur := (RingEquiv.forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff
    e.symm g.toRingEquiv hcomp).mp hE
  have hle := (fieldRange_le_narrowHilbertClassField_iff j.fieldRange.val).mpr hur
  rw [fieldRange_val] at hle
  exact hle ⟨⟨x, mem_adjoin_simple_self K x⟩, rfl⟩

end TauCeti.ClassFieldTheory
