/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Principal
import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Rat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.RingTheory.Henselian.SquareClasses
/-! # The principal idele two for the field of discriminant five

The inert prime two contributes a minus sign. The product formula forces
a second minus sign at the ramified prime five. At five an integral unit
has positive sign exactly when its residue is a square. -/
public section
namespace TauCeti.ClassFieldTheory
open IsDedekindDomain _root_.NumberField Rat.HeightOneSpectrum
variable (L : Type*) [Field L] [CharZero L] [Algebra.IsQuadraticExtension ℚ L]
  (hD : discr L = 5)
include hD
/-- At the inert prime two, the sign of two is the Kronecker value `χ₅(2) = -1`. -/
theorem finiteNormCharacter_two_of_discr_eq_five_of_absNorm_eq_two
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = 2) :
    finiteNormCharacter ℚ L v (Units.mk0 2 two_ne_zero) = -1 :=
  finiteNormCharacter_two_eq_neg_one_of_discr_mod_eight_eq_five_of_absNorm_eq_two
    L v (by rw [hD]; decide) hv
/-- Away from two and five the local sign of two is positive. -/
theorem finiteNormCharacter_two_of_discr_eq_five_of_absNorm_ne_two_of_absNorm_ne_five
    (v : HeightOneSpectrum (𝓞 ℚ))
    (h2 : Ideal.absNorm v.asIdeal ≠ 2) (h5 : Ideal.absNorm v.asIdeal ≠ 5) :
    finiteNormCharacter ℚ L v (Units.mk0 2 two_ne_zero) = 1 := by
  simpa only [Nat.cast_ofNat] using
    finiteNormCharacter_natCast_eq_one_of_prime_of_absNorm_ne_of_absNorm_not_dvd_discr
      L v 2 Nat.prime_two h2
      (by
        rw [hD, Int.natCast_dvd, show (5 : ℤ).natAbs = 5 by decide]
        exact (Nat.prime_dvd_prime_iff_eq (prime_absNorm_asIdeal v) Nat.prime_five).not.mpr h5)
/-- At the prime five the local sign of two is negative. -/
theorem finiteNormCharacter_two_of_discr_eq_five_of_absNorm_eq_five
    (w : HeightOneSpectrum (𝓞 ℚ)) (hw : Ideal.absNorm w.asIdeal = 5) :
    finiteNormCharacter ℚ L w (Units.mk0 2 two_ne_zero) = -1 := by
  classical
  obtain ⟨v, hv⟩ := exists_absNorm_eq (𝓞 ℚ) Nat.prime_two
  have hne : v ≠ w := by rintro rfl; omega
  let f := fun u : HeightOneSpectrum (𝓞 ℚ) ↦ finiteNormCharacter ℚ L u (Units.mk0 2 two_ne_zero)
  have hs : Function.mulSupport f ⊆ (↑({v, w} : Finset _) : Set _) := by
    refine Function.mulSupport_subset_iff'.mpr fun u hn ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact finiteNormCharacter_two_of_discr_eq_five_of_absNorm_ne_two_of_absNorm_ne_five L hD u
      (fun h ↦ hn.1 (absNorm_asIdeal_injective (h.trans hv.symm)))
      (fun h ↦ hn.2 (absNorm_asIdeal_injective (h.trans hw.symm)))
  have h : ∏ᶠ u, f u = 1 := by
    refine (finprod_congr fun u ↦ congrArg (finiteNormCharacter ℚ L u) ?_).trans
      (finprod_finiteNormCharacter_rat_eq_one_of_pos L (x := Units.mk0 2 two_ne_zero) (by norm_num))
    apply Units.ext
    simp
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, Finset.prod_pair hne] at h
  simpa only [f, finiteNormCharacter_two_of_discr_eq_five_of_absNorm_eq_two L hD v hv,
    neg_one_mul, neg_eq_iff_eq_neg] using h

open _root_.ValuativeRel _root_.IsLocalRing
/-- At five an integral unit has positive sign exactly when its residue is a square. -/
theorem finiteNormCharacter_eq_one_iff_isSquare_residue_of_discr_eq_five_of_absNorm_eq_five
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : Ideal.absNorm v.asIdeal = 5)
    (a : 𝒪[v.adicCompletion ℚ]ˣ) :
    finiteNormCharacter ℚ L v (Units.map (Subring.subtype 𝒪[v.adicCompletion ℚ] :
      𝒪[v.adicCompletion ℚ] →* v.adicCompletion ℚ) a) = 1 ↔
        IsSquare (residue 𝒪[v.adicCompletion ℚ] a) := by
  have h2 : IsUnit (2 : 𝒪[v.adicCompletion ℚ]) := by
    exact_mod_cast (v.isUnit_natCast_integer_adicCompletion_iff (K := ℚ) 2).mpr
      (natCast_notMem_asIdeal_of_absNorm_eq 2 hv (by decide))
  let f := Units.map (Subring.subtype 𝒪[v.adicCompletion ℚ] :
    𝒪[v.adicCompletion ℚ] →* v.adicCompletion ℚ)
  let χ := (finiteNormCharacter ℚ L v).comp f
  have he : f h2.unit = Units.mk0 2 two_ne_zero := by
    apply Units.ext
    simp only [f, Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec, map_ofNat, Units.val_mk0]
  have hχ : χ h2.unit ≠ 1 := by
    have h := finiteNormCharacter_two_of_discr_eq_five_of_absNorm_eq_five L hD v hv
    rw [MonoidHom.comp_apply, he, h]
    decide
  simpa only [χ, f, MonoidHom.comp_apply] using χ.eq_one_iff_isSquare_residue_of_map_ne_one
    (MonoidHom.intUnits_map_eq_one_of_isSquare χ) h2 hχ a
end TauCeti.ClassFieldTheory
