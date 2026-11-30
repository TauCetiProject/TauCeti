/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealExtension

/-!
# Fractional ideals and ideal classes of extended ideles

For an integral extension of Dedekind domains,
`IdeleGroup.toFractionalIdeal_toFiniteIdele_unitsMap_adeleExtension` identifies the fractional
ideal of an extended idele with the extension of the original ideal.
It uses `IdeleGroup.toFiniteIdele_unitsMap_adeleExtension` and the finite-idele ideal comparison.
The corresponding prime multiplicity formula is
`IdeleGroup.count_toFractionalIdeal_toFiniteIdele_unitsMap_adeleExtension`, using the
finite-idele order formula and the ramification index at the prime above.

Extension of ideles also induces the usual extension of ideal classes. In particular, the
trivial-modulus ray-class quotient commutes with extension of scalars. Thus an idelic
principalization statement can be read as triviality of the extension map on ideal classes,
without choosing representatives or rebuilding the class-group map.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§1–2 and §7; Chapter III, §1.
-/

public section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace NumberField.IdeleGroup

open IsDedekindDomain.FiniteAdeleRing

variable {R K B L : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Algebra B L] [IsFractionRing B L]
  [IsScalarTower R B L]

/-- The fractional ideal of the finite component of an extended idele is the extension of the
original fractional ideal, for an integral, torsion-free extension of Dedekind domains.
See Neukirch, *Algebraic Number Theory*, VI §1 for the idele-to-ideal map, VI §2, p. 368
for idele extension, and III §1, Proposition (1.2)(iii) and p. 187 for valuation scaling
and ideal extension. -/
theorem toFractionalIdeal_toFiniteIdele_unitsMap_adeleExtension [Module.IsTorsionFree R B]
    (x : IdeleGroup R K) :
    toFractionalIdeal (toFiniteIdele B L
        (Units.map (NumberField.adeleExtension R K B L : _ →* _) x)) =
      Units.map (FractionalIdeal.extendedHom L B :
        FractionalIdeal R⁰ K →+* FractionalIdeal B⁰ L).toMonoidHom
        (toFractionalIdeal (toFiniteIdele R K x)) := by
  rw [toFiniteIdele_unitsMap_adeleExtension, toFractionalIdeal_unitsMap_finiteAdeleExtension]

/-- Extension of an idele multiplies its fractional-ideal multiplicity at the prime below `w`
by the ramification index at `w`. The base rings are Dedekind domains and the extension is integral.
See Neukirch, *Algebraic Number Theory*, VI §§1–2 (the idele-to-ideal map and idele extension,
p. 368), and III §1, Proposition (1.2)(iii) and p. 187 (valuation scaling and ideal extension). -/
theorem count_toFractionalIdeal_toFiniteIdele_unitsMap_adeleExtension
    (x : IdeleGroup R K) (w : HeightOneSpectrum B) :
    FractionalIdeal.count L w
        (toFractionalIdeal (toFiniteIdele B L
          (Units.map (NumberField.adeleExtension R K B L : _ →* _) x)) :
          FractionalIdeal B⁰ L) =
      (w.asIdeal.ramificationIdx R : ℤ) *
        FractionalIdeal.count K (w.under R)
          (toFractionalIdeal (toFiniteIdele R K x) : FractionalIdeal R⁰ K) := by
  have : FaithfulSMul R B := FaithfulSMul.of_field_isFractionRing R B K L
  simp only [toFiniteIdele_unitsMap_adeleExtension, count_coe_toFractionalIdeal,
    adicOrd_unitsMap_finiteAdeleExtension, HeightOneSpectrum.under_asIdeal,
    HeightOneSpectrum.ramificationIdx'_asIdeal_under]

end NumberField.IdeleGroup

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Extension of idele classes induces extension of ideal classes.** The quotient on either
side is the trivial-modulus ray-class quotient, identified with the ordinary class group. -/
@[simp]
theorem oneEquivClassGroup_rayClassQuotient_ideleClassExtension
    (c : IdeleClassGroup (𝓞 K) K) :
    oneEquivClassGroup (rayClassQuotient (Modulus.one L) (ideleClassExtension K L c)) =
      ClassGroup.extendedHom (𝓞 K) (𝓞 L)
        (oneEquivClassGroup (rayClassQuotient (Modulus.one K) c)) := by
  induction c using QuotientGroup.induction_on with
  | H x =>
    rw [ideleClassExtension_mk, oneEquivClassGroup_rayClassQuotient_mk,
      oneEquivClassGroup_rayClassQuotient_mk, toFiniteIdele_ideleExtension]
    exact FiniteAdeleRing.toClassGroup_unitsMap_finiteAdeleExtension
      (K := K) (L := L) (IdeleGroup.toFiniteIdele (𝓞 K) K x)

/-- **Idelic criterion for principalization of ideal classes.** Extension kills every ideal
class exactly when every extended idele class lies in the trivial-modulus ray subgroup. -/
theorem extendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup :
    ClassGroup.extendedHom (𝓞 K) (𝓞 L) = 1 ↔
      ∀ c : IdeleClassGroup (𝓞 K) K,
        ideleClassExtension K L c ∈ raySubgroup (Modulus.one L) := by
  have hmem (c : IdeleClassGroup (𝓞 K) K) :
      ideleClassExtension K L c ∈ raySubgroup (Modulus.one L) ↔
        ClassGroup.extendedHom (𝓞 K) (𝓞 L)
          (oneEquivClassGroup (rayClassQuotient (Modulus.one K) c)) = 1 := by
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker,
      ← (oneEquivClassGroup (K := L)).map_eq_one_iff,
      oneEquivClassGroup_rayClassQuotient_ideleClassExtension]
  simp_rw [hmem]
  constructor
  · intro h c
    simp [h]
  · intro h
    ext a
    obtain ⟨c, rfl⟩ := (oneEquivClassGroup (K := K)).surjective.comp
      (rayClassQuotient_surjective (Modulus.one K)) a
    exact h c

end TauCeti.GlobalNumberFields
