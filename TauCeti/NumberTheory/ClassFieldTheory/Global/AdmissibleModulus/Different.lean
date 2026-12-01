/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
public import TauCeti.NumberTheory.LocalField.Discriminant.Normalized
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Discriminant
import TauCeti.NumberTheory.Padics.PadicVal.Nat

/-!
# The normalized different of an abelian number field extension

At each finite place, the different exponent divided by the ramification index is the mean
of the global character conductor exponents. In particular it is bounded by the exponent of
any admissible modulus. Over `ℚ` this also gives a logarithmic depth bound in terms of just
one conductor factor, at primes not dividing the complementary factor.

This uses the conductor–discriminant formula as in Neukirch,
*Algebraic Number Theory*, Chapter VII, §11.
-/

public section

open IsDedekindDomain NumberField IntermediateField TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

namespace TauCeti.ClassFieldTheory

section NumberFields

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L]

/-- An abelian extension `L/K` has exactly `[L : K]` complex characters. -/
theorem card_monoidHom_gal_units_complex :
    Nat.card (Gal(L/K) →* ℂˣ) = Module.finrank K L := by
  have : NeZero (Monoid.exponent Gal(L/K)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  open scoped IsMulCommutative in
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ, IsGalois.card_aut_eq_finrank]

/-- The normalized different at `w` is the mean of the conductor exponents at `v` of the
subextensions cut out by the complex characters of `Gal(L/K)`. -/
theorem localRootDiscrExp_adicCompletion_eq_mean (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    localRootDiscrExp (v.adicCompletion K) (w.adicCompletion L) =
      (∑ᶠ χ : Gal(L/K) →* ℂˣ, ((abelianConductor K (fixedField χ.ker)).exponent v : ℚ)) /
        Module.finrank K L := by
  have : NeZero (Monoid.exponent Gal(L/K)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let D := MulAction.stabilizer Gal(L/K) w.asIdeal
  have hdeg : Module.finrank K L =
      D.index * Module.finrank (v.adicCompletion K) (w.adicCompletion L) := by
    rw [← IsGalois.card_aut_eq_finrank, ← D.index_mul_card,
      HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w]
  have hindex : (D.index : ℚ) ≠ 0 := by exact_mod_cast D.index_ne_zero_of_finite
  rw [← Nat.cast_finsum, ← multiplicity_relDiscr_eq_finsum_exponent_abelianConductor ℂ v,
    HeightOneSpectrum.multiplicity_relDiscr_eq_index_mul_discriminantExponent v w,
    localRootDiscrExp_def, hdeg]
  push_cast
  exact (mul_div_mul_left _ _ hindex).symm

/-- The normalized different at a place above `v` is bounded by the exponent of `v` in any
admissible modulus. -/
theorem IsAdmissibleModulus.localRootDiscrExp_le_exponent {𝔪 : Modulus K}
    (h : IsAdmissibleModulus K L 𝔪) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    localRootDiscrExp (v.adicCompletion K) (w.adicCompletion L) ≤ (𝔪.exponent v : ℚ) := by
  have := Fintype.ofFinite (Gal(L/K) →* ℂˣ)
  rw [localRootDiscrExp_adicCompletion_eq_mean v w, finsum_eq_sum_of_fintype,
    div_le_iff₀ (by exact_mod_cast Module.finrank_pos (R := K) (M := L)),
    ← card_monoidHom_gal_units_complex, Nat.card_eq_fintype_card]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) fun (χ : Gal(L/K) →* ℂˣ) _ ↦
      (Nat.cast_le (α := ℚ)).2 <| Modulus.exponent_mono
        (Modulus.dvd_trans (abelianConductor_dvd_abelianConductor L)
          ((isAdmissibleModulus_iff_abelianConductor_dvd 𝔪).1 h)) v

end NumberFields

/-- If the finite conductor of an abelian extension of `ℚ` has norm `S * Q`, then at any
prime not dividing `Q`, the normalized different is at most `log₂ S`. -/
theorem localRootDiscrExp_le_logb_of_conductor_factorization
    {E : Type} [Field E] [NumberField E] [IsAbelianGalois ℚ E] {S Q : ℕ}
    (hcond : Ideal.absNorm (abelianConductor ℚ E).finitePart = S * Q)
    (w : HeightOneSpectrum (𝓞 E)) (hQ : ¬ Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal ∣ Q) :
    (localRootDiscrExp ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion E) : ℝ) ≤
      Real.logb 2 S := by
  let v := w.under (𝓞 ℚ)
  let p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have hSQ : S * Q ≠ 0 := hcond ▸ NeZero.ne _
  have hQ₀ : Q ≠ 0 := fun h ↦ hSQ (by simp [h])
  have hS : S ≠ 0 := fun h ↦ hSQ (by simp [h])
  have hlog : (S.factorization p : ℝ) ≤ Real.logb 2 S := by
    rw [Nat.factorization_def S hp, ← Nat.padicValNat_def, ← Real.log_div_log]
    exact TauCeti.padicValNat_le_log_div_log_two p S
  have h := (isAdmissibleModulus_abelianConductor ℚ E).localRootDiscrExp_le_exponent v w
  rw [Modulus.exponent_eq_factorization_absNorm, hcond, Nat.factorization_mul hS hQ₀,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hQ, add_zero] at h
  exact le_trans (by exact_mod_cast h) hlog

end TauCeti.ClassFieldTheory
