/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import TauCeti.NumberTheory.Chebotarev.DegreeOneNormality
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Ring class fields of quadratic orders are Galois over the rationals

For a Galois number field, automorphisms preserving an order preserve the ring-class
kernel on ideals prime to its conductor. Relative Artin reciprocity then makes residue
degree one uniform above rational primes away from the index. Chebotarev gives normality
over the rationals. Every order of a quadratic number field is invariant.

## Provenance

* Xiangmiao Yin, [ring class field normality](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/ClassField.lean#L114-L122).
  The argument adapts the order and conjugation invariance in that formalization and
  detects normality here using residue degrees.

## References

* David A. Cox, *Primes of the Form x² + ny²*, §9, Lemma 9.3 (normality).
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField Pointwise

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields Filter IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (O : NumberFieldOrder K)

private theorem inertiaDeg_eq_one_of_liesOver_same_prime [IsGalois ℚ K]
    (hO : ∀ (σ : Gal(K/ℚ)) (x : K), σ x ∈ O.toSubalgebra ↔ x ∈ O.toSubalgebra)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (O.index : 𝓞 ℚ) ∉ v.asIdeal)
    (P P' : Ideal (𝓞 (ringClassField O))) [P.IsPrime] [P'.IsPrime]
    [P.LiesOver v.asIdeal] [P'.LiesOver v.asIdeal] (hP : P.inertiaDeg (𝓞 ℚ) = 1) :
    P'.inertiaDeg (𝓞 ℚ) = 1 := by
  let q := P.under (𝓞 K)
  let q' := P'.under (𝓞 K)
  let I : integralIdealsPrimeTo O.conductorModulus :=
    ⟨q, O.mem_integralIdealsPrimeTo_conductorModulus_of_liesOver v hv q⟩
  let J : integralIdealsPrimeTo O.conductorModulus :=
    ⟨q', O.mem_integralIdealsPrimeTo_conductorModulus_of_liesOver v hv q'⟩
  obtain ⟨hbase, hrel⟩ := mul_eq_one.mp ((Ideal.inertiaDeg_tower q P).symm.trans hP)
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal q q' Gal(K/ℚ)
  have hIJ := O.idealClass_smul_mem_ker_rayClassToPic_iff σ (hO σ) I
  have heq : (⟨σ • (I : Ideal (𝓞 K)),
      O.smul_mem_integralIdealsPrimeTo_conductorModulus σ (hO σ) I⟩ :
        integralIdealsPrimeTo O.conductorModulus) = J := Subtype.ext hσ
  rw [heq] at hIJ
  simp only [MonoidHom.mem_ker, NumberFieldOrder.rayClassToPic_idealClass] at hIJ
  have hbase' : q'.inertiaDeg (𝓞 ℚ) = 1 :=
    (Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal q' q Gal(K/ℚ)).trans hbase
  have hpic := hIJ.mpr ((inertiaDeg_eq_one_iff_picClass_eq_one O I P).mp hrel)
  rw [Ideal.inertiaDeg_tower q' P', hbase', one_mul]
  exact (inertiaDeg_eq_one_iff_picClass_eq_one O J P').mpr hpic

/-- The ring class field of a Galois-stable order in a Galois number field is
Galois over the rationals. -/
theorem isGalois_ringClassField_of_forall_apply_mem_iff [IsGalois ℚ K]
    (hO : ∀ (σ : Gal(K/ℚ)) (x : K), σ x ∈ O.toSubalgebra ↔ x ∈ O.toSubalgebra) :
    IsGalois ℚ (ringClassField O) := by
  apply NumberField.isGalois_of_eventually_inertiaDeg_eq_one_imp_forall
  let d : Ideal (𝓞 ℚ) := Ideal.span {(O.index : 𝓞 ℚ)}
  have hd : d ≠ ⊥ := fun h ↦
    (Nat.cast_ne_zero.mpr O.index_ne_zero) (Ideal.span_singleton_eq_bot.mp h)
  have hf : {v : HeightOneSpectrum (𝓞 ℚ) | d ≤ v.asIdeal}.Finite :=
    Ideal.finite_heightOneSpectrum_le hd
  filter_upwards [hf.compl_mem_cofinite] with v hv
  intro P hP P' hP'
  have := hP.1
  have := hP.2
  have := hP'.1
  have := hP'.2
  exact inertiaDeg_eq_one_of_liesOver_same_prime O hO v
    (fun h ↦ hv ((Ideal.span_singleton_le_iff_mem _).mpr h)) P P'

/-- **Cox, Lemma 9.3 (normality).** The ring class field of every order in a quadratic
number field is Galois over the rationals, for every conductor. -/
theorem isGalois_ringClassField_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) :
    IsGalois ℚ (ringClassField O) := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  exact isGalois_ringClassField_of_forall_apply_mem_iff O (O.apply_mem_iff_of_finrank_eq_two hK)

end TauCeti.ClassFieldTheory
