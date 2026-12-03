/-
Copyright (c) 2026 Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiangmiao Yin
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import TauCeti.NumberTheory.Chebotarev.DegreeOneNormality
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Conductor
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Ring class fields of quadratic orders are Galois over the rationals

For a quadratic order of index `f`, both the conductor and the condition that a generator
has the form `a + f * y` with rational integer `a` are invariant under conjugation.
Hence two conjugate ideals prime to the conductor have ray classes in the ring-class
kernel simultaneously. Relative Artin reciprocity now makes residue degree one uniform
above each rational prime away from `f`. Chebotarev gives normality over the rationals.

This proves the normality assertion of Cox, *Primes of the Form x² + ny²*, Lemma 9.3,
for every conductor. The same argument applies to real quadratic orders.
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField Pointwise

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)

private theorem exists_generator_smul (hK : Module.finrank ℚ K = 2) (σ : Gal(K/ℚ))
    {J : Ideal (𝓞 K)} (h : ∃ β ∈ O.toRingOfIntegers, J = Ideal.span {β}) :
    ∃ β ∈ O.toRingOfIntegers, σ • J = Ideal.span {β} := by
  obtain ⟨β, hβ, rfl⟩ := h
  obtain ⟨a, y, rfl⟩ := (O.mem_toRingOfIntegers_iff_exists_int_add_index_mul hK β).mp hβ
  let g := MulSemiringAction.toRingHom (Gal(K/ℚ)) (𝓞 K) σ
  refine ⟨g (a + O.index * y), ?_, ?_⟩
  · exact (O.mem_toRingOfIntegers_iff_exists_int_add_index_mul hK _).mpr
      ⟨a, g y, by rw [map_add, map_mul, map_intCast, map_natCast]⟩
  · rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]

/-- A rational automorphism of a quadratic field sends conductor-coprime ideals of an order
to conductor-coprime ideals. -/
theorem smul_mem_integralIdealsPrimeTo_conductor (hK : Module.finrank ℚ K = 2)
    (σ : Gal(K/ℚ)) (I : integralIdealsPrimeTo O.conductorModulus) :
    σ • (I : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus := by
  obtain ⟨hne, hcop⟩ := O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp I.property
  have hc : σ • O.conductor = O.conductor := by
    rw [O.conductor_eq_span_index hK, Ideal.pointwise_smul_def, Ideal.map_span,
      Set.image_singleton, map_natCast]
  apply O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr
  refine ⟨?_, ?_⟩
  · intro h
    apply hne
    simpa only [inv_smul_smul, Ideal.smul_bot] using congrArg (σ⁻¹ • ·) h
  · rw [← hc, ← Ideal.smul_sup, hcop, Ideal.pointwise_smul_def, Ideal.map_top]

/-- **Conjugation preserves the ring-class kernel.** On every ideal class representative
prime to the conductor, the kernel of the map from the ray class group to the Picard group
is invariant under every rational automorphism of the quadratic base. -/
theorem idealClass_smul_mem_ker_rayClassToPic_iff (hK : Module.finrank ℚ K = 2)
    (σ : Gal(K/ℚ)) (I : integralIdealsPrimeTo O.conductorModulus) :
    idealClass O.conductorModulus
        ⟨σ • (I : Ideal (𝓞 K)), O.smul_mem_integralIdealsPrimeTo_conductor hK σ I⟩ ∈
          O.rayClassToPic.ker ↔ idealClass O.conductorModulus I ∈ O.rayClassToPic.ker := by
  simp only [MonoidHom.mem_ker, rayClassToPic_idealClass, picClass_eq_one_iff]
  exact ⟨fun h ↦ by simpa only [inv_smul_smul] using O.exists_generator_smul hK σ⁻¹ h,
    O.exists_generator_smul hK σ⟩

end TauCeti.GlobalNumberFields.NumberFieldOrder

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields Filter IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (O : NumberFieldOrder K)

private theorem mem_primeTo_of_index_notMem
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (O.index : 𝓞 ℚ) ∉ v.asIdeal)
    (q : Ideal (𝓞 K)) [q.IsPrime] [q.LiesOver v.asIdeal] :
    q ∈ integralIdealsPrimeTo O.conductorModulus := by
  have hq := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q
  have hm := ‹q.IsPrime›.isMaximal hq
  refine O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨hq, hm.out.2 _ ?_⟩
  rw [left_lt_sup]
  intro hle
  exact hv ((Ideal.mem_of_liesOver q v.asIdeal _).mpr
    (by simpa only [map_natCast] using hle O.natCast_index_mem_conductor))

private theorem degreeOne_of_liesOver_same_prime (hK : Module.finrank ℚ K = 2)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (O.index : 𝓞 ℚ) ∉ v.asIdeal)
    (P P' : Ideal (𝓞 (ringClassField O))) [P.IsPrime] [P'.IsPrime]
    [P.LiesOver v.asIdeal] [P'.LiesOver v.asIdeal] (hP : P.inertiaDeg (𝓞 ℚ) = 1) :
    P'.inertiaDeg (𝓞 ℚ) = 1 := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  let q := P.under (𝓞 K)
  let q' := P'.under (𝓞 K)
  let I : integralIdealsPrimeTo O.conductorModulus := ⟨q, mem_primeTo_of_index_notMem O v hv q⟩
  let J : integralIdealsPrimeTo O.conductorModulus := ⟨q', mem_primeTo_of_index_notMem O v hv q'⟩
  obtain ⟨hbase, hrel⟩ := mul_eq_one.mp ((Ideal.inertiaDeg_tower q P).symm.trans hP)
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal q q' Gal(K/ℚ)
  have hIJ := O.idealClass_smul_mem_ker_rayClassToPic_iff hK σ I
  have heq : (⟨σ • (I : Ideal (𝓞 K)), O.smul_mem_integralIdealsPrimeTo_conductor hK σ I⟩ :
      integralIdealsPrimeTo O.conductorModulus) = J := Subtype.ext hσ
  rw [heq] at hIJ
  simp only [MonoidHom.mem_ker, NumberFieldOrder.rayClassToPic_idealClass] at hIJ
  rw [Ideal.inertiaDeg_tower q' P', ← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal q' Gal(K/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal q Gal(K/ℚ), hbase, one_mul,
    ← orderOf_picClass_eq_inertiaDeg O J P', orderOf_eq_one_iff]
  exact hIJ.mpr (orderOf_eq_one_iff.mp ((orderOf_picClass_eq_inertiaDeg O I P).trans hrel))

/-- **Cox, Lemma 9.3 (normality).** The ring class field of every order in a quadratic
number field is Galois over the rationals, with no condition on the conductor. -/
theorem isGalois_ringClassField_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) :
    IsGalois ℚ (ringClassField O) := by
  apply NumberField.isGalois_of_eventually_degreeOne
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
  exact degreeOne_of_liesOver_same_prime O hK v
    (fun h ↦ hv ((Ideal.span_singleton_le_iff_mem _).mpr h)) P P'

end TauCeti.ClassFieldTheory
