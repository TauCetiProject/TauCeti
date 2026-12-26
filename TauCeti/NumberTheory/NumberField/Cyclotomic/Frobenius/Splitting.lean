/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.FrobeniusCoset
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Inertia
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import Mathlib.RingTheory.Ideal.Int
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Splitting in a cyclotomic subfield via the Frobenius coset

Let `E` be any subfield of a rational cyclotomic field. At a rational prime `p`, the order of
a Frobenius representative modulo the image of inertia is the residue degree in `E`. The index
of the subgroup it generates in that quotient is the number of primes above `p`.

The proof identifies the cosets defined by reduction on units with their action on the residue
field at any chosen prime of `E`. In particular it works when `p` divides the cyclotomic level.
-/

public section

open scoped IsMulCommutative
open NumberField Ideal IsCyclotomicExtension.Rat

namespace IntermediateField

variable {N p : ℕ} [NeZero N] [hp : Fact p.Prime]
variable {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L]
    (E : IntermediateField ℚ L)

/-- Membership in the `i`-th Frobenius coset of the Artin map is equivalent to inducing
the `i`-th power of Frobenius at a chosen prime of the subfield. -/
theorem mem_frobeniusCoset_cyclotomicArtin_iff_forall (P : Ideal (𝓞 E)) [P.IsPrime]
    [P.LiesOver (span {(p : ℤ)})] {σ : Gal(E/ℚ)} {i : ℕ} :
    σ ∈ (E.cyclotomicArtin N).frobeniusCoset hp.out i ↔
      ∀ x : 𝓞 E, Ideal.Quotient.mk P (σ • x) = Ideal.Quotient.mk P x ^ (p ^ i) := by
  obtain ⟨Q, -, hQ, hQP⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (𝓞 L)) (by simp)
  have : Q.LiesOver P := ⟨hQP.symm⟩
  have := Ideal.LiesOver.trans (𝔓 := Q) (P := P) (p := span {(p : ℤ)})
  have h := image_unitsMap_fiber_eq_setOf_forall_quotient_mk_smul_eq_pow
    (Nat.ordProj_mul_ordCompl_eq_self N p).symm (Nat.coprime_ordCompl hp.out (NeZero.ne N)) E Q i
  rw [hQP] at h
  rw [MonoidHom.mem_frobeniusCoset_iff]
  exact Set.ext_iff.mp h σ

/-- The image of cyclotomic inertia is the inertia group at any prime above `p`. -/
theorem cyclotomicInertia_cyclotomicArtin (P : Ideal (𝓞 E)) [P.IsPrime]
    [P.LiesOver (span {(p : ℤ)})] :
    (E.cyclotomicArtin N).cyclotomicInertia p = P.inertia Gal(E/ℚ) := by
  ext σ
  have h := E.mem_frobeniusCoset_cyclotomicArtin_iff_forall
    (N := N) (p := p) (i := 0) (σ := σ) P
  simpa only [MonoidHom.mem_frobeniusCoset_iff, MonoidHom.mem_cyclotomicInertia_iff,
    pow_zero, pow_one, Ideal.Quotient.eq, Ideal.mem_inertia] using h

/-- The first Frobenius coset of the Artin map consists precisely of the arithmetic
Frobenius elements at a prime above `p`. -/
theorem mem_frobeniusCoset_cyclotomicArtin_iff (P : Ideal (𝓞 E)) [P.IsPrime]
    [P.LiesOver (span {(p : ℤ)})] {σ : Gal(E/ℚ)} :
    σ ∈ (E.cyclotomicArtin N).frobeniusCoset hp.out 1 ↔ IsArithFrobAt ℤ σ P := by
  rw [E.mem_frobeniusCoset_cyclotomicArtin_iff_forall P]
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [← P.over_def (span {(p : ℤ)}), ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton]
    simp
  simp only [pow_one, ← map_pow, Ideal.Quotient.eq, IsArithFrobAt,
    AlgHom.IsArithFrobAt, hcard]
  rfl

/-- The residue degree in the subfield equals the order of any representative of the
Frobenius coset in the quotient by cyclotomic inertia. -/
theorem inertiaDeg_eq_orderOf_frobeniusCoset (P : Ideal (𝓞 E)) [P.IsPrime]
    [P.LiesOver (span {(p : ℤ)})] {σ : Gal(E/ℚ)}
    (hσ : σ ∈ (E.cyclotomicArtin N).frobeniusCoset hp.out 1) :
    haveI := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
    P.inertiaDeg ℤ =
      orderOf (QuotientGroup.mk' ((E.cyclotomicArtin N).cyclotomicInertia p) σ) := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  have h := (E.mem_frobeniusCoset_cyclotomicArtin_iff P).mp hσ
  have h' := Ideal.orderOf_mk_inertia_eq_inertiaDeg_of_isArithFrobAt P
    ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ P).mpr h)
  rw [Ideal.inertiaDeg_ringOfIntegers_rat_eq_int,
    ← E.cyclotomicInertia_cyclotomicArtin (N := N) (p := p) P] at h'
  exact h'.symm

/-- The number of primes above `p` times the Frobenius order modulo inertia equals the
cardinality of the Galois group modulo inertia. -/
theorem ncard_primesOver_mul_orderOf_frobeniusCoset {σ : Gal(E/ℚ)}
    (hσ : σ ∈ (E.cyclotomicArtin N).frobeniusCoset hp.out 1) :
    haveI := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
    (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard *
      orderOf (QuotientGroup.mk' ((E.cyclotomicArtin N).cyclotomicInertia p) σ) =
        Nat.card (Gal(E/ℚ) ⧸ (E.cyclotomicArtin N).cyclotomicInertia p) := by
  have := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
  obtain ⟨P, -, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (span {(p : ℤ)}) (⊥ : Ideal (𝓞 E)) (by simp)
  have : P.LiesOver (span {(p : ℤ)}) := ⟨hPp.symm⟩
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (span {(p : ℤ)}) (𝓞 E) Gal(E/ℚ)
  let I := (E.cyclotomicArtin N).cyclotomicInertia p
  have hI : Nat.card I = (span {(p : ℤ)}).ramificationIdxIn (𝓞 E) := by
    rw [show I = P.inertia Gal(E/ℚ) from E.cyclotomicInertia_cyclotomicArtin P,
      Ideal.card_inertia_eq_ramificationIdx ℤ Gal(E/ℚ) P,
      ramificationIdxIn_eq_ramificationIdx _ P Gal(E/ℚ)]
  rw [← hI, I.card_eq_card_quotient_mul_card_subgroup, mul_comm (Nat.card I), ← mul_assoc] at h
  rw [← E.inertiaDeg_eq_orderOf_frobeniusCoset P hσ,
    ← inertiaDegIn_eq_inertiaDeg (span {(p : ℤ)}) P Gal(E/ℚ)]
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := I)) h

end IntermediateField
