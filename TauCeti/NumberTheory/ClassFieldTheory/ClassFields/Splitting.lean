/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.RamificationInertia.Splitting

/-!
# Splitting of primes in ray class fields

For a prime ideal away from a modulus, its residue degree in the ray class field is the order
of its ray class. Consequently the number of primes above it, multiplied by that order, is the
order of the ray class group. Complete splitting is equivalent to having a generator congruent
to one modulo the finite part and positive at the prescribed real places.

At the trivial modulus this gives the classical splitting criterion for the Hilbert class
field: a prime splits completely exactly when it is principal. In the narrow Hilbert class
field the generator must instead be totally positive. These criteria are stated for arbitrary
nonzero prime ideals.

## Main results

* `TauCeti.ClassFieldTheory.orderOf_idealClass_eq_inertiaDeg`: ray-class order is residue degree.
* `TauCeti.ClassFieldTheory.ncard_primesOver_rayClassField_mul_orderOf_idealClass`: the
  decomposition law in ray-class coordinates.
* `TauCeti.ClassFieldTheory.ncard_primesOver_rayClassField_eq_finrank_iff`: the generator
  criterion for complete splitting in a ray class field.
* `TauCeti.ClassFieldTheory.ncard_primesOver_hilbertClassField_eq_finrank_iff`: complete
  splitting in the Hilbert class field is equivalent to principality.
* `IntermediateField.ncard_primesOver_hilbertClassField_eq_finrank_of_isPrincipal`: a principal
  prime splits completely in every subfield of the Hilbert class field.
* `TauCeti.ClassFieldTheory.ncard_primesOver_narrowHilbertClassField_eq_finrank_iff`: the
  analogous criterion with a totally positive generator.
* `TauCeti.ClassFieldTheory.mem_frobeniusPrimeSet_rayClassField_iff`: a prime away from `𝔪` has
  Artin class `[σ]` in the ray class field of `𝔪` exactly when `σ` is the Artin image of its ray
  class.
* `TauCeti.ClassFieldTheory.mem_frobeniusPrimeSet_narrowHilbertClassField_iff`: a prime has
  Artin class `[σ]` in the narrow Hilbert class field exactly when `σ` is the Artin image of its
  narrow class.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §3.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors
open IsDedekindDomain (HeightOneSpectrum)

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- **The residue degree in a ray class field is the order of the ray class**: for a prime
`𝔭` away from `𝔪` and a prime `Q` of the ray class field above it, `f(Q / 𝔭)` is the order of
`[𝔭]` in the ray class group. -/
theorem orderOf_idealClass_eq_inertiaDeg (𝔪 : Modulus K) (J : integralIdealsPrimeTo 𝔪)
    (Q : Ideal (𝓞 (rayClassField 𝔪))) [Q.IsPrime] [Q.LiesOver (J : Ideal (𝓞 K))] :
    orderOf (idealClass 𝔪 J) = Q.inertiaDeg (𝓞 K) := by
  rw [← (rayClassArtinEquiv 𝔪).orderOf_eq, rayClassArtinEquiv_apply,
    orderOf_rayClassArtinMap_idealClass _ J Q]

/-- **Prime decomposition in the ray class field**: the number of primes above `𝔭`, multiplied
by the order of its ray class, is the order of the ray class group. -/
theorem ncard_primesOver_rayClassField_mul_orderOf_idealClass (𝔪 : Modulus K)
    (J : integralIdealsPrimeTo 𝔪) [(J : Ideal (𝓞 K)).IsMaximal] :
    ((J : Ideal (𝓞 K)).primesOver (𝓞 (rayClassField 𝔪))).ncard *
        orderOf (idealClass 𝔪 J) = Nat.card (RayClassGroup 𝔪) := by
  rw [← (rayClassArtinEquiv 𝔪).orderOf_eq, rayClassArtinEquiv_apply,
    ncard_primesOver_mul_orderOf_rayClassArtinMap_idealClass, finrank_rayClassField]

/-- **Complete splitting in a ray class field**: a prime away from `𝔪` has as many primes
above it as the extension degree exactly when it has an integral generator congruent to one
modulo the finite part of `𝔪` and positive at every real place in the infinite part. -/
theorem ncard_primesOver_rayClassField_eq_finrank_iff (𝔪 : Modulus K)
    (J : integralIdealsPrimeTo 𝔪) [(J : Ideal (𝓞 K)).IsMaximal] :
    ((J : Ideal (𝓞 K)).primesOver (𝓞 (rayClassField 𝔪))).ncard =
        Module.finrank K (rayClassField 𝔪) ↔
      ∃ α : 𝓞 K, α - 1 ∈ 𝔪.finitePart ∧
        (∀ w ∈ 𝔪.infinitePart,
          0 < InfinitePlace.embedding_of_isReal w.property (algebraMap (𝓞 K) K α)) ∧
        (J : Ideal (𝓞 K)) = Ideal.span {α} := by
  rw [ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
      (isAdmissibleModulus_rayClassField 𝔪),
    ← rayClassArtinEquiv_apply, MulEquiv.map_eq_one_iff,
    idealClass_eq_one_iff_exists_generator]

/-- **A prime splits completely in the Hilbert class field exactly when it is principal.**
The prime is an arbitrary nonzero prime of `𝓞 K`; no auxiliary congruence condition is needed. -/
theorem ncard_primesOver_hilbertClassField_eq_finrank_iff (K : Type) [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥) :
    (p.primesOver (𝓞 (hilbertClassField K))).ncard =
        Module.finrank K (hilbertClassField K) ↔
      ∃ α : 𝓞 K, p = Ideal.span {α} := by
  let J : integralIdealsPrimeTo (Modulus.one K) := ⟨p, by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    exact ⟨hp, by simp⟩⟩
  have : (J : Ideal (𝓞 K)).IsMaximal := (inferInstance : p.IsPrime).isMaximal hp
  simpa only [Modulus.one_finitePart, Submodule.mem_top, Modulus.one_infinitePart,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and] using
    ncard_primesOver_rayClassField_eq_finrank_iff (Modulus.one K) J

/-- **Complete splitting in the narrow Hilbert class field**: a nonzero prime splits completely
exactly when it has an integral generator positive at every real place of `K`. -/
theorem ncard_primesOver_narrowHilbertClassField_eq_finrank_iff (K : Type) [Field K]
    [NumberField K] (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥) :
    (p.primesOver (𝓞 (narrowHilbertClassField K))).ncard =
        Module.finrank K (narrowHilbertClassField K) ↔
      ∃ α : 𝓞 K, (∀ w : {w : InfinitePlace K // w.IsReal},
        0 < InfinitePlace.embedding_of_isReal w.property (algebraMap (𝓞 K) K α)) ∧
        p = Ideal.span {α} := by
  let J : integralIdealsPrimeTo (narrowModulus K) := ⟨p, by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff,
      narrowModulus_support]
    exact ⟨hp, by simp⟩⟩
  have : (J : Ideal (𝓞 K)).IsMaximal := (inferInstance : p.IsPrime).isMaximal hp
  simpa only [narrowModulus_finitePart, Submodule.mem_top, mem_narrowModulus_infinitePart,
    forall_const, true_and] using
    ncard_primesOver_rayClassField_eq_finrank_iff (narrowModulus K) J

open _root_.NumberField.Chebotarev in
/-- **The Frobenius fibres of the ray class field are the ray classes.** A prime of `𝓞 K` away from
`𝔪` has Artin class `[σ]` in the ray class field of `𝔪` exactly when `σ` is the Artin image of its
ray class. -/
theorem mem_frobeniusPrimeSet_rayClassField_iff {𝔪 : Modulus K} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∈ integralIdealsPrimeTo 𝔪) {σ : Gal(rayClassField 𝔪/K)} :
    v ∈ frobeniusPrimeSet K (rayClassField 𝔪) (ConjClasses.mk σ) ↔
      rayClassArtinEquiv 𝔪 (idealClass 𝔪 ⟨v.asIdeal, hv⟩) = σ := by
  let J : integralIdealsPrimeTo 𝔪 := ⟨v.asIdeal, hv⟩
  obtain ⟨Q, hQ, hQv⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 (rayClassField 𝔪))))
  refine mem_frobeniusPrimeSet_mk_iff_eq_of_isArithFrobAt (fun Q' _ _ ↦
    (isAdmissibleModulus_rayClassField 𝔪).isUnramifiedAt_of_integralIdealsPrimeTo J Q') Q ?_
  rw [rayClassArtinEquiv_apply]
  exact isArithFrobAt_rayClassArtinMap_idealClass _ J Q

open _root_.NumberField.Chebotarev in
/-- **The Frobenius fibres of the narrow Hilbert class field are the narrow classes.** A prime `v`
of `𝓞 K` has Artin class `[σ]` in the narrow Hilbert class field exactly when `σ` is the Artin
image of the narrow class of `v`. Every prime is unramified there, so every prime lies in exactly
one fibre. -/
theorem mem_frobeniusPrimeSet_narrowHilbertClassField_iff {v : HeightOneSpectrum (𝓞 K)}
    {σ : Gal(narrowHilbertClassField K/K)} :
    v ∈ frobeniusPrimeSet K (narrowHilbertClassField K) (ConjClasses.mk σ) ↔
      narrowHilbertClassArtinEquiv K
        (NarrowClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) = σ := by
  have hur : ∀ (Q : Ideal (𝓞 (narrowHilbertClassField K))) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q := fun Q _ _ ↦
    isUnramifiedAt_narrowHilbertClassField K
      ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  let Q : v.asIdeal.primesOver (𝓞 (narrowHilbertClassField K)) := Classical.choice inferInstance
  have : Q.val.IsPrime := Q.property.1
  have : Q.val.LiesOver v.asIdeal := Q.property.2
  exact mem_frobeniusPrimeSet_mk_iff_eq_of_isArithFrobAt hur Q.val
    (isArithFrobAt_narrowHilbertClassArtinEquiv_mk0 _ Q.val)

end TauCeti.ClassFieldTheory

namespace IntermediateField

open TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- **Principal primes split completely in every subfield of the Hilbert class field.** A nonzero
principal prime of `𝓞 K` has `[E : K]` primes above it in every intermediate field `E` of the
Hilbert class field: it splits completely in the Hilbert class field, and complete splitting
descends to `E`. -/
theorem ncard_primesOver_hilbertClassField_eq_finrank_of_isPrincipal
    (E : IntermediateField K (hilbertClassField K)) (p : Ideal (𝓞 K)) [p.IsPrime] (hp : p ≠ ⊥)
    (hpr : p.IsPrincipal) : (p.primesOver (𝓞 E)).ncard = Module.finrank K E := by
  have hsplit := (ncard_primesOver_hilbertClassField_eq_finrank_iff K p hp).mpr hpr.principal
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 (hilbertClassField K)) (hilbertClassField K)]
    at hsplit
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E]
  exact Ideal.ncard_primesOver_eq_finrank_tower_bot (T := 𝓞 (hilbertClassField K)) p hsplit

end IntermediateField
