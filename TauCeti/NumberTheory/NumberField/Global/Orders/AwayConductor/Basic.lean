/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
public import TauCeti.NumberTheory.NumberField.Global.Orders.Picard
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
public import TauCeti.RingTheory.Ideal.Conductor
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.ClassGroup.CoprimeRepresentative
import TauCeti.RingTheory.FractionalIdeal.Operations
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Semilocal

/-!
# Ideals of an order away from its conductor

Let `O` be an order in a number field `K` with conductor `𝔣`. Extension `I ↦ I 𝓞 K` and
contraction `J ↦ J ∩ O` are inverse monoid isomorphisms between the nonzero ideals of `O`
coprime to `𝔣` and the nonzero ideals of `𝓞 K` coprime to `𝔣`. On the maximal-order side the
carrier is the integral prime-to monoid `integralIdealsPrimeTo` of the conductor viewed as a
modulus, `NumberFieldOrder.conductorModulus`, the same monoid the ray class group is built on.

Every nonzero ideal of `O` coprime to `𝔣` is invertible, even though `O` need not be a Dedekind
domain. These ideals therefore map injectively to the group of invertible fractional ideals of
`O`, whose classes modulo principal ideals form the Picard group `Pic O` (via `mkPic`); they are
the order-side ideals used to describe `Pic O` by ideals prime to the conductor. Here `O` is
represented by its copy `O.toRingOfIntegers` inside `𝓞 K`, and an ideal of `O` is coprime to `𝔣`
when it is coprime to the contraction
`O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)` of `𝔣` to `O`. Every
class of `Pic O` is the class of such an ideal, because that contraction is a nonzero ideal of `O`,
so it has finite quotient and lies in only finitely many maximal ideals of `O`
(`ClassGroup.exists_mk_eq_and_sup_eq_top`).

## Main definitions

* `TauCeti.GlobalNumberFields.NumberFieldOrder.conductorModulus`: the conductor of an order as a
  modulus without real places.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.integralIdealsAwayConductor`: the monoid of nonzero
  ideals of an order coprime to its conductor.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.integralIdealsAwayConductorEquiv`: extension and
  contraction between ideals of the order and of the maximal order away from the conductor.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.integralIdealsAwayConductorToInvertible`: the
  invertible fractional ideal of an ideal of the order coprime to the conductor.

## Main results

* `TauCeti.GlobalNumberFields.NumberFieldOrder.isUnit_coeIdeal_of_mem_integralIdealsAwayConductor`:
  a nonzero ideal of an order coprime to the conductor is an invertible fractional ideal.
* `NumberFieldOrder.mkPic_comp_integralIdealsAwayConductorToInvertible_surjective`:
  every class of `Pic O` is the class of a nonzero ideal of `O` coprime to the conductor.

## Provenance

Xiangmiao Yin contributed the lemmas on conjugation and primes away from the index in
[Tau Ceti #52291](https://github.com/TauCetiProject/TauCeti/pull/52291) and the conductor
coprimality lemmas used in the norm criterion in
[Tau Ceti #52641](https://github.com/TauCetiProject/TauCeti/pull/52641).

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §12, Proposition 12.10.
* G. S. Kopp and J. C. Lagarias, *Class Field Theory for Orders of Number Fields*, §2.
* D. A. Cox, *Primes of the Form x² + ny²*, §7, Proposition 7.20 (the quadratic case).
-/

public section
noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

namespace NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)

/-! ### The conductor as a modulus -/

/-- The conductor of an order as a modulus of `K`, with no real places. Its integral prime-to
monoid consists of the nonzero ideals of `𝓞 K` coprime to the conductor. -/
def conductorModulus : Modulus K :=
  Modulus.ofIdeal O.conductor O.conductor_ne_bot

@[simp]
theorem conductorModulus_finitePart : O.conductorModulus.finitePart = O.conductor :=
  Modulus.ofIdeal_finitePart O.conductor O.conductor_ne_bot

@[simp]
theorem conductorModulus_infinitePart : O.conductorModulus.infinitePart = ∅ :=
  Modulus.ofIdeal_infinitePart O.conductor O.conductor_ne_bot

/-- The conductor modulus of the maximal order is the trivial modulus. -/
@[simp]
theorem conductorModulus_maximalNumberFieldOrder :
    (maximalNumberFieldOrder K).conductorModulus = Modulus.one K :=
  Modulus.ext (by simp) (by simp)

/-- Enlarging an order makes its conductor modulus a divisor of the conductor modulus of the
smaller order. -/
theorem conductorModulus_dvd_conductorModulus {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) : O'.conductorModulus ∣ O.conductorModulus :=
  Modulus.dvd_iff.mpr ⟨Ideal.dvd_iff_le.mpr (conductor_mono h), by simp⟩

/-- An ideal of `𝓞 K` is prime to the conductor modulus exactly when it is nonzero and coprime
to the conductor. -/
theorem mem_integralIdealsPrimeTo_conductorModulus_iff {J : Ideal (𝓞 K)} :
    J ∈ integralIdealsPrimeTo O.conductorModulus ↔ J ≠ ⊥ ∧ J ⊔ O.conductor = ⊤ :=
  Modulus.mem_integralIdealsPrimeTo.trans Modulus.isCoprimeTo_iff_sup_eq_top

open scoped Pointwise in
/-- Automorphisms preserving the order send conductor-coprime ideals to conductor-coprime ideals. -/
theorem smul_mem_integralIdealsPrimeTo_conductorModulus (σ : Gal(K/ℚ))
    (hσ : ∀ x : K, σ x ∈ O.toSubalgebra ↔ x ∈ O.toSubalgebra)
    (I : integralIdealsPrimeTo O.conductorModulus) :
    σ • (I : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus := by
  obtain ⟨hne, hcop⟩ := O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp I.property
  apply O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr
  refine ⟨?_, ?_⟩
  · intro h
    apply hne
    simpa only [inv_smul_smul, Ideal.smul_bot] using congrArg (σ⁻¹ • ·) h
  · rw [← O.smul_conductor_eq σ hσ, ← Ideal.smul_sup, hcop, Ideal.pointwise_smul_def, Ideal.map_top]

/-- A prime above a rational prime away from the index of an order is coprime to its
conductor. -/
theorem mem_integralIdealsPrimeTo_conductorModulus_of_liesOver
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hv : (O.index : 𝓞 ℚ) ∉ v.asIdeal)
    (q : Ideal (𝓞 K)) [q.IsPrime] [q.LiesOver v.asIdeal] :
    q ∈ integralIdealsPrimeTo O.conductorModulus := by
  have hq := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q
  have hm := ‹q.IsPrime›.isMaximal hq
  refine O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨hq, hm.out.2 _ ?_⟩
  rw [left_lt_sup]
  intro hle
  exact hv ((Ideal.mem_of_liesOver q v.asIdeal _).mpr
    (by simpa only [map_natCast] using hle O.natCast_index_mem_conductor))

/-- An ideal containing a nonzero rational integer coprime to the index of an order is nonzero
and coprime to the conductor. -/
theorem mem_integralIdealsPrimeTo_conductorModulus_of_natCast_mem
    {m : ℕ} (hm : m ≠ 0) (hc : m.Coprime O.index) {q : Ideal (𝓞 K)} (hmq : (m : 𝓞 K) ∈ q) :
    q ∈ integralIdealsPrimeTo O.conductorModulus := by
  refine O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨?_, ?_⟩
  · intro hq
    exact Nat.cast_ne_zero.mpr hm (by simpa [hq] using hmq : (m : 𝓞 K) = 0)
  · exact eq_top_mono (sup_le_sup ((Ideal.span_singleton_le_iff_mem q).mpr hmq)
      ((Ideal.span_singleton_le_iff_mem O.conductor).mpr O.natCast_index_mem_conductor))
      ((Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc.cast)

/-- An ideal above a rational prime away from the index belongs to the conductor modulus's
integral prime-to monoid. -/
theorem mem_integralIdealsPrimeTo_conductorModulus_of_liesOver_span_natPrime
    {p : ℕ} [Fact p.Prime] (hc : ¬ p ∣ O.index)
    (q : Ideal (𝓞 K)) [q.LiesOver (Ideal.span {(p : ℤ)})] :
    q ∈ integralIdealsPrimeTo O.conductorModulus := by
  apply O.mem_integralIdealsPrimeTo_conductorModulus_of_natCast_mem (Fact.out : p.Prime).ne_zero
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hc)
  simpa using (q.mem_of_liesOver (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
    (Ideal.mem_span_singleton_self _)

/-! ### Ideals of the order coprime to the conductor -/

/-- The monoid of nonzero ideals of an order coprime to its conductor. The order is represented
by its copy `O.toRingOfIntegers` inside `𝓞 K`, and the conductor by its contraction to it. -/
def integralIdealsAwayConductor : Submonoid (Ideal O.toRingOfIntegers) where
  carrier := {I | I ≠ ⊥ ∧
    I ⊔ O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) = ⊤}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' {I J} hI hJ := ⟨mul_ne_zero hI.1 hJ.1, Ideal.isCoprime_iff_sup_eq.mp <|
    (Ideal.isCoprime_iff_sup_eq.mpr hI.2).mul_left (Ideal.isCoprime_iff_sup_eq.mpr hJ.2)⟩

@[simp]
theorem mem_integralIdealsAwayConductor_iff {I : Ideal O.toRingOfIntegers} :
    I ∈ O.integralIdealsAwayConductor ↔ I ≠ ⊥ ∧
      I ⊔ O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) = ⊤ :=
  Iff.rfl

/-- **Extension and contraction away from the conductor.** Extending ideals from an order to
`𝓞 K` is a monoid isomorphism from the nonzero ideals of the order coprime to the conductor onto
the nonzero ideals of `𝓞 K` coprime to the conductor, whose inverse is contraction. -/
def integralIdealsAwayConductorEquiv :
    O.integralIdealsAwayConductor ≃* integralIdealsPrimeTo O.conductorModulus where
  toFun I := ⟨I.val.map (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K), by
    rw [mem_integralIdealsPrimeTo_conductorModulus_iff]
    refine ⟨fun h => I.property.1 ?_,
      Ideal.map_sup_eq_top_of_coprime_comap I.property.2⟩
    exact (comap_map_of_coprime_comap (S := O.toRingOfIntegers.toSubring)
      O.conductor_le_toRingOfIntegers I.property.2).symm.trans
        ((congrArg (Ideal.comap O.toRingOfIntegers.toSubring.subtype) h).trans
          (Ideal.comap_bot_of_injective _ Subtype.val_injective))⟩
  invFun J := ⟨J.val.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K), by
    have hJ := (O.mem_integralIdealsPrimeTo_conductorModulus_iff).mp J.property
    refine ⟨fun h => hJ.1 ?_, (comap_sup_comap_eq_top_iff (S := O.toRingOfIntegers.toSubring)
      O.conductor_le_toRingOfIntegers).mpr hJ.2⟩
    exact (map_comap_of_coprime (S := O.toRingOfIntegers.toSubring)
      O.conductor_le_toRingOfIntegers hJ.2).symm.trans
        ((congrArg (Ideal.map O.toRingOfIntegers.toSubring.subtype) h).trans Ideal.map_bot)⟩
  left_inv I := Subtype.ext <|
    comap_map_of_coprime_comap (S := O.toRingOfIntegers.toSubring)
      O.conductor_le_toRingOfIntegers I.property.2
  right_inv J := Subtype.ext <|
    map_comap_of_coprime (S := O.toRingOfIntegers.toSubring)
      O.conductor_le_toRingOfIntegers ((O.mem_integralIdealsPrimeTo_conductorModulus_iff).mp
          J.property).2
  map_mul' I J := Subtype.ext (Ideal.map_mul _ _ _)

/-- The isomorphism `integralIdealsAwayConductorEquiv` extends an ideal of the order to `𝓞 K`. -/
@[simp]
theorem coe_integralIdealsAwayConductorEquiv_apply (I : O.integralIdealsAwayConductor) :
    (O.integralIdealsAwayConductorEquiv I : Ideal (𝓞 K)) =
      (I : Ideal O.toRingOfIntegers).map
        (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) :=
  (rfl)

/-- The inverse of `integralIdealsAwayConductorEquiv` contracts an ideal of `𝓞 K` to the
order. -/
@[simp]
theorem coe_integralIdealsAwayConductorEquiv_symm_apply
    (J : integralIdealsPrimeTo O.conductorModulus) :
    (O.integralIdealsAwayConductorEquiv.symm J : Ideal O.toRingOfIntegers) =
      (J : Ideal (𝓞 K)).comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) :=
  (rfl)

/-! ### Invertibility -/

variable {O}

/-- Over `ℤ`, an ideal `I` of the order coprime to the conductor `𝔣` satisfies `I + 𝔣 = O`. -/
private theorem restrictScalars_coeIdeal_sup_conductor {I : Ideal O.toRingOfIntegers}
    (hI : I ⊔ O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) = ⊤) :
    (((I.map O.toRingOfIntegersEquiv : Ideal O.toSubalgebra) :
        FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :
          Submodule O.toSubalgebra K).restrictScalars ℤ ⊔
        ((O.conductor : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars ℤ =
      (1 : Submodule O.toSubalgebra K).restrictScalars ℤ := by
  apply le_antisymm
  · refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · have h := FractionalIdeal.coeIdeal_le_one (S := O.toSubalgebra⁰) hy
      rwa [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_one] at h
    · obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hy
      exact Submodule.mem_one.mpr ⟨⟨_, O.conductor_le_order hc⟩, rfl⟩
  · intro y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hy
    obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hI)
    -- Write `a = a u + a c` with `a u ∈ I` and `a c ∈ 𝔣`.
    let a' := O.toRingOfIntegersEquiv.symm a
    have ha : algebraMap O.toSubalgebra K a = ((a' * u : O.toRingOfIntegers) : 𝓞 K) +
        ((a' : 𝓞 K) * (c : 𝓞 K) : 𝓞 K) := by
      have := congrArg (fun t : O.toRingOfIntegers => (((a' * t : O.toRingOfIntegers) :
        𝓞 K) : K)) huc
      simp only [mul_add, mul_one, Subalgebra.coe_add, Subalgebra.coe_mul] at this
      simpa [a', RingOfIntegers.coe_eq_algebraMap] using this.symm
    rw [ha]
    refine Submodule.add_mem_sup
      (mem_coeIdeal_map_toRingOfIntegersEquiv.mpr ⟨_, I.mul_mem_left a' hu, rfl⟩) ?_
    exact (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨_, O.conductor.mul_mem_left _ hc, rfl⟩

/-- **Ideals coprime to the conductor are invertible.** A nonzero ideal of an order coprime to
its conductor is an invertible fractional ideal of the order. -/
theorem isUnit_coeIdeal_of_mem_integralIdealsAwayConductor {I : Ideal O.toRingOfIntegers}
    (hI : I ∈ O.integralIdealsAwayConductor) :
    IsUnit ((I.map O.toRingOfIntegersEquiv : Ideal O.toSubalgebra) :
      FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
  set Ifr : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K :=
    ((I.map O.toRingOfIntegersEquiv : Ideal O.toSubalgebra) :
      FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)
  set M : FractionalIdeal (𝓞 K)⁰ K :=
    ((I.map (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K)
  have hM : M ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr
    ((O.mem_integralIdealsPrimeTo_conductorModulus_iff).mp
      (O.integralIdealsAwayConductorEquiv ⟨I, hI⟩).property).1
  -- Work with `ℤ`-submodules of `K`, where ideals of `O` and of `𝓞 K` can be multiplied.
  set i := (Ifr : Submodule O.toSubalgebra K).restrictScalars ℤ
  set one := (1 : Submodule O.toSubalgebra K).restrictScalars ℤ
  set b := (1 : Submodule (𝓞 K) K).restrictScalars ℤ
  set f := ((O.conductor : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars ℤ
  set j := ((M⁻¹ : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars ℤ
  have hi : i * one = i := by rw [← Submodule.restrictScalars_mul, mul_one]
  have hbf : b * f = f := by rw [← Submodule.restrictScalars_mul, one_mul]
  have hMj : (M : Submodule (𝓞 K) K).restrictScalars ℤ * j = b := by
    rw [← Submodule.restrictScalars_mul, ← FractionalIdeal.coeToSubmodule_mul, mul_inv_cancel₀ hM,
      FractionalIdeal.coeToSubmodule_one]
  -- `I + 𝔣 = O`, since `I` is coprime to the conductor and `𝔣 ⊆ O`.
  have hif : i ⊔ f = one := restrictScalars_coeIdeal_sup_conductor hI.2
  -- The `ℤ`-submodule `O + 𝔣 M⁻¹` is an inverse of `I`; it lies in `I⁻¹`, so `I * I⁻¹ = O`.
  have hinv : i * (one ⊔ f * j) = one :=
    calc i * (one ⊔ f * j) = i ⊔ (i * b) * f * j := by
          rw [Submodule.mul_sup, hi, mul_assoc i b f, hbf, mul_assoc]
      _ = i ⊔ (M : Submodule (𝓞 K) K).restrictScalars ℤ * j * f := by
          rw [Ideal.restrictScalars_coeIdeal_map_toRingOfIntegersEquiv_mul_one, mul_right_comm]
      _ = i ⊔ f := by rw [hMj, hbf]
      _ = one := hif
  exact FractionalIdeal.isUnit_of_restrictScalars_mul_eq_one (A := ℤ) hinv

variable (O)

/-- The invertible fractional ideal of an order attached to a nonzero ideal coprime to the
conductor. -/
def integralIdealsAwayConductorToInvertible :
    O.integralIdealsAwayConductor →* O.invertibleProperFractionalIdeals where
  toFun I := (isUnit_coeIdeal_of_mem_integralIdealsAwayConductor I.property).unit
  map_one' := Units.ext <| by simp [Ideal.map_top]
  map_mul' I J := Units.ext <| by simp [Ideal.map_mul, FractionalIdeal.coeIdeal_mul]

/-- The invertible fractional ideal attached to `I` is `I` itself, as a fractional ideal of the
order. -/
@[simp]
theorem coe_integralIdealsAwayConductorToInvertible_apply (I : O.integralIdealsAwayConductor) :
    (O.integralIdealsAwayConductorToInvertible I :
        FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
      (((I : Ideal O.toRingOfIntegers).map O.toRingOfIntegersEquiv : Ideal O.toSubalgebra) :
        FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :=
  (rfl)

/-- Distinct ideals coprime to the conductor give distinct invertible fractional ideals. -/
theorem integralIdealsAwayConductorToInvertible_injective :
    Function.Injective O.integralIdealsAwayConductorToInvertible := by
  intro I J h
  have h' := congrArg (fun u : O.invertibleProperFractionalIdeals =>
    (u : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)) h
  simp only [coe_integralIdealsAwayConductorToInvertible_apply] at h'
  have h'' := congrArg
    (Ideal.comap (O.toRingOfIntegersEquiv : O.toRingOfIntegers →+* O.toSubalgebra))
    (FractionalIdeal.coeIdeal_injective h')
  rwa [Ideal.comap_map_of_bijective _ O.toRingOfIntegersEquiv.bijective,
    Ideal.comap_map_of_bijective _ O.toRingOfIntegersEquiv.bijective, SetLike.coe_eq_coe] at h''

/-! ### Picard classes away from the conductor -/

/-- The contraction of the conductor to the order is a nonzero ideal. -/
private theorem comap_conductor_ne_bot :
    O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot O.conductor_ne_bot
  refine (Submodule.ne_bot_iff _).mpr ⟨⟨x, O.conductor_le_toRingOfIntegers hx⟩, hx, ?_⟩
  exact fun h => hx0 (congrArg Subtype.val h)

/-- **Every Picard class has a representative coprime to the conductor.** Every class in the
wide Picard group `Pic O` is the class of a nonzero ideal of `O` coprime to its conductor. -/
theorem mkPic_comp_integralIdealsAwayConductorToInvertible_surjective :
    Function.Surjective (O.mkPic.comp O.integralIdealsAwayConductorToInvertible) := by
  intro c
  set e := O.toRingOfIntegersEquiv
  set 𝔣 := O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)
  have h𝔣 : 𝔣.map (e : O.toRingOfIntegers →+* O.toSubalgebra) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (f := (e : O.toRingOfIntegers →+* O.toSubalgebra))
      e.injective).not.mpr O.comap_conductor_ne_bot
  have : Finite (O.toSubalgebra ⧸ 𝔣.map (e : O.toRingOfIntegers →+* O.toSubalgebra)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ h𝔣
  obtain ⟨I, hI, hc, hI𝔣⟩ := ClassGroup.exists_mk_eq_and_sup_eq_top (K := K)
    (Ideal.finite_setOfPred_isMaximal_and_le
      (𝔣.map (e : O.toRingOfIntegers →+* O.toSubalgebra))) c
  have hIe : (I.comap (e : O.toRingOfIntegers →+* O.toSubalgebra)).map
      (e : O.toRingOfIntegers →+* O.toSubalgebra) = I :=
    Ideal.map_comap_of_surjective _ e.surjective I
  have hmem : I.comap (e : O.toRingOfIntegers →+* O.toSubalgebra) ∈
      O.integralIdealsAwayConductor := by
    refine ⟨fun h => hI.ne_zero ?_, ?_⟩
    · rw [← hIe, h, Ideal.map_bot, FractionalIdeal.coeIdeal_bot]
    · have h := congrArg (Ideal.map (e.symm : O.toSubalgebra →+* O.toRingOfIntegers)) hI𝔣
      rwa [Ideal.map_sup, Ideal.map_top, Ideal.map_symm, Ideal.map_symm,
        Ideal.comap_map_of_bijective _ e.bijective] at h
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [MonoidHom.comp_apply, ← hc]
  congr 1
  exact Units.ext (by rw [coe_integralIdealsAwayConductorToInvertible_apply, hIe, IsUnit.unit_spec])

end NumberFieldOrder

end TauCeti.GlobalNumberFields
