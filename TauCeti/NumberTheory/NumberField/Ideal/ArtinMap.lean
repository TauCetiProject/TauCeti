/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Abelian.Basic
public import TauCeti.NumberTheory.NumberField.ArtinSymbol
public import TauCeti.RingTheory.DedekindDomain.Ideal.Away
import Mathlib.Algebra.Group.IsCommutative
import TauCeti.Algebra.Group.Conj
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# The ideal-theoretic Artin map away from a finite set of primes

Let `L/K` be a finite abelian extension of number fields and let `S` be a finite set of finite
places of `K` outside which `L/K` is unramified. At a prime `v ∉ S` the Artin symbol is a
conjugacy class in an abelian group, hence a single automorphism, and extending that assignment
multiplicatively over the unique factorization of fractional ideals gives the **Artin map**

`artinHomAway : idealsAway K S →* (L ≃ₐ[K] L)`

on the group `idealsAway K S` of invertible fractional ideals of multiplicity zero along `S`.

The excluded set `S` is a parameter: no relation between `S` and the ramified primes is assumed
beyond the hypothesis `hur` that every prime outside `S` is unramified. Specializing `S` to the
support of the relative discriminant, or to the support of a modulus, is a separate matter.

Commutativity of `Gal(L/K)` enters as an explicit hypothesis `hab` rather than as an instance,
because the ambient group is a Galois group of a general extension. Where the construction needs
a bundled commutative structure — for the bijection between the group and its conjugacy classes,
and for the finitely supported product over all primes — the scoped `Group` plus
`IsMulCommutative` instance supplies it.

Nothing about the kernel, the image, or a factorization through ray class groups is proved here.

The construction follows Jürgen Neukirch, *Algebraic Number Theory*, Chapter VI, §7.

## Main definitions

* `TauCeti.NumberFieldArithmetic.artinElement`: the Artin automorphism at an unramified prime.
* `TauCeti.NumberFieldArithmetic.artinElementAway`: the local Artin automorphism, extended by `1`
  on `S`.
* `TauCeti.NumberFieldArithmetic.artinHomAway`: the Artin map on `idealsAway K S`.
* `TauCeti.NumberFieldArithmetic.artinHomAwayIntegral`: its restriction to the integral ideals
  prime to `S`.

## Main results

* `TauCeti.NumberFieldArithmetic.artinHomAway_apply`: the value at an ideal is the product of the
  local Artin automorphisms with the multiplicities of the ideal as exponents.
* `TauCeti.NumberFieldArithmetic.artinHomAway_apply_prime`: the value at a prime outside `S` is
  the Frobenius there.
* `TauCeti.NumberFieldArithmetic.artinHomAway_apply_eq_pow_absNorm_of_pow_eq_one`: at a prime
  `v` outside `S` not dividing `m`, the Artin map raises the `m`-th roots of unity to the power
  `𝔑v`; over `ℚ` the exponent is the prime number in `v`
  (`TauCeti.NumberFieldArithmetic.artinHomAway_apply_eq_pow_of_pow_eq_one`).
* `TauCeti.NumberFieldArithmetic.artinHomAway_eq_of_apply_prime`: those values determine the map.
* `TauCeti.NumberFieldArithmetic.artinHomAway_mono`: enlarging `S` restricts the map.
* `TauCeti.NumberFieldArithmetic.artinHomAway_restrict`: restriction of automorphisms to an
  intermediate field carries the Artin map of `L/K` to the Artin map of `M/K`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped nonZeroDivisors NumberField IsMulCommutative

namespace TauCeti.NumberFieldArithmetic

variable {K : Type*} [Field K] [NumberField K]

section ArtinHomAway

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)

open scoped Classical in
/-- The Artin automorphism at an unramified prime of `K` in an abelian extension `L/K`.

This is the unique element of the Artin symbol, taken through the bijection
`ConjClasses.mkEquiv` between an abelian group and its conjugacy classes. -/
noncomputable def artinElement (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q) : L ≃ₐ[K] L :=
  letI := IsMulCommutative.of_comm fun σ τ ↦ (hab σ τ).eq
  ConjClasses.mkEquiv.symm (artinSymbol (L := L) 𝔭 hur)

/-- At an unramified prime, the Artin automorphism represents the Artin symbol. -/
theorem artinSymbol_eq_mk_artinElement (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    artinSymbol (L := L) 𝔭 hur = ConjClasses.mk (artinElement hab 𝔭 hur) := by
  let _ := IsMulCommutative.of_comm fun σ τ ↦ (hab σ τ).eq
  exact (ConjClasses.mkEquiv.apply_symm_apply _).symm

include hab in
/-- The Artin automorphism at an unramified prime is an arithmetic Frobenius at every prime
above it. -/
theorem isArithFrobAt_artinElement (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭] :
    IsArithFrobAt (𝓞 K) (artinElement hab 𝔭 hur) Q := by
  let _ := IsMulCommutative.of_comm fun σ τ ↦ (hab σ τ).eq
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot (NeZero.ne 𝔭) Q)
  have hconj : IsConj (artinElement hab 𝔭 hur) σ :=
    ConjClasses.mk_eq_mk_iff_isConj.mp <|
      (artinSymbol_eq_mk_artinElement hab 𝔭 hur).symm.trans
        (artinSymbol_eq_mk_of_isArithFrobAt 𝔭 hur Q σ hσ)
  exact isConj_iff_eq.mp hconj ▸ hσ

include hab in
/-- Any arithmetic Frobenius at an unramified prime equals its Artin automorphism. -/
theorem artinElement_eq_of_isArithFrobAt (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.LiesOver 𝔭] {σ : L ≃ₐ[K] L}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) : artinElement hab 𝔭 hur = σ := by
  have hQ : Q ≠ ⊤ := (Ideal.ne_top_iff_of_liesOver Q 𝔭).mpr ‹𝔭.IsMaximal›.ne_top
  obtain ⟨P, hPmax, hQP⟩ := Ideal.exists_le_maximal Q hQ
  have : P.IsPrime := hPmax.isPrime
  have hunder : P.under (𝓞 K) = 𝔭 :=
    (‹𝔭.IsMaximal›.eq_of_le (Ideal.IsPrime.under (𝓞 K) P).ne_top
      (by rw [Ideal.over_def Q 𝔭]; exact Ideal.comap_mono hQP)).symm
  have : P.LiesOver 𝔭 := ⟨hunder.symm⟩
  have hσP : IsArithFrobAt (𝓞 K) σ P := hσ.of_le hQP (hunder.trans (Ideal.over_def Q 𝔭))
  exact isArithFrobAt_eq_of_isUnramifiedAt (isArithFrobAt_artinElement hab 𝔭 hur P) hσP

open scoped Classical in
/-- The Artin automorphism at a finite place of `K`, extended by `1` inside the excluded set `S`.

At `v ∉ S` this is the unique element of the Artin symbol of `v`, taken through the bijection
`ConjClasses.mkEquiv` between an abelian group and its conjugacy classes. The commutativity
hypothesis `hab` is what makes that bijection available, so without it there is no automorphism
here to name and only the class `artinSymbol` is defined. -/
noncomputable def artinElementAway (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)
    (v : HeightOneSpectrum (𝓞 K)) : L ≃ₐ[K] L :=
  if hv : v ∈ S then 1 else artinElement hab v.asIdeal (hur v hv)

/-- Inside the excluded set the Artin automorphism is trivial by definition. -/
@[simp]
theorem artinElementAway_eq_one_of_mem {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    artinElementAway (L := L) hab S hur v = 1 :=
  dite_eq_left hv

/-- Outside the excluded set, `artinElementAway` is the ordinary Artin automorphism at the
prime. -/
theorem artinElementAway_eq_artinElement {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    artinElementAway (L := L) hab S hur v = artinElement hab v.asIdeal (hur v hv) := by
  rw [artinElementAway, dite_eq_right hv]

/-- Outside the excluded set the Artin automorphism represents the Artin symbol. -/
theorem artinSymbol_eq_mk_artinElementAway {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    artinSymbol (L := L) v.asIdeal (hur v hv) =
      ConjClasses.mk (artinElementAway hab S hur v) := by
  rw [artinElementAway, dite_eq_right hv]
  exact artinSymbol_eq_mk_artinElement hab v.asIdeal (hur v hv)

include hab in
/-- **The Artin automorphism at `v ∉ S` is an arithmetic Frobenius at every prime above `v`.**
For a general Galois extension only the conjugacy class of a Frobenius is attached to `v`; here
the class is a single element, so it is a Frobenius at each prime above `v` at once. -/
theorem isArithFrobAt_artinElementAway {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    IsArithFrobAt (𝓞 K) (artinElementAway hab S hur v) Q := by
  rw [artinElementAway, dite_eq_right hv]
  exact isArithFrobAt_artinElement hab v.asIdeal (hur v hv) Q

include hab in
/-- **The Artin automorphism at `v ∉ S` is the Frobenius there.** Any arithmetic Frobenius at any
prime above `v` equals it, which is what makes the assignment `v ↦ artinElementAway hab S hur v`
well defined without a choice of prime above `v`. -/
theorem artinElementAway_eq_of_isArithFrobAt {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    (Q : Ideal (𝓞 L)) [Q.LiesOver v.asIdeal] {σ : L ≃ₐ[K] L}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    artinElementAway hab S hur v = σ := by
  rw [artinElementAway, dite_eq_right hv]
  exact artinElement_eq_of_isArithFrobAt hab v.asIdeal (hur v hv) Q hσ

/-- **The ideal-theoretic Artin map.** The multiplicative extension of `artinElementAway` along
the unique factorization of an invertible fractional ideal, on the group of fractional ideals
with multiplicity zero at every prime of `S`. -/
noncomputable def artinHomAway : idealsAway K S →* (L ≃ₐ[K] L) :=
  letI := IsMulCommutative.of_comm fun σ τ ↦ (hab σ τ).eq
  MonoidHom.mk' (fun I ↦ ∏ᶠ v : HeightOneSpectrum (𝓞 K), artinElementAway hab S hur v ^
      FractionalIdeal.count K v ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K))
    fun I J ↦ by
      refine Eq.trans (finprod_congr fun v ↦ ?_)
        (finprod_mul_distrib (FractionalIdeal.hasFiniteMulSupport_zpow_count _ _)
          (FractionalIdeal.hasFiniteMulSupport_zpow_count _ _))
      rw [Subgroup.coe_mul, Units.val_mul,
        FractionalIdeal.count_mul K v (Units.ne_zero _) (Units.ne_zero _), zpow_add]

/-- **The Artin map is the product of the local Artin automorphisms, with the multiplicities of
the ideal as exponents.** The product is over all finite places of `K`, all but finitely many
factors being trivial. It is taken in the commutative structure that `hab` itself supplies, so
no bundled commutativity is asked of the caller. -/
theorem artinHomAway_apply (I : idealsAway K S) :
    artinHomAway (L := L) hab S hur I =
      letI := IsMulCommutative.of_comm fun σ τ ↦ (hab σ τ).eq
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), artinElementAway hab S hur v ^ FractionalIdeal.count K v
        ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) :=
  -- The defining equation of the `MonoidHom.mk'` that `artinHomAway` is built from: the `letI`
  -- above supplies the same commutative structure as the one in the definition.
  (rfl)

/-- **The value of the Artin map at a prime outside `S` is its local Artin automorphism.** -/
theorem artinHomAway_apply_eq_artinElementAway (I : idealsAway K S)
    (v : HeightOneSpectrum (𝓞 K))
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) :
    artinHomAway (L := L) hab S hur I = artinElementAway hab S hur v := by
  let _ := IsMulCommutative.of_comm fun σ τ ↦ (hab σ τ).eq
  rw [artinHomAway_apply hab S hur I, finprod_eq_single _ v, hI,
    FractionalIdeal.count_self, zpow_one]
  intro w hw
  rw [hI, FractionalIdeal.count_maximal_coprime K w (Ne.symm hw), zpow_zero]

/-- **The value of the Artin map at a prime outside `S` is the Frobenius there.** -/
theorem artinHomAway_apply_prime (I : idealsAway K S) (v : HeightOneSpectrum (𝓞 K))
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K))
    (Q : Ideal (𝓞 L)) [Q.LiesOver v.asIdeal] (σ : L ≃ₐ[K] L)
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    artinHomAway (L := L) hab S hur I = σ := by
  rw [artinHomAway_apply_eq_artinElementAway hab S hur I v hI,
    artinElementAway_eq_of_isArithFrobAt hab S hur (notMem_of_coe_eq_asIdeal I.property hI) Q hσ]

/-- **The Artin map on roots of unity.** At a prime `v` outside `S` not dividing `m`, the Artin
symbol of `L / K` raises every `m`-th root of unity in `L` to the power `𝔑v`, the absolute norm
of `v`. -/
theorem artinHomAway_apply_eq_pow_absNorm_of_pow_eq_one (I : idealsAway K S)
    (v : HeightOneSpectrum (𝓞 K))
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K))
    {m : ℕ} (hm : (m : 𝓞 K) ∉ v.asIdeal) {ζ : L} (hζ : ζ ^ m = 1) :
    artinHomAway (L := L) hab S hur I ζ = ζ ^ Ideal.absNorm v.asIdeal := by
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt K Q (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  rw [artinHomAway_apply_prime hab S hur I v hI Q σ hσ,
    hσ.apply_eq_pow_absNorm_of_pow_eq_one hζ v hm Q]

/-- **The values on the primes outside `S` determine the Artin map.** The carrier is generated by
those primes, so a homomorphism taking the Frobenius value at each of them is the Artin map. -/
theorem artinHomAway_eq_of_apply_prime (φ : idealsAway K S →* (L ≃ₐ[K] L))
    (hφ : ∀ (I : idealsAway K S) (v : HeightOneSpectrum (𝓞 K)), v ∉ S →
      ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver v.asIdeal) (σ : L ≃ₐ[K] L),
        IsArithFrobAt (𝓞 K) σ Q → φ I = σ) :
    φ = artinHomAway (L := L) hab S hur := by
  refine idealsAway_hom_ext fun I v hv hI ↦ ?_
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt K Q (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  rw [hφ I v hv hI Q ‹_› ‹_› σ hσ, artinHomAway_apply_prime hab S hur I v hI Q σ hσ]

/-- **Enlarging the excluded set restricts the Artin map.** For `S ⊆ S'` the Artin map for `S'`
is the Artin map for `S` composed with the inclusion of carriers. -/
theorem artinHomAway_mono (S' : Finset (HeightOneSpectrum (𝓞 K))) (h : S ⊆ S')
    (hur' : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S' →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    artinHomAway (L := L) hab S' hur' =
      (artinHomAway (L := L) hab S hur).comp (idealsAwayInclusion K h) := by
  refine (artinHomAway_eq_of_apply_prime hab S' hur' _ ?_).symm
  intro I v _ hI Q _ hQl σ hσ
  exact artinHomAway_apply_prime hab S hur (idealsAwayInclusion K h I) v
    (by rw [coe_idealsAwayInclusion]; exact hI) Q σ hσ

end ArtinHomAway

section Rat

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
  (hab : ∀ σ τ : L ≃ₐ[ℚ] L, Commute σ τ)
  (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
  (hur : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 ℚ) Q)

/-- **The Artin map over `ℚ` on roots of unity.** At a prime `v` of `𝓞 ℚ` outside `S` containing a
prime number `p`, the Artin symbol of `L / ℚ` raises every `m`-th root of unity in `L` to the
power `p`, provided `p ∤ m`. -/
theorem artinHomAway_apply_eq_pow_of_pow_eq_one (I : idealsAway ℚ S)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hI : ((I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      (v.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ))
    {p m : ℕ} (hp : p.Prime) (hpv : (p : 𝓞 ℚ) ∈ v.asIdeal) (hpm : ¬ p ∣ m) {ζ : L}
    (hζ : ζ ^ m = 1) : artinHomAway (L := L) hab S hur I ζ = ζ ^ p := by
  have hN := Rat.HeightOneSpectrum.absNorm_asIdeal_eq_of_natCast_mem hp hpv
  rw [artinHomAway_apply_eq_pow_absNorm_of_pow_eq_one hab S hur I v hI
    (Rat.HeightOneSpectrum.natCast_notMem_asIdeal_of_absNorm_eq m hN hpm) hζ, hN]

end Rat

section Restrict

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)

/-- **The Artin map is functorial in the top field.** Restriction of automorphisms to a normal
intermediate field `M` carries the Artin map of `L/K` to the Artin map of `M/K`, over the same
excluded set and with both the commutativity and the unramifiedness hypothesis for `M/K` derived
from the ones for `L/K`. -/
theorem artinHomAway_restrict (M : Type*) [Field M] [NumberField M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [IsGalois K M] :
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M).comp (artinHomAway (L := L) hab S hur) =
      artinHomAway (L := M) (commute_of_tower (K := K) (L := L) (M := M) hab) S
        (isUnramifiedAway_of_intermediateField M S hur) := by
  refine artinHomAway_eq_of_apply_prime (commute_of_tower (K := K) (L := L) (M := M) hab)
    S _ _ ?_
  intro I v hv hI P _ hPl τ hτ
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt K Q (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
  have : IsMulCommutative (M ≃ₐ[K] M) :=
    .of_comm fun σ τ ↦ (commute_of_tower (K := K) (L := L) hab σ τ).eq
  rw [MonoidHom.comp_apply, artinHomAway_apply_prime hab S hur I v hI Q σ hσ]
  -- Both sides represent the Artin symbol of `v` for `M/K`, which is the image of the one for
  -- `L/K` under restriction; in a commutative group a class has only one representative.
  refine ConjClasses.mk_injective ?_
  rw [← ConjClasses.map_mk (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M) σ,
    ← artinSymbol_eq_mk_of_isArithFrobAt v.asIdeal (hur v hv) Q σ hσ,
    artinSymbol_map_restrictNormalHom v.asIdeal (hur v hv),
    artinSymbol_eq_mk_of_isArithFrobAt v.asIdeal _ P τ hτ]

end Restrict

section Integral

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)

/-- **The integral Artin homomorphism.** The Artin map read on the monoid of nonzero integral
ideals divisible by no prime of `S`; this is the shape the classical statements take. -/
noncomputable def artinHomAwayIntegral : integralIdealsAway (R := 𝓞 K) S →* (L ≃ₐ[K] L) :=
  (artinHomAway (L := L) hab S hur).comp (integralIdealsAwayHom K S)

/-- **The integral Artin homomorphism is the Artin map read through the inclusion of the integral
ideals prime to `S` into `idealsAway K S`.** -/
@[simp]
theorem artinHomAwayIntegral_apply (I : integralIdealsAway (R := 𝓞 K) S) :
    artinHomAwayIntegral (L := L) hab S hur I =
      artinHomAway (L := L) hab S hur (integralIdealsAwayHom K S I) :=
  (rfl)

/-- **The value of the integral Artin homomorphism at a prime outside `S` is the Frobenius
there.** -/
theorem artinHomAwayIntegral_apply_prime (v : HeightOneSpectrum (𝓞 K))
    (hmem : v.asIdeal ∈ integralIdealsAway (R := 𝓞 K) S)
    (Q : Ideal (𝓞 L)) [Q.LiesOver v.asIdeal] (σ : L ≃ₐ[K] L)
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    artinHomAwayIntegral (L := L) hab S hur ⟨v.asIdeal, hmem⟩ = σ :=
  artinHomAway_apply_prime hab S hur _ v
    (coe_integralIdealsAwayHom S ⟨v.asIdeal, hmem⟩) Q σ hσ

end Integral

end TauCeti.NumberFieldArithmetic
