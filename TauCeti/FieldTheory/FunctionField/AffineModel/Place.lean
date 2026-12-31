/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.Valuation.Integral
public import TauCeti.FieldTheory.FunctionField.Place.Adic

/-!
# Affine models: a place finite on a Dedekind subring is one of its height one primes

An *affine model* of `F / k` is a Dedekind `k`-subalgebra `R` of `F` whose fraction field is `F`;
the standard example is the integral closure `R_x` of `k[x]` in `F` for a transcendental `x`. This
file proves the forward direction of the places ↔ height one primes correspondence: a place of
`F / k` whose valuation ring contains `R` is the adic place of a *unique* height one prime `𝔭` of
`R`, in the strong sense that the valuation of the place *equals* — not merely is equivalent to —
the normalized `𝔭`-adic valuation. The prime in question is the centre `{r : R | ord_P r > 0}` of
the place on `R`, so the valuation ring of the place is the localization of `R` there. The converse
— that every height one prime of `R` arises this way, which upgrades this injection into a
bijection — is not proved here; it is proved in
`TauCeti/FieldTheory/FunctionField/AffineModel/Prime.lean`, using the place of a prime from
`TauCeti/FieldTheory/FunctionField/Place/Adic.lean`.

This is the "places → height one primes" half of the affine-model dictionary that reduces divisor
theory on the finite chart of a model to Mathlib's factorization calculus for fractional ideals.
Which places are finite on `R_x` is settled by the two order-of-`x` criteria below: `k[x]` lies in
the valuation ring of `P` exactly when `x` has no pole at `P`, and the valuation ring, being
integrally closed, then swallows everything integral over `k[x]`.

## Main results

* `TauCeti.Place.mem_integers_of_isIntegral_adjoin`: everything integral over `k[x]` lies in `𝒪_P`
  as soon as `x ∈ 𝒪_P`.
* `TauCeti.Place.center`: the height one prime of an affine model below a place finite on it,
  with `TauCeti.Place.valuation_center` identifying the adic valuation of that prime with the
  valuation of the place, `TauCeti.Place.center_integers_asIdeal` identifying the centre on `𝒪_P`
  with the maximal ideal of `𝒪_P`, `TauCeti.Place.center_injective` showing that a place finite on a
  model is determined by its centre, and `TauCeti.Place.comap_center_asIdeal` showing that the
  centre on a larger model contracts to the centre on a smaller one.
* `TauCeti.Place.forall_algebraMap_mem_integers_iff_of_isLocalization_atPrime`: the places finite
  on the localization of a one-dimensional model `A` at a maximal ideal `𝔪` are those finite on `A`
  with centre `𝔪`.
* `TauCeti.Place.ordFrac_integers`: Mathlib's order of vanishing `Ring.ordFrac` along `𝒪_P` is the
  inverse of the valuation of the place.
* `TauCeti.Place.existsUnique_valuation_eq`: the uniqueness statement,
  `TauCeti.Place.valuationSubringAtPrime_eq_integers`, and
  `TauCeti.Place.isLocalization_integers_center`: the valuation ring of the place is the
  localization of the model at the centre (for the `R`-algebra `TauCeti.Place.integersAlgebra`).
* `TauCeti.Place.ord_algebraMap_eq_multiplicity_center`: the coefficient formula
  `ord_P r = mult_(centre) (r)`, which reads an order at the place off the factorization of an
  ideal of the model.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections I.1 and III.2.
-/

public section

open IsDedekindDomain

namespace TauCeti

namespace Place

universe u v w

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] (P : Place k F)

section Integers

/-- Every element of `F` integral over `k[x]` lies in the valuation ring of `P`, as soon as `x`
has no pole at `P`. This is what makes the integral closure of `k[x]` in `F` — the affine model
attached to `x` — an object of the finite chart of `P`. -/
theorem mem_integers_of_isIntegral_adjoin {x : F} (hx : x ∈ P.integers) {y : F}
    (hy : IsIntegral (Algebra.adjoin k ({x} : Set F)) y) : y ∈ P.integers :=
  P.mem_integers_of_isIntegral
    (fun r ↦ P.adjoin_le_integers_iff.mpr hx r.val r.property) hy

end Integers

section AffineModel

variable {R : Type w} [CommRing R] [Algebra R F] [IsFractionRing R F]

section Center

variable (hR : ∀ r : R, algebraMap R F r ∈ P.integers)

include hR

/-- The **centre** on `R` of a place `P` finite on `R`: the nonzero prime ideal consisting of
the elements with a zero at `P`, bundled as a `HeightOneSpectrum R`. For a Dedekind affine model,
this is a height one prime. -/
def center : HeightOneSpectrum R :=
  P.valuation.heightOneSpectrum R fun r ↦ P.mem_integers_iff.mp (hR r)

/-- The centre of `P` on `R` consists of the elements of `R` at which the valuation of `P` is
`< 1`. -/
@[simp]
theorem mem_center_asIdeal {r : R} :
    r ∈ (P.center hR).asIdeal ↔ P.valuation (algebraMap R F r) < 1 := by
  rw [center, Valuation.asIdeal_heightOneSpectrum, Valuation.mem_centerIdeal]

/-- The additive form of `TauCeti.Place.mem_center_asIdeal`: the centre of `P` on `R` consists of
the elements of `R` with a zero at `P`. The hypothesis `r ≠ 0` guards the junk value
`ord_P 0 = 0`. -/
theorem mem_center_asIdeal_iff_ord_pos {r : R} (hr : r ≠ 0) :
    r ∈ (P.center hR).asIdeal ↔ 0 < P.ord (algebraMap R F r) := by
  have hr' : algebraMap R F r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr
  rw [mem_center_asIdeal, P.valuation_eq_exp_neg_ord hr', ← WithZero.exp_zero (M := ℤ),
    WithZero.exp_lt_exp]
  omega

/-- **The centre is compatible with enlarging the model**: if the model `R` sits inside a second
model `B` with the same fraction field `F`, the centre of `P` on `B` contracts to the centre of
`P` on `R`. -/
theorem comap_center_asIdeal {B : Type*} [CommRing B] [Algebra B F] [IsFractionRing B F]
    [Algebra R B] [IsScalarTower R B F] (hB : ∀ b : B, algebraMap B F b ∈ P.integers) :
    (P.center hB).asIdeal.comap (algebraMap R B) = (P.center hR).asIdeal := by
  ext r
  rw [Ideal.mem_comap, mem_center_asIdeal, mem_center_asIdeal, IsScalarTower.algebraMap_apply R B F]

section Dedekind

variable [IsDedekindDomain R]

/-- **The valuation of a place finite on an affine model is the adic valuation of its centre.**
This is the exact, not merely up-to-equivalence, form of the correspondence between places and
height one primes. -/
@[simp]
theorem valuation_center : (P.center hR).valuation F = P.valuation :=
  Valuation.valuation_heightOneSpectrum P.valuation_surjective _

/-- **The coefficient formula at a place finite on an affine model**: the order at `P` of a
nonzero element of the model is the multiplicity of the centre of `P` in the ideal it generates.
This is what turns a divisor supported on the finite chart of a model into a factorization of
ideals. The hypothesis `r ≠ 0` guards the junk values `ord_P 0 = 0` and `mult_𝔭 ⊥ = 1`. -/
theorem ord_algebraMap_eq_multiplicity_center {r : R} (hr : r ≠ 0) :
    P.ord (algebraMap R F r) = multiplicity (P.center hR).asIdeal (Ideal.span {r}) := by
  have hr' : algebraMap R F r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr
  rw [P.ord_eq_iff_valuation_eq_exp_neg hr', ← P.valuation_center hR,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hr]

/-- A height one prime whose adic valuation is that of `P` is the centre of `P`. -/
theorem eq_center {𝔭 : HeightOneSpectrum R} (h : 𝔭.valuation F = P.valuation) :
    𝔭 = P.center hR :=
  Valuation.eq_heightOneSpectrum P.valuation_surjective _ h

/-- **A place of `F / k` whose valuation ring contains an affine model `R` is the adic place of a
unique height one prime of `R`** (Stichtenoth, Section III.2). -/
theorem existsUnique_valuation_eq :
    ∃! 𝔭 : HeightOneSpectrum R, 𝔭.valuation F = P.valuation :=
  Valuation.existsUnique_heightOneSpectrum_valuation_eq R P.valuation_surjective
    fun r ↦ P.mem_integers_iff.mp (hR r)

/-- The valuation ring of a place finite on an affine model is the localization of the model at
the centre of the place. -/
theorem valuationSubringAtPrime_eq_integers :
    HeightOneSpectrum.valuationSubringAtPrime F (P.center hR) = P.integers := by
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring, P.valuation_center hR]
  exact SetLike.ext fun _ ↦ P.mem_integers_iff.symm

/-- The valuation ring of a place finite on a Dedekind affine model `R` is the localization of `R`
at the centre of `P`. -/
theorem isLocalization_integers_center [Algebra R P.integers] [IsScalarTower R P.integers F] :
    IsLocalization.AtPrime P.integers (P.center hR).asIdeal :=
  (P.center hR).isLocalization_of_eq_valuationSubring (by rw [integers_def, P.valuation_center hR])

/-- Distinct places finite on an affine model have distinct centres: a place is recovered from its
centre. -/
theorem center_injective {Q : Place k F} (hQ : ∀ r : R, algebraMap R F r ∈ Q.integers)
    (h : P.center hR = Q.center hQ) : P = Q :=
  Place.ext (by rw [← P.valuation_center hR, ← Q.valuation_center hQ, h])

end Dedekind

end Center

/-- **The places finite on the local ring of a closed point.** Let `A` be a domain of dimension at
most one with fraction field `F`, `𝔪` a maximal ideal and `D` the localization of `A` at `𝔪`. A
place `P` of `F / k` is finite on `D` exactly when it is finite on `A` and every element of `𝔪`
vanishes at `P`, that is, when `P` is centred at `𝔪`. -/
theorem forall_algebraMap_mem_integers_iff_of_isLocalization_atPrime {A : Type*} [CommRing A]
    [Algebra A F] [IsFractionRing A F] [Ring.KrullDimLE 1 A] (𝔪 : Ideal A) [𝔪.IsMaximal]
    (D : Type*) [CommRing D] [Algebra A D] [IsLocalization.AtPrime D 𝔪] [Algebra D F]
    [IsScalarTower A D F] :
    (∀ d : D, algebraMap D F d ∈ P.integers) ↔
      ∀ a : A, P.valuation (algebraMap A F a) ≤ 1 ∧
        (a ∈ 𝔪 → P.valuation (algebraMap A F a) < 1) := by
  have : IsDomain A := .of_faithfulSMul A F
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hA (a : A) : algebraMap A F a ∈ P.integers :=
      IsScalarTower.algebraMap_apply A D F a ▸ h _
    have : IsFractionRing D F := .isFractionRing_of_isDomain_of_isLocalization 𝔪.primeCompl D F
    have : IsLocalRing D := IsLocalization.AtPrime.isLocalRing D 𝔪
    -- the centre on `A` is a nonzero prime contained in `𝔪`, hence equal to it
    have hle : (P.center hA).asIdeal ≤ 𝔪 := by
      rw [← P.comap_center_asIdeal hA h, ← IsLocalization.AtPrime.under_maximalIdeal D 𝔪]
      exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal (P.center h).isPrime.ne_top)
    have heq := ((P.center hA).isPrime.isMaximal_of_ne_bot (P.center hA).ne_bot).eq_of_le
      Ideal.IsPrime.ne_top' hle
    exact fun a ↦ ⟨P.mem_integers_iff.mp (hA a), fun ha ↦
      (P.mem_center_asIdeal hA).mp (heq.symm ▸ ha)⟩
  · have hA (a : A) : algebraMap A F a ∈ P.integers := P.mem_integers_iff.mpr (h a).1
    have heq : 𝔪 = (P.center hA).asIdeal := (inferInstance : 𝔪.IsMaximal).eq_of_le
      (P.center hA).isPrime.ne_top fun a ha ↦ (P.mem_center_asIdeal hA).mpr ((h a).2 ha)
    have hc : P.integers.IsCenteredAt 𝔪 :=
      ⟨hA, fun a ↦ by
        rw [heq, P.mem_center_asIdeal hA,
          ← P.mem_maximalIdeal_iff_valuation_lt_one (f := ⟨_, hA a⟩),
          ← ValuationSubring.coe_mem_nonunits_iff]⟩
    exact (hc.map_of_isLocalization (S := D) 𝔪.primeCompl disjoint_compl_left).algebraMap_mem

/-- The centre of `P` on its own valuation ring `𝒪_P` is the maximal ideal of `𝒪_P`. -/
@[simp]
theorem center_integers_asIdeal (hC : ∀ c : P.integers, algebraMap P.integers F c ∈ P.integers) :
    (P.center hC).asIdeal = IsLocalRing.maximalIdeal P.integers := by
  ext x
  rw [mem_center_asIdeal, ValuationSubring.algebraMap_apply, mem_maximalIdeal_iff_valuation_lt_one]

/-- The order of vanishing along the valuation ring of a place, Mathlib's `Ring.ordFrac`, is the
inverse of the valuation of the place. -/
theorem ordFrac_integers (x : F) : Ring.ordFrac P.integers x = (P.valuation x)⁻¹ := by
  have hR : ∀ r : P.integers, algebraMap P.integers F r ∈ P.integers := fun r ↦ r.property
  have h : IsDiscreteValuationRing.maximalIdeal P.integers = P.center hR :=
    HeightOneSpectrum.ext (P.center_integers_asIdeal hR).symm
  rw [Ring.ordFrac_eq_valuation_inv, h, valuation_center]

variable [IsDedekindDomain R]

/-- A place at which `x` has no pole is the adic place of a unique height one prime of any affine
model integral over `k[x]`: the finite chart of `x` is covered by the height one primes of the
model. -/
theorem existsUnique_valuation_eq_of_isIntegral_adjoin {x : F} (hx : x ∈ P.integers)
    (hint : ∀ r : R, IsIntegral (Algebra.adjoin k ({x} : Set F)) (algebraMap R F r)) :
    ∃! 𝔭 : HeightOneSpectrum R, 𝔭.valuation F = P.valuation :=
  P.existsUnique_valuation_eq fun r ↦ P.mem_integers_of_isIntegral_adjoin hx (hint r)

end AffineModel

end Place

end TauCeti
