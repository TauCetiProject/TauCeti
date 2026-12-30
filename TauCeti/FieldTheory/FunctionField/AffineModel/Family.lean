/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Length.LocalMultiplicity
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Ideal.MinimalPrime.Regular
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.Algebra.Regular.SMul
import TauCeti.FieldTheory.FunctionField.AffineModel.OrderOfVanishing
import TauCeti.FieldTheory.FunctionField.Divisor.Center
import TauCeti.FieldTheory.FunctionField.Place.OfLaurentSeries
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.FieldTheory.RatFunc.Basic
import TauCeti.RingTheory.Intersection.Proper
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Parameter
import TauCeti.RingTheory.LaurentSeries.RatFunc
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Conservation of number in a one-parameter family of affine schemes

Let `k` be an algebraically closed field, `A` a `k`-algebra of finite type, `I` an ideal of `A` and
`t ∈ A` a parameter. The scheme `V(I)` is a family over the affine line with coordinate `t`, whose
fibre over `ε ∈ k` is cut out by `I + (t - ε)`. This file counts the isolated points of the fibres,
each with its multiplicity `Ideal.localMultiplicity`, and describes how the count depends on `ε`.

The components of `V(I)` that matter are the *horizontal* ones
(`TauCeti.IsHorizontalComponent`): the curves on which `t` is not constant. Such a component `V(q)`
has a function field `K_q`, on which `t` has `[K_q : k(t)]` zeros and as many poles, and it
contributes `μ_q · [K_q : k(t)]` to the *horizontal degree* `TauCeti.horizontalDegree k I t`, where
`μ_q` is the multiplicity of `V(I)` along `V(q)`. The horizontal degree is the number of points of
the general fibre. A special fibre can have fewer isolated points for two reasons, both of which
produce a place of some `K_q` over `t = ε` that is not centred at an isolated point of the fibre
(`TauCeti.IsLostZero`): the place is at infinity, that is, not finite on `A`, or its centre lies on
a further component of `V(I)` and is not isolated in the fibre.

If `t - ε` is a nonzerodivisor on the local rings of `V(I)` at the isolated points of the fibre
(`TauCeti.IsRegularAtIsolatedPoints`), the length of the fibre at such a point is the sum of the
orders of `t - ε` at the places centred there. This holds when `A` is regular and `I` is generated
by fewer than `dim A` elements (`TauCeti.isRegularAtIsolatedPoints_span_range`). The degree of the
divisor of zeros of `t - ε` on `K_q` then gives an exact formula for the number of lost points.

## Main definitions

* `TauCeti.IsHorizontalComponent k I t q`: `V(q)` is a component of `V(I)` of dimension at most one
  on which `t` is transcendental over `k`.
* `TauCeti.horizontalDegree k I t`: the sum of `μ_q · [K_q : k(t)]` over these components.
* `TauCeti.isolatedFiberLength k I t ε`: the number of isolated closed points of the fibre over
  `ε`, counted with multiplicity.
* `TauCeti.IsRegularAtIsolatedPoints I t ε`: `t - ε` is a nonzerodivisor on `V(I)` at the isolated
  points of the fibre over `ε`.
* `TauCeti.IsLostZero I t ε q P`: the place `P` of `K_q` is a zero of `t - ε` that is not centred at
  an isolated point of the fibre.

## Main results

* `TauCeti.isolatedFiberLength_add_finsum`: **conservation of number**, the isolated points of a
  fibre and the lost zeros together make up the horizontal degree.
* `TauCeti.isolatedFiberLength_le_horizontalDegree`,
  `TauCeti.isolatedFiberLength_eq_horizontalDegree_iff`: a fibre has at most as many isolated points
  as the horizontal degree, with equality exactly when there are no lost zeros.
* `TauCeti.finite_setOf_isolatedFiberLength_ne`: equality holds for all but finitely many `ε`.
* `TauCeti.exists_isLostZero_of_ratFunc`: a rational section of the family along which some unit of
  `A` acquires a zero or a pole over `t = 0` produces a lost zero over `0`.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Theorem C.5, Corollary C.6 and Proposition C.9.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd edition, Theorem 1.4.11.
-/

public section

open IntermediateField

namespace TauCeti

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

variable (k) in
/-- The prime `q` defines a **horizontal component** of `V(I)` for the parameter `t`: it is a
minimal prime of `I`, the variety `V(q)` has dimension at most one, and `t` is transcendental over
`k` on it. So `V(q)` is a curve on which `t` is not constant. -/
structure IsHorizontalComponent (I : Ideal A) (t : A) (q : PrimeSpectrum A) : Prop where
  /-- `V(q)` is an irreducible component of `V(I)`. -/
  mem_minimalPrimes : q.asIdeal ∈ I.minimalPrimes
  /-- `V(q)` has dimension at most one. -/
  ringKrullDim_le_one : ringKrullDim (A ⧸ q.asIdeal) ≤ 1
  /-- `t` is transcendental over `k` on `V(q)`. -/
  transcendental : Transcendental k (Ideal.Quotient.mk q.asIdeal t)

variable (k) in
/-- The **horizontal degree** of the family `V(I)` over the affine line with coordinate `t`: the
sum, over the horizontal components `V(q)`, of the multiplicity of `V(I)` along `V(q)` times the
degree `[K_q : k(t)]` of the function field of `V(q)` over `k(t)`. -/
noncomputable def horizontalDegree (I : Ideal A) (t : A) : ℕ :=
  ∑ᶠ (q : PrimeSpectrum A) (_ : IsHorizontalComponent k I t q),
    (I.localMultiplicity q).toNat *
      Module.finrank k⟮algebraMap A (FractionRing (A ⧸ q.asIdeal)) t⟯
        (FractionRing (A ⧸ q.asIdeal))

theorem horizontalDegree_def (I : Ideal A) (t : A) :
    horizontalDegree k I t = ∑ᶠ (q : PrimeSpectrum A) (_ : IsHorizontalComponent k I t q),
      (I.localMultiplicity q).toNat *
        Module.finrank k⟮algebraMap A (FractionRing (A ⧸ q.asIdeal)) t⟯
          (FractionRing (A ⧸ q.asIdeal)) :=
  (rfl)

variable (k) in
/-- The **isolated length of the fibre** of `V(I)` over `t = ε`: the sum of the multiplicities of
the fibre at its isolated closed points, which are the maximal ideals of `A` minimal over
`I + (t - ε)`. -/
noncomputable def isolatedFiberLength (I : Ideal A) (t : A) (ε : k) : ℕ :=
  ∑ᶠ (p : PrimeSpectrum A) (_ : p.asIdeal.IsMaximal ∧
      p.asIdeal ∈ (I ⊔ Ideal.span {t - algebraMap k A ε}).minimalPrimes),
    ((I ⊔ Ideal.span {t - algebraMap k A ε}).localMultiplicity p).toNat

/-- The function `t - ε` is **regular at the isolated points** of its zero fibre on `V(I)` if it is
a nonzerodivisor on the local ring `A_p ⧸ I A_p` of `V(I)` at every isolated closed point `p` of the
fibre. -/
def IsRegularAtIsolatedPoints (I : Ideal A) (t : A) (ε : k) : Prop :=
  ∀ p : PrimeSpectrum A, p.asIdeal.IsMaximal →
    p.asIdeal ∈ (I ⊔ Ideal.span {t - algebraMap k A ε}).minimalPrimes →
    IsSMulRegular (Localization.AtPrime p.asIdeal ⧸
        I.map (algebraMap A (Localization.AtPrime p.asIdeal)))
      (algebraMap A (Localization.AtPrime p.asIdeal) (t - algebraMap k A ε))

/-- Unfolding of `TauCeti.IsRegularAtIsolatedPoints`. -/
theorem isRegularAtIsolatedPoints_iff {I : Ideal A} {t : A} {ε : k} :
    IsRegularAtIsolatedPoints I t ε ↔ ∀ p : PrimeSpectrum A, p.asIdeal.IsMaximal →
      p.asIdeal ∈ (I ⊔ Ideal.span {t - algebraMap k A ε}).minimalPrimes →
      IsSMulRegular (Localization.AtPrime p.asIdeal ⧸
          I.map (algebraMap A (Localization.AtPrime p.asIdeal)))
        (algebraMap A (Localization.AtPrime p.asIdeal) (t - algebraMap k A ε)) :=
  Iff.rfl

/-- A **lost zero** of `t - ε` on the component `V(q)`: a place of the function field of `V(q)` at
which `t - ε` vanishes and which is not centred at an isolated closed point of the fibre of `V(I)`
over `ε`. -/
structure IsLostZero (I : Ideal A) (t : A) (ε : k) (q : PrimeSpectrum A)
    (P : Place k (FractionRing (A ⧸ q.asIdeal))) : Prop where
  /-- `t - ε` vanishes at `P`. -/
  ord_pos : 0 < P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε))
  /-- `P` is not centred at an isolated closed point of the fibre over `ε`. -/
  not_isCenteredAt (p : PrimeSpectrum A) (hp : p.asIdeal.IsMaximal)
    (hpI : p.asIdeal ∈ (I ⊔ Ideal.span {t - algebraMap k A ε}).minimalPrimes) :
    ¬P.integers.IsCenteredAt p.asIdeal

variable {I : Ideal A} {t : A} {q : PrimeSpectrum A}

namespace IsHorizontalComponent

/-- On a horizontal component, `t` is a transcendental element of the function field. -/
theorem transcendental_algebraMap (h : IsHorizontalComponent k I t q) :
    Transcendental k (algebraMap A (FractionRing (A ⧸ q.asIdeal)) t) := by
  rw [IsScalarTower.algebraMap_apply A (A ⧸ q.asIdeal)]
  exact (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).mpr h.transcendental

/-- On a horizontal component, `t - ε` is a transcendental element of the function field. -/
theorem transcendental_algebraMap_sub (h : IsHorizontalComponent k I t q) (ε : k) :
    Transcendental k (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) := by
  intro halg
  refine h.transcendental_algebraMap ?_
  have := halg.add (isAlgebraic_algebraMap (A := FractionRing (A ⧸ q.asIdeal)) ε)
  rwa [map_sub, ← IsScalarTower.algebraMap_apply, sub_add_cancel] at this

variable [Algebra.FiniteType k A]

/-- The function field of a horizontal component is an algebraic function field of one variable. -/
theorem isFunctionField (h : IsHorizontalComponent k I t q) :
    IsFunctionField k (FractionRing (A ⧸ q.asIdeal)) := by
  have : Algebra.EssFiniteType (A ⧸ q.asIdeal) (FractionRing (A ⧸ q.asIdeal)) :=
    .of_isLocalization _ (nonZeroDivisors (A ⧸ q.asIdeal))
  have : Algebra.EssFiniteType k (FractionRing (A ⧸ q.asIdeal)) := .comp k (A ⧸ q.asIdeal) _
  refine .of_algHom_of_trdeg_le_one (AlgHom.id k _) ?_ h.transcendental_algebraMap
  have hd := h.ringKrullDim_le_one
  rw [ringKrullDim_eq_toNat_trdeg_of_isFractionRing k _ (FractionRing (A ⧸ q.asIdeal))] at hd
  rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k _)]
  exact_mod_cast hd

/-- A component `V(q)` of `V(I)` is horizontal as soon as some fibre `t = ε` meets it in an isolated
point `p` without containing it. -/
theorem of_mem_minimalPrimes_sup [IsAlgClosed k] {p : PrimeSpectrum A} [p.asIdeal.IsMaximal] {ε : k}
    (hq : q.asIdeal ∈ I.minimalPrimes)
    (hp : p.asIdeal ∈ (q.asIdeal ⊔ Ideal.span {t - algebraMap k A ε}).minimalPrimes)
    (ht : t - algebraMap k A ε ∉ q.asIdeal) : IsHorizontalComponent k I t q := by
  refine ⟨hq, Ideal.ringKrullDim_quotient_le_one_of_mem_minimalPrimes_sup k hp, fun halg ↦ ?_⟩
  -- a function algebraic over `k` is a constant, which can only be `ε`
  obtain ⟨c, hc⟩ : ∃ c : k, algebraMap k (A ⧸ q.asIdeal) c = Ideal.Quotient.mk q.asIdeal t :=
    IsAlgClosed.isIntegral_iff_mem_range.mp halg.isIntegral
  have hcq : t - algebraMap k A c ∈ q.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hc]
    exact sub_self _
  have hcε : algebraMap k A (c - ε) ∈ p.asIdeal := by
    have h1 := sub_mem (hp.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
      (hp.1.2 (Ideal.mem_sup_left hcq))
    simpa using h1
  have : c = ε := by
    by_contra hne
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hcε
      ((IsUnit.mk0 _ (sub_ne_zero.mpr hne)).map (algebraMap k A)))
  exact ht (this ▸ hcq)

variable (I t) in
/-- There are finitely many horizontal components. -/
theorem finite_setOf : {q : PrimeSpectrum A | IsHorizontalComponent k I t q}.Finite := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact ((I.finite_minimalPrimes_of_isNoetherianRing A).preimage
      fun _ _ _ _ ↦ PrimeSpectrum.ext).subset fun _ h ↦ h.mem_minimalPrimes

/-- On a horizontal component `V(q)`, the zeros of `t - ε` centred at the points of a finite set `s`
of points of the fibre over `ε`, together with the other ones, number `[K_q : k(t)]`. -/
theorem sum_finsum_add_finsum [IsAlgClosed k] (h : IsHorizontalComponent k I t q) {ε : k}
    (s : Finset (PrimeSpectrum A)) (hs : ∀ p ∈ s, t - algebraMap k A ε ∈ p.asIdeal) :
    ∑ p ∈ s, ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal)))
        (_ : P.integers.IsCenteredAt p.asIdeal),
        P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) +
      ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal)))
        (_ : 0 < P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) ∧
          ∀ p ∈ s, ¬P.integers.IsCenteredAt p.asIdeal),
        P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) =
      Module.finrank k⟮algebraMap A (FractionRing (A ⧸ q.asIdeal)) t⟯
        (FractionRing (A ⧸ q.asIdeal)) := by
  have key := Divisor.sum_finsum_isCenteredAt_add_finsum h.isFunctionField
    (h.transcendental_algebraMap_sub ε) (s := s) (p := PrimeSpectrum.asIdeal)
    (fun _ _ _ _ ↦ PrimeSpectrum.ext) hs
  have hdeg (P : Place k (FractionRing (A ⧸ q.asIdeal))) : P.degree = 1 :=
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField h.isFunctionField
  simp only [hdeg, Nat.cast_one, mul_one] at key
  rwa [show k⟮algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)⟯ =
      k⟮algebraMap A (FractionRing (A ⧸ q.asIdeal)) t⟯ by
    rw [map_sub, ← IsScalarTower.algebraMap_apply, sub_eq_add_neg, ← map_neg,
      adjoin_simple_add_algebraMap]] at key

end IsHorizontalComponent

/-- The centre on `A` of a place of the function field of `V(q)` contains `q`. -/
theorem _root_.PrimeSpectrum.le_of_isCenteredAt (q : PrimeSpectrum A)
    (P : Place k (FractionRing (A ⧸ q.asIdeal))) {p : Ideal A} (hP : P.integers.IsCenteredAt p) :
    q.asIdeal ≤ p := fun r hr ↦ by
  rw [← hP.algebraMap_mem_nonunits_iff, IsScalarTower.algebraMap_apply A (A ⧸ q.asIdeal),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  exact P.integers.nonunits.zero_mem

variable [IsAlgClosed k] [Algebra.FiniteType k A] {ε : k}

/-- **The multiplicity of an isolated point of a fibre as a sum of orders at places.** Let `p` be an
isolated closed point of the fibre `t = ε`, and let `t - ε` be a nonzerodivisor on `A_p ⧸ I A_p`.
The multiplicity of the fibre at `p` is the sum, over the horizontal components `V(q)`, of the
multiplicity of `V(I)` along `V(q)` times the sum of the orders of `t - ε` at the places of `V(q)`
centred at `p`. -/
theorem toNat_localMultiplicity_eq_finsum {p : PrimeSpectrum A} [p.asIdeal.IsMaximal]
    (hp : p.asIdeal ∈ (I ⊔ Ideal.span {t - algebraMap k A ε}).minimalPrimes)
    (hreg : IsSMulRegular (Localization.AtPrime p.asIdeal ⧸
        I.map (algebraMap A (Localization.AtPrime p.asIdeal)))
      (algebraMap A (Localization.AtPrime p.asIdeal) (t - algebraMap k A ε))) :
    (((I ⊔ Ideal.span {t - algebraMap k A ε}).localMultiplicity p).toNat : ℤ) =
      ∑ᶠ (q : PrimeSpectrum A) (_ : IsHorizontalComponent k I t q),
        ((I.localMultiplicity q).toNat : ℤ) *
        ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal))) (_ : P.integers.IsCenteredAt p.asIdeal),
          P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) := by
  have hnotMem (q : Ideal A) (hq : q ∈ I.minimalPrimes) (hqp : q ≤ p.asIdeal) :
      t - algebraMap k A ε ∉ q := by
    refine Ideal.notMem_of_mem_minimalPrimes_of_mk_mem_nonZeroDivisors hq
      (M := p.asIdeal.primeCompl) (S := Localization.AtPrime p.asIdeal)
      (Set.disjoint_left.mpr fun _ hx hxq ↦ hx (hqp hxq)) ?_
    rwa [← Ideal.Quotient.algebraMap_eq, ← isSMulRegular_iff_mem_nonZeroDivisors,
      isSMulRegular_algebraMap_iff]
  have hmin (q : Ideal A) (hq : q ∈ I.minimalPrimes) (hqp : q ≤ p.asIdeal) :
      p.asIdeal ∈ (q ⊔ Ideal.span {t - algebraMap k A ε}).minimalPrimes :=
    ⟨⟨p.isPrime, sup_le hqp (le_sup_right.trans hp.1.2)⟩, fun r hr hrp ↦
      hp.2 ⟨hr.1, (sup_le_sup_right hq.1.2 _).trans hr.2⟩ hrp⟩
  have h := (I.length_quotient_eq_finsum_mul_ord (k := k) p.asIdeal (fun q hq hqp ↦
    have := hq.isPrime
    Ideal.ringKrullDim_quotient_le_one_of_mem_minimalPrimes_sup k (hmin q hq hqp)) hreg).2
  rw [Ideal.localMultiplicity_def, h]
  refine finsum_congr fun q ↦ ?_
  rw [Ideal.localMultiplicity_def]
  by_cases hqp : q.asIdeal ≤ p.asIdeal
  · have hiff : q.asIdeal ∈ I.minimalPrimes ∧ q.asIdeal ≤ p.asIdeal ↔
        IsHorizontalComponent k I t q :=
      ⟨fun hq ↦ .of_mem_minimalPrimes_sup hq.1 (hmin _ hq.1 hqp) (hnotMem _ hq.1 hqp),
        fun hq ↦ ⟨hq.mem_minimalPrimes, hqp⟩⟩
    refine finsum_congr_Prop (propext hiff) fun _ ↦ congrArg _ <| finsum_congr fun P ↦
      finsum_congr_Prop (propext (Place.isCenteredAt_iff_of_isMaximal P).symm) fun _ ↦ rfl
  · -- no place of a component missing `p` is centred at `p`
    have h0 : ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal)))
        (_ : P.integers.IsCenteredAt p.asIdeal),
          P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) = 0 :=
      finsum_mem_eq_zero_of_forall_eq_zero
        (s := {P : Place k (FractionRing (A ⧸ q.asIdeal)) | P.integers.IsCenteredAt p.asIdeal})
        fun P hP ↦ absurd (q.le_of_isCenteredAt P hP) hqp
    simp only [h0, mul_zero, finsum_zero, hqp, and_false, finsum_false]

/-- **Conservation of number**, for a finite set `s` of isolated closed points of the fibre `t = ε`
at which `t - ε` is a nonzerodivisor on `V(I)`: the multiplicities of the fibre at the points of
`s`, and the orders of `t - ε` at its zeros on the horizontal components not centred at a point of
`s`, weighted by the multiplicities of the components, add up to the horizontal degree. -/
theorem sum_toNat_localMultiplicity_add_finsum (s : Finset (PrimeSpectrum A))
    (hs : ∀ p ∈ s, p.asIdeal.IsMaximal ∧
      p.asIdeal ∈ (I ⊔ Ideal.span {t - algebraMap k A ε}).minimalPrimes)
    (hreg : ∀ p ∈ s, IsSMulRegular (Localization.AtPrime p.asIdeal ⧸
        I.map (algebraMap A (Localization.AtPrime p.asIdeal)))
      (algebraMap A (Localization.AtPrime p.asIdeal) (t - algebraMap k A ε))) :
    ∑ p ∈ s, (((I ⊔ Ideal.span {t - algebraMap k A ε}).localMultiplicity p).toNat : ℤ) +
      ∑ᶠ (q : PrimeSpectrum A) (_ : IsHorizontalComponent k I t q),
        ((I.localMultiplicity q).toNat : ℤ) *
        ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal)))
          (_ : 0 < P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) ∧
            ∀ p ∈ s, ¬P.integers.IsCenteredAt p.asIdeal),
          P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) =
      horizontalDegree k I t := by
  have hH := IsHorizontalComponent.finite_setOf (k := k) I t
  rw [Finset.sum_congr rfl fun p hp ↦ by
      have := (hs p hp).1
      exact (toNat_localMultiplicity_eq_finsum (hs p hp).2 (hreg p hp)).trans
        (finsum_mem_eq_finite_toFinset_sum _ hH),
    Finset.sum_comm, horizontalDegree]
  refine (congrArg _ (finsum_mem_eq_finite_toFinset_sum _ hH)).trans ?_
  refine Eq.trans ?_ (congrArg _ (finsum_mem_eq_finite_toFinset_sum _ hH)).symm
  rw [← Finset.sum_add_distrib, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [← Finset.mul_sum, ← mul_add, Nat.cast_mul,
    (hH.mem_toFinset.mp hq : IsHorizontalComponent k I t q).sum_finsum_add_finsum s fun p hp ↦
      (hs p hp).2.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))]


omit [IsAlgClosed k] in
/-- A fibre has finitely many isolated closed points. -/
theorem finite_setOf_isMaximal_and_mem_minimalPrimes_sup (I : Ideal A) (t : A) (ε : k) :
    {p : PrimeSpectrum A | p.asIdeal.IsMaximal ∧
      p.asIdeal ∈ (I ⊔ Ideal.span {t - algebraMap k A ε}).minimalPrimes}.Finite := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact ((Ideal.finite_minimalPrimes_of_isNoetherianRing A _).preimage
      fun _ _ _ _ ↦ PrimeSpectrum.ext).subset fun _ h ↦ h.2

omit [IsAlgClosed k] in
/-- The isolated length of a fibre as a finite sum. -/
theorem isolatedFiberLength_eq_sum (I : Ideal A) (t : A) (ε : k) :
    isolatedFiberLength k I t ε =
      ∑ p ∈ (finite_setOf_isMaximal_and_mem_minimalPrimes_sup I t ε).toFinset,
      ((I ⊔ Ideal.span {t - algebraMap k A ε}).localMultiplicity p).toNat :=
  finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMaximal_and_mem_minimalPrimes_sup I t ε)

/-- **Conservation of number.** If `t - ε` is regular at the isolated points of the fibre over `ε`,
the isolated length of the fibre and the orders of `t - ε` at its lost zeros, weighted by the
multiplicities of the components, add up to the horizontal degree. -/
theorem isolatedFiberLength_add_finsum (hreg : IsRegularAtIsolatedPoints I t ε) :
    (isolatedFiberLength k I t ε : ℤ) +
      ∑ᶠ (q : PrimeSpectrum A) (_ : IsHorizontalComponent k I t q),
        ((I.localMultiplicity q).toNat : ℤ) *
        ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal))) (_ : IsLostZero I t ε q P),
          P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) =
      horizontalDegree k I t := by
  have hs := finite_setOf_isMaximal_and_mem_minimalPrimes_sup I t ε
  have key := sum_toNat_localMultiplicity_add_finsum (ε := ε) hs.toFinset
    (fun p hp ↦ hs.mem_toFinset.mp hp)
    fun p hp ↦ hreg p (hs.mem_toFinset.mp hp).1 (hs.mem_toFinset.mp hp).2
  have hlost (q : PrimeSpectrum A) (P : Place k (FractionRing (A ⧸ q.asIdeal))) :
      (0 < P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) ∧
        ∀ p ∈ hs.toFinset, ¬P.integers.IsCenteredAt p.asIdeal) = IsLostZero I t ε q P :=
    propext ⟨fun h ↦ ⟨h.1, fun p hp hpI ↦ h.2 p (hs.mem_toFinset.mpr ⟨hp, hpI⟩)⟩,
      fun h ↦ ⟨h.ord_pos, fun p hp ↦ (hs.mem_toFinset.mp hp).elim (h.not_isCenteredAt p)⟩⟩
  simp only [hlost, ← Nat.cast_sum] at key
  rw [← key, isolatedFiberLength_eq_sum]

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
private theorem finsum_isLostZero_nonneg (q : PrimeSpectrum A) :
    0 ≤ ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal))) (_ : IsLostZero I t ε q P),
      P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun h ↦ h.ord_pos.le

/-- If `t - ε` is regular at the isolated points of the fibre over `ε`, the isolated length of the
fibre is at most the horizontal degree. -/
theorem isolatedFiberLength_le_horizontalDegree (hreg : IsRegularAtIsolatedPoints I t ε) :
    isolatedFiberLength k I t ε ≤ horizontalDegree k I t := by
  have key := isolatedFiberLength_add_finsum hreg
  have : (0 : ℤ) ≤ ∑ᶠ (q : PrimeSpectrum A) (_ : IsHorizontalComponent k I t q),
        ((I.localMultiplicity q).toNat : ℤ) *
        ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal))) (_ : IsLostZero I t ε q P),
          P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) :=
    finsum_nonneg fun q ↦ finsum_nonneg fun _ ↦
      mul_nonneg (Nat.cast_nonneg _) (finsum_isLostZero_nonneg q)
  omega

/-- If `t - ε` is regular at the isolated points of the fibre over `ε`, the isolated length of the
fibre is the horizontal degree if and only if `t - ε` has no lost zeros on the horizontal
components. -/
theorem isolatedFiberLength_eq_horizontalDegree_iff (hreg : IsRegularAtIsolatedPoints I t ε) :
    isolatedFiberLength k I t ε = horizontalDegree k I t ↔
      ∀ q, IsHorizontalComponent k I t q → ∀ P, ¬IsLostZero I t ε q P := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have key := isolatedFiberLength_add_finsum hreg
  refine ⟨fun h q hq P hP ↦ ?_, fun h ↦ ?_⟩
  · have hpos : 0 < ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal))) (_ : IsLostZero I t ε q P),
        P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) :=
      finsum_cond_pos (fun _ h ↦ h.ord_pos.le) ⟨P, hP, hP.ord_pos⟩
        ((Place.finite_setOf_ord_pos hq.isFunctionField _).subset fun P hP ↦ by
          exact (hP.2 : IsLostZero I t ε q P).ord_pos)
    have : 0 < ∑ᶠ (q : PrimeSpectrum A) (_ : IsHorizontalComponent k I t q),
        ((I.localMultiplicity q).toNat : ℤ) *
        ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal))) (_ : IsLostZero I t ε q P),
          P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) :=
      finsum_cond_pos (fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (finsum_isLostZero_nonneg q))
        ⟨q, hq, mul_pos (mod_cast Ideal.toNat_localMultiplicity_pos hq.mem_minimalPrimes) hpos⟩
        ((IsHorizontalComponent.finite_setOf I t).subset fun q hq ↦ hq.2)
    omega
  · have h0 : ∑ᶠ (q : PrimeSpectrum A) (_ : IsHorizontalComponent k I t q),
        ((I.localMultiplicity q).toNat : ℤ) *
        ∑ᶠ (P : Place k (FractionRing (A ⧸ q.asIdeal))) (_ : IsLostZero I t ε q P),
          P.ord (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε)) = 0 :=
      finsum_mem_eq_zero_of_forall_eq_zero (s := {q | IsHorizontalComponent k I t q}) fun q hq ↦
        mul_eq_zero_of_right _ <| finsum_mem_eq_zero_of_forall_eq_zero
          (s := {P | IsLostZero I t ε q P}) fun P hP ↦ absurd hP (h q hq P)
    omega


omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- A prime contains `t - ε` for at most one `ε`. -/
private theorem eq_of_sub_mem {p : Ideal A} [p.IsPrime] {ε ε' : k} (h : t - algebraMap k A ε ∈ p)
    (h' : t - algebraMap k A ε' ∈ p) : ε = ε' := by
  by_contra hne
  have h1 := sub_mem h' h
  rw [sub_sub_sub_cancel_left, ← map_sub] at h1
  exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h1
      ((IsUnit.mk0 _ (sub_ne_zero.mpr hne)).map (algebraMap k A)))

omit [IsAlgClosed k] in
/-- Only finitely many places of a horizontal component are at infinity: they are poles of members
of a finite generating set of `A`. -/
private theorem finite_setOf_not_forall_mem_integers (hq : IsHorizontalComponent k I t q) :
    {P : Place k (FractionRing (A ⧸ q.asIdeal)) |
      ¬∀ a, algebraMap A (FractionRing (A ⧸ q.asIdeal)) a ∈ P.integers}.Finite := by
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := k) (A := A)
  refine (S.finite_toSet.biUnion fun a _ ↦ Place.finite_setOf_ord_neg hq.isFunctionField
    (algebraMap A (FractionRing (A ⧸ q.asIdeal)) a)).subset fun P hP ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  by_contra! h
  refine hP fun a ↦ ?_
  induction hS ▸ Algebra.mem_top (R := k) (x := a) using Algebra.adjoin_induction with
  | mem a ha => exact P.mem_integers_iff_ord_nonneg.mpr (h a ha)
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply]
    exact P.algebraMap_mem_integers c
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- A lost zero that is finite on `A` is centred at a point where its component `V(q)` meets another
component `V(q')` of `V(I)`. -/
private theorem IsLostZero.exists_mem_minimalPrimes (hq : IsHorizontalComponent k I t q)
    {P : Place k (FractionRing (A ⧸ q.asIdeal))} (hP : IsLostZero I t ε q P)
    (hA : ∀ a, algebraMap A (FractionRing (A ⧸ q.asIdeal)) a ∈ P.integers) :
    ∃ q' ∈ I.minimalPrimes, ∃ p ∈ (q.asIdeal ⊔ q').minimalPrimes, t - algebraMap k A ε ∈ p := by
  obtain ⟨χ, hχ⟩ := P.exists_algHom_isCenteredAt_ker
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hq.isFunctionField) hA
  set p := RingHom.ker (χ : A →+* k)
  have hmax : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦
    ⟨algebraMap k A c, by simp⟩
  have htp : t - algebraMap k A ε ∈ p := by
    have h := hχ
    rw [P.integers_def] at h
    exact h.apply_algebraMap_lt_one_iff.mp (P.valuation_lt_one_of_ord_pos hP.ord_pos)
  have hqp : q.asIdeal ≤ p := q.le_of_isCenteredAt P hχ
  have hIp : I ⊔ Ideal.span {t - algebraMap k A ε} ≤ p :=
    sup_le (hq.mem_minimalPrimes.1.2.trans hqp) ((Ideal.span_singleton_le_iff_mem _).mpr htp)
  have hnot := hP.not_isCenteredAt ⟨p, hmax.isPrime⟩ hmax
  obtain ⟨r, hr, hrp⟩ := Ideal.exists_minimalPrimes_le hIp
  have := hr.1.1
  have hne : r ≠ p := fun h ↦ hnot (h ▸ hr) hχ
  obtain ⟨q', hq', hq'r⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hr.1.2)
  have htr : t - algebraMap k A ε ∈ r :=
    hr.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  refine ⟨q', hq', p, ⟨⟨hmax.isPrime, sup_le hqp (hq'r.trans hrp)⟩, fun r' hr' hr'p ↦ ?_⟩, htp⟩
  have := hr'.1
  have : Ring.KrullDimLE 1 (A ⧸ q.asIdeal) := Ring.krullDimLE_iff.mpr hq.ringKrullDim_le_one
  have hlt : q.asIdeal < r' := by
    refine lt_of_le_of_ne (le_sup_left.trans hr'.2) fun h ↦ ?_
    have hq'q : q' = q.asIdeal :=
      have hle : q' ≤ q.asIdeal := h ▸ le_sup_right.trans hr'.2
      le_antisymm hle (hq.mem_minimalPrimes.2 hq'.1 hle)
    have : q.asIdeal < r := lt_of_le_of_ne (hq'q ▸ hq'r) fun h ↦ by
      refine hq.transcendental ?_
      have : Ideal.Quotient.mk q.asIdeal t = algebraMap k _ ε := by
        rw [← sub_eq_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (h ▸ htr)
      rw [this]
      exact isAlgebraic_algebraMap ε
    exact hne ((Ideal.isMaximal_of_lt_of_krullDimLE_one this).eq_of_le hmax.ne_top hrp)
  exact ((Ideal.isMaximal_of_lt_of_krullDimLE_one hlt).eq_of_le hmax.ne_top hr'p).ge

/-- Only finitely many fibres have lost zeros. -/
theorem finite_setOf_exists_isLostZero (I : Ideal A) (t : A) :
    {ε : k | ∃ q, IsHorizontalComponent k I t q ∧ ∃ P, IsLostZero I t ε q P}.Finite := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  suffices h : ∀ q, IsHorizontalComponent k I t q → {ε : k | ∃ P, IsLostZero I t ε q P}.Finite by
    refine ((IsHorizontalComponent.finite_setOf (k := k) I t).biUnion h).subset ?_
    rintro ε ⟨q, hq, h⟩
    exact Set.mem_biUnion (show q ∈ {q | _} from hq) h
  intro q hq
  refine (((finite_setOf_not_forall_mem_integers hq).biUnion (t := fun P ↦ {ε : k | 0 < P.ord
      (algebraMap A (FractionRing (A ⧸ q.asIdeal)) (t - algebraMap k A ε))}) fun P _ ↦ ?_).union
    ((I.finite_minimalPrimes_of_isNoetherianRing A).biUnion fun q' _ ↦
      ((q.asIdeal ⊔ q').finite_minimalPrimes_of_isNoetherianRing A).biUnion
        (t := fun p ↦ {ε : k | t - algebraMap k A ε ∈ p}) fun p hp ↦ ?_)).subset ?_
  · refine Set.Subsingleton.finite fun ε hε ε' hε' ↦ P.eq_of_valuation_sub_lt_one
      (f := algebraMap A (FractionRing (A ⧸ q.asIdeal)) t) ?_ ?_
    · simpa only [map_sub, ← IsScalarTower.algebraMap_apply] using P.valuation_lt_one_of_ord_pos hε
    · simpa only [map_sub, ← IsScalarTower.algebraMap_apply] using P.valuation_lt_one_of_ord_pos hε'
  · have := hp.1.1
    exact Set.Subsingleton.finite fun ε hε ε' hε' ↦ eq_of_sub_mem hε hε'
  · rintro ε ⟨P, hP⟩
    by_cases hA : ∀ a, algebraMap A (FractionRing (A ⧸ q.asIdeal)) a ∈ P.integers
    · obtain ⟨q', hq', p, hp, h⟩ := hP.exists_mem_minimalPrimes hq hA
      exact Or.inr (Set.mem_biUnion hq' (Set.mem_biUnion hp h))
    · exact Or.inl (Set.mem_biUnion (show P ∈ {P | _} from hA) hP.ord_pos)

/-- **Generic constancy of the count.** If every `t - ε` is regular at the isolated points of
its zero fibre, all but finitely many fibres have isolated length equal to the horizontal degree. -/
theorem finite_setOf_isolatedFiberLength_ne (hreg : ∀ ε : k, IsRegularAtIsolatedPoints I t ε) :
    {ε : k | isolatedFiberLength k I t ε ≠ horizontalDegree k I t}.Finite := by
  refine (finite_setOf_exists_isLostZero I t).subset fun ε hε ↦ ?_
  rw [Set.mem_ofPred_eq, Ne, isolatedFiberLength_eq_horizontalDegree_iff (hreg ε)] at hε
  push Not at hε
  exact hε


omit [IsAlgClosed k] in
/-- If `A` is a regular domain and `I` is generated by a family of fewer than `dim A` elements,
every `t - ε` is regular at the isolated points of its zero fibre on `V(I)`: there the generators of
`I` and `t - ε` form a system of parameters of the Cohen–Macaulay local ring of `A`, hence a regular
sequence. -/
theorem isRegularAtIsolatedPoints_span_range [IsDomain A] [IsRegularRing A] {ι : Type*} [Finite ι]
    (h : ι → A) (hdim : ((Nat.card ι + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A) :
    IsRegularAtIsolatedPoints (Ideal.span (Set.range h)) t ε := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  intro p hp hpI
  have hx := Ideal.localMultiplicity_ne_top_of_mem_minimalPrimes hpI
  rw [Ideal.localMultiplicity_def, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, ← Set.range_comp] at hx
  have hdim' : ((Nat.card ι + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime p.asIdeal) := by
    rwa [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal,
      height_eq_ringKrullDim_of_isMaximal k]
  have := IsRegularLocalRing.isCohenMacaulay.mk_mem_nonZeroDivisors_of_length_ne_top _ hdim' hx
  rw [Ideal.map_span, ← Set.range_comp]
  rwa [← Ideal.Quotient.algebraMap_eq, ← isSMulRegular_iff_mem_nonZeroDivisors,
    isSMulRegular_algebraMap_iff] at this

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
open scoped _root_.RatFunc in
/-- A `k`-algebra map `ψ : A → k(X)` hitting `X`, with kernel `q`, embeds the function field of
`V(q)` into `k(X)`. The order at `X = 0` restricts to a place of this function field. -/
private theorem exists_place_ord_eq_order (ψ : A →ₐ[k] RatFunc k) (ht : ψ t = RatFunc.X)
    {q : Ideal A} [q.IsPrime] (hq : q = RingHom.ker (ψ : A →+* RatFunc k)) :
    ∃ P : Place k (FractionRing (A ⧸ q)), ∀ a,
      P.ord (algebraMap A (FractionRing (A ⧸ q)) a) = (ψ a : LaurentSeries k).order := by
  let j : (A ⧸ q) →ₐ[k] RatFunc k := Ideal.Quotient.liftₐ q ψ fun a ha ↦ hq.le ha
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).mpr fun a ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hq.ge h)
  let J : FractionRing (A ⧸ q) →ₐ[k] RatFunc k := IsFractionRing.liftAlgHom hj
  have hJ (a : A) : J (algebraMap A (FractionRing (A ⧸ q)) a) = ψ a := by
    rw [IsScalarTower.algebraMap_apply A (A ⧸ q), IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  let Φ : FractionRing (A ⧸ q) →ₐ[k] LaurentSeries k :=
    (IsScalarTower.toAlgHom k (RatFunc k) (LaurentSeries k)).comp J
  have hΦ (a : A) : Φ (algebraMap A (FractionRing (A ⧸ q)) a) = (ψ a : LaurentSeries k) := by
    rw [AlgHom.comp_apply, hJ, IsScalarTower.toAlgHom_apply]
  refine ⟨Place.ofLaurentSeries Φ ⟨algebraMap A _ t, ?_⟩, fun a ↦ ?_⟩
  · rw [hΦ, ht, RatFunc.coe_X, HahnSeries.order_single one_ne_zero]
  · rw [Place.ord_ofLaurentSeries, hΦ]

/-- **A rational section escaping over `0` produces a lost zero.** Let `ψ : A → k(X)` be a
`k`-algebra map with `ψ t = X` that kills `I`, and suppose that the closure of the section it
defines passes through an isolated closed point `p` of some fibre `t = ε₁`. If a unit `u` of `A` has
a zero or a pole at `X = 0` along the section, then `t` has a lost zero over `0`. -/
theorem exists_isLostZero_of_ratFunc (ψ : A →ₐ[k] RatFunc k) (hψ : ∀ a ∈ I, ψ a = 0)
    (ht : ψ t = RatFunc.X) {ε₁ : k} {p : PrimeSpectrum A} (hp : p.asIdeal.IsMaximal)
    (hpI : p.asIdeal ∈ (I ⊔ Ideal.span {t - algebraMap k A ε₁}).minimalPrimes)
    (hψp : RingHom.ker (ψ : A →+* RatFunc k) ≤ p.asIdeal) {u : A} (hu : IsUnit u)
    (hord : ((ψ u : RatFunc k) : LaurentSeries k).order ≠ 0) :
    ∃ q, IsHorizontalComponent k I t q ∧ ∃ P, IsLostZero I t (0 : k) q P := by
  have hX : ψ (t - algebraMap k A ε₁) ≠ 0 := by
    rw [map_sub, ht, AlgHom.commutes, RatFunc.algebraMap_eq_C]
    exact TauCeti.RatFunc.X_sub_C_ne_zero ε₁
  have : (RingHom.ker (ψ : A →+* RatFunc k)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, hq, hqψ⟩ :=
    Ideal.exists_minimalPrimes_le (I := I) (J := RingHom.ker (ψ : A →+* RatFunc k)) hψ
  have := hq.1.1
  have hhor : IsHorizontalComponent k I t ⟨q, hq.1.1⟩ := .of_mem_minimalPrimes_sup (p := p) hq
    ⟨⟨p.isPrime, sup_le (hqψ.trans hψp) (le_sup_right.trans hpI.1.2)⟩, fun r hr hrp ↦
      hpI.2 ⟨hr.1, (sup_le_sup_right hq.1.2 _).trans hr.2⟩ hrp⟩ fun h ↦ hX (hqψ h)
  -- the component is the kernel of `ψ`, since `t - ε₁` vanishes at `p` but not on the kernel
  have hqker : q = RingHom.ker (ψ : A →+* RatFunc k) := by
    by_contra hne
    have : Ring.KrullDimLE 1 (A ⧸ q) := Ring.krullDimLE_iff.mpr hhor.ringKrullDim_le_one
    have hmax := Ideal.isMaximal_of_lt_of_krullDimLE_one (lt_of_le_of_ne hqψ hne)
    exact hX ((hmax.eq_of_le hp.ne_top hψp).ge
      (hpI.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
  obtain ⟨P, hP⟩ := exists_place_ord_eq_order ψ ht hqker
  refine ⟨⟨q, hq.1.1⟩, hhor, P, ?_, fun p' _ _ hPp' ↦ hord ?_⟩
  · rw [map_zero, sub_zero, hP, ht, RatFunc.coe_X, HahnSeries.order_single one_ne_zero]
    exact one_pos
  · -- a place finite on `A` has order zero on the units of `A`
    rw [← hP]
    have hmem := hPp'.algebraMap_mem
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have huv := congrArg (algebraMap A (FractionRing (A ⧸ q))) hv
    rw [map_mul, map_one] at huv
    have h := P.ord_mul (left_ne_zero_of_mul_eq_one huv) (right_ne_zero_of_mul_eq_one huv)
    rw [huv, P.ord_one] at h
    have hu0 : 0 ≤ P.ord (algebraMap A (FractionRing (A ⧸ q)) u) :=
      P.mem_integers_iff_ord_nonneg.mp (hmem u)
    have hv0 : 0 ≤ P.ord (algebraMap A (FractionRing (A ⧸ q)) v) :=
      P.mem_integers_iff_ord_nonneg.mp (hmem v)
    omega

end TauCeti
