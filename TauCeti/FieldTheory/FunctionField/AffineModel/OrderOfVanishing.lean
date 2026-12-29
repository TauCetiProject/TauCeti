/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
public import TauCeti.RingTheory.Japanese
import Mathlib.Data.ENat.BigOperators
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.Length.MinimalPrimes
import TauCeti.RingTheory.OrderOfVanishing.Basic
import TauCeti.RingTheory.UniversallyJapanese

/-!
# Orders of vanishing on a singular curve as sums over places

Let `D` be a one-dimensional Noetherian local domain containing a field `k`, with fraction field
`K`, whose normalization is finite over `D`. The order of vanishing `ord_D(g) = ℓ_D(D ⧸ gD)` of a
nonzero `g ∈ D` is the sum, over the places `P` of `K / k` finite on `D`, of the orders `ord_P(g)`
weighted by the residue degrees:

`[κ(D) : k] · ord_D(g) = Σ_P deg(P) · ord_P(g)`.

The places are the maximal ideals of the normalization `B` of `D`. The lengths of `D ⧸ gD` and
`B ⧸ gB` agree, and the second is computed one maximal ideal of `B` at a time.

For a closed point `𝔪` of an affine curve with coordinate ring `A`, normal or not, the places
finite on `A_𝔪` are the branches of the curve at `𝔪`: those finite on `A` with centre `𝔪`. Finally,
let `Z = V(I)` be a closed subscheme of an affine `k`-scheme `Spec R` of finite type and `p` a
closed point such that the components of `Z` through `p` are curves. A function `g` that is a
non-zero-divisor on `Z` at `p` cuts out a finite scheme there. Over an algebraically closed field,
its length is the sum of the orders of `g` along the branches at `p` of the components of `Z`, each
counted with the multiplicity of the component in `Z`.

## Main results

* `TauCeti.Place.ord_ofPrime_algebraMap_eq_toNat_ord`: on a Dedekind domain, the order at the
  place of a prime `𝔭` is the order of vanishing in the localization at `𝔭`.
* `TauCeti.finrank_residueField_mul_toNat_length_quotient_eq_finsum`: the length over `D` of
  `B ⧸ bB`, for a Dedekind domain `B` finite over `D`, as a sum over the places finite on `B`.
* `TauCeti.finrank_residueField_mul_toNat_ord_eq_finsum`: the formula for `ord_D(g)`.
* `TauCeti.Place.forall_algebraMap_mem_integers_iff_of_isLocalization_atPrime`: the places finite
  on `A_𝔪` are those finite on `A` with centre `𝔪`.
* `TauCeti.finrank_quotient_mul_toNat_ord_eq_finsum_of_isLocalization_atPrime`: the formula at a
  closed point of an affine curve.
* `TauCeti.finrank_quotient_mul_toNat_length_quotient_eq_finsum`: the length at a closed point of
  the zero scheme of a function on a one-dimensional closed subscheme, over any field.
* `TauCeti.length_quotient_eq_finsum_mul_ord`: the same over an algebraically closed field, where
  all residue degrees are one.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Appendix C, Theorem C.5.
* W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998, Example A.3.1 and Appendix A.2–A.3.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.2.
-/

public section

open IsDedekindDomain IsLocalRing

open scoped nonZeroDivisors

namespace TauCeti

section LocalRing

variable {k K D : Type*} [Field k] [Field K] [Algebra k K] [CommRing D] [Algebra k D] [Algebra D K]
  [IsFractionRing D K] [IsScalarTower k D K]

namespace Place

/-- On a Dedekind `k`-algebra `D` with fraction field `K`, the order of a nonzero `b ∈ D` at the
place of a prime `𝔭` is its order of vanishing in the localization `D_𝔭`. -/
theorem ord_ofPrime_algebraMap_eq_toNat_ord [IsDedekindDomain D] (𝔭 : HeightOneSpectrum D) {b : D}
    (hb : b ≠ 0) :
    (ofPrime k K 𝔭).ord (algebraMap D K b) =
      ((Ring.ord (Localization.AtPrime 𝔭.asIdeal) (algebraMap D _ b)).toNat : ℤ) := by
  have hb' : algebraMap D (ofPrime k K 𝔭).integers b ≠ 0 := fun h ↦ hb <|
    IsFractionRing.injective D K <| by
      rw [IsScalarTower.algebraMap_apply D (ofPrime k K 𝔭).integers K, h, map_zero, map_zero]
  rw [ord_def, ← WithZero.log_inv, ← ordFrac_integers,
    IsScalarTower.algebraMap_apply D (ofPrime k K 𝔭).integers K, Ring.log_ordFrac_algebraMap hb',
    Ring.ord_algebraMap_isLocalization 𝔭.asIdeal.primeCompl (Localization.AtPrime 𝔭.asIdeal)]

end Place

variable [IsLocalRing D] [IsNoetherianRing D] [Ring.KrullDimLE 1 D]

omit [Field k] [Algebra k K] [Algebra k D] [IsScalarTower k D K] in
/-- A finite extension `B` of `D` inside its fraction field has rank one, so passing from `D` to `B`
does not change the length of the quotient by an element of `D`. -/
private lemma length_quotient_span_singleton_of_isFractionRing [IsDomain D] {B : Type*} [CommRing B]
    [IsDomain B] [Algebra D B] [Module.Finite D B] [Algebra B K] [IsFractionRing B K]
    [IsScalarTower D B K] {g : D} (hg : g ≠ 0) :
    Module.length D (B ⧸ Ideal.span {algebraMap D B g}) = Ring.ord D g := by
  have : FaithfulSMul D B := .tower_bot D B K
  have h := length_quotient_lsmul_eq_finrank_mul_ord (M := B) hg
  rw [← IsFractionRing.finrank_eq D K B K, Module.finrank_self, Nat.cast_one, one_mul] at h
  rw [← h]
  refine (Submodule.quotEquivOfEq
    ((Ideal.span {algebraMap D B g}).restrictScalars D) _ ?_).length_eq
  ext x
  simp [Ideal.mem_span_singleton', Algebra.smul_def, mul_comm]

omit [IsFractionRing D K] [IsNoetherianRing D] [Ring.KrullDimLE 1 D] [Algebra D K]
  [IsScalarTower k D K] in
/-- The contribution of one prime `𝔭` of `B` to a length over `D`: the degree of its place is the
length over `D` of the residue field of `B_𝔭` times the residue degree of `D`. -/
private lemma degree_mul_ord_ofPrime {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra D B]
    [Algebra k B] [IsScalarTower k D B] [Algebra B K] [IsFractionRing B K] [IsScalarTower k B K]
    (𝔭 : HeightOneSpectrum B) {b : B} (hb : b ≠ 0) :
    ((Place.ofPrime k K 𝔭).degree : ℤ) * (Place.ofPrime k K 𝔭).ord (algebraMap B K b) =
      Module.finrank k (ResidueField D) * ((Ring.ord (Localization.AtPrime 𝔭.asIdeal)
        (algebraMap B _ b) *
          Module.length D (ResidueField (Localization.AtPrime 𝔭.asIdeal))).toNat : ℤ) := by
  rw [Place.ord_ofPrime_algebraMap_eq_toNat_ord _ hb, Place.degree_ofPrime, ENat.toNat_mul,
    MaximalSpectrum.length_residueField_localization_eq ⟨𝔭.asIdeal, 𝔭.isMaximal⟩,
    finrank_eq_length_mul_finrank_residueField k D (B ⧸ 𝔭.asIdeal)]
  push_cast
  ring

omit [IsFractionRing D K] [Algebra D K] [IsScalarTower k D K] in
/-- **Lengths over a local ring as sums over places.** Let `D` be a Noetherian local domain of
dimension at most one containing a field `k`, and `B` a Dedekind domain finite over `D`, with
fraction field `K`. For `b ≠ 0` in `B`, `[κ(D) : k] · ℓ_D(B ⧸ bB) = Σ_P deg(P) · ord_P(b)`, the sum
running over the places `P` of `K / k` finite on `B`. When `κ(D)` is infinite over `k`, both sides
are zero, by the convention that an infinite degree is zero. -/
theorem finrank_residueField_mul_toNat_length_quotient_eq_finsum [IsDomain D] {B : Type*}
    [CommRing B] [IsDedekindDomain B] [Algebra D B] [Module.Finite D B] [Algebra k B]
    [IsScalarTower k D B] [Algebra B K] [IsFractionRing B K] [IsScalarTower k B K]
    {b : B} (hb : b ≠ 0) :
    (Module.finrank k (ResidueField D) : ℤ) *
        ((Module.length D (B ⧸ Ideal.span {b})).toNat : ℤ) =
      ∑ᶠ (P : Place k K) (_ : ∀ c : B, algebraMap B K c ∈ P.integers),
        (P.degree : ℤ) * P.ord (algebraMap B K b) := by
  classical
  by_cases hB : IsField B
  · -- both sides vanish, since no place contains the whole field
    have : Subsingleton (B ⧸ Ideal.span {b}) := Ideal.Quotient.subsingleton_iff.mpr <|
      Ideal.span_singleton_eq_top.mpr <| let ⟨c, hc⟩ := hB.mul_inv_cancel hb; .of_mul_eq_one c hc
    rw [Module.length_eq_zero, ENat.toNat_zero, Nat.cast_zero, mul_zero]
    refine (finsum_eq_zero_of_forall_eq_zero fun P ↦ ?_).symm
    rw [finsum_eq_if, ite_eq_right_iff]
    refine fun hP ↦ (P.integers_ne_top <| eq_top_iff.mpr fun x _ ↦ ?_).elim
    obtain ⟨d, rfl⟩ := IsFractionRing.surjective_iff_isField.mpr hB x
    exact hP d
  -- the places containing `B` are those of its maximal ideals
  have h := finsum_mem_range (f := fun P : Place k K ↦ (P.degree : ℤ) * P.ord (algebraMap B K b))
    (Place.ofPrime_injective k K (R := B))
  rw [Place.range_ofPrime] at h
  refine Eq.trans ?_ h.symm
  simp_rw [degree_mul_ord_ofPrime (D := D) (k := k) (K := K) _ hb]
  rw [← finsum_comp_equiv (HeightOneSpectrum.equivMaximalSpectrum hB).symm, ← mul_finsum]
  congr 1
  -- the local lengths vanish away from the maximal ideals containing `b`
  have hfin := finite_setOf_mem_maximalSpectrum D hb
  have hsupp := (Function.support_mul_subset_left _ (fun m : MaximalSpectrum B ↦
    Module.length D (ResidueField (Localization.AtPrime m.asIdeal)))).trans (support_ord_subset b)
  have hsum := length_quotient_span_singleton_eq_finsum_ord (A := D) hb
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simpa using hsupp)] at hsum
  have hne := ENat.sum_ne_top.1 <| hsum ▸
    Module.length_ne_top_iff.2 (isFiniteLength_quotient_span_singleton (A := D) hb)
  rw [hsum, ENat.toNat_sum hne, Nat.cast_sum]
  refine (finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_).symm
  rw [Set.Finite.coe_toFinset]
  exact hsupp fun h ↦ hm <| by
    simpa using congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ)) h

/-- **The order of vanishing in a one-dimensional local domain as a sum over places** (Fulton,
Example A.3.1). Let `D` be a Noetherian local domain of dimension at most one
containing a field `k`, with fraction field `K`, whose normalization is finite over `D`. For `g ≠ 0`
in `D`, `[κ(D) : k] · ord_D(g) = Σ_P deg(P) · ord_P(g)`, the sum running over the places `P` of
`K / k` finite on `D`. -/
theorem finrank_residueField_mul_toNat_ord_eq_finsum [Ring.IsN1 D] {g : D} (hg : g ≠ 0) :
    (Module.finrank k (ResidueField D) : ℤ) * ((Ring.ord D g).toNat : ℤ) =
      ∑ᶠ (P : Place k K) (_ : ∀ d : D, algebraMap D K d ∈ P.integers),
        (P.degree : ℤ) * P.ord (algebraMap D K g) := by
  have : IsDomain D := .of_faithfulSMul D K
  have : Ring.DimensionLEOne D := ⟨fun hp0 hp ↦ hp.isMaximal_of_ne_bot hp0⟩
  -- the normalization `B` of `D`
  let B := integralClosure D K
  have : IsFractionRing B K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsDedekindDomain B := integralClosure.isDedekindDomain D K K
  have : IsScalarTower k B K := inferInstance
  have hb : algebraMap D B g ≠ 0 := by simpa using hg
  -- the places containing `D` are the places containing `B`
  have hplaces (P : Place k K) :
      (∀ d : D, algebraMap D K d ∈ P.integers) ↔ ∀ b : B, algebraMap B K b ∈ P.integers :=
    ⟨fun h b ↦ P.mem_integers_of_isIntegral h b.property, fun h d ↦ h (algebraMap D B d)⟩
  simp_rw [hplaces]
  rw [← length_quotient_span_singleton_of_isFractionRing (K := K) (B := B) hg]
  exact finrank_residueField_mul_toNat_length_quotient_eq_finsum hb

end LocalRing

section Localization

variable {k K A : Type*} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra A K]
  [IsFractionRing A K]

namespace Place

/-- **The places finite on the local ring of a closed point.** Let `A` be a domain of dimension at
most one with fraction field `K`, `𝔪` a maximal ideal and `D` the localization of `A` at `𝔪`. A
place `P` of `K / k` is finite on `D` exactly when it is finite on `A` and every element of `𝔪`
vanishes at `P`, that is, when `P` is centred at `𝔪`. -/
theorem forall_algebraMap_mem_integers_iff_of_isLocalization_atPrime (P : Place k K)
    [Ring.KrullDimLE 1 A] (𝔪 : Ideal A) [𝔪.IsMaximal] (D : Type*) [CommRing D] [Algebra A D]
    [IsLocalization.AtPrime D 𝔪] [Algebra D K] [IsScalarTower A D K] :
    (∀ d : D, algebraMap D K d ∈ P.integers) ↔
      ∀ a : A, P.valuation (algebraMap A K a) ≤ 1 ∧
        (a ∈ 𝔪 → P.valuation (algebraMap A K a) < 1) := by
  have : IsDomain A := .of_faithfulSMul A K
  refine ⟨fun h ↦ ?_, fun h d ↦ ?_⟩
  · have hA (a : A) : algebraMap A K a ∈ P.integers :=
      IsScalarTower.algebraMap_apply A D K a ▸ h _
    -- the centre `𝔠` of `P` on `A` is a prime contained in `𝔪`
    let 𝔠 : Ideal A := (maximalIdeal P.integers).comap ((algebraMap A K).codRestrict _ hA)
    have hmem (a : A) : a ∈ 𝔠 ↔ P.valuation (algebraMap A K a) < 1 :=
      P.mem_maximalIdeal_iff_valuation_lt_one
    have h𝔠 : 𝔠 ≤ 𝔪 := fun a ha ↦ by
      by_contra ha'
      obtain ⟨u, hu⟩ := IsLocalization.map_units D (⟨a, ha'⟩ : 𝔪.primeCompl)
      have h1 : algebraMap A K a * algebraMap D K ↑u⁻¹ = 1 := by
        rw [IsScalarTower.algebraMap_apply A D K, ← map_mul, ← hu, Units.mul_inv, map_one]
      refine (mul_lt_one_of_lt_of_le ((hmem a).mp ha) (P.mem_integers_iff.mp (h ↑u⁻¹))).ne ?_
      rw [← map_mul, h1, map_one]
    refine fun a ↦ ⟨P.mem_integers_iff.mp (hA a), fun ha ↦ (hmem a).mp ?_⟩
    rcases Ring.krullDimLE_one_iff.mp ‹_› 𝔠 inferInstance with hmin | hmax
    · -- a place cannot be a unit at all nonzero elements of `A`
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hmin
      refine (P.integers_ne_top <| eq_top_iff.mpr fun x _ ↦ P.mem_integers_iff.mpr ?_).elim
      obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      have hc1 : P.valuation (algebraMap A K c) = 1 := (P.mem_integers_iff.mp (hA c)).antisymm <|
        not_lt.mp fun hlt ↦ nonZeroDivisors.ne_zero hc <| (Submodule.mem_bot A).mp <|
          hmin ▸ (hmem c).mpr hlt
      rw [map_div₀, hc1, div_one]
      exact P.mem_integers_iff.mp (hA b)
    · exact hmax.eq_of_le Ideal.IsPrime.ne_top' h𝔠 ▸ ha
  · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔪.primeCompl d
    -- a denominator is invertible modulo `𝔪`, so it is a unit at `P`
    have hs : P.valuation (algebraMap A K s) = 1 := by
      obtain ⟨b, c, hc, hbc⟩ := (inferInstance : 𝔪.IsMaximal).exists_inv s.property
      refine (h s).1.antisymm <| not_lt.mp fun hlt ↦ ?_
      have h1 : P.valuation (algebraMap A K b * algebraMap A K s + algebraMap A K c) < 1 :=
        P.valuation.map_add_lt
          (by rw [map_mul]; exact (mul_le_of_le_one_left' (h b).1).trans_lt hlt)
          ((h c).2 hc)
      rw [← map_mul, ← map_add, hbc, map_one, map_one] at h1
      exact h1.false
    have hd : algebraMap D K (IsLocalization.mk' D a s) * algebraMap A K s = algebraMap A K a := by
      rw [IsScalarTower.algebraMap_apply A D K, IsScalarTower.algebraMap_apply A D K, ← map_mul,
        IsLocalization.mk'_spec]
    rw [mem_integers_iff, ← mul_one (P.valuation _), ← hs, ← map_mul, hd, hs]
    exact (h a).1

end Place

/-- **The order of vanishing at a closed point of an affine curve.** Let `A` be a domain
of finite type over a field `k`, of dimension at most one, with fraction field `K`, and let `D` be
its localization at a maximal ideal `𝔪`. For `g ≠ 0` in `A`,
`[A ⧸ 𝔪 : k] · ord_D(g) = Σ_P deg(P) · ord_P(g)`, the sum running over the places `P` of `K / k`
finite on `A` and centred at `𝔪`. The curve `Spec A` may be singular at `𝔪`. -/
theorem finrank_quotient_mul_toNat_ord_eq_finsum_of_isLocalization_atPrime [Algebra k A]
    [IsScalarTower k A K] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A] (𝔪 : Ideal A)
    [𝔪.IsMaximal] (D : Type*) [CommRing D] [Algebra A D] [IsLocalization.AtPrime D 𝔪] {g : A}
    (hg : g ≠ 0) :
    (Module.finrank k (A ⧸ 𝔪) : ℤ) * ((Ring.ord D (algebraMap A D g)).toNat : ℤ) =
      ∑ᶠ (P : Place k K) (_ : ∀ a : A, P.valuation (algebraMap A K a) ≤ 1 ∧
          (a ∈ 𝔪 → P.valuation (algebraMap A K a) < 1)),
        (P.degree : ℤ) * P.ord (algebraMap A K g) := by
  have : IsDomain A := .of_faithfulSMul A K
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Ring.IsJapanese A := Ring.IsUniversallyJapanese.isJapanese k A
  have hM : 𝔪.primeCompl ≤ A⁰ := 𝔪.primeCompl_le_nonZeroDivisors
  -- the local ring `D` inside `K`
  let : Algebra D K := (IsLocalization.lift (M := 𝔪.primeCompl) (g := algebraMap A K)
    fun s ↦ (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (hM s.property)))).toAlgebra
  have : IsScalarTower A D K := .of_algebraMap_eq fun a ↦ (IsLocalization.lift_eq _ a).symm
  have : IsFractionRing D K := .isFractionRing_of_isDomain_of_isLocalization 𝔪.primeCompl D K
  let : Algebra k D := ((algebraMap A D).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A D := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k D K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k A D, ← IsScalarTower.algebraMap_apply A D K,
      ← IsScalarTower.algebraMap_apply k A K]
  have : IsLocalRing D := IsLocalization.AtPrime.isLocalRing D 𝔪
  have : IsNoetherianRing D := IsLocalization.isNoetherianRing 𝔪.primeCompl D inferInstance
  have : Ring.IsN1 D := Ring.isN1_of_isLocalization 𝔪.primeCompl D
  have : Ring.KrullDimLE 1 D := Ring.krullDimLE_iff.mpr <|
    (IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 D).trans_le <|
      𝔪.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top' |>.trans <|
        Ring.krullDimLE_iff.mp inferInstance
  have hgD : algebraMap A D g ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective D hM)).mpr hg
  rw [((IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 D).restrictScalars
    k).toLinearEquiv.finrank_eq]
  have h := finrank_residueField_mul_toNat_ord_eq_finsum (k := k) (K := K) hgD
  simp_rw [Place.forall_algebraMap_mem_integers_iff_of_isLocalization_atPrime _ 𝔪 D,
    ← IsScalarTower.algebraMap_apply A D K] at h
  exact h

/-- Over an algebraically closed field, every place finite on a domain of finite type and of
dimension at most one has degree one. -/
theorem Place.degree_eq_one_of_isAlgClosed_of_krullDimLE_one [IsAlgClosed k] [Algebra k A]
    [IsScalarTower k A K] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A] (P : Place k K)
    (hA : ∀ a : A, algebraMap A K a ∈ P.integers) : P.degree = 1 := by
  have : IsDomain A := .of_faithfulSMul A K
  refine P.degree_eq_one_of_isAlgClosed_of_isFunctionField ?_
  have : Algebra.EssFiniteType A K := .of_isLocalization K A⁰
  have : Algebra.EssFiniteType k K := .comp k A K
  rw [isFunctionField_iff_trdeg_eq_one, ← Cardinal.toNat_eq_one,
    ← Nat.cast_eq_one (R := WithBot ℕ∞), ← ringKrullDim_eq_toNat_trdeg_of_isFractionRing k A K]
  refine le_antisymm (Ring.krullDimLE_iff.mp inferInstance) ((WithBot.one_le_iff_pos _).mpr ?_)
  -- in dimension zero `A` is the whole field, which no place contains
  refine not_le.mp fun h0 ↦ P.integers_ne_top <| eq_top_iff.mpr fun x _ ↦ ?_
  have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr h0
  obtain ⟨a, rfl⟩ := IsFractionRing.surjective_iff_isField.mpr
    (Ring.KrullDimLE.isField_of_isDomain (R := A)) x
  exact hA a

end Localization

section AffineCurve

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]

/-- The order of vanishing of `g` at the closed point `p` of an integral curve `V(q)` in `Spec R`,
as a sum over the places of its function field finite on `V(q)` and centred at `p`. -/
theorem finrank_quotient_mul_toNat_ord_quotient_map_eq_finsum (q p : Ideal R) [q.IsPrime]
    [p.IsMaximal] (hqp : q ≤ p) [Ring.KrullDimLE 1 (R ⧸ q)] {g : R} (hg : g ∉ q) :
    (Module.finrank k (R ⧸ p) : ℤ) *
        ((Ring.ord (Localization.AtPrime p ⧸ q.map (algebraMap R (Localization.AtPrime p)))
          (Ideal.Quotient.mk _ (algebraMap R (Localization.AtPrime p) g))).toNat : ℤ) =
      ∑ᶠ (P : Place k (FractionRing (R ⧸ q)))
        (_ : ∀ r : R, P.valuation (algebraMap (R ⧸ q) (FractionRing (R ⧸ q))
            (Ideal.Quotient.mk q r)) ≤ 1 ∧
          (r ∈ p → P.valuation (algebraMap (R ⧸ q) (FractionRing (R ⧸ q))
            (Ideal.Quotient.mk q r)) < 1)),
        (P.degree : ℤ) *
          P.ord (algebraMap (R ⧸ q) (FractionRing (R ⧸ q)) (Ideal.Quotient.mk q g)) := by
  let 𝔪 : Ideal (R ⧸ q) := p.map (Ideal.Quotient.mk q)
  have hmem (r : R) : Ideal.Quotient.mk q r ∈ 𝔪 ↔ r ∈ p := by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_eq_left.mpr hqp]
  have : 𝔪.IsMaximal :=
    .map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le hqp)
  have : 𝔪.LiesOver p := ⟨Ideal.ext fun r ↦ (hmem r).symm⟩
  have : IsLocalization.AtPrime
      (Localization.AtPrime p ⧸ q.map (algebraMap R (Localization.AtPrime p))) 𝔪 := by
    rw [IsLocalization.AtPrime, ← Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective
      (p := p) (P := 𝔪) Ideal.Quotient.mk_surjective]
    infer_instance
  have h := finrank_quotient_mul_toNat_ord_eq_finsum_of_isLocalization_atPrime (k := k)
    (K := FractionRing (R ⧸ q)) 𝔪
    (Localization.AtPrime p ⧸ q.map (algebraMap R (Localization.AtPrime p)))
    (g := Ideal.Quotient.mk q g) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  rw [(DoubleQuot.quotQuotEquivQuotOfLEₐ k hqp).toLinearEquiv.finrank_eq] at h
  simp_rw [Ideal.Quotient.mk_surjective.forall, hmem] at h
  exact h

/-- An element acting regularly on `S ⧸ J` is a non-zero-divisor there. -/
private lemma mk_mem_nonZeroDivisors_of_isSMulRegular {S : Type*} [CommRing S] {J : Ideal S}
    {a : S} (ha : IsSMulRegular (S ⧸ J) a) : Ideal.Quotient.mk J a ∈ (S ⧸ J)⁰ :=
  mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ ha <|
    ((Algebra.smul_def a x).trans ((mul_comm _ _).trans hx)).trans (smul_zero a).symm

omit [Field k] [Algebra k R] [Algebra.FiniteType k R] in
/-- An element of `R` that acts regularly on `R_p ⧸ I R_p` lies in no minimal prime of `I` contained
in `p`. -/
private lemma notMem_of_mem_nonZeroDivisors_quotient_map {I p q : Ideal R} [p.IsPrime]
    (hq : q ∈ I.minimalPrimes) (hqp : q ≤ p) {g : R}
    (hg : Ideal.Quotient.mk (I.map (algebraMap R (Localization.AtPrime p)))
      (algebraMap R (Localization.AtPrime p) g) ∈
        (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))⁰) : g ∉ q := by
  intro hgq
  set S := Localization.AtPrime p
  have hqS : q.map (algebraMap R S) ∈ (I.map (algebraMap R S)).minimalPrimes := by
    rw [IsLocalization.minimalPrimes_map p.primeCompl S, Set.mem_preimage,
      IsLocalization.under_map_of_isPrime_disjoint p.primeCompl S hq.isPrime
        (Set.disjoint_left.mpr fun x hx hxq ↦ hx (hqp hxq))]
    exact hq
  obtain ⟨q', hq', h⟩ := Ideal.minimalPrimes_eq_comap (I := I.map (algebraMap R S)) ▸ hqS
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
    (Ideal.mem_comap.mp (h ▸ Ideal.mem_map_of_mem _ hgq)) hq' hg

/-- **The length of a zero scheme on a curve as a sum over places** (Mondal, Theorem C.5, over an
arbitrary field). Let `R` be a `k`-algebra of finite type, `p` a maximal ideal and `I` an ideal such
that every minimal prime `q ⊆ p` of `I` has `dim (R ⧸ q) ≤ 1`. If `g ∈ R` acts regularly on
`R_p ⧸ I R_p`, then
`[R ⧸ p : k] · ℓ(R_p ⧸ (I, g) R_p) = Σ_q ℓ(R_q ⧸ I R_q) · Σ_P deg(P) · ord_P(g)`,
where `q` runs over the minimal primes `q ⊆ p` of `I` and `P` over the places of the function field
of `R ⧸ q` finite on `R ⧸ q` and centred at `p`. The length on the left is finite by
`TauCeti.length_localization_quotient_map_sup_span_singleton_ne_top`. -/
theorem finrank_quotient_mul_toNat_length_quotient_eq_finsum (I p : Ideal R) [p.IsMaximal]
    (hI : ∀ q ∈ I.minimalPrimes, q ≤ p → ringKrullDim (R ⧸ q) ≤ 1) {g : R}
    (hg : IsSMulRegular (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))
      (algebraMap R (Localization.AtPrime p) g)) :
    (Module.finrank k (R ⧸ p) : ℤ) * ((Module.length (Localization.AtPrime p)
        (Localization.AtPrime p ⧸
          (I ⊔ Ideal.span {g}).map (algebraMap R (Localization.AtPrime p)))).toNat : ℤ) =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ I.minimalPrimes ∧ q.asIdeal ≤ p),
        ((Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
          I.map (algebraMap R (Localization.AtPrime q.asIdeal)))).toNat : ℤ) *
        ∑ᶠ (P : Place k (FractionRing (R ⧸ q.asIdeal)))
          (_ : ∀ r : R, P.valuation (algebraMap (R ⧸ q.asIdeal) (FractionRing (R ⧸ q.asIdeal))
              (Ideal.Quotient.mk q.asIdeal r)) ≤ 1 ∧
            (r ∈ p → P.valuation (algebraMap (R ⧸ q.asIdeal) (FractionRing (R ⧸ q.asIdeal))
              (Ideal.Quotient.mk q.asIdeal r)) < 1)),
          (P.degree : ℤ) * P.ord (algebraMap (R ⧸ q.asIdeal) (FractionRing (R ⧸ q.asIdeal))
            (Ideal.Quotient.mk q.asIdeal g)) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have ha := mk_mem_nonZeroDivisors_of_isSMulRegular hg
  have hs : {q : PrimeSpectrum R | q.asIdeal ∈ I.minimalPrimes ∧ q.asIdeal ≤ p}.Finite :=
    ((I.finite_minimalPrimes_of_isNoetherianRing R).preimage
      fun _ _ _ _ ↦ PrimeSpectrum.ext).subset fun _ h ↦ h.1
  have hsum := (length_localization_quotient_map_sup_span_singleton_eq_finsum I p ha).trans
    (finsum_mem_eq_finite_toFinset_sum _ hs)
  refine Eq.trans ?_ (finsum_mem_eq_finite_toFinset_sum _ hs).symm
  rw [hsum, ENat.toNat_sum (ENat.sum_ne_top.mp
      (hsum ▸ length_localization_quotient_map_sup_span_singleton_ne_top hI ha)),
    Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hqI, hqp⟩ := hs.mem_toFinset.mp hq
  have : Ring.KrullDimLE 1 (R ⧸ q.asIdeal) := Ring.krullDimLE_iff.mpr (hI _ hqI hqp)
  rw [← finrank_quotient_mul_toNat_ord_quotient_map_eq_finsum q.asIdeal p hqp
    (notMem_of_mem_nonZeroDivisors_quotient_map hqI hqp ha), ENat.toNat_mul]
  push_cast
  ring

/-- **The length of a zero scheme on a curve as a sum of orders at places** (Mondal, Theorem C.5).
Let `k` be algebraically closed, `R` a `k`-algebra of finite type, `p` a maximal ideal and `I` an
ideal such that every minimal prime `q ⊆ p` of `I` has `dim (R ⧸ q) ≤ 1`. If `g ∈ R` acts regularly
on `R_p ⧸ I R_p`, then `R_p ⧸ (I, g) R_p` has finite length, and
`ℓ(R_p ⧸ (I, g) R_p) = Σ_q ℓ(R_q ⧸ I R_q) · Σ_P ord_P(g)`,
where `q` runs over the minimal primes `q ⊆ p` of `I` and `P` over the places of the function field
of `R ⧸ q` finite on `R ⧸ q` and centred at `p`. -/
theorem length_quotient_eq_finsum_mul_ord [IsAlgClosed k] (I p : Ideal R) [p.IsMaximal]
    (hI : ∀ q ∈ I.minimalPrimes, q ≤ p → ringKrullDim (R ⧸ q) ≤ 1) {g : R}
    (hg : IsSMulRegular (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))
      (algebraMap R (Localization.AtPrime p) g)) :
    Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸
        (I ⊔ Ideal.span {g}).map (algebraMap R (Localization.AtPrime p))) ≠ ⊤ ∧
    ((Module.length (Localization.AtPrime p) (Localization.AtPrime p ⧸
        (I ⊔ Ideal.span {g}).map (algebraMap R (Localization.AtPrime p)))).toNat : ℤ) =
      ∑ᶠ (q : PrimeSpectrum R) (_ : q.asIdeal ∈ I.minimalPrimes ∧ q.asIdeal ≤ p),
        ((Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal ⧸
          I.map (algebraMap R (Localization.AtPrime q.asIdeal)))).toNat : ℤ) *
        ∑ᶠ (P : Place k (FractionRing (R ⧸ q.asIdeal)))
          (_ : ∀ r : R, P.valuation (algebraMap (R ⧸ q.asIdeal) (FractionRing (R ⧸ q.asIdeal))
              (Ideal.Quotient.mk q.asIdeal r)) ≤ 1 ∧
            (r ∈ p → P.valuation (algebraMap (R ⧸ q.asIdeal) (FractionRing (R ⧸ q.asIdeal))
              (Ideal.Quotient.mk q.asIdeal r)) < 1)),
          P.ord (algebraMap (R ⧸ q.asIdeal) (FractionRing (R ⧸ q.asIdeal))
            (Ideal.Quotient.mk q.asIdeal g)) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  refine ⟨length_localization_quotient_map_sup_span_singleton_ne_top hI
    (mk_mem_nonZeroDivisors_of_isSMulRegular hg), ?_⟩
  have h := finrank_quotient_mul_toNat_length_quotient_eq_finsum (k := k) I p hI hg
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  have : Module.Finite k (R ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ p)
  have h1 : Module.finrank k (R ⧸ p) = 1 :=
    (AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ p))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).toLinearEquiv.finrank_eq.symm.trans
        (Module.finrank_self k)
  rw [h1, Nat.cast_one, one_mul] at h
  refine h.trans <| finsum_congr fun q ↦ finsum_congr fun hq ↦ congrArg _ <|
    finsum_congr fun P ↦ finsum_congr fun hP ↦ ?_
  have : Ring.KrullDimLE 1 (R ⧸ q.asIdeal) := Ring.krullDimLE_iff.mpr (hI _ hq.1 hq.2)
  rw [P.degree_eq_one_of_isAlgClosed_of_krullDimLE_one (A := R ⧸ q.asIdeal), Nat.cast_one, one_mul]
  exact Ideal.Quotient.mk_surjective.forall.mpr fun r ↦ P.mem_integers_iff.mpr (hP r).1

end AffineCurve

end TauCeti
