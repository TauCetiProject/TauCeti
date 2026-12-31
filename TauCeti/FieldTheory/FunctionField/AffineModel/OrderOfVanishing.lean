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
import TauCeti.Algebra.Regular.SMul
import TauCeti.FieldTheory.FunctionField.AffineModel.Dimension
import TauCeti.RingTheory.Ideal.MinimalPrime.Between
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.Ideal.MinimalPrime.Regular
import TauCeti.RingTheory.KrullDimension.Localization
import TauCeti.RingTheory.Length.Algebra
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.Length.MinimalPrimes
import TauCeti.RingTheory.Localization.AtPrime.Quotient
import TauCeti.RingTheory.OrderOfVanishing.Basic
import TauCeti.RingTheory.QuasiFinite.Basic
import TauCeti.RingTheory.UniversallyJapanese

/-!
# Orders of vanishing on a singular curve as sums over places

Let `D` be a one-dimensional Noetherian local domain containing a field `k`, with fraction field
`K`, whose normalization is finite over `D`. For a nonzero `g ∈ D`, the order of vanishing
`ord_D(g) = ℓ_D(D ⧸ gD)`, scaled by the residue degree of `D`, is the sum over the places `P` of
`K / k` finite on `D` of the orders `ord_P(g)`, weighted by the degrees of the places:

`[κ(D) : k] · ord_D(g) = Σ_P deg(P) · ord_P(g)`.

Infinite degrees count as zero here, so the identity determines `ord_D(g)` only when `κ(D)` is
finite over `k`. When it is not, both sides are zero. At a closed point of a scheme of finite type
over `k` the residue degree is finite.

The places are the maximal ideals of the normalization `B` of `D`. The lengths of `D ⧸ gD` and
`B ⧸ gB` agree, and the second is computed one maximal ideal of `B` at a time.

For a closed point `𝔪` of an affine curve with coordinate ring `A`, normal or not, the places
finite on `A_𝔪` are the branches of the curve at `𝔪`: those finite on `A` with centre `𝔪`. Finally,
let `Z = V(I)` be a closed subscheme of finite type over `k` of an affine `k`-scheme `Spec R` and
`p` a closed point such that the components of `Z` through `p` are curves. A function `g` that is a
non-zero-divisor on `Z` at `p` cuts out a finite scheme there. Over an algebraically closed field,
its length is the sum of the orders of `g` along the branches at `p` of the components of `Z`, each
counted with the multiplicity of the component in `Z`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.ord_ofPrime_algebraMap_eq_toNat_ord`: on a Dedekind domain,
  the order at the place of a prime `𝔭` is the order of vanishing in the localization at `𝔭`.
* `TauCeti.finrank_residueField_mul_toNat_length_quotient_eq_finsum`: the length over a local ring
  `D` of `B ⧸ bB`, for a Dedekind domain `B` finite over `D`, multiplied by `[κ(D) : k]`, as a sum
  over the places finite on `B`.
* `TauCeti.finrank_residueField_mul_toNat_ord_eq_finsum`: the formula for `[κ(D) : k] · ord_D(g)`.
* `Ideal.finrank_quotient_mul_toNat_ord_eq_finsum_of_isLocalization_atPrime`: the formula at a
  closed point of an affine curve.
* `TauCeti.Place.degree_eq_one_of_isAlgClosed_of_krullDimLE_one`: over an algebraically closed
  field, the places of the function field of an affine curve have degree one.
* `Ideal.finrank_quotient_mul_toNat_length_quotient_eq_finsum`: the length at a closed point of
  the zero scheme of a function on a one-dimensional closed subscheme, over any field, multiplied by
  the degree of the point.
* `Ideal.length_quotient_eq_finsum_mul_ord`: the same over an algebraically closed field, where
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

/-- On a Dedekind `k`-algebra `D` with fraction field `K`, the order of a nonzero `b ∈ D` at the
place of a prime `𝔭` is its order of vanishing in the localization `D_𝔭`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.ord_ofPrime_algebraMap_eq_toNat_ord
    [IsDedekindDomain D] (𝔭 : HeightOneSpectrum D) {b : D} (hb : b ≠ 0) :
    (Place.ofPrime k K 𝔭).ord (algebraMap D K b) =
      ((Ring.ord (Localization.AtPrime 𝔭.asIdeal) (algebraMap D _ b)).toNat : ℤ) := by
  have hb' : algebraMap D (Place.ofPrime k K 𝔭).integers b ≠ 0 := fun h ↦ hb <|
    IsFractionRing.injective D K <| by
      rw [IsScalarTower.algebraMap_apply D (Place.ofPrime k K 𝔭).integers K, h, map_zero, map_zero]
  rw [Place.ord_def, ← WithZero.log_inv, ← Place.ordFrac_integers,
    IsScalarTower.algebraMap_apply D (Place.ofPrime k K 𝔭).integers K,
    Ring.log_ordFrac_algebraMap hb',
    Ring.ord_algebraMap_isLocalization 𝔭.asIdeal.primeCompl (Localization.AtPrime 𝔭.asIdeal)]

variable [IsLocalRing D]

omit [IsFractionRing D K] [Algebra D K] [IsScalarTower k D K] in
/-- The contribution of one prime `𝔭` of `B` to a length over `D`: the degree of its place is the
length over `D` of the residue field of `B_𝔭` times the residue degree of `D`. -/
private lemma degree_mul_ord_ofPrime {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra D B]
    [Algebra k B] [IsScalarTower k D B] [Algebra B K] [IsFractionRing B K] [IsScalarTower k B K]
    (𝔭 : HeightOneSpectrum B) {b : B} (hb : b ≠ 0) :
    ((Place.ofPrime k K 𝔭).degree : ℤ) * (Place.ofPrime k K 𝔭).ord (algebraMap B K b) =
      Module.finrank k (ResidueField D) * ((Ring.ord (Localization.AtPrime 𝔭.asIdeal)
        (algebraMap B _ b) *
          Module.length D (ResidueField (Localization.AtPrime 𝔭.asIdeal))).toNat : ℤ) := by
  rw [𝔭.ord_ofPrime_algebraMap_eq_toNat_ord hb, Place.degree_ofPrime, ENat.toNat_mul,
    MaximalSpectrum.length_residueField_localization_eq ⟨𝔭.asIdeal, 𝔭.isMaximal⟩,
    finrank_eq_length_mul_finrank_residueField k D (B ⧸ 𝔭.asIdeal)]
  push_cast
  ring

omit [IsFractionRing D K] [Algebra D K] [IsScalarTower k D K] in
/-- **Lengths over a local ring as sums over places.** Let `D` be a local algebra over a field `k`,
and `B` a Dedekind domain finite over `D`, with fraction field `K`. For `b ≠ 0` in `B`,
`[κ(D) : k] · ℓ_D(B ⧸ bB) = Σ_P deg(P) · ord_P(b)`, the sum running over the places `P` of `K / k`
finite on `B`. When `κ(D)` is infinite over `k`, both sides are zero, by the convention that an
infinite degree is zero. -/
theorem finrank_residueField_mul_toNat_length_quotient_eq_finsum {B : Type*} [CommRing B]
    [IsDedekindDomain B] [Algebra D B] [Module.Finite D B] [Algebra k B] [IsScalarTower k D B]
    [Algebra B K] [IsFractionRing B K] [IsScalarTower k B K] {b : B} (hb : b ≠ 0) :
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
  -- both sums run over the finitely many maximal ideals of `B`
  have : Finite (MaximalSpectrum B) := finite_maximalSpectrum_of_isIntegral_of_quasiFinite D
  let : Fintype (MaximalSpectrum B) := .ofFinite _
  have : IsArtinianRing (B ⧸ Ideal.span {b}) := isArtinianRing_quotient_span_singleton B hb
  have hsum := ((Ideal.span {b}).length_quotient_eq_finsum_length_localization (A := D)).trans
    (finsum_congr fun m ↦ by rw [Ideal.map_span, Set.image_singleton, ← Ring.ord])
  rw [finsum_eq_sum_of_fintype] at hsum
  have hne := ENat.sum_ne_top.1 <| hsum ▸ Module.length_ne_top_iff.2
    ((isFiniteLength_iff_of_finite D B _).1 (isFiniteLength_quotient_span_singleton (A := B) hb))
  rw [hsum, ENat.toNat_sum hne, Nat.cast_sum, finsum_eq_sum_of_fintype]
  -- The summands at `m` agree by unfolding only `equivMaximalSpectrum`: the ideal underlying
  -- `(equivMaximalSpectrum hB).symm m` is `m.asIdeal` by definition. The localizations depend on
  -- this ideal, so it cannot be rewritten.
  exact Finset.sum_congr rfl fun m _ ↦ rfl

/-- **The order of vanishing in a one-dimensional local domain as a sum over places** (Fulton,
Example A.3.1). Let `D` be a Noetherian local domain of dimension at most one
containing a field `k`, with fraction field `K`, whose normalization is finite over `D`. For `g ≠ 0`
in `D`, `[κ(D) : k] · ord_D(g) = Σ_P deg(P) · ord_P(g)`, the sum running over the places `P` of
`K / k` finite on `D`. This recovers `ord_D(g)` when `κ(D)` is finite over `k`; otherwise both sides
are zero, by the convention that an infinite degree is zero. -/
theorem finrank_residueField_mul_toNat_ord_eq_finsum [IsNoetherianRing D] [Ring.KrullDimLE 1 D]
    [Ring.IsN1 D] {g : D} (hg : g ≠ 0) :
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
    ⟨fun h b ↦ P.mem_integers_of_isIntegral h b.property,
      fun h d ↦ by rw [IsScalarTower.algebraMap_apply D B K]; exact h _⟩
  simp_rw [hplaces]
  rw [← length_quotient_span_singleton_of_isFractionRing K (B := B) hg,
    IsScalarTower.algebraMap_apply D B K]
  exact finrank_residueField_mul_toNat_length_quotient_eq_finsum hb

end LocalRing

section Localization

variable {k K A : Type*} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra A K]
  [IsFractionRing A K]

/-- **The order of vanishing at a closed point of an affine curve.** Let `A` be a domain
of finite type over a field `k`, of dimension at most one, with fraction field `K`, and let `D` be
its localization at a maximal ideal `𝔪`. For `g ≠ 0` in `A`,
`[A ⧸ 𝔪 : k] · ord_D(g) = Σ_P deg(P) · ord_P(g)`, the sum running over the places `P` of `K / k`
finite on `A` and centred at `𝔪`. The curve `Spec A` may be singular at `𝔪`. -/
theorem _root_.Ideal.finrank_quotient_mul_toNat_ord_eq_finsum_of_isLocalization_atPrime
    [Algebra k A] [IsScalarTower k A K] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A] (𝔪 : Ideal A)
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
  let f := Localization.mapToFractionRing K 𝔪.primeCompl D hM
  let : Algebra D K := f.toRingHom.toAlgebra
  have : IsScalarTower A D K := .of_algebraMap_eq fun a ↦ (f.commutes a).symm
  have : IsFractionRing D K := .isFractionRing_of_isDomain_of_isLocalization 𝔪.primeCompl D K
  let : Algebra k D := ((algebraMap A D).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A D := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k D K := .to₁₃₄ k A D K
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

variable (A) in
/-- Over an algebraically closed field `k`, every place of the fraction field of a domain `A` of
finite type and of dimension at most one has degree one, whether or not it is finite on `A`. -/
theorem Place.degree_eq_one_of_isAlgClosed_of_krullDimLE_one [IsAlgClosed k] [Algebra k A]
    [IsScalarTower k A K] [Algebra.FiniteType k A] [Ring.KrullDimLE 1 A] (P : Place k K) :
    P.degree = 1 := by
  obtain ⟨t, ht⟩ := P.ord_surjective 1
  exact P.degree_eq_one_of_isAlgClosed_of_isFunctionField <|
    .of_ringKrullDim_le_one A (Ring.krullDimLE_iff.mp inferInstance)
      (P.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero))

end Localization

section AffineCurve

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- The order of vanishing of `g` at the closed point `p` of an integral curve `V(q)` in `Spec R`,
multiplied by the degree `[R ⧸ p : k]` of the point, as a sum over the places of its function field
finite on `V(q)` and centred at `p`. -/
theorem _root_.Ideal.finrank_quotient_mul_toNat_ord_quotient_map_eq_finsum (q p : Ideal R)
    [Algebra.FiniteType k (R ⧸ q)] [q.IsPrime] [p.IsMaximal] (hqp : q ≤ p)
    [Ring.KrullDimLE 1 (R ⧸ q)] {g : R} (hg : g ∉ q) :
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
    rw [← Ideal.mem_comap, Ideal.comap_map_mk hqp]
  have : 𝔪.IsMaximal :=
    .map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le hqp)
  have : 𝔪.LiesOver p := ⟨Ideal.ext fun r ↦ (hmem r).symm⟩
  have := IsLocalization.AtPrime.quotient (Localization.AtPrime p) q p 𝔪
  have h := 𝔪.finrank_quotient_mul_toNat_ord_eq_finsum_of_isLocalization_atPrime (k := k)
    (K := FractionRing (R ⧸ q))
    (Localization.AtPrime p ⧸ q.map (algebraMap R (Localization.AtPrime p)))
    (g := Ideal.Quotient.mk q g) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  rw [(DoubleQuot.quotQuotEquivQuotOfLEₐ k hqp).toLinearEquiv.finrank_eq,
    Ideal.Quotient.algebraMap_quotient_map_quotient] at h
  simp_rw [Ideal.Quotient.mk_surjective.forall, hmem] at h
  exact h

/-- **The length of a zero scheme on a curve as a sum over places** (Mondal, Theorem C.5, over an
arbitrary field). Let `R` be a `k`-algebra, `p` a maximal ideal and `I` an ideal such that
`R ⧸ I` is of finite type over `k` and every minimal prime `q ⊆ p` of `I` has `dim (R ⧸ q) ≤ 1`. If
`g ∈ R` acts regularly on `R_p ⧸ I R_p`, then
`[R ⧸ p : k] · ℓ(R_p ⧸ (I, g) R_p) = Σ_q ℓ(R_q ⧸ I R_q) · Σ_P deg(P) · ord_P(g)`,
where `q` runs over the minimal primes `q ⊆ p` of `I` and `P` over the places of the function field
of `R ⧸ q` finite on `R ⧸ q` and centred at `p`. The length on the left is finite by
`TauCeti.length_localization_quotient_map_sup_span_singleton_ne_top`. -/
theorem _root_.Ideal.finrank_quotient_mul_toNat_length_quotient_eq_finsum (I p : Ideal R)
    [Algebra.FiniteType k (R ⧸ I)] [p.IsMaximal]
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
  have : IsNoetherianRing (R ⧸ I) := Algebra.FiniteType.isNoetherianRing k _
  have ha : Ideal.Quotient.mk (I.map (algebraMap R (Localization.AtPrime p)))
      (algebraMap R (Localization.AtPrime p) g) ∈
        (Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)))⁰ := by
    rwa [← Ideal.Quotient.algebraMap_eq, ← isSMulRegular_iff_mem_nonZeroDivisors,
      isSMulRegular_algebraMap_iff]
  have hs : {q : PrimeSpectrum R | q.asIdeal ∈ I.minimalPrimes ∧ q.asIdeal ≤ p}.Finite :=
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing_quotient (le_refl I)).preimage
      fun _ _ _ _ ↦ PrimeSpectrum.ext).subset fun _ h ↦ h.1
  have hsum := (I.length_localization_quotient_map_sup_span_singleton_eq_finsum p ha).trans
    (finsum_mem_eq_finite_toFinset_sum _ hs)
  refine Eq.trans ?_ (finsum_mem_eq_finite_toFinset_sum _ hs).symm
  have hIp (q : Ideal R) (hq : q ∈ I.minimalPrimes) (hqp : q ≤ p) :=
    (ringKrullDim_quotient_map_algebraMap_le (S := Localization.AtPrime p) p.primeCompl q).trans
      (hI q hq hqp)
  rw [hsum, ENat.toNat_sum (ENat.sum_ne_top.mp
      (hsum ▸ length_localization_quotient_map_sup_span_singleton_ne_top hIp ha)),
    Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hqI, hqp⟩ := hs.mem_toFinset.mp hq
  have : Ring.KrullDimLE 1 (R ⧸ q.asIdeal) := Ring.krullDimLE_iff.mpr (hI _ hqI hqp)
  have : Algebra.FiniteType k (R ⧸ q.asIdeal) :=
    .of_surjective (Ideal.Quotient.factorₐ k hqI.1.2) (Ideal.Quotient.factor_surjective hqI.1.2)
  have hgq : g ∉ q.asIdeal := Ideal.notMem_of_mem_minimalPrimes_of_mk_mem_nonZeroDivisors hqI
    (Set.disjoint_left.mpr fun _ hx hxq ↦ hx (hqp hxq) : Disjoint (p.primeCompl : Set R) _) ha
  rw [← q.asIdeal.finrank_quotient_mul_toNat_ord_quotient_map_eq_finsum p hqp hgq, ENat.toNat_mul]
  push_cast
  ring

/-- **The length of a zero scheme on a curve as a sum of orders at places** (Mondal, Theorem C.5).
Let `k` be algebraically closed, `R` a `k`-algebra, `p` a maximal ideal and `I` an ideal such that
`R ⧸ I` is of finite type over `k` and every minimal prime `q ⊆ p` of `I` has `dim (R ⧸ q) ≤ 1`. If
`g ∈ R` acts regularly on `R_p ⧸ I R_p`, then `R_p ⧸ (I, g) R_p` has finite length, and
`ℓ(R_p ⧸ (I, g) R_p) = Σ_q ℓ(R_q ⧸ I R_q) · Σ_P ord_P(g)`,
where `q` runs over the minimal primes `q ⊆ p` of `I` and `P` over the places of the function field
of `R ⧸ q` finite on `R ⧸ q` and centred at `p`. -/
theorem _root_.Ideal.length_quotient_eq_finsum_mul_ord [IsAlgClosed k] (I p : Ideal R)
    [Algebra.FiniteType k (R ⧸ I)] [p.IsMaximal]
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
  have : IsNoetherianRing (R ⧸ I) := Algebra.FiniteType.isNoetherianRing k _
  refine ⟨length_localization_quotient_map_sup_span_singleton_ne_top (fun q hq hqp ↦
    (ringKrullDim_quotient_map_algebraMap_le p.primeCompl q).trans (hI q hq hqp)) <| by
    rwa [← Ideal.Quotient.algebraMap_eq, ← isSMulRegular_iff_mem_nonZeroDivisors,
      isSMulRegular_algebraMap_iff], ?_⟩
  have hft {J : Ideal R} (hJ : I ≤ J) : Algebra.FiniteType k (R ⧸ J) :=
    .of_surjective (Ideal.Quotient.factorₐ k hJ) (Ideal.Quotient.factor_surjective hJ)
  by_cases hIp : I ≤ p
  swap
  · -- `p` does not lie on `V(I)`, and both sides vanish
    have hnone (q : PrimeSpectrum R) : ¬(q.asIdeal ∈ I.minimalPrimes ∧ q.asIdeal ≤ p) :=
      fun hq ↦ hIp (hq.1.1.2.trans hq.2)
    have : Subsingleton (Localization.AtPrime p ⧸
        (I ⊔ Ideal.span {g}).map (algebraMap R (Localization.AtPrime p))) :=
      Ideal.Quotient.subsingleton_iff.mpr <|
        IsLocalization.AtPrime.map_eq_top_of_not_le _ fun h ↦ hIp (le_sup_left.trans h)
    simp only [Module.length_eq_zero, ENat.toNat_zero, Nat.cast_zero, hnone, finsum_false,
      finsum_zero]
  have h := I.finrank_quotient_mul_toNat_length_quotient_eq_finsum (k := k) p hI hg
  have := hft hIp
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  have : Module.Finite k (R ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ p)
  have h1 : Module.finrank k (R ⧸ p) = 1 :=
    Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [h1, Nat.cast_one, one_mul] at h
  refine h.trans <| finsum_congr fun q ↦ finsum_congr fun hq ↦ congrArg _ <|
    finsum_congr fun P ↦ finsum_congr fun _ ↦ ?_
  have : Ring.KrullDimLE 1 (R ⧸ q.asIdeal) := Ring.krullDimLE_iff.mpr (hI _ hq.1 hq.2)
  have := hft hq.1.1.2
  rw [P.degree_eq_one_of_isAlgClosed_of_krullDimLE_one (R ⧸ q.asIdeal), Nat.cast_one, one_mul]

end AffineCurve

end TauCeti
