/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.Redei.SecondKind
public import TauCeti.NumberTheory.Redei.Symbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Data.ZMod.Two
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PrimeTorsion
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.ProductFormula
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.ExistsRamified
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Inertia
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Ramification
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Artin reciprocity and the Rédei value at `-ab`

Let `a` and `b` be squarefree integers, and let `F` be a conic field of `(a, b)`
(`TauCeti.IsConicFieldOf`) that is unramified over `K = ℚ(√(ab))` at every prime. This file proves
that the Rédei value of `F` at `-ab` vanishes. By `Int.IsSecondKind.isUnramifiedOverQuadAt` this
applies to every minimally ramified field for the squarefree parts of `d₁` and `d₂`, when
`D = d₁ d₂` is a decomposition of the second kind: the Rédei symbol `[d₁, d₂, -d₁d₂]` is `0`.

By `TauCeti.redeiValue_neg`, the Rédei value of `F` at `-ab` is the sum of its values at `ab` and at
`-1`. So for `ab > 0` the result says that `F` is totally real exactly when an even number of the
primes dividing `ab` have split defect `1` in `F`. This compares two values of the same field `F`,
and does not assume that `(a, b, ab)` or `(a, b, -1)` is an admissible triple.

The proof is Artin reciprocity for the cyclic extension `F / K` and the element `√(ab)` of `K`: the
product of its local Artin symbols over all places of `K` is trivial.

* A prime `p ∣ ab` ramifies in `K`, and `√(ab)` is a uniformizer at the place above it. As `F / K`
  is unramified, the symbol is a Frobenius element. It is trivial exactly when the split defect of
  `F` at `p` vanishes. It has square one: it commutes with inertia at `p`, so it is central in
  `Gal(F/ℚ)`, and `NumberField.pow_index_eq_one_of_mem_center` applies.
* At the other finite places `√(ab)` is a unit, and the symbol is trivial.
* If `ab > 0`, then `√(ab)` is negative at exactly one real place, where the symbol is complex
  conjugation; it is trivial exactly when `F` is totally real. If `ab < 0`, there is no real place.

The Galois group is cyclic, so it has at most one element of order two, and the product is trivial
exactly when the number of nontrivial factors is even. Stevenhagen argues instead with the Hilbert
class fields of `K` in the wide and in the narrow sense.

## Main results

* `TauCeti.splitDefect_eq_zero_iff_of_isArithFrobAt`: the split defect at `p` vanishes exactly when
  a Frobenius element over an intermediate field is trivial, at an unramified prime that lies over
  a prime of residue degree one.
* `TauCeti.IsConicFieldOf.isCoprime_fundamentalDiscriminant`: if a conic field of `(a, b)` is
  unramified over `ℚ(√(ab))` at every prime, the fundamental discriminants of `a` and `b` are
  coprime.
* `TauCeti.IsConicFieldOf.redeiValue_neg_mul_eq_zero`: such a conic field has Rédei value `0` at
  `-ab`.
* `Int.IsSecondKind.isRedeiAdmissible`: for a decomposition of the second kind, the squarefree parts
  `a`, `b` of the two factors and `-ab` form an admissible triple.
* `Int.IsSecondKind.redeiValue_neg_squarefreePart_eq_zero`: the Rédei symbol of this triple
  vanishes.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Proposition 7.10;
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open IntermediateField IsDedekindDomain NumberField TauCeti.Multiquadratic
open TauCeti.ClassFieldTheory NumberField.InfinitePlace

namespace TauCeti

/-! ### The split defect and Frobenius elements -/

/-- **The split defect as a Frobenius element.** Let `F` be a number field Galois over `ℚ`, let `K`
be a subfield, and let `Q` be a prime of `𝓞 F` above `p` that is unramified over `K` and lies over a
prime of `K` of residue degree one over `ℚ`. Then the split defect of `F` at `p` vanishes exactly
when a Frobenius element of `F / K` at `Q` is trivial. -/
theorem splitDefect_eq_zero_iff_of_isArithFrobAt {F : Type*} [Field F] [NumberField F]
    [IsGalois ℚ F] {K : Type*} [Field K] [NumberField K] [Algebra K F] [IsGalois K F] {p : ℕ}
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (hf : (Q.under (𝓞 K)).inertiaDeg ℤ = 1) {σ : F ≃ₐ[K] F}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) : splitDefect F p = 0 ↔ σ = 1 := by
  rw [splitDefect_eq_zero_iff_inertiaDeg_eq_one Q, Ideal.inertiaDeg_tower (Q.under (𝓞 K)) Q, hf,
    one_mul, ← Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ, orderOf_eq_one_iff]

/-! ### Local Artin symbols of the square root of the radicand -/

section Quadratic

variable {K : Type} [Field K] [NumberField K] {F : Type} [Field F] [NumberField F] [Algebra K F]
  {d : ℤ} {δ : Kˣ}

/-- If `δ² = d` in a number field `K`, then twice the order of `δ` at a place `v` above `p` is
`e v_p(d)`, where `e` is the ramification index of `v` over `ℤ`. -/
private theorem two_mul_toAdd_normalizedValuation (hδ : (δ : K) ^ 2 = d)
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} [Fact p.Prime]
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    2 * (normalizedValuation (v.adicCompletion K)
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) δ)).toAdd =
      v.asIdeal.ramificationIdx ℤ * padicValRat p d := by
  have hd : (d : ℚ) ≠ 0 := by
    rintro h
    simp [Int.cast_eq_zero.mp h] at hδ
  have h := congrArg WithZero.log (v.valuation_algebraMap_rat (L := K) (p := p) hd)
  rw [map_intCast, ← hδ, map_pow, WithZero.log_pow, WithZero.log_exp] at h
  rw [v.toAdd_normalizedValuation_unitsMap_algebraMap, Valuation.ord_def]
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith

omit [NumberField F] [Algebra K F] in
/-- A square root of `d ≠ 1` generates a quadratic field. -/
private theorem adjoin_eq_top (hK : Module.finrank ℚ K = 2) (hd : Squarefree d) (hd1 : d ≠ 1)
    (hδ : (δ : K) ^ 2 = d) : ℚ⟮(δ : K)⟯ = ⊤ :=
  IntermediateField.adjoin_simple_eq_top_of_finrank_eq_two_of_not_isSquare hK
    (a := (d : ℚ)) (by simpa using hδ) (hd.isSquare_intCast_rat_iff_eq_one.not.mpr hd1)

omit [NumberField F] [Algebra K F] in
/-- A prime dividing `d` ramifies in `ℚ(√d)`. -/
private theorem mem_ramifiedPrimes_of_dvd (hK : Module.finrank ℚ K = 2) (hd : Squarefree d)
    (hd1 : d ≠ 1) (hδ : (δ : K) ^ 2 = d) {p : ℕ} [hp : Fact p.Prime] (hpd : (p : ℤ) ∣ d) :
    p ∈ ramifiedPrimes K := by
  obtain ⟨P, _, -, _⟩ := NumberField.exists_prime_ne_zero_liesOver (K := K) p hp.out
  have htop : Algebra.adjoin ℚ {(δ : K)} = ⊤ :=
    Algebra.adjoin_eq_top_of_intermediateField (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x)
      (adjoin_eq_top hK hd hd1 hδ)
  rw [NumberField.mem_ramifiedPrimes_iff_ramificationIdx_eq_two hK P,
    ramificationIdx_eq_ite_dvd_fundamentalDiscriminant hd (by simpa using hδ) htop hp.out,
    ite_eq_left (hpd.trans (dvd_fundamentalDiscriminant d))]

/-- A product over the finite places of `ℚ(√d)` whose factors are trivial at the places above the
primes not dividing `d` is a product over the primes `p ∣ d`, each of which has a single place
above it. -/
private theorem exists_finprod_eq_prod_primeFactors (hK : Module.finrank ℚ K = 2)
    (hd : Squarefree d) (hd1 : d ≠ 1) (hδ : (δ : K) ^ 2 = d) {M : Type*} [CommMonoid M]
    (f : HeightOneSpectrum (𝓞 K) → M)
    (hf : ∀ (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime]
      [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})], ¬(p : ℤ) ∣ d → f v = 1) :
    ∃ g : ℕ → HeightOneSpectrum (𝓞 K),
      (∀ p ∈ d.natAbs.primeFactors, (g p).asIdeal.LiesOver (Ideal.span {(p : ℤ)})) ∧
        ∏ᶠ v, f v = ∏ p ∈ d.natAbs.primeFactors, f (g p) := by
  classical
  have hex (p : ℕ) (hp : p.Prime) : ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    let ⟨P, hP, hP0, hPp⟩ := NumberField.exists_prime_ne_zero_liesOver (K := K) p hp
    ⟨⟨P, hP, hP0⟩, hPp⟩
  have : Nonempty (HeightOneSpectrum (𝓞 K)) := ⟨(hex 2 Nat.prime_two).choose⟩
  choose! g hg' using hex
  have hg (p : ℕ) (hp : p ∈ d.natAbs.primeFactors) := hg' p (Nat.prime_of_mem_primeFactors hp)
  refine ⟨g, hg, ?_⟩
  have hinj : Set.InjOn g (d.natAbs.primeFactors : Set ℕ) := fun p hp q hq hpq ↦ by
    have h1 := (hg p hp).over
    have h2 := (hg q hq).over
    rw [hpq, ← h2, Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h1
    simpa using h1
  rw [finprod_eq_prod_of_mulSupport_subset (s := d.natAbs.primeFactors.image g) f fun v hv ↦ ?_,
    Finset.prod_image hinj]
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  obtain ⟨p, hp, _⟩ : ∃ p : ℕ, p.Prime ∧ v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime v.asIdeal, inferInstance⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpd : (p : ℤ) ∣ d := not_not.mp fun h ↦ hv (hf v p h)
  have hmem : p ∈ d.natAbs.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, Int.natCast_dvd.mp hpd, Int.natAbs_ne_zero.mpr hd.ne_zero⟩
  have h2 : (g p).asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := ⟨(g p).isPrime, hg p hmem⟩
  rw [NumberField.primesOver_eq_singleton_of_mem_ramifiedPrimes hK
    (mem_ramifiedPrimes_of_dvd hK hd hd1 hδ hpd) v.asIdeal] at h2
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hmem, HeightOneSpectrum.ext h2⟩)

variable [IsGalois K F]

/-- At a place above a prime not dividing `d`, the number `√d` is a unit, so its local Artin symbol
is trivial if the extension is unramified there. -/
private theorem localArtinAt_eq_one_of_not_dvd (hδ : (δ : K) ^ 2 = d)
    (hur : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} [Fact p.Prime]
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] (hpd : ¬(p : ℤ) ∣ d) :
    localArtinAt K F v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom δ) = 1 := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 F) v
  have := hur w
  have h := two_mul_toAdd_normalizedValuation hδ (w.under (𝓞 K)) (p := p)
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hpd] at h
  refine localArtinAt_eq_one_of_normalizedValuation_eq_one _ w (Multiplicative.toAdd.injective ?_)
  simpa using h

open scoped IsMulCommutative in
omit [IsGalois K F] in
/-- Let `F / ℚ` be Galois, and abelian and unramified over `K = ℚ(√d)`. Then a Frobenius element of
`F / ℚ` at a prime dividing `d` that fixes `K` has square one. It commutes with the inertia group,
which is not contained in `Gal(F/K)`, so it is central in `Gal(F/ℚ)`. -/
private theorem sq_eq_one_of_isArithFrobAt [IsGalois ℚ F] [IsMulCommutative Gal(F/K)]
    (hK : Module.finrank ℚ K = 2) (hd : Squarefree d) (hd1 : d ≠ 1) (hδ : (δ : K) ^ 2 = d)
    (hur : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    {p : ℕ} [hp : Fact p.Prime] (hpd : (p : ℤ) ∣ d) (Q : HeightOneSpectrum (𝓞 F))
    [Q.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] {σ : F ≃ₐ[K] F}
    (hσ : IsArithFrobAt ℤ (σ.restrictScalars ℚ) Q.asIdeal) : σ ^ 2 = 1 := by
  have : IsGalois K F := IsGalois.tower_top_of_isGalois ℚ K F
  let C : Subgroup Gal(F/ℚ) := (AlgEquiv.restrictScalarsHom ℚ : Gal(F/K) →* Gal(F/ℚ)).range
  have : IsGaloisGroup C K F := IsGaloisGroup.range_restrictScalarsHom ℚ K F
  have hC : C.index = 2 := (IsGaloisGroup.index_eq_finrank C ℚ K F).trans hK
  have : NeZero Q.asIdeal := ⟨Q.ne_bot⟩
  have := hur Q
  have hunr : IsUnramifiedOverQuadAt d F p :=
    (isUnramifiedOverQuadAt_iff_ramificationIdx_eq_one hd (by simpa using hδ)
      (adjoin_eq_top hK hd hd1 hδ) Q.asIdeal).mpr (Ideal.ramificationIdx_eq_one_iff.mpr (hur Q))
  -- As `p` ramifies in `K`, some inertia element `τ` does not fix `K`.
  have hram : ¬Q.asIdeal.inertia Gal(F/ℚ) ≤ C := by
    rw [← NumberField.ramificationIdx_under_eq_one_iff_inertia_le (F := K) C Q.asIdeal Q.isPrime,
      NumberField.ramificationIdx_eq_two_of_mem_ramifiedPrimes hK
        (mem_ramifiedPrimes_of_dvd hK hd hd1 hδ hpd) (Q.asIdeal.under (𝓞 K))]
    decide
  obtain ⟨τ, hτ, hτC⟩ := not_le_iff_exists_mem_notMem.mp hram
  have hcomm : Commute τ (σ.restrictScalars ℚ) :=
    hunr.commute_of_mem_inertia Q.asIdeal hτ hσ.mem_stabilizer
  have hσC : ∀ g ∈ C, Commute g (σ.restrictScalars ℚ) := by
    rintro _ ⟨g, rfl⟩
    exact Commute.map (show Commute g σ from mul_comm g σ) (AlgEquiv.restrictScalarsHom ℚ)
  have hcenter : σ.restrictScalars ℚ ∈ Subgroup.center Gal(F/ℚ) := by
    refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
    by_cases hg : g ∈ C
    · exact hσC g hg
    · have h := hσC (g * τ) ((Subgroup.mul_mem_iff_of_index_two hC).mpr (iff_of_false hg hτC))
      simpa using (h.mul_left hcomm.inv_left).eq
  refine AlgEquiv.restrictScalarsHom_injective ℚ ?_
  rw [map_pow, map_one, ← hC]
  refine NumberField.pow_index_eq_one_of_mem_center (K := F) (F := K) C (fun q _ ↦ ?_) hcenter
  rcases eq_or_ne q ⊥ with rfl | hq
  · exact Algebra.isUnramifiedIn_bot
  · exact fun P _ _ ↦ hur ⟨P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot hq P⟩

/-- At the place `v` above a prime `p ∣ d`, the number `√d` is a uniformizer, so its local Artin
symbol is a Frobenius element if the extension is unramified there. As `p` ramifies in `ℚ(√d)`, that
element is a Frobenius element over `ℚ`, and it is trivial exactly when the split defect of `F` at
`p` vanishes. -/
private theorem localArtinAt_of_dvd [IsGalois ℚ F] [IsMulCommutative Gal(F/K)]
    (hK : Module.finrank ℚ K = 2)
    (hd : Squarefree d) (hd1 : d ≠ 1) (hδ : (δ : K) ^ 2 = d)
    (hur : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    {p : ℕ} [hp : Fact p.Prime] (hpd : (p : ℤ) ∣ d)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    localArtinAt K F v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom δ) ^ 2 = 1 ∧
      (localArtinAt K F v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom δ) = 1 ↔
        splitDefect F p = 0) := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 F) v
  have := hur w
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    Ideal.LiesOver.trans w.asIdeal (w.under (𝓞 K)).asIdeal _
  have hram := mem_ramifiedPrimes_of_dvd hK hd hd1 hδ hpd
  have hf := NumberField.inertiaDeg_eq_one_of_mem_ramifiedPrimes hK hram (w.under (𝓞 K)).asIdeal
  have hval : padicValInt p d = 1 := by
    rw [padicValInt, ← Nat.factorization_def _ hp.out, Nat.factorization_eq_one_of_squarefree
      (Int.squarefree_natAbs.mpr hd) hp.out (Int.natCast_dvd.mp hpd)]
  have h := two_mul_toAdd_normalizedValuation hδ (w.under (𝓞 K)) (p := p)
  rw [NumberField.ramificationIdx_eq_two_of_mem_ramifiedPrimes hK hram, padicValRat.of_int,
    hval] at h
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K w.asIdeal w.ne_bot
  have h1 : (normalizedValuation ((w.under (𝓞 K)).adicCompletion K) (Units.map
      (algebraMap K ((w.under (𝓞 K)).adicCompletion K)).toMonoidHom δ)).toAdd = 1 :=
    mul_left_cancel₀ two_ne_zero (by simpa using h)
  have hsq := sq_eq_one_of_isArithFrobAt hK hd hd1 hδ hur hpd w <|
    Ideal.isArithFrobAt_ringOfIntegers_rat_iff _ _ |>.mp <|
      NumberField.isArithFrobAt_restrictScalars_of_inertiaDeg_eq_one hσ (by simpa using hf)
  rw [localArtinAt_eq_of_isArithFrobAt _ w hσ, h1, zpow_one, ← map_pow, hsq, map_one]
  exact ⟨rfl, (map_eq_one_iff _ Group.Abelianization.of_injective).trans
    (splitDefect_eq_zero_iff_of_isArithFrobAt w.asIdeal hf hσ).symm⟩

/-- At a real place where `δ` is negative, the local Artin symbol of `δ` is the class of complex
conjugation: it has square one, and it is trivial exactly when `F` is totally real. -/
private theorem infiniteLocalArtinAt_of_neg [IsGalois ℚ F] [IsMulCommutative Gal(F/K)]
    {v : InfinitePlace K} (hv : v.IsReal) (hneg : embedding_of_isReal hv (δ : K) < 0) :
    infiniteLocalArtinAt K F v (Units.map (algebraMap K v.Completion).toMonoidHom δ) ^ 2 = 1 ∧
      (infiniteLocalArtinAt K F v (Units.map (algebraMap K v.Completion).toMonoidHom δ) = 1 ↔
        IsTotallyReal F) := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := F) v
  rcases w.isUnramified_or_isRamified K with hw | hw
  · rw [infiniteLocalArtinAt_eq_one_of_isUnramified _ w hw, one_pow]
    have hreal : w.IsReal :=
      (isUnramified_iff.mp hw).resolve_right (not_isComplex_iff_isReal.mpr hv)
    refine ⟨rfl, iff_of_true rfl (isTotallyReal_or_isTotallyComplex.resolve_right fun _ ↦ ?_)⟩
    exact not_isComplex_iff_isReal.mpr hreal (IsTotallyComplex.isComplex w)
  · rw [infiniteLocalArtinAt_eq_complexConjugationAt _ w hw (by simpa using hneg), ← map_pow,
      ← NumberField.orderOf_complexConjugationAt K w hw, pow_orderOf_eq_one, map_one]
    refine ⟨rfl, iff_of_false (fun h ↦ NumberField.complexConjugationAt_ne_one K w hw
      (Group.Abelianization.of_injective (h.trans (map_one _).symm))) fun _ ↦ ?_⟩
    exact not_isReal_iff_isComplex.mpr hw.isComplex (IsTotallyReal.isReal w)

/-- **The infinite part.** The product of the local Artin symbols of `√d` over the infinite places
of `ℚ(√d)` has square one, and it is trivial exactly when the archimedean defect of `F` at `-d`
vanishes. For `d < 0` there are no real places; for `d > 0` the number `√d` is negative at exactly
one of the two real places. -/
private theorem prod_infiniteLocalArtinAt [IsGalois ℚ F] [IsMulCommutative Gal(F/K)]
    (hK : Module.finrank ℚ K = 2) (hd : Squarefree d) (hd1 : d ≠ 1) (hδ : (δ : K) ^ 2 = d) :
    (∏ v : InfinitePlace K,
      infiniteLocalArtinAt K F v (Units.map (algebraMap K v.Completion).toMonoidHom δ)) ^ 2 = 1 ∧
      (∏ v : InfinitePlace K,
        infiniteLocalArtinAt K F v (Units.map (algebraMap K v.Completion).toMonoidHom δ) = 1 ↔
        archDefect F (-d) = 0) := by
  have hδ' : (δ : K) ^ 2 = algebraMap ℚ K d := by simpa using hδ
  rcases hd.ne_zero.lt_or_gt with hneg | hpos
  · have : IsTotallyComplex K :=
      NumberField.isTotallyComplex_of_sq_ratCast_of_neg (by simpa using hδ)
        (Int.cast_lt_zero.mpr hneg)
    rw [Finset.prod_eq_one fun v _ ↦
      infiniteLocalArtinAt_eq_one_of_isComplex (IsTotallyComplex.isComplex v) _]
    simp [archDefect_of_nonneg (neg_nonneg.mpr hneg.le)]
  · have hs : Real.sqrt d ^ 2 = ((d : ℚ) : ℝ) := by
      rw [Real.sq_sqrt (by exact_mod_cast hpos.le), Rat.cast_intCast]
    have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    obtain ⟨w, w', hne, hw, hw'⟩ := NumberField.exists_realPlaces_of_sq_eq hK hδ'
      (hd.isSquare_intCast_rat_iff_eq_one.not.mpr hd1) hs
    have hcard : Nat.card (InfinitePlace K) ≤ 2 := by
      rw [Nat.card_eq_fintype_card, card_eq_nrRealPlaces_add_nrComplexPlaces]
      have := card_add_two_mul_card_eq_rank K
      omega
    rw [Fintype.prod_eq_mul_of_natCard_le_two hcard (Subtype.coe_injective.ne hne),
      infiniteLocalArtinAt_eq_one_of_pos w.property (by simpa [hw] using hs0), one_mul]
    have h := infiniteLocalArtinAt_of_neg (F := F) w'.property (δ := δ) (by simpa [hw'] using hs0)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [archDefect_eq_zero_iff, or_iff_right (by simpa using hpos)]

omit [IsGalois K F] in
/-- **The product formula for `√d`.** Let `F` be a number field Galois over `ℚ`, and cyclic and
unramified at every finite place over a quadratic field `K = ℚ(√d)`. Then the Rédei value of `F` at
`-d` vanishes: it is the product of the local Artin symbols of `√d`. -/
private theorem redeiValue_neg_eq_zero [IsGalois ℚ F] [IsCyclic Gal(F/K)]
    (hK : Module.finrank ℚ K = 2) (hd : Squarefree d) (hd1 : d ≠ 1) (hδ : (δ : K) ^ 2 = d)
    (hur : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    redeiValue F (-d) = 0 := by
  have : IsGalois K F := IsGalois.tower_top_of_isGalois ℚ K F
  classical
  have : IsCyclic (Group.Abelianization Gal(F/K)) :=
    isCyclic_of_surjective _ (Group.Abelianization.surjective_of Gal(F/K))
  let f (v : HeightOneSpectrum (𝓞 K)) : Group.Abelianization Gal(F/K) :=
    localArtinAt K F v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom δ)
  obtain ⟨g, hg, hprod⟩ := exists_finprod_eq_prod_primeFactors hK hd hd1 hδ f
    fun v p _ _ h ↦ localArtinAt_eq_one_of_not_dvd hδ hur v h
  have hfin (p : ℕ) (hp : p ∈ d.natAbs.primeFactors) :
      f (g p) ^ 2 = 1 ∧ (f (g p) = 1 ↔ splitDefect F p = 0) := by
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have := hg p hp
    have hpd : (p : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    exact localArtinAt_of_dvd hK hd hd1 hδ hur hpd (g p)
  have hfin2 (p : ℕ) (hp : p ∈ d.natAbs.primeFactors) : f (g p) ^ 2 = 1 := (hfin p hp).1
  obtain ⟨hinf, hinf'⟩ := prod_infiniteLocalArtinAt (F := F) hK hd hd1 hδ
  have h := finprod_localArtinAt_mul_prod_infiniteLocalArtinAt_eq_one K F δ
  rw [hprod, IsCyclic.mul_eq_one_iff_of_sq_eq_one
    (by rw [← Finset.prod_pow, Finset.prod_eq_one hfin2]) hinf, hinf',
    IsCyclic.prod_eq_one_iff_even_card_filter_ne_one hfin2, ← ZMod.natCast_eq_zero_iff_even] at h
  -- The number of nontrivial finite factors is the sum of the split defects.
  have hsum : ∑ p ∈ d.natAbs.primeFactors, splitDefect F p =
      ((d.natAbs.primeFactors.filter fun p ↦ f (g p) ≠ 1).card : ZMod 2) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    split_ifs with h2
    · exact (ZMod.eq_zero_or_eq_one _).resolve_left ((hfin p hp).2.not.mp h2)
    · exact (hfin p hp).2.mp (not_not.mp h2)
  rw [redeiValue_def, Int.natAbs_neg, hsum, ZMod.eq_iff_eq_zero_iff.mpr h]
  exact CharTwo.add_self_eq_zero _

end Quadratic

/-! ### Unramified conic fields -/

namespace IsConicFieldOf

variable {a b : ℤ} {x y z : ℚ}

/-- Let `a` and `b` be squarefree integers with a conic field that is unramified over `ℚ(√(ab))` at
every prime. Then the fundamental discriminants of `a` and `b` are coprime. -/
theorem isCoprime_fundamentalDiscriminant {F : Type*} [Field F] [Algebra ℚ F]
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (hb : Squarefree b)
    (hur : ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p) :
    IsCoprime (fundamentalDiscriminant a) (fundamentalDiscriminant b) := by
  have : CharZero F := algebraRat.charZero F
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  rw [Int.isCoprime_iff_gcd_eq_one, Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hpg
  have : Fact p.Prime := ⟨hp⟩
  have hpa := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_left _ _)
  have hpb := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_right _ _)
  have h1 := h.kroneckerSym_fundamentalDiscriminant_eq_one
    (Int.squarefree_iff_prime_sq_not_dvd.mp ha p hp)
    (Int.squarefree_iff_prime_sq_not_dvd.mp hb p hp) hpa (hur p)
  have h0 := kroneckerSym_eq_zero_iff.not.mp (h1.trans_ne one_ne_zero)
  have hdvd := Int.dvd_coe_gcd hpb (dvd_refl (p : ℤ))
  rw [not_not.mp h0] at hdvd
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)

/-- A conic field of `(a, b)` is cyclic over `ℚ(√(ab))`, for squarefree integers `a` and `b`. If
`a = 1` or `b = 1`, its degree over `ℚ(√(ab))` is at most two. -/
private theorem isCyclic_algEquiv_adjoin_mul_of_squarefree {F : Type*} [Field F] [NumberField F]
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (hb : Squarefree b) {sa sb r : F}
    (hsa : sa ^ 2 = algebraMap ℚ F a) (hsb : sb ^ 2 = algebraMap ℚ F b)
    (hr : r ^ 2 = algebraMap ℚ F x + algebraMap ℚ F y * sa) (htop : adjoin ℚ {sa, sb, r} = ⊤) :
    IsCyclic Gal(F/ℚ⟮sa * sb⟯) := by
  by_cases hab : a ≠ 1 ∧ b ≠ 1
  · exact h.isCyclic_algEquiv_adjoin_mul (ha.isSquare_intCast_rat_iff_eq_one.not.mpr hab.1)
      (hb.isSquare_intCast_rat_iff_eq_one.not.mpr hab.2) hsa hsb
  have hmem := mem_adjoin_simple_self ℚ (sa * sb)
  -- One of `√a` and `√b` is `± 1`, so both lie in `ℚ(√a √b)`.
  have hs : sa ∈ ℚ⟮sa * sb⟯ ∧ sb ∈ ℚ⟮sa * sb⟯ := by
    rw [not_and_or, not_not, not_not] at hab
    rcases hab with rfl | rfl
    · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.mp (show sa ^ 2 = 1 ^ 2 by simpa using hsa) <;>
        simpa [one_mem, neg_mem_iff] using hmem
    · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.mp (show sb ^ 2 = 1 ^ 2 by simpa using hsb) <;>
        simpa [one_mem, neg_mem_iff] using hmem
  have hgen : adjoin ℚ⟮sa * sb⟯ {r} = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := ℚ), eq_top_iff, ← htop, adjoin_le_iff]
    rintro _ (rfl | rfl | rfl)
    · exact (adjoin ℚ⟮_ * sb⟯ {r}).algebraMap_mem ⟨_, hs.1⟩
    · exact (adjoin ℚ⟮sa * _⟯ {r}).algebraMap_mem ⟨_, hs.2⟩
    · exact mem_adjoin_simple_self _ _
  have hle : Module.finrank ℚ⟮sa * sb⟯ F ≤ 2 :=
    TauCeti.IntermediateField.finrank_le_of_adjoin_simple_eq_top_of_pow_mem hgen two_ne_zero
      ⟨algebraMap ℚ _ x + algebraMap ℚ _ y * ⟨sa, hs.1⟩, by simp [hr]⟩
  have := h.isGalois
  have : IsGalois ℚ⟮sa * sb⟯ F := IsGalois.tower_top_of_isGalois ℚ _ F
  have hcard := (IsGalois.card_aut_eq_finrank ℚ⟮sa * sb⟯ F).trans_le hle
  interval_cases hn : Nat.card Gal(F/ℚ⟮sa * sb⟯)
  · exact absurd hn Nat.card_pos.ne'
  · exact isCyclic_of_card_dvd_prime (p := 2) (hn ▸ one_dvd 2)
  · exact isCyclic_of_prime_card (p := 2) hn

/-- The version of `TauCeti.IsConicFieldOf.redeiValue_neg_mul_eq_zero` for fields in the lowest
universe, where the local Artin symbols are defined. -/
private theorem redeiValue_neg_mul_eq_zero_aux {F : Type} [Field F] [NumberField F]
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (hb : Squarefree b)
    (hur : ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p) :
    redeiValue F (-(a * b)) = 0 := by
  have := h.isGalois
  have hcop := h.isCoprime_fundamentalDiscriminant ha hb hur
  have hab : Squarefree (a * b) := squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr <|
    hcop.of_isCoprime_of_dvd_left (dvd_fundamentalDiscriminant a) |>.of_isCoprime_of_dvd_right
      (dvd_fundamentalDiscriminant b), ha, hb⟩
  have hpart : ((a : ℚ) * b).squarefreePart = a * b := by
    rw [← Int.cast_mul, Rat.squarefreePart_intCast_of_squarefree hab]
  obtain ⟨-, -, sa, sb, r, hsa, hsb, hr, htop⟩ := isConicFieldOf_iff.mp h
  have hs : (sa * sb) ^ 2 = algebraMap ℚ F ((a * b : ℤ) : ℚ) := by
    rw [mul_pow, hsa, hsb, Int.cast_mul, map_mul]
  have hs0 : sa * sb ≠ 0 := fun h0 ↦ by
    simp [h0, ha.ne_zero, hb.ne_zero] at hs
  have hgen : (AdjoinSimple.gen ℚ (sa * sb)) ^ 2 = (a * b : ℤ) := by
    simpa using (AdjoinSimple.gen_pow_eq_algebraMap_iff (F := ℚ)).mpr hs
  have hunr (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊥) :
      Algebra.IsUnramifiedAt (𝓞 ℚ⟮sa * sb⟯) P := by
    have : NeZero P := ⟨hP⟩
    obtain ⟨p, hp, _⟩ : ∃ p : ℕ, p.Prime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) :=
      ⟨Ideal.absNorm (P.under ℤ), Nat.absNorm_under_prime P, inferInstance⟩
    have : Fact p.Prime := ⟨hp⟩
    exact Ideal.ramificationIdx_eq_one_iff.mp <|
      (isUnramifiedOverQuadAt_iff_ramificationIdx_eq_one hab (by simpa using hgen)
        (adjoin_adjoinSimple_gen_eq_top _) P).mp (hpart ▸ hur p)
  by_cases hab1 : a * b = 1
  · -- Here `F` is unramified over `ℚ`, so `F = ℚ`.
    have hK : Module.finrank ℚ ℚ⟮sa * sb⟯ = 1 := by
      rw [finrank_adjoin_simple_eq_one_iff, mem_bot]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (show (sa * sb) ^ 2 = 1 ^ 2 by rw [hs, hab1]; simp) with h1 | h1
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [h1]⟩
    have hF := NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn (M := F) hK
      fun q _ hq P _ _ ↦ hunr P (Ideal.ne_bot_of_liesOver_of_ne_bot hq P)
    have : IsTotallyReal F := .ofRingEquiv (RingEquiv.ofBijective (algebraMap ℚ F)
      (Module.Free.bijective_algebraMap_of_finrank_eq_one hF))
    rw [hab1, redeiValue_neg_one_eq_zero_iff]
    infer_instance
  have := h.isCyclic_algEquiv_adjoin_mul_of_squarefree ha hb hsa hsb hr htop
  exact redeiValue_neg_eq_zero (K := ℚ⟮sa * sb⟯)
    (δ := Units.mk0 (AdjoinSimple.gen ℚ (sa * sb)) fun h0 ↦ hs0 (congrArg Subtype.val h0))
    (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hs
      (hab.isSquare_intCast_rat_iff_eq_one.not.mpr hab1)) hab hab1 hgen
    fun w ↦ hunr w.asIdeal w.ne_bot

/-- **The Rédei value of an unramified conic field at `-ab`.** Let `a` and `b` be squarefree
integers, and let `F` be a conic field of `(a, b)` that is unramified over `ℚ(√(ab))` at every
prime. Then the Rédei value of `F` at `-ab` vanishes. -/
theorem redeiValue_neg_mul_eq_zero {F : Type*} [Field F] [Algebra ℚ F]
    (h : IsConicFieldOf (a : ℚ) b x y z F) (ha : Squarefree a) (hb : Squarefree b)
    (hur : ∀ (p : ℕ) [Fact p.Prime], IsUnramifiedOverQuadAt ((a : ℚ) * b).squarefreePart F p) :
    redeiValue F (-(a * b)) = 0 := by
  have := h.numberField
  obtain rfl : ‹Algebra ℚ F› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := h.isGalois
  let e : F ≃ₐ[ℚ] (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosure ℚ).fieldRange :=
    AlgEquiv.ofInjectiveField _
  have := (h.of_algEquiv e).numberField
  rw [redeiValue_congr e]
  exact (h.of_algEquiv e).redeiValue_neg_mul_eq_zero_aux ha hb fun p _ ↦
    (isUnramifiedOverQuadAt_congr e).mp (hur p)

end IsConicFieldOf

end TauCeti

/-! ### Decompositions of the second kind -/

open TauCeti

namespace Int.IsSecondKind

variable {D d₁ : ℤ}

/-- If `d₁` is of the second kind, then the squarefree part of `D` is the product of those of `d₁`
and `D / d₁`. -/
theorem squarefreePart_eq_mul (h : IsSecondKind D d₁) : (D : ℚ).squarefreePart =
    (d₁ : ℚ).squarefreePart * ((D / d₁ : ℤ) : ℚ).squarefreePart := by
  rw [h.dvd.squarefreePart_intCast_eq, ← Int.cast_mul, Rat.squarefreePart_intCast_of_squarefree]
  exact _root_.squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr <|
      h.isCoprime.of_isCoprime_of_dvd_left (Rat.squarefreePart_intCast_dvd _)
        |>.of_isCoprime_of_dvd_right (Rat.squarefreePart_intCast_dvd _),
    Rat.squarefree_squarefreePart (Int.cast_ne_zero.mpr h.isFundamentalDiscr.ne_zero),
    Rat.squarefree_squarefreePart (Int.cast_ne_zero.mpr h.isFundamentalDiscr_div.ne_zero)⟩

/-- **An admissible triple.** If `d₁` is of the second kind, `a` and `b` are the squarefree parts of
`d₁` and `D / d₁`, and `d = ab` is that of `D`, then the triple `(a, b, -d)` is admissible. -/
theorem isRedeiAdmissible (h : IsSecondKind D d₁) :
    IsRedeiAdmissible (d₁ : ℚ).squarefreePart ((D / d₁ : ℤ) : ℚ).squarefreePart
      (-(D : ℚ).squarefreePart) := by
  have h1 := h.isFundamentalDiscr
  have h2 := h.isFundamentalDiscr_div
  have ha := h1.squarefreePart_eq_one_iff.not.mpr h.ne_one
  have hb := h2.squarefreePart_eq_one_iff.not.mpr h.div.ne_one
  have hsa := Rat.squarefree_squarefreePart (Int.cast_ne_zero.mpr h1.ne_zero : (d₁ : ℚ) ≠ 0)
  have hsb := Rat.squarefree_squarefreePart
    (Int.cast_ne_zero.mpr h2.ne_zero : ((D / d₁ : ℤ) : ℚ) ≠ 0)
  have hsol := h.conicSymbol_eq_one
  have hmul := h.squarefreePart_eq_mul
  -- `(a, -ab) = (a, b)`, since `-a` is a norm from `ℚ(√a)`.
  have hneg {r s : ℤ} (hr : r ≠ 0) (hs : s ≠ 0) :
      conicSymbol ℚ (r : ℚ) ((-(r * s) : ℤ) : ℚ) = conicSymbol ℚ (r : ℚ) s := by
    have := conicSymbol_eq_hilbertSymbol two_ne_zero (Units.mk0 (r : ℚ) (Int.cast_ne_zero.mpr hr))
    have h3 := hilbertSymbol_neg_self_mul (Units.mk0 (r : ℚ) (Int.cast_ne_zero.mpr hr))
      (Units.mk0 (s : ℚ) (Int.cast_ne_zero.mpr hs))
    rw [← this, ← this] at h3
    simpa using h3
  refine ⟨hsa, hsb, (Rat.squarefree_squarefreePart
    (Int.cast_ne_zero.mpr h.isFundamentalDiscr_self.ne_zero)).neg, ha, hb, fun h3 ↦ ?_, hsol, ?_,
    ?_, ?_⟩
  · rw [hmul, neg_eq_iff_eq_neg, Int.mul_eq_neg_one_iff_eq_one_or_neg_one] at h3
    exact h3.elim (fun h3 ↦ ha h3.1) fun h3 ↦ hb h3.2
  · rw [hmul, hneg hsa.ne_zero hsb.ne_zero, hsol]
  · rw [hmul, mul_comm, hneg hsb.ne_zero hsa.ne_zero, conicSymbol_comm, hsol]
  · rw [h1.fundamentalDiscriminant_squarefreePart, h2.fundamentalDiscriminant_squarefreePart,
      Int.isCoprime_iff_gcd_eq_one.mp h.isCoprime, Nat.cast_one, Int.one_gcd]

/-- **The Rédei symbol `[d₁, d₂, -d]` of a decomposition of the second kind vanishes.** Let `d₁` be
of the second kind, let `a` and `b` be the squarefree parts of `d₁` and `D / d₁`, and let `d = ab`
be that of `D`. Then every field minimally ramified for `(a, b)` has Rédei value `0` at `-d`. -/
theorem redeiValue_neg_squarefreePart_eq_zero (h : IsSecondKind D d₁) {F : Type*} [Field F]
    [Algebra ℚ F] (hF : IsMinRamified (d₁ : ℚ).squarefreePart ((D / d₁ : ℤ) : ℚ).squarefreePart F) :
    redeiValue F (-(D : ℚ).squarefreePart) = 0 := by
  obtain ⟨x, y, z, hxyz⟩ := isMinRamified_iff.mp hF
  have hadm := h.isRedeiAdmissible
  rw [h.squarefreePart_eq_mul]
  refine hxyz.isConicFieldOf.redeiValue_neg_mul_eq_zero hadm.squarefree₁ hadm.squarefree₂
    fun p _ ↦ ?_
  rw [← h.dvd.squarefreePart_intCast_eq]
  exact h.isUnramifiedOverQuadAt hF p

end Int.IsSecondKind

/-! ### Example -/

/-- As `41 ≡ 1 mod 5` and `5 ≡ 13² mod 41`, the decomposition `205 = 5 · 41` is of the second kind.
So the Rédei symbol `[5, 41, -205]` vanishes: every field minimally ramified for `(5, 41)` has Rédei
value `0` at `-205`. -/
example {F : Type*} [Field F] [Algebra ℚ F] (hF : IsMinRamified 5 41 F) :
    redeiValue F (-205) = 0 := by
  have h5 : Nat.Prime 5 := by norm_num
  have h41 : Nat.Prime 41 := by norm_num
  have h : Int.IsSecondKind (5 * 41) 5 := by
    refine Int.isSecondKind_mul_iff.mpr ⟨by decide +kernel, by decide +kernel, by decide, by decide,
      fun p hp hpd ↦ ?_, fun p hp hpd ↦ ?_⟩
    · obtain rfl : p = 5 := (Nat.prime_dvd_prime_iff_eq hp h5).mp (by exact_mod_cast hpd)
      rw [kroneckerSym_eq_jacobiSym _ (by decide)]
      norm_num
    · obtain rfl : p = 41 := (Nat.prime_dvd_prime_iff_eq hp h41).mp (by exact_mod_cast hpd)
      rw [kroneckerSym_eq_jacobiSym _ (by decide)]
      norm_num
  have h1 : ((5 : ℤ) : ℚ).squarefreePart = 5 :=
    Rat.squarefreePart_intCast_of_squarefree (Nat.prime_iff_prime_int.mp h5).squarefree
  have h2 : ((5 * 41 / 5 : ℤ) : ℚ).squarefreePart = 41 :=
    Rat.squarefreePart_intCast_of_squarefree (Nat.prime_iff_prime_int.mp h41).squarefree
  have h3 := h.redeiValue_neg_squarefreePart_eq_zero (F := F) (by rwa [h1, h2])
  rwa [h.squarefreePart_eq_mul, h1, h2] at h3
