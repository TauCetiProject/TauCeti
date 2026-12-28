/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PELData
public import TauCeti.NumberTheory.NumberField.CMField.SafePlace

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.NumberField.CMField.Different
import TauCeti.NumberTheory.NumberField.CMField.Split.ImaginaryQuadratic
import TauCeti.NumberTheory.NumberField.CMField.Split.PlaceAvoidance
import TauCeti.NumberTheory.NumberField.CMType.Induced.Quadratic
import TauCeti.NumberTheory.NumberField.CMType.InverseDifferent
import TauCeti.NumberTheory.NumberField.Cyclotomic.PrimesOverBound
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.SmoothNumbers.FactoredNumbers
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Existence of PEL data good at all safe places

Let `K₀ ⊆ E` be CM number fields with `K₀` imaginary quadratic (`[K₀ : ℚ] = 2`), and let
`β₀ ∈ 𝓞 K₀` satisfy `conj β₀ = 1 - β₀` (for instance `K₀ = ℚ(√-d)` with `d ≡ 3 (mod 4)` and
`β₀ = (1 + √-d) / 2`). Assume that `E` contains a primitive `5040`-th root of unity or, more
generally, that
* `𝓞 E` contains a unit `γ` with `conj γ = -γ`, for instance a square root of `-1`, and
* every finite place `w` of `E` above a split place of `K₀` shares that place with a second place
  `v ≠ w` of `E`, for instance because every rational prime has more than two primes of `𝓞 E` above
  it.

(Together with `conj β₀ = 1 - β₀`, the existence of such a unit `γ` already forces the relative
different `𝔇_{E/E⁺}` of `E` over its maximal real subfield to be trivial.)

Given a complex embedding `σ : E →+* ℂ`, a nonempty finite index type `n`, and a finite set `B` of
finite places of `E`, this file constructs a CM type `Φ` of `E` containing `σ` whose other
embeddings restrict to `star (σ|_{K₀})` on `K₀`, and a positive integer `N` lying in no place of
`B`, such that every nonzero level `𝔑 ∈ 𝓞 E` divisible by `N` carries PEL data
`D : TauCeti.PELData E Φ ⟨σ, hσ⟩ n` with `D.beta = β₀` and `D.level = 𝔑` that are good
(`TauCeti.PELData.IsGoodAt`) at every finite place safe for `𝔑` and `β₀` (`TauCeti.IsSafePlace`).

The construction combines four ingredients with `TauCeti.exists_forall_dvd_exists_pelData` and
`TauCeti.eventually_hasPadding`:

* **Prescribed CM type** (`TauCeti.CMType.exists_mem_and_forall_ne_comp_eq_star`): start from the
  CM type of `E` induced by `{star (σ|_{K₀})}` on `K₀` and flip the single pair `{σ, star σ}`.
* **Purely imaginary parameter in the inverse different**
  (`TauCeti.exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one`): given a unit `γ` of
  `𝓞 E` with `conj γ = -γ`, trivial relative different `𝔇_{E/E⁺} = ⊤`, and `s ≠ 0`, construct a
  purely imaginary `ξ` in the inverse different with positive imaginary parts under `Φ` and
  `m ξ = s c - 1`.
* **Splitting bound**: when `E` contains a primitive `5040`-th root of unity, every rational prime
  has more than two primes of `𝓞 E` above it
  (`IsPrimitiveRoot.four_lt_ncard_primesOver_of_5040`), so above the place `u` of `K₀` below a safe
  place `w` there is a second place `v ≠ w`
  (`IsDedekindDomain.HeightOneSpectrum.exists_liesOver_notMem_and_conjPlace_notMem`).
* **Goodness at safe places** (`TauCeti.PELData.isGoodAt_of_isSafePlace`): a safe place `w` not
  containing `#T`, with a second place `v ≠ w` above `w ∩ 𝓞 K₀`, is good for `D`.

## Main results

* `TauCeti.PELData.isGoodAt_of_isSafePlace`: PEL data with `β = β₀` are good at every safe place
  not containing `#T` that shares its place of `K₀` with another place of `E`.
* `TauCeti.exists_pelData_isGoodAt_of_isSafePlace`: existence of PEL data good at all safe places,
  under the explicit arithmetic hypotheses on `E`.
* `TauCeti.exists_pelData_isGoodAt_of_isSafePlace_of_isPrimitiveRoot`: specialization to a CM
  field containing a primitive `5040`-th root of unity.

## References

* Adapted from `Lib/Shimura/IntegralModel/PELDataExistence.lean`
  (`New.Variety.pel_good_of_safe`, `New.Variety.exists_forall_dvd_exists_isSafeGoodPEL`,
  `New.Variety.exists_pel`) and `Lib/GaloisRep/Main/QuadraticStep.lean`
  (`New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne`) in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (Apache 2.0, Copyright 2026 Anthropic, PBC). The construction of `TauCeti.PELData` delegates to
  `TauCeti.exists_forall_dvd_exists_pelData`.
-/

public section

noncomputable section

open Filter Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.IsCMField

namespace TauCeti

/-! ### Goodness of PEL data at safe places -/

section GoodAtSafe

variable {K₀ E : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀]
  [Field E] [NumberField E] [Algebra K₀ E]

/-- At a safe place `w` for `𝔑` and `β₀`, `(𝔑)` is coprime to `w * (p, conj β₀ - b)`. -/
private theorem span_level_sup_mul_eq_top (hK₀ : Module.finrank ℚ K₀ = 2) {β₀ : 𝓞 K₀}
    {𝔑 : 𝓞 E} {w : HeightOneSpectrum (𝓞 E)}
    (hw : IsSafePlace β₀ (Ideal.span {𝔑}) w) {p : ℕ} (hp : p.Prime)
    (hup : (w.under (𝓞 K₀)).asIdeal.under ℤ = Ideal.span {(p : ℤ)}) {b : ℤ}
    (hb : β₀ - b ∈ (w.under (𝓞 K₀)).asIdeal)
    (hcop : IsCoprime (β₀ - b) (ringOfIntegersComplexConj K₀ (β₀ - b))) :
    Ideal.span {𝔑} ⊔
      w.asIdeal * Ideal.span {(p : 𝓞 E),
        algebraMap (𝓞 K₀) (𝓞 E) (ringOfIntegersComplexConj K₀ β₀) - b} = ⊤ := by
  by_contra hne_top
  obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
  have hP_prime : P.IsPrime := hP_max.isPrime
  have hlevP : Ideal.span {𝔑} ≤ P := le_sup_left.trans hle
  rcases hP_prime.mul_le.mp (le_sup_right.trans hle) with hwP | hgenP
  · exact hw.not_le ((w.isMaximal.eq_of_le hP_prime.ne_top hwP) ▸ hlevP)
  · have hP_ne_bot : P ≠ ⊥ := by
      rintro rfl
      exact hw.not_le (hlevP.trans bot_le)
    let P' : HeightOneSpectrum (𝓞 E) := ⟨P, hP_prime, hP_ne_bot⟩
    have hpP : (p : 𝓞 E) ∈ P := hgenP (Ideal.subset_span (Set.mem_insert _ _))
    have hconjP : algebraMap (𝓞 K₀) (𝓞 E) (ringOfIntegersComplexConj K₀ β₀) - b ∈ P :=
      hgenP (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have : P'.asIdeal.LiesOver ((w.under (𝓞 K₀)).asIdeal.under ℤ) := by
      have : Fact p.Prime := ⟨hp⟩
      rw [hup]
      exact (NumberField.liesOver_span_natCast_iff hP_prime.ne_top).mpr hpP
    rcases under_eq_or_under_eq_conjPlace_of_finrank_eq_two hK₀ (w.under (𝓞 K₀)) (v := P') with
      hPu | hPcu
    · have hstar_mem : ringOfIntegersComplexConj K₀ (β₀ - b) ∈ (w.under (𝓞 K₀)).asIdeal := by
        rw [← hPu]
        exact Ideal.mem_comap.mpr (by simpa using hconjP)
      exact (w.under (𝓞 K₀)).isPrime.notMem_of_isCoprime_of_mem hcop hb hstar_mem
    · exact hw.not_le_of_under_eq P' hPcu hlevP

/-- **PEL data with `β = β₀` are good at safe places.** Let `K₀ ⊆ E` be CM fields with
`[K₀ : ℚ] = 2`, `β₀ ∈ 𝓞 K₀`, `D : PELData E Φ φ₀ n` with `D.beta = β₀`, and `w` a finite place of
`E` safe for `D.level` and `β₀` (`TauCeti.IsSafePlace`). If `#D.dualTorsion` does not lie in `w`
(which also forces `D.paddedNorm ∉ w`), and some second place `v ≠ w` of `E` lies over the same
place of `K₀` as `w`, then `D` is good at `w`. -/
theorem PELData.isGoodAt_of_isSafePlace [IsCMField E] {Φ : CMType E} {φ₀ : Φ} {n : Type*}
    [Fintype n] (hK₀ : Module.finrank ℚ K₀ = 2) {β₀ : 𝓞 K₀} (D : PELData E Φ φ₀ n)
    (hβ : D.beta = algebraMap (𝓞 K₀) (𝓞 E) β₀) {w : HeightOneSpectrum (𝓞 E)}
    (hw : IsSafePlace β₀ (Ideal.span {D.level}) w)
    (hT : (Nat.card D.dualTorsion : 𝓞 E) ∉ w.asIdeal)
    (hv : ∃ v : HeightOneSpectrum (𝓞 E), v ≠ w ∧ v.under (𝓞 K₀) = w.under (𝓞 K₀)) :
    D.IsGoodAt w.asIdeal := by
  have hr : (D.paddedNorm : 𝓞 E) ∉ w.asIdeal := fun h ↦
    hT (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast D.paddedNorm_dvd_natCard_dualTorsion) h)
  let u : HeightOneSpectrum (𝓞 K₀) := w.under (𝓞 K₀)
  obtain ⟨b, hb, hcop⟩ := hw.exists_sub_intCast_mem
  obtain ⟨v, hvw, hvu⟩ := hv
  let p : ℕ := rationalPrimeBelow u
  have hp : p.Prime := prime_rationalPrimeBelow u
  have hup : u.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := under_eq_span_rationalPrimeBelow u
  have hp_mem_u : (p : 𝓞 K₀) ∈ u.asIdeal :=
    Ideal.dvd_span_singleton.mp u.asIdeal_dvd_span_singleton_rationalPrimeBelow
  have hconj_map : ringOfIntegersComplexConj E D.beta =
      algebraMap (𝓞 K₀) (𝓞 E) (ringOfIntegersComplexConj K₀ β₀) := by
    simpa only [hβ, complexConj_smul_eq_ringOfIntegersComplexConj] using
      complexConj_smul_algebraMap_ringOfIntegers E β₀
  have hcop_E : IsCoprime (D.beta - b) (ringOfIntegersComplexConj E D.beta - b) := by
    simpa only [map_sub, map_intCast, ← hβ, ← hconj_map] using hcop.map (algebraMap (𝓞 K₀) (𝓞 E))
  have hp_mem_v : (p : 𝓞 E) ∈ v.asIdeal := by
    have : (p : 𝓞 K₀) ∈ (v.under (𝓞 K₀)).asIdeal := hvu.symm ▸ hp_mem_u
    simpa using Ideal.mem_comap.mp this
  have hβ_mem_v : D.beta - b ∈ v.asIdeal := by
    have : β₀ - b ∈ (v.under (𝓞 K₀)).asIdeal := hvu.symm ▸ hb
    simpa [hβ] using Ideal.mem_comap.mp this
  refine ⟨hr, hT, p, b, hp, by simpa using Ideal.mem_comap.mp hp_mem_u,
    by simpa [hβ] using Ideal.mem_comap.mp hb, hcop_E, ?_, v,
    fun h ↦ hvw (HeightOneSpectrum.ext h), hp_mem_v, hβ_mem_v⟩
  rw [hconj_map]
  exact span_level_sup_mul_eq_top hK₀ hw hp hup hb hcop

end GoodAtSafe

/-! ### Existence of PEL data good at all safe places -/

section Existence

variable {K₀ E : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀]
  [Field E] [NumberField E] [IsCMField E] [Algebra K₀ E]

/-- The conditions on `β = algebraMap (𝓞 K₀) (𝓞 E) β₀` required by
`TauCeti.exists_forall_dvd_exists_pelData` when `conj β₀ = 1 - β₀` and every `φ ∈ Φ` other than
`σ` restricts to `star (σ|_{K₀})` on `K₀`. -/
private theorem beta_pel_conditions {Φ : CMType E} {σ : E →+* ℂ} (hσ : σ ∈ Φ)
    (hΦ_restrict : ∀ φ : Φ, φ ≠ ⟨σ, hσ⟩ →
      (φ : E →+* ℂ).comp (algebraMap K₀ E) = star (σ.comp (algebraMap K₀ E)))
    {β₀ : 𝓞 K₀} (hβ₀ : ringOfIntegersComplexConj K₀ β₀ = 1 - β₀) :
    let β : 𝓞 E := algebraMap (𝓞 K₀) (𝓞 E) β₀
    ringOfIntegersComplexConj E β = 1 - β ∧
      ∀ φ : Φ, φ ≠ ⟨σ, hσ⟩ →
        (φ : E →+* ℂ) β = (σ : E →+* ℂ) (ringOfIntegersComplexConj E β) := by
  let β : 𝓞 E := algebraMap (𝓞 K₀) (𝓞 E) β₀
  have hβ_conj : ringOfIntegersComplexConj E β = 1 - β := by
    simpa only [complexConj_smul_eq_ringOfIntegersComplexConj, hβ₀, map_sub, map_one] using
      complexConj_smul_algebraMap_ringOfIntegers E β₀
  refine ⟨hβ_conj, fun φ hφ ↦ ?_⟩
  have hcomp := RingHom.congr_fun (hΦ_restrict φ hφ) (β₀ : K₀)
  have h1 : ((φ : E →+* ℂ) (β : E)) = (φ : E →+* ℂ).comp (algebraMap K₀ E) (β₀ : K₀) := by
    simp [β, RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  have h2 : (σ : E →+* ℂ) ((ringOfIntegersComplexConj E β : 𝓞 E) : E) =
      star (σ.comp (algebraMap K₀ E)) (β₀ : K₀) := by
    rw [coe_ringOfIntegersComplexConj, complexEmbedding_complexConj]
    simp [β, RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  rw [h1, hcomp, h2]

/-- A natural number coprime to `m!` lies in no finite place of `E` of absolute norm at most
`m`. -/
private theorem natCast_notMem_of_coprime_factorial {E : Type*} [Field E] [NumberField E]
    {m N : ℕ} (hN : m.factorial.Coprime N) {w : HeightOneSpectrum (𝓞 E)}
    (hw : Ideal.absNorm w.asIdeal ≤ m) : (N : 𝓞 E) ∉ w.asIdeal := by
  have hpos : 0 < Ideal.absNorm w.asIdeal :=
    Nat.pos_of_ne_zero (by simp [Ideal.absNorm_eq_zero_iff, w.ne_bot])
  exact natCast_notMem_of_coprime_absNorm w.isPrime.ne_top
    (hN.of_dvd_left (Nat.dvd_factorial hpos hw)).symm

/-- If neither `k` nor `r` lies in the finite place `w`, then no divisor of `(k (r²)^d)^e` lies
in `w`. This is applied to `#T`, using the bound of
`TauCeti.exists_forall_dvd_exists_pelData`. -/
private theorem natCast_notMem_of_dvd_mul_sq_pow_pow {E : Type*} [Field E]
    {w : HeightOneSpectrum (𝓞 E)} {t k r d e : ℕ} (ht : t ∣ (k * (r ^ 2) ^ d) ^ e)
    (hk : (k : 𝓞 E) ∉ w.asIdeal) (hr : (r : 𝓞 E) ∉ w.asIdeal) : (t : 𝓞 E) ∉ w.asIdeal := by
  intro hmem
  have hprod : ((k * (r ^ 2) ^ d) ^ e : 𝓞 E) ∈ w.asIdeal := by
    exact_mod_cast w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast ht) hmem
  rcases w.isPrime.mem_or_mem (w.isPrime.mem_of_pow_mem _ hprod) with h | h
  · exact hk h
  · exact hr (w.isPrime.mem_of_pow_mem 2 (w.isPrime.mem_of_pow_mem _ h))

/-- **Existence of PEL data good at all safe places.** Let `K₀ ⊆ E` be CM number fields with
`[K₀ : ℚ] = 2`, `β₀ ∈ 𝓞 K₀` with `conj β₀ = 1 - β₀`, `n` a nonempty finite type, `σ : E →+* ℂ`,
and `B` a finite set of finite places of `E`. Assume `𝓞 E` contains a unit `γ`
with `conj γ = -γ`, and every finite place `w` of `E` above a split place of `K₀` shares that place
with a second place `v ≠ w` of `E`. Then there are a CM type `Φ` of `E` containing `σ` whose other
embeddings restrict to `star (σ|_{K₀})` on `K₀`, and a positive integer `N` lying in no place of
`B`, such that every nonzero `𝔑 ∈ 𝓞 E` divisible by `N` carries PEL data of rank `#n` with `β = β₀`
and level `𝔑` that are good at every finite place safe for `𝔑` and `β₀`. -/
theorem exists_pelData_isGoodAt_of_isSafePlace (hK₀ : Module.finrank ℚ K₀ = 2) {β₀ : 𝓞 K₀}
    (hβ₀ : ringOfIntegersComplexConj K₀ β₀ = 1 - β₀) (n : Type*) [Fintype n] [Nonempty n]
    {γ : 𝓞 E} (hγ : IsUnit γ) (hγ_conj : ringOfIntegersComplexConj E γ = -γ)
    (hsplit : ∀ w : HeightOneSpectrum (𝓞 E), (w.under (𝓞 K₀)).conjPlace ≠ w.under (𝓞 K₀) →
      ∃ v : HeightOneSpectrum (𝓞 E), v ≠ w ∧ v.under (𝓞 K₀) = w.under (𝓞 K₀))
    (σ : E →+* ℂ) (B : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ (Φ : CMType E) (hσ : σ ∈ Φ),
      (∀ φ : Φ, φ ≠ ⟨σ, hσ⟩ →
        (φ : E →+* ℂ).comp (algebraMap K₀ E) = star (σ.comp (algebraMap K₀ E))) ∧
      ∃ N : ℕ, 0 < N ∧ (∀ w ∈ B, (N : 𝓞 E) ∉ w.asIdeal) ∧
        ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → (N : 𝓞 E) ∣ 𝔑 →
          ∃ D : PELData E Φ ⟨σ, hσ⟩ n,
            D.beta = algebraMap (𝓞 K₀) (𝓞 E) β₀ ∧ D.level = 𝔑 ∧
            ∀ w : HeightOneSpectrum (𝓞 E),
              IsSafePlace β₀ (Ideal.span {𝔑}) w → D.IsGoodAt w.asIdeal := by
  obtain ⟨Φ, hσ, hΦ_restrict⟩ := CMType.exists_mem_and_forall_ne_comp_eq_star hK₀ σ
  obtain ⟨hβ_conj, hβΦ⟩ := beta_pel_conditions hσ hΦ_restrict hβ₀
  let β : 𝓞 E := algebraMap (𝓞 K₀) (𝓞 E) β₀
  have hdiff : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ :=
    differentIdeal_eq_top_of_add_ringOfIntegersComplexConj_eq_one hγ hγ_conj
      (by rw [hβ_conj, add_sub_cancel])
  obtain ⟨r₀, hr₀⟩ :=
    ((eventually_hasPadding E 1).and (eventually_hasPadding E β)).exists_forall_of_atTop
  -- `s` is a factorial, so that it is even, at least `r₀`, and divisible by `N(w)` for `w ∈ B`.
  let s : ℕ := Nat.factorial (r₀ + B.sup (fun w ↦ Ideal.absNorm w.asIdeal) + 2)
  have hs_ge : r₀ + B.sup (fun w ↦ Ideal.absNorm w.asIdeal) + 2 ≤ s := Nat.self_le_factorial _
  have h2_dvd_s : 2 ∣ s := Nat.dvd_factorial (by norm_num) (by omega)
  -- The padding `r = s + 1` and the numerator `κ = s c - 1` of `ξ` are coprime to `s`, hence odd.
  let r : ℕ := s + 1
  have hr_cop : s.Coprime r := by simp [r]
  obtain ⟨ξ, c, hξ_conj, hξ_im, hξ_int, m, hm, hmξ⟩ :=
    exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one Φ hγ hγ_conj hdiff
      (Nat.factorial_ne_zero _)
  let κ : 𝓞 E := (s : 𝓞 E) * c - 1
  have hκ_cop : s.Coprime (Ideal.absNorm (Ideal.span {κ})) :=
    (Ideal.absNorm_coprime_of_isCoprime_span_natCast ((Ideal.isCoprime_span_singleton_iff _ _).mpr
      ⟨-1, c, by simp only [κ]; ring⟩)).symm
  have hκ_odd : Odd (Ideal.absNorm (Ideal.span {κ})) := (hκ_cop.of_dvd_left h2_dvd_s).odd_of_left
  obtain ⟨N₀, hN₀_pos, hN₀_pf, hN₀_pel⟩ :=
    exists_forall_dvd_exists_pelData (Φ := Φ) (φ₀ := ⟨σ, hσ⟩) n hβ_conj hβΦ hξ_conj hξ_im
      hξ_int hm hmξ hκ_odd ((hr_cop.of_dvd_left h2_dvd_s).odd_of_left)
      (hr₀ r (by omega)).1 (hr₀ r (by omega)).2
  -- `N` includes the factor `r N(κ)`, so that safe places for levels divisible by `N` avoid `#T`.
  let N : ℕ := r * Ideal.absNorm (Ideal.span {κ}) * N₀
  have hN_cop : s.Coprime N :=
    (hr_cop.mul_right hκ_cop).mul_right (Nat.coprime_of_mem_factoredNumbers
      (Nat.mem_factoredNumbers_of_primeFactors_subset hN₀_pos.ne' hN₀_pf)
      (hr_cop.mul_right hκ_cop)).symm
  refine ⟨Φ, hσ, hΦ_restrict, N, mul_pos (mul_pos (by omega) hκ_odd.pos) hN₀_pos,
    fun w hwB ↦ ?_, fun 𝔑 h𝔑 hN𝔑 ↦ ?_⟩
  · -- `N` is coprime to `s`, which is the factorial of a number that is at least `N(w)`.
    have := Finset.le_sup (f := fun w : HeightOneSpectrum (𝓞 E) ↦ Ideal.absNorm w.asIdeal) hwB
    exact natCast_notMem_of_coprime_factorial hN_cop (by omega)
  · -- A safe place `w` does not contain the divisors `r` and `N(κ)` of `N`, so not `#T` either.
    obtain ⟨D, hDβ, hDlev, -, -, hDT⟩ :=
      hN₀_pel 𝔑 h𝔑 ((Nat.cast_dvd_cast (dvd_mul_left N₀ _)).trans hN𝔑)
    refine ⟨D, hDβ, hDlev, fun w hw ↦ ?_⟩
    have hnot {a : ℕ} (ha : a ∣ N) : (a : 𝓞 E) ∉ w.asIdeal := fun hmem ↦
      hw.not_le ((Ideal.span_singleton_le_iff_mem _).mpr
        (w.asIdeal.mem_of_dvd ((Nat.cast_dvd_cast ha).trans hN𝔑) hmem))
    have hwT : (Nat.card D.dualTorsion : 𝓞 E) ∉ w.asIdeal :=
      natCast_notMem_of_dvd_mul_sq_pow_pow hDT
        (hnot ((dvd_mul_left _ r).trans (dvd_mul_right _ _)))
        (hnot ((dvd_mul_right r _).trans (dvd_mul_right _ _)))
    exact D.isGoodAt_of_isSafePlace hK₀ hDβ (hDlev ▸ hw) hwT (hsplit w hw.conjPlace_under_ne)

/-- **Existence of PEL data good at all safe places, under a primitive `5040`-th root of unity.**
Specialization of `TauCeti.exists_pelData_isGoodAt_of_isSafePlace` to a CM field `E` containing a
primitive `5040`-th root of unity. -/
theorem exists_pelData_isGoodAt_of_isSafePlace_of_isPrimitiveRoot
    (hK₀ : Module.finrank ℚ K₀ = 2) {β₀ : 𝓞 K₀}
    (hβ₀ : ringOfIntegersComplexConj K₀ β₀ = 1 - β₀) (n : Type*) [Fintype n] [Nonempty n]
    {ζ : E} (hζ : IsPrimitiveRoot ζ 5040) (σ : E →+* ℂ) (B : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ (Φ : CMType E) (hσ : σ ∈ Φ),
      (∀ φ : Φ, φ ≠ ⟨σ, hσ⟩ →
        (φ : E →+* ℂ).comp (algebraMap K₀ E) = star (σ.comp (algebraMap K₀ E))) ∧
      ∃ N : ℕ, 0 < N ∧ (∀ w ∈ B, (N : 𝓞 E) ∉ w.asIdeal) ∧
        ∀ 𝔑 : 𝓞 E, 𝔑 ≠ 0 → (N : 𝓞 E) ∣ 𝔑 →
          ∃ D : PELData E Φ ⟨σ, hσ⟩ n,
            D.beta = algebraMap (𝓞 K₀) (𝓞 E) β₀ ∧ D.level = 𝔑 ∧
            ∀ w : HeightOneSpectrum (𝓞 E),
              IsSafePlace β₀ (Ideal.span {𝔑}) w → D.IsGoodAt w.asIdeal := by
  have h₄ : IsPrimitiveRoot (ζ ^ 1260) 4 := hζ.pow (by norm_num) (by norm_num)
  have hγ := h₄.toInteger_isPrimitiveRoot.sq_eq_neg_one
  refine exists_pelData_isGoodAt_of_isSafePlace hK₀ hβ₀ n
    (h₄.toInteger_isPrimitiveRoot.isUnit (by norm_num))
    (ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one hγ) (fun w _ ↦ ?_) σ B
  -- More than two primes of `𝓞 E` lie above the rational prime below `w`.
  have : Fact (rationalPrimeBelow (w.under (𝓞 K₀))).Prime := ⟨prime_rationalPrimeBelow _⟩
  obtain ⟨v, hv_over, hv_ne, -⟩ := exists_liesOver_notMem_and_conjPlace_notMem hK₀
    (w.under (𝓞 K₀)) {w} (by
      rw [Finset.card_singleton, mul_one, under_eq_span_rationalPrimeBelow]
      exact lt_trans (by decide) hζ.four_lt_ncard_primesOver_of_5040)
  exact ⟨v, Finset.notMem_singleton.mp hv_ne, under_eq_iff_liesOver.mpr hv_over⟩

end Existence

end TauCeti
