/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMField.PELData
public import TauCeti.NumberTheory.NumberField.CMField.SafePlace

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.NumberField.CMField.Different
import TauCeti.NumberTheory.NumberField.CMField.Split.ImaginaryQuadratic
import TauCeti.NumberTheory.NumberField.CMField.Split.PlaceAvoidance
import TauCeti.NumberTheory.NumberField.CMType.Generalized.PositiveCone
import TauCeti.NumberTheory.NumberField.Cyclotomic.PrimesOverBound
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.SmoothNumbers.FactoredNumbers
import TauCeti.RingTheory.Algebraic.Denominator
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Existence of PEL data good at all safe places

Let `K₀ ⊆ E` be CM number fields with `K₀` imaginary quadratic (`[K₀ : ℚ] = 2`), and let
`β₀ ∈ 𝓞 K₀` satisfy `conj β₀ = 1 - β₀` (for instance `K₀ = ℚ(√-d)` with `d ≡ 3 (mod 4)` and
`β₀ = (1 + √-d) / 2`). Assume that `E` contains a primitive `5040`-th root of unity or, more
generally, that
* `E` contains a square root `γ` of `-1`,
* the relative different `𝔇_{E/E⁺}` of `E` over its maximal real subfield is trivial, and
* every rational prime has more than two primes of `𝓞 E` above it.

Given a complex embedding `σ : E →+* ℂ`, a nonempty finite index type `n`, and a finite set `B` of
finite places of `E`, this file constructs a CM type `Φ` of `E` containing `σ` whose other
embeddings restrict to `star (σ|_{K₀})` on `K₀`, and a positive integer `N` lying in no place of
`B`, such that every nonzero level `𝔑 ∈ 𝓞 E` divisible by `N` carries PEL data
`D : TauCeti.PELData E Φ ⟨σ, hσ⟩ n` with `D.beta = β₀` and `D.level = 𝔑` that are good
(`TauCeti.PELData.IsGoodAt`) at every finite place safe for `𝔑` and `β₀` (`TauCeti.IsSafePlace`).

The construction combines four ingredients with `TauCeti.exists_forall_dvd_exists_pelData` and
`TauCeti.eventually_hasPadding`:

* **Prescribed CM type** (`TauCeti.CMType.exists_mem_and_forall_ne_comp_eq_star`): start from the
  CM type of `E` induced by `{star (σ|_{K₀})}` on `K₀` and flip the single pair `{σ, star σ}`
  (`TauCeti.CMType.flipPair`).
* **Purely imaginary parameter in the inverse different**
  (`TauCeti.exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one`): given `γ ∈ 𝓞 E` with
  `γ ^ 2 = -1`, trivial relative different `𝔇_{E/E⁺} = ⊤`, and `s ≠ 0`, choose `a` in the inverse
  different of `E⁺` generating it modulo `s`, and shift `a * γ` by a large `s`-multiple of a
  purely imaginary integer from the positive imaginary cone of `Φ`
  (`TauCeti.GeneralizedCMType.positiveImaginaryCone_nonempty`).
* **Splitting bound**: every rational prime has more than two primes of `𝓞 E` above it, for
  instance when `E` contains a primitive `5040`-th root of unity
  (`IsPrimitiveRoot.four_lt_ncard_primesOver_of_5040`), so above the place `u` of `K₀` below a safe
  place `w` there is a second place `v ≠ w`
  (`IsDedekindDomain.HeightOneSpectrum.exists_liesOver_notMem_and_conjPlace_notMem`).
* **Goodness at safe places** (`TauCeti.PELData.isGoodAt_of_isSafePlace`): a safe place `w` not
  containing `r` or `#T`, with a second place `v ≠ w` above `w ∩ 𝓞 K₀`, is good for `D`.

## Main results

* `TauCeti.CMType.exists_mem_and_forall_ne_comp_eq_star`: existence of a CM type containing `σ`
  whose other embeddings restrict to `star (σ|_{K₀})` on an imaginary quadratic field `K₀`.
* `TauCeti.exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one`: existence of a purely
  imaginary `ξ` in the inverse different with positive imaginary parts under `Φ` and
  `m ξ = s c - 1` for some `m ∈ 𝔇_{E/ℚ}` and `c ∈ 𝓞 E`.
* `TauCeti.PELData.isGoodAt_of_isSafePlace`: PEL data with `β = β₀` are good at every safe place
  not containing `r` or `#T` that shares its place of `K₀` with another place of `E`.
* `TauCeti.exists_pelData_isGoodAt_of_isSafePlace`: existence of PEL data good at all safe places,
  under the explicit arithmetic hypotheses on `E`.
* `TauCeti.exists_pelData_isGoodAt_of_isSafePlace_of_isPrimitiveRoot`: specialization to a CM
  field containing a primitive `5040`-th root of unity.

## References

* Adapted from `Lib/Shimura/IntegralModel/PELDataExistence.lean`
  (`New.Variety.exists_cmBase_restrict_ne`, `New.Variety.exists_star_eq_neg_and_im_pos`,
  `New.Variety.pel_good_of_safe`, `New.Variety.exists_forall_dvd_exists_isSafeGoodPEL`,
  `New.Variety.exists_pel`) and `Lib/GaloisRep/Main/QuadraticStep.lean`
  (`New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne`) in the folder `grh` of
  https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
  (Apache 2.0, Copyright 2026 Anthropic, PBC). The choice of imaginary shift uses
  `TauCeti.GeneralizedCMType.positiveImaginaryCone_nonempty` instead of an adelic fundamental
  domain, and the construction of `TauCeti.PELData` delegates to
  `TauCeti.exists_forall_dvd_exists_pelData`.
-/

public section

noncomputable section

open Filter FractionalIdeal Ideal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti

/-! ### CM types with prescribed restriction to an imaginary quadratic subfield -/

section CMType

variable {K₀ E : Type*} [Field K₀] [CharZero K₀] [IsTotallyComplex K₀] [CommRing E] [Algebra K₀ E]

/-- **A CM type with prescribed base embedding and opposite restriction to `K₀`.** Let `K₀`
be an imaginary quadratic field, `E` a commutative `K₀`-algebra, and `σ : E →+* ℂ`. There is a CM
type `Φ` of `E` containing `σ` such that every other embedding `φ ∈ Φ` restricts to
`star (σ|_{K₀})` on `K₀`, and in particular differs from `σ` on `K₀`. -/
theorem CMType.exists_mem_and_forall_ne_comp_eq_star (hK₀ : Module.finrank ℚ K₀ = 2)
    (σ : E →+* ℂ) :
    ∃ (Φ : CMType E) (hσ : σ ∈ Φ),
      ∀ φ : Φ, φ ≠ ⟨σ, hσ⟩ →
        (φ : E →+* ℂ).comp (algebraMap K₀ E) = star (σ.comp (algebraMap K₀ E)) := by
  classical
  have : FiniteDimensional ℚ K₀ := .of_finrank_pos (by omega)
  have : NumberField K₀ := {}
  let ι : K₀ →+* E := algebraMap K₀ E
  let σ₀ : K₀ →+* ℂ := σ.comp ι
  have hσ₀_ne : star σ₀ ≠ σ₀ :=
    CMType.nonempty_iff.mp (CMType.nonempty_iff_isTotallyComplex.mpr inferInstance) σ₀
  let Φ₀ : CMType K₀ := CMType.ofPair (star σ₀) (by simpa using hσ₀_ne.symm)
    (NumberField.ComplexEmbedding.eq_or_eq_star_of_finrank_eq_two hK₀ (star σ₀))
  let Φ' : CMType E := Φ₀.induced ι
  have hstar : star σ ∈ Φ' := by
    simp only [Φ', Φ₀, CMType.mem_induced, CMType.mem_ofPair]
    rfl
  have hσ : σ ∈ Φ'.flipPair σ := by
    simpa [CMType.mem_flipPair] using hstar
  refine ⟨Φ'.flipPair σ, hσ, fun ⟨φ, hφ⟩ hne ↦ ?_⟩
  have hφσ : φ ≠ σ := fun h ↦ hne (Subtype.ext h)
  have hφ_mem : φ ∈ Φ' := by
    rcases eq_or_ne φ (star σ) with rfl | h
    · exact hstar
    · exact (CMType.mem_flipPair.mp hφ).mpr (by simp [hφσ, h])
  simpa [Φ', Φ₀, σ₀] using hφ_mem

end CMType

/-! ### Purely imaginary parameter in the inverse different -/

section InverseDifferentParam

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Every CM type `Φ` of a CM number field `E` has a purely imaginary algebraic integer `z₀ ∈ 𝓞 E`
with positive imaginary part under every embedding of `Φ`. -/
private theorem exists_ringOfIntegers_complexConj_eq_neg_and_im_pos (Φ : CMType E) :
    ∃ z₀ : 𝓞 E, complexConj E (z₀ : E) = -(z₀ : E) ∧
      ∀ φ : Φ, 0 < ((φ : E →+* ℂ) (z₀ : E)).im := by
  obtain ⟨w, hw⟩ := (GeneralizedCMType.ofCMType Φ).positiveImaginaryCone_nonempty
  rw [GeneralizedCMType.mem_positiveImaginaryCone_iff_complexConj_eq_neg] at hw
  obtain ⟨hw_conj, hw_im⟩ := hw
  let d : ℕ := Algebra.natDenominator w
  have hd_pos : 0 < d := Nat.pos_of_ne_zero
    (Algebra.natDenominator_ne_zero_of_isAlgebraic_rat (.of_finite ℚ w))
  let z₀ : 𝓞 E := ⟨d • w, Algebra.isIntegral_natDenominator_smul w⟩
  have hz₀ : (z₀ : E) = (d : E) * w := nsmul_eq_mul d w
  refine ⟨z₀, by rw [hz₀, map_mul, map_natCast, hw_conj, mul_neg], fun φ ↦ ?_⟩
  have hφ1 : GeneralizedCMType.ofCMType Φ (φ : E →+* ℂ) = 1 :=
    GeneralizedCMType.ofCMType_apply_eq_one_iff.mpr φ.property
  rw [hz₀, map_mul, map_natCast]
  simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hd_pos) (hw_im φ hφ1)

omit [IsCMField E] in
/-- Given `x : E`, `z₀ : 𝓞 E` with `Im φ(z₀) > 0` for all `φ ∈ Φ`, and `s ≠ 0`, some `k : ℕ`
satisfies `Im φ(x + s k z₀) > 0` for all `φ ∈ Φ`. -/
private theorem exists_nat_im_add_mul_pos (Φ : CMType E) (x : E) {z₀ : 𝓞 E}
    (hz₀_im : ∀ φ : Φ, 0 < ((φ : E →+* ℂ) (z₀ : E)).im) {s : ℕ} (hs : s ≠ 0) :
    ∃ k : ℕ, ∀ φ : Φ, 0 < ((φ : E →+* ℂ) (x + (s : E) * (k : E) * (z₀ : E))).im := by
  let _ : Fintype Φ := Fintype.ofFinite Φ
  have hΦ_ne : (Finset.univ : Finset Φ).Nonempty := by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (E →+* ℂ))
    by_cases hτ : τ ∈ Φ
    · exact ⟨⟨τ, hτ⟩, Finset.mem_univ _⟩
    · exact ⟨⟨star τ, by rwa [CMType.star_mem_iff]⟩, Finset.mem_univ _⟩
  let B : ℝ := Finset.univ.sup' hΦ_ne fun φ : Φ ↦
    |((φ : E →+* ℂ) x).im| / ((s : ℝ) * ((φ : E →+* ℂ) (z₀ : E)).im)
  obtain ⟨k, hk⟩ := exists_nat_gt B
  refine ⟨k, fun φ ↦ ?_⟩
  have hden : 0 < (s : ℝ) * ((φ : E →+* ℂ) (z₀ : E)).im :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)) (hz₀_im φ)
  have hlt : |((φ : E →+* ℂ) x).im| / ((s : ℝ) * ((φ : E →+* ℂ) (z₀ : E)).im) < k :=
    lt_of_le_of_lt (Finset.le_sup' (f := fun φ : Φ ↦
      |((φ : E →+* ℂ) x).im| / ((s : ℝ) * ((φ : E →+* ℂ) (z₀ : E)).im)) (Finset.mem_univ φ)) hk
  have hmul : |((φ : E →+* ℂ) x).im| < (k : ℝ) * ((s : ℝ) * ((φ : E →+* ℂ) (z₀ : E)).im) :=
    (div_lt_iff₀ hden).mp hlt
  have hneg : -((φ : E →+* ℂ) x).im < (s : ℝ) * (k : ℝ) * ((φ : E →+* ℂ) (z₀ : E)).im := by
    have := neg_le_abs ((φ : E →+* ℂ) x).im
    linarith
  have him_term : ((φ : E →+* ℂ) ((s : E) * (k : E) * (z₀ : E))).im =
      (s : ℝ) * (k : ℝ) * ((φ : E →+* ℂ) (z₀ : E)).im := by
    simp [Complex.mul_im]
  rw [map_add, Complex.add_im, him_term]
  linarith

/-- For a nonzero natural number `s` and a number field `F`, there exist `cF : 𝓞 F`,
`μ ∈ differentIdeal ℤ (𝓞 F)`, and `a ∈ dual ℤ ℚ 1` such that `s * cF + μ * a = 1` in `F`. -/
private theorem exists_add_mul_mem_dual_one_eq_one {F : Type*} [Field F] [NumberField F] {s : ℕ}
    (hs : s ≠ 0) :
    ∃ (cF μ : 𝓞 F) (a : F), μ ∈ differentIdeal ℤ (𝓞 F) ∧
      a ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      algebraMap (𝓞 F) F ((s : 𝓞 F) * cF) + algebraMap (𝓞 F) F μ * a = 1 := by
  let codiffF : FractionalIdeal (𝓞 F)⁰ F := dual ℤ ℚ 1
  have hsF : (Ideal.span {(s : 𝓞 F)} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [coeIdeal_ne_zero, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hs
  obtain ⟨μ₀, h_sum⟩ : ∃ μ₀ : F,
      (Ideal.span {(s : 𝓞 F)} : FractionalIdeal (𝓞 F)⁰ F) +
        spanSingleton (𝓞 F)⁰ μ₀ * codiffF = 1 :=
    IsDedekindDomain.exists_add_spanSingleton_mul_eq coeIdeal_le_one hsF
      (dual_ne_zero ℤ ℚ one_ne_zero)
  have h1_mem : (1 : F) ∈ (Ideal.span {(s : 𝓞 F)} : FractionalIdeal (𝓞 F)⁰ F) +
      spanSingleton (𝓞 F)⁰ μ₀ * codiffF := by
    rw [h_sum]
    exact FractionalIdeal.one_mem_one _
  rw [FractionalIdeal.mem_add] at h1_mem
  obtain ⟨x₁, hx₁, x₂, hx₂, hx_add⟩ := h1_mem
  obtain ⟨y₁, hy₁, rfl⟩ := (mem_coeIdeal _).mp hx₁
  obtain ⟨cF, rfl⟩ := Ideal.mem_span_singleton.mp hy₁
  obtain ⟨a, ha, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx₂
  have hμ₀_inv : μ₀ ∈ (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F), mem_inv_iff (dual_ne_zero ℤ ℚ one_ne_zero)]
    exact fun z hz ↦ (h_sum ▸ le_add_self) (mul_mem_mul (mem_spanSingleton_self _ _) hz)
  obtain ⟨μ, hμ, rfl⟩ := (mem_coeIdeal _).mp hμ₀_inv
  exact ⟨cF, μ, a, hμ, ha, hx_add⟩

/-- **Existence of a purely imaginary parameter `ξ` in the inverse different.** Given a CM type `Φ`
of `E`, an integer `γ ∈ 𝓞 E` with `γ ^ 2 = -1`, trivial relative different
`differentIdeal (𝓞 E⁺) (𝓞 E) = ⊤`, and `s ≠ 0`, there exist `ξ ∈ E`, `c ∈ 𝓞 E`, and
`m ∈ differentIdeal ℤ (𝓞 E)` such that:
* `conj ξ = -ξ` and `Im φ(ξ) > 0` for every `φ ∈ Φ`;
* `ξ` lies in the inverse different, i.e., `ψ_f(ξ u) = 1` for all `u ∈ Ô`;
* `m ξ = s c - 1`. -/
theorem exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one (Φ : CMType E) {γ : 𝓞 E}
    (hγ : γ ^ 2 = -1)
    (hdiff : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤) {s : ℕ} (hs : s ≠ 0) :
    ∃ (ξ : E) (c : 𝓞 E),
      complexConj E ξ = -ξ ∧
      (∀ φ : Φ, 0 < ((φ : E →+* ℂ) ξ).im) ∧
      (∀ u ∈ integralAdeles (𝓞 E) E, finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] ξ * u) = 1) ∧
      ∃ m ∈ differentIdeal ℤ (𝓞 E),
        algebraMap (𝓞 E) E (s * c - 1) = algebraMap (𝓞 E) E m * ξ := by
  let F := maximalRealSubfield E
  have hγ_conj : ringOfIntegersComplexConj E γ = -γ :=
    ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one hγ
  have hγ_sq_E : (γ : E) * (γ : E) = -1 := by
    have := congrArg (algebraMap (𝓞 E) E) hγ
    simpa [sq] using this
  obtain ⟨cF, μ, a, hμ, ha, hx_add⟩ := exists_add_mul_mem_dual_one_eq_one (F := F) hs
  obtain ⟨z₀, hz₀_conj, hz₀_im⟩ := exists_ringOfIntegers_complexConj_eq_neg_and_im_pos Φ
  obtain ⟨k, hk⟩ := exists_nat_im_add_mul_pos Φ (algebraMap F E a * (γ : E)) hz₀_im hs
  let ξ : E := algebraMap F E a * (γ : E) + (s : E) * (k : E) * (z₀ : E)
  let m : 𝓞 E := γ * algebraMap (𝓞 F) (𝓞 E) μ
  let c : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) cF + m * (k : 𝓞 E) * z₀
  refine ⟨ξ, c, ?_, hk, ?_, m, ?_, ?_⟩
  · have ha_conj : complexConj E (algebraMap F E a) = algebraMap F E a :=
      AlgEquiv.commutes (complexConj E) a
    have hγE : complexConj E (γ : E) = -(γ : E) := by
      rw [← coe_ringOfIntegersComplexConj, hγ_conj]; rfl
    simp only [ξ, map_add, map_mul, map_natCast, ha_conj, hγE, hz₀_conj]
    ring
  · have hγ_mem : (γ : E) ∈ dual (𝓞 F) F (1 : FractionalIdeal (𝓞 E)⁰ E) :=
      FractionalIdeal.one_le_dual_one (𝓞 F) F (coe_mem_one (𝓞 E)⁰ γ)
    have hξ_mem : ξ ∈ (dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E) :=
      Submodule.add_mem _ (by
        rw [← Algebra.smul_def]
        exact smul_mem_dual_one ℤ ℚ _ _ _ _ ha hγ_mem) (by
        have hint : (s : E) * (k : E) * (z₀ : E) =
            algebraMap (𝓞 E) E ((s : 𝓞 E) * (k : 𝓞 E) * z₀) := by simp
        rw [hint]
        exact FractionalIdeal.one_le_dual_one ℤ ℚ (coe_mem_one (𝓞 E)⁰ _))
    exact (forall_finiteAdeleAddChar_mul_eq_one_iff (algebraMap E 𝔸ᶠ[E] ξ)).mpr
      ((algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hξ_mem)
  · rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E), hdiff, top_mul]
    exact Ideal.mul_mem_left _ γ (Ideal.mem_map_of_mem _ hμ)
  · have hx_E : (s : E) * algebraMap (𝓞 F) E cF + algebraMap (𝓞 F) E μ * algebraMap F E a = 1 := by
      have h := congrArg (algebraMap F E) hx_add
      simp only [map_add, map_mul, map_natCast, map_one, ← IsScalarTower.algebraMap_apply] at h
      exact h
    simp only [c, m, ξ, map_sub, map_add, map_mul, map_natCast, map_one,
      ← IsScalarTower.algebraMap_apply]
    linear_combination hx_E - algebraMap (𝓞 F) E μ * algebraMap F E a * hγ_sq_E

end InverseDifferentParam

/-! ### Goodness of PEL data at safe places -/

section GoodAtSafe

variable {K₀ E : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀]
  [Field E] [NumberField E] [IsCMField E] [Algebra K₀ E]

/-- At a safe place `w` for `𝔑 ≠ 0` and `β₀`, `(𝔑)` is coprime to `w * (p, conj β - b)`. -/
private theorem span_level_sup_mul_eq_top (hK₀ : Module.finrank ℚ K₀ = 2) {β₀ : 𝓞 K₀}
    {𝔑 : 𝓞 E} (h𝔑 : 𝔑 ≠ 0) {w : HeightOneSpectrum (𝓞 E)}
    (hw : IsSafePlace β₀ (Ideal.span {𝔑}) w) {p : ℕ} (hp : p.Prime)
    (hup : (w.under (𝓞 K₀)).asIdeal.under ℤ = Ideal.span {(p : ℤ)}) {b : ℤ}
    (hb : β₀ - b ∈ (w.under (𝓞 K₀)).asIdeal)
    (hcop : IsCoprime (β₀ - b) (ringOfIntegersComplexConj K₀ (β₀ - b))) :
    Ideal.span {𝔑} ⊔
      w.asIdeal * Ideal.span {(p : 𝓞 E),
        ringOfIntegersComplexConj E (algebraMap (𝓞 K₀) (𝓞 E) β₀) - b} = ⊤ := by
  by_contra hne_top
  obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
  have hP_prime : P.IsPrime := hP_max.isPrime
  have hlevP : Ideal.span {𝔑} ≤ P := le_sup_left.trans hle
  rcases hP_prime.mul_le.mp (le_sup_right.trans hle) with hwP | hgenP
  · exact hw.not_le ((w.isMaximal.eq_of_le hP_prime.ne_top hwP) ▸ hlevP)
  · have hP_ne_bot : P ≠ ⊥ := fun h ↦
      h𝔑 (Ideal.mem_bot.mp (h ▸ hlevP (Ideal.mem_span_singleton_self _)))
    let P' : HeightOneSpectrum (𝓞 E) := ⟨P, hP_prime, hP_ne_bot⟩
    have hpP : (p : 𝓞 E) ∈ P := hgenP (Ideal.subset_span (Set.mem_insert _ _))
    have hconjP : ringOfIntegersComplexConj E (algebraMap (𝓞 K₀) (𝓞 E) β₀) - b ∈ P :=
      hgenP (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have : P'.asIdeal.LiesOver ((w.under (𝓞 K₀)).asIdeal.under ℤ) := by
      have : Fact p.Prime := ⟨hp⟩
      rw [hup]
      exact (NumberField.liesOver_span_natCast_iff hP_prime.ne_top).mpr hpP
    rcases under_eq_or_under_eq_conjPlace_of_finrank_eq_two hK₀ (w.under (𝓞 K₀)) (v := P') with
      hPu | hPcu
    · have hconj_map : ringOfIntegersComplexConj E (algebraMap (𝓞 K₀) (𝓞 E) β₀) =
          algebraMap (𝓞 K₀) (𝓞 E) (ringOfIntegersComplexConj K₀ β₀) :=
        complexConj_smul_algebraMap_ringOfIntegers E β₀
      have hstar_mem : ringOfIntegersComplexConj K₀ (β₀ - b) ∈ (w.under (𝓞 K₀)).asIdeal := by
        rw [← hPu]
        exact Ideal.mem_comap.mpr (by simpa [hconj_map] using hconjP)
      exact (w.under (𝓞 K₀)).isPrime.notMem_of_isCoprime_of_mem hcop hb hstar_mem
    · exact hw.not_le_of_under_eq P' hPcu hlevP

/-- **PEL data with `β = β₀` are good at safe places.** Let `K₀ ⊆ E` be CM fields with
`[K₀ : ℚ] = 2`, `β₀ ∈ 𝓞 K₀`, `D : PELData E Φ φ₀ n` with `D.beta = β₀`, and `w` a finite place of
`E` safe for `D.level` and `β₀` (`TauCeti.IsSafePlace`). If neither `D.paddedNorm` nor
`#D.dualTorsion` lies in `w`, and some second place `v ≠ w` of `E` lies over the same place of
`K₀` as `w`, then `D` is good at `w`. -/
theorem PELData.isGoodAt_of_isSafePlace {Φ : CMType E} {φ₀ : Φ} {n : Type*} [Fintype n]
    (hK₀ : Module.finrank ℚ K₀ = 2) {β₀ : 𝓞 K₀} (D : PELData E Φ φ₀ n)
    (hβ : D.beta = algebraMap (𝓞 K₀) (𝓞 E) β₀) {w : HeightOneSpectrum (𝓞 E)}
    (hw : IsSafePlace β₀ (Ideal.span {D.level}) w)
    (hr : (D.paddedNorm : 𝓞 E) ∉ w.asIdeal)
    (hT : (Nat.card D.dualTorsion : 𝓞 E) ∉ w.asIdeal)
    (hv : ∃ v : HeightOneSpectrum (𝓞 E), v ≠ w ∧ v.under (𝓞 K₀) = w.under (𝓞 K₀)) :
    D.IsGoodAt w.asIdeal := by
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
    rw [hβ]
    exact complexConj_smul_algebraMap_ringOfIntegers E β₀
  have hcop_E : IsCoprime (D.beta - b) (ringOfIntegersComplexConj E D.beta - b) := by
    have h := hcop.map (algebraMap (𝓞 K₀) (𝓞 E))
    rw [map_sub, map_intCast, map_sub, map_intCast, ← hβ, map_sub, map_intCast, ← hconj_map] at h
    exact h
  have hp_mem_v : (p : 𝓞 E) ∈ v.asIdeal := by
    have : (p : 𝓞 K₀) ∈ (v.under (𝓞 K₀)).asIdeal := hvu.symm ▸ hp_mem_u
    simpa using Ideal.mem_comap.mp this
  have hβ_mem_v : D.beta - b ∈ v.asIdeal := by
    have : β₀ - b ∈ (v.under (𝓞 K₀)).asIdeal := hvu.symm ▸ hb
    simpa [hβ] using Ideal.mem_comap.mp this
  refine ⟨hr, hT, p, b, hp, by simpa using Ideal.mem_comap.mp hp_mem_u,
    by simpa [hβ] using Ideal.mem_comap.mp hb, hcop_E, ?_, v,
    fun h ↦ hvw (HeightOneSpectrum.ext h), hp_mem_v, hβ_mem_v⟩
  rw [hβ]
  exact span_level_sup_mul_eq_top hK₀ D.level_ne_zero hw hp hup hb hcop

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
      (∀ φ : Φ, φ ≠ ⟨σ, hσ⟩ →
        (φ : E →+* ℂ) β = (σ : E →+* ℂ) (ringOfIntegersComplexConj E β)) ∧
      (σ : E →+* ℂ) (ringOfIntegersComplexConj E β) ≠ (σ : E →+* ℂ) β := by
  let β : 𝓞 E := algebraMap (𝓞 K₀) (𝓞 E) β₀
  have hβ_conj : ringOfIntegersComplexConj E β = 1 - β := by
    have h : ringOfIntegersComplexConj E β =
        algebraMap (𝓞 K₀) (𝓞 E) (ringOfIntegersComplexConj K₀ β₀) :=
      complexConj_smul_algebraMap_ringOfIntegers E β₀
    rw [h, hβ₀, map_sub, map_one]
  refine ⟨hβ_conj, fun φ hφ ↦ ?_, fun heq ↦ ?_⟩
  · have hcomp := RingHom.congr_fun (hΦ_restrict φ hφ) (β₀ : K₀)
    have h1 : ((φ : E →+* ℂ) (β : E)) = (φ : E →+* ℂ).comp (algebraMap K₀ E) (β₀ : K₀) := by
      simp [β, RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    have h2 : (σ : E →+* ℂ) ((ringOfIntegersComplexConj E β : 𝓞 E) : E) =
        star (σ.comp (algebraMap K₀ E)) (β₀ : K₀) := by
      rw [coe_ringOfIntegersComplexConj, complexEmbedding_complexConj]
      simp [β, RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
    rw [h1, hcomp, h2]
  · have hEq : ringOfIntegersComplexConj E β = β :=
      FaithfulSMul.algebraMap_injective (𝓞 E) E (σ.injective heq)
    have h2 : ((2 : ℕ) : 𝓞 E) * β = 1 := by
      push_cast
      linear_combination hβ_conj - hEq
    exact absurd (isUnit_natCast_iff_eq_one.mp (IsUnit.of_mul_eq_one β h2)) (by norm_num)

/-- If `t` divides `(k * (r ^ 2) ^ d) ^ e` and neither `r` nor `k` lies in a prime ideal `P`, then
`t ∉ P`. -/
private theorem natCast_notMem_of_dvd_mul_sq_pow_pow {R : Type*} [CommRing R] {P : Ideal R}
    (hP : P.IsPrime) {t k r d e : ℕ} (hdvd : t ∣ (k * (r ^ 2) ^ d) ^ e)
    (hr : (r : R) ∉ P) (hk : (k : R) ∉ P) : (t : R) ∉ P := by
  intro hmem
  have hprod_mem : ((k * (r ^ 2) ^ d) ^ e : R) ∈ P := by
    exact_mod_cast P.mem_of_dvd (Nat.cast_dvd_cast hdvd) hmem
  rcases hP.mem_or_mem (hP.mem_of_pow_mem _ hprod_mem) with h | h
  · exact hk h
  · exact hr (hP.mem_of_pow_mem 2 (hP.mem_of_pow_mem _ h))

/-- If `N` is coprime to `(m + sup_{w ∈ B} N(w) + 2)!`, then `N` lies in no place of `B`. -/
private theorem natCast_notMem_of_coprime_factorial {E : Type*} [Field E] [NumberField E]
    {B : Finset (HeightOneSpectrum (𝓞 E))} {m N : ℕ}
    (hcop : (Nat.factorial (m + B.sup (fun w ↦ Ideal.absNorm w.asIdeal) + 2)).Coprime N)
    {w : HeightOneSpectrum (𝓞 E)} (hwB : w ∈ B) : (N : 𝓞 E) ∉ w.asIdeal := by
  have hw_pos : 1 ≤ Ideal.absNorm w.asIdeal :=
    Nat.one_le_iff_ne_zero.mpr (by simp [Ideal.absNorm_eq_zero_iff, w.ne_bot])
  have hw_dvd : Ideal.absNorm w.asIdeal ∣
      Nat.factorial (m + B.sup (fun w ↦ Ideal.absNorm w.asIdeal) + 2) :=
    Nat.dvd_factorial hw_pos <|
      le_trans (Finset.le_sup (f := fun w : HeightOneSpectrum (𝓞 E) ↦ Ideal.absNorm w.asIdeal) hwB)
        (by omega)
  exact w.isPrime.notMem_of_isCoprime_of_mem (hcop.of_dvd_left hw_dvd).cast w.asIdeal.absNorm_mem

/-- **Existence of PEL data good at all safe places.** Let `K₀ ⊆ E` be CM number fields with
`[K₀ : ℚ] = 2`, `β₀ ∈ 𝓞 K₀` with `conj β₀ = 1 - β₀`, `n` a nonempty finite type, `σ : E →+* ℂ`,
and `B` a finite set of finite places of `E`. Assume `E` contains `γ ∈ 𝓞 E` with `γ ^ 2 = -1`, has
trivial relative different over `E⁺`, and has more than two primes above every rational prime.
Then there are a CM type `Φ` of `E` containing `σ` whose other embeddings restrict to
`star (σ|_{K₀})` on `K₀`, and a positive integer `N` lying in no place of `B`, such that every
nonzero `𝔑 ∈ 𝓞 E` divisible by `N` carries PEL data of rank `#n` with `β = β₀` and level `𝔑` that
are good at every finite place safe for `𝔑` and `β₀`. -/
theorem exists_pelData_isGoodAt_of_isSafePlace (hK₀ : Module.finrank ℚ K₀ = 2) {β₀ : 𝓞 K₀}
    (hβ₀ : ringOfIntegersComplexConj K₀ β₀ = 1 - β₀) (n : Type*) [Fintype n] [Nonempty n]
    {γ : 𝓞 E} (hγ : γ ^ 2 = -1)
    (hdiff : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤)
    (hsplit : ∀ p : ℕ, p.Prime → 2 < ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard)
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
  classical
  obtain ⟨Φ, hσ, hΦ_restrict⟩ := CMType.exists_mem_and_forall_ne_comp_eq_star hK₀ σ
  obtain ⟨hβ_conj, hβΦ, hβσ⟩ := beta_pel_conditions hσ hΦ_restrict hβ₀
  let β : 𝓞 E := algebraMap (𝓞 K₀) (𝓞 E) β₀
  obtain ⟨r₀, hr₀⟩ :=
    ((eventually_hasPadding E 1).and (eventually_hasPadding E β)).exists_forall_of_atTop
  let s : ℕ := Nat.factorial (r₀ + B.sup (fun w ↦ Ideal.absNorm w.asIdeal) + 2)
  have hs_ge : r₀ + B.sup (fun w ↦ Ideal.absNorm w.asIdeal) + 2 ≤ s := Nat.self_le_factorial _
  have h2_dvd_s : 2 ∣ s := Nat.dvd_factorial (by norm_num) (by omega)
  let r : ℕ := s + 1
  have hr_cop : s.Coprime r := by simp [r]
  obtain ⟨ξ, c, hξ_conj, hξ_im, hξ_int, m, hm, hmξ⟩ :=
    exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one Φ hγ hdiff (Nat.factorial_ne_zero _)
  let κ : 𝓞 E := (s : 𝓞 E) * c - 1
  have hκ_cop : s.Coprime (Ideal.absNorm (Ideal.span {κ})) :=
    (Ideal.absNorm_coprime_of_isCoprime_span_natCast ((Ideal.isCoprime_span_singleton_iff _ _).mpr
      ⟨-1, c, by simp only [κ]; ring⟩)).symm
  have hκ_odd : Odd (Ideal.absNorm (Ideal.span {κ})) := (hκ_cop.of_dvd_left h2_dvd_s).odd_of_left
  obtain ⟨N₀, hN₀_pos, hN₀_pf, hN₀_pel⟩ :=
    exists_forall_dvd_exists_pelData (Φ := Φ) (φ₀ := ⟨σ, hσ⟩) n hβ_conj hβΦ hβσ hξ_conj hξ_im
      hξ_int hm hmξ hκ_odd (by omega) ((hr_cop.of_dvd_left h2_dvd_s).odd_of_left)
      (hr₀ r (by omega)).1 (hr₀ r (by omega)).2
  let N : ℕ := r * Ideal.absNorm (Ideal.span {κ}) * N₀
  have hN_cop : s.Coprime N :=
    (hr_cop.mul_right hκ_cop).mul_right (Nat.coprime_of_mem_factoredNumbers
      (Nat.mem_factoredNumbers_of_primeFactors_subset hN₀_pos.ne' hN₀_pf)
      (hr_cop.mul_right hκ_cop)).symm
  refine ⟨Φ, hσ, hΦ_restrict, N, mul_pos (mul_pos (by omega) hκ_odd.pos) hN₀_pos,
    fun _ hwB ↦ natCast_notMem_of_coprime_factorial hN_cop hwB, fun 𝔑 h𝔑 hN𝔑 ↦ ?_⟩
  obtain ⟨D, hDβ, hDlev, -, hDr, hDT⟩ :=
    hN₀_pel 𝔑 h𝔑 ((Nat.cast_dvd_cast (dvd_mul_left N₀ _)).trans hN𝔑)
  refine ⟨D, hDβ, hDlev, fun w hw ↦ ?_⟩
  have hwN : (N : 𝓞 E) ∉ w.asIdeal := fun hmem ↦
    hw.not_le ((Ideal.span_singleton_le_iff_mem _).mpr (w.asIdeal.mem_of_dvd hN𝔑 hmem))
  have hnot {a : ℕ} (ha : a ∣ N) : (a : 𝓞 E) ∉ w.asIdeal := fun hmem ↦
    hwN (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast ha) hmem)
  have hwr : (r : 𝓞 E) ∉ w.asIdeal := hnot ((dvd_mul_right r _).trans (dvd_mul_right _ _))
  have hwκ : (Ideal.absNorm (Ideal.span {κ}) : 𝓞 E) ∉ w.asIdeal :=
    hnot ((dvd_mul_left _ r).trans (dvd_mul_right _ _))
  obtain ⟨v, hv_over, hv_ne, -⟩ := exists_liesOver_notMem_and_conjPlace_notMem hK₀
    (w.under (𝓞 K₀)) {w} (by
      rw [Finset.card_singleton, mul_one, under_eq_span_rationalPrimeBelow]
      exact hsplit _ (prime_rationalPrimeBelow _))
  exact D.isGoodAt_of_isSafePlace hK₀ hDβ (hDlev ▸ hw) (hDr ▸ hwr)
    (natCast_notMem_of_dvd_mul_sq_pow_pow w.isPrime hDT hwr hwκ)
    ⟨v, Finset.notMem_singleton.mp hv_ne, under_eq_iff_liesOver.mpr hv_over⟩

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
  have h₇ : IsPrimitiveRoot (ζ ^ 720) 7 := hζ.pow (by norm_num) (by norm_num)
  exact exists_pelData_isGoodAt_of_isSafePlace hK₀ hβ₀ n
    (γ := ⟨ζ ^ 1260, h₄.isIntegral (by norm_num)⟩)
    (h₄.toInteger_isPrimitiveRoot.sq_eq_neg_one)
    (differentIdeal_eq_top_of_isPrimitiveRoot h₄ h₇)
    (fun p hp ↦ by
      have : Fact p.Prime := ⟨hp⟩
      exact lt_trans (by decide) hζ.four_lt_ncard_primesOver_of_5040)
    σ B

end Existence

end TauCeti
