/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMField.PELData
public import TauCeti.NumberTheory.NumberField.CMField.SafePlace

import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.Different
import TauCeti.NumberTheory.NumberField.CMField.Split.ImaginaryQuadratic
import TauCeti.NumberTheory.NumberField.CMField.Split.PlaceAvoidance
import TauCeti.NumberTheory.NumberField.CMType.Generalized.PositiveCone
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass.Card
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Existence of PEL data good at all safe places

Let `K₀ ⊆ E` be CM number fields with `K₀` imaginary quadratic (`[K₀ : ℚ] = 2`), and let
`β₀ ∈ 𝓞 K₀` satisfy `conj β₀ = 1 - β₀` (for instance `K₀ = ℚ(√-d)` with `d ≡ 3 (mod 4)` and
`β₀ = (1 + √-d) / 2`). Given a complex embedding `σ : E →+* ℂ`, a nonempty finite index type `n`,
and a finite set `B` of finite places of `E`, this file constructs a CM type `Φ` of `E` containing
`σ` whose other embeddings restrict to `star (σ|_{K₀})` on `K₀`, and a positive integer `N` lying
in no place of `B`, such that every nonzero level `𝔑 ∈ 𝓞 E` divisible by `N` carries PEL data
`D : TauCeti.PELData E Φ ⟨σ, hσ⟩ n` with `D.beta = β₀` and `D.level = 𝔑` that are good
(`TauCeti.PELData.IsGoodAt`) at every finite place safe for `𝔑` and `β₀` (`TauCeti.IsSafePlace`).

The construction combines four ingredients with `TauCeti.exists_forall_dvd_exists_pelData` and
`TauCeti.eventually_hasPadding`:

* **Prescribed CM type** (`TauCeti.CMType.exists_mem_and_forall_ne_comp_eq_star`): start from the
  CM type of `E` induced by `{star (σ|_{K₀})}` on `K₀` and flip the single pair `{σ, star σ}`.
* **Purely imaginary parameter in the inverse different**
  (`TauCeti.exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one`): given `γ ∈ 𝓞 E` with
  `γ ^ 2 = -1`, trivial relative different `𝔇_{E/E⁺} = ⊤`, and `s ≠ 0`, choose `a` in the inverse
  different of `E⁺` generating it modulo `s`, and shift `a * γ` by a large `s`-multiple of a
  purely imaginary integer from the positive imaginary cone of `Φ`
  (`TauCeti.GeneralizedCMType.positiveImaginaryCone_nonempty`).
* **Splitting bound from roots of unity** (`TauCeti.four_lt_ncard_primesOver_of_isPrimitiveRoot`):
  if `E` contains primitive `80`-th and `63`-th roots of unity (for instance a primitive `5040`-th
  root of unity), every rational prime has more than four primes of `𝓞 E` above it, so above the
  place `u` of `K₀` below a safe place `w` there is a second place `v ≠ w`
  (`IsDedekindDomain.HeightOneSpectrum.exists_liesOver_notMem_and_conjPlace_notMem`).
* **Goodness at safe places** (`TauCeti.PELData.isGoodAt_of_isSafePlace`): a safe place `w` not
  containing `r` or `#T`, with a second place `v ≠ w` above `w ∩ 𝓞 K₀`, is good for `D`.

## Main results

* `TauCeti.CMType.exists_mem_and_forall_ne_comp_eq_star`: existence of a CM type containing `σ`
  whose other embeddings restrict to `star (σ|_{K₀})` on an imaginary quadratic subfield `K₀`.
* `TauCeti.exists_complexConj_eq_neg_and_im_pos_and_mul_eq_sub_one`: existence of a purely
  imaginary `ξ` in the inverse different with positive imaginary parts under `Φ` and
  `m ξ = s c - 1` for some `m ∈ 𝔇_{E/ℚ}` and `c ∈ 𝓞 E`.
* `TauCeti.four_lt_ncard_primesOver_of_isPrimitiveRoot`: more than four primes of `𝓞 E` lie above
  every rational prime when `E` contains primitive `80`-th and `63`-th roots of unity.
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

variable {K₀ E : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀]
  [Field E] [NumberField E] [IsCMField E] [Algebra K₀ E]

/-- **A CM type with prescribed base embedding and opposite restriction to `K₀`.** Let `K₀ ⊆ E` be
CM fields with `[K₀ : ℚ] = 2`, and let `σ : E →+* ℂ`. There is a CM type `Φ` of `E` containing `σ`
such that every other embedding `φ ∈ Φ` restricts to `star (σ|_{K₀})` on `K₀`, and in particular
differs from `σ` on `K₀`. -/
theorem CMType.exists_mem_and_forall_ne_comp_eq_star (hK₀ : Module.finrank ℚ K₀ = 2)
    (σ : E →+* ℂ) :
    ∃ (Φ : CMType E) (hσ : σ ∈ Φ),
      ∀ φ : Φ, φ ≠ ⟨σ, hσ⟩ →
        (φ : E →+* ℂ).comp (algebraMap K₀ E) = star (σ.comp (algebraMap K₀ E)) := by
  classical
  let ι : K₀ →+* E := algebraMap K₀ E
  let σ₀ : K₀ →+* ℂ := σ.comp ι
  have hσ₀_ne : star σ₀ ≠ σ₀ := (CMType.nonempty_iff.mp inferInstance) σ₀
  have hσ_ne : star σ ≠ σ := (CMType.nonempty_iff.mp inferInstance) σ
  have hpair : ∀ ψ : K₀ →+* ℂ, ψ = star σ₀ ∨ ψ = star (star σ₀) := by
    intro ψ
    have hcard : Fintype.card (K₀ →+* ℂ) = 2 := by
      rw [NumberField.Embeddings.card K₀ ℂ, hK₀]
    have hmem : ψ ∈ ({σ₀, star σ₀} : Finset (K₀ →+* ℂ)) := by
      have hsub : ({σ₀, star σ₀} : Finset (K₀ →+* ℂ)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hσ₀_ne.symm, hcard])
      rw [hsub]
      exact Finset.mem_univ ψ
    rcases Finset.mem_insert.mp hmem with rfl | h
    · exact .inr (star_star σ₀).symm
    · exact .inl (Finset.mem_singleton.mp h)
  let Φ₀ : CMType K₀ := CMType.ofPair (star σ₀) (by simpa using hσ₀_ne.symm) hpair
  let Φ' : CMType E := Φ₀.induced ι
  let Φ : CMType E :=
    { carrier := insert σ ((Φ' : Set (E →+* ℂ)) \ {star σ})
      star_mem_iff' := fun φ ↦ by
        simp only [Set.mem_insert_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
        by_cases h1 : φ = σ
        · subst h1; simp [hσ_ne]
        · by_cases h2 : φ = star σ
          · subst h2; simp [hσ_ne]
          · have h3 : star φ ≠ σ := fun h ↦ h2 (by rw [← h, star_star])
            have h4 : star φ ≠ star σ := fun h ↦ h1 (star_injective h)
            simp [h1, h2, h3, h4, CMType.star_mem_iff] }
  have hσ : σ ∈ Φ := Set.mem_insert σ _
  refine ⟨Φ, hσ, fun ⟨φ, hφ⟩ hne ↦ ?_⟩
  have hφ_mem : φ ∈ Φ' := ((Set.mem_insert_iff.mp hφ).resolve_left (fun h ↦ hne (Subtype.ext h))).1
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
  obtain ⟨z, d, hd_mem, hzd⟩ := IsFractionRing.div_surjective (A := 𝓞 E) w
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
  have habs_pos : 0 < Ideal.absNorm (Ideal.span {d}) := Nat.pos_of_ne_zero <| by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hd_ne
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {d}))
  have hqE : ((Ideal.absNorm (Ideal.span {d}) : ℕ) : E) = (d : E) * (q : E) := by exact_mod_cast hq
  have hdE : (d : E) ≠ 0 := by exact_mod_cast hd_ne
  have hz₀ : ((q * z : 𝓞 E) : E) = ((Ideal.absNorm (Ideal.span {d}) : ℕ) : E) * w := by
    rw [← hzd]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, hqE]
    field_simp
  refine ⟨q * z, by rw [hz₀, map_mul, map_natCast, hw_conj, mul_neg], fun φ ↦ ?_⟩
  have hφ1 : GeneralizedCMType.ofCMType Φ (φ : E →+* ℂ) = 1 :=
    GeneralizedCMType.ofCMType_apply_eq_one_iff.mpr φ.property
  rw [hz₀, map_mul, map_natCast]
  simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr habs_pos) (hw_im φ hφ1)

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

omit [IsCMField E] in
/-- If `𝔇_{E/E⁺} = ⊤`, then multiplying an element of the inverse different of `E⁺` by an integer
`γ ∈ 𝓞 E` stays in the inverse different of `E`. -/
private theorem mul_mem_dual_one_of_differentIdeal_eq_top
    (hdiff : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤)
    {a : maximalRealSubfield E}
    (ha : a ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 (maximalRealSubfield E))⁰ (maximalRealSubfield E)))
    (γ : 𝓞 E) :
    algebraMap (maximalRealSubfield E) E a * (γ : E) ∈
      dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
  let F := maximalRealSubfield E
  rw [← inv_inv (dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E)),
    ← coeIdeal_differentIdeal ℤ ℚ E (𝓞 E), mem_inv_iff (by
      rw [coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)]; exact inv_ne_zero (dual_ne_zero ℤ ℚ one_ne_zero))]
  intro x hx
  rw [mem_coeIdeal] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 E), hdiff, top_mul] at hd
  rw [mul_comm]
  refine Submodule.span_induction (p := fun d _ ↦
    algebraMap (𝓞 E) E d * (algebraMap F E a * (γ : E)) ∈ (1 : FractionalIdeal (𝓞 E)⁰ E))
    ?_ ?_ ?_ ?_ hd
  · rintro _ ⟨d₀, hd₀, rfl⟩
    have hd₀a : algebraMap (𝓞 F) F d₀ * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hd₀' : algebraMap (𝓞 F) F d₀ ∈ (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) :=
        (mem_coeIdeal _).mpr ⟨d₀, hd₀, rfl⟩
      rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at hd₀'
      exact (mem_inv_iff (dual_ne_zero ℤ ℚ one_ne_zero)).mp hd₀' a ha
    obtain ⟨r₀, hr₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hd₀a
    refine (FractionalIdeal.mem_one_iff (𝓞 E)⁰).mpr ⟨algebraMap (𝓞 F) (𝓞 E) r₀ * γ, ?_⟩
    have hmul_E : algebraMap (𝓞 F) E d₀ * algebraMap F E a = algebraMap (𝓞 F) E r₀ := by
      have h := congrArg (algebraMap F E) hr₀
      simp only [map_mul, ← IsScalarTower.algebraMap_apply] at h
      exact h.symm
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← mul_assoc, hmul_E]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, add_mul]
    exact Submodule.add_mem (1 : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule hx hy
  · intro r x _ hx
    rw [smul_eq_mul, map_mul, mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem (1 : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule r hx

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
  · have hξ_mem : ξ ∈ (dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E) :=
      Submodule.add_mem _ (mul_mem_dual_one_of_differentIdeal_eq_top hdiff ha γ) (by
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

/-! ### Prime splitting lower bound from `80`-th and `63`-th roots of unity -/

section SplittingBound

/-- If a number field `E` contains a primitive `m`-th root of unity and a rational prime `p` does
not divide `m`, then `m.totient ≤ ((span {(p : ℤ)}).primesOver (𝓞 E)).ncard * k` whenever `k > 0`
kills the unit group `(ZMod m)ˣ`. -/
private theorem totient_le_ncard_primesOver_mul {E : Type*} [Field E] [NumberField E]
    {m k p : ℕ} [NeZero m] [Fact p.Prime] {ζ : E} (hζ : IsPrimitiveRoot ζ m) (hpm : ¬ p ∣ m)
    (hk : 0 < k) (hexp : ∀ x : ZMod m, IsUnit x → x ^ k = 1) :
    m.totient ≤ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard * k := by
  let K : IntermediateField ℚ E := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {m} ℚ K :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hmul : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard * orderOf (p : ZMod m) =
      m.totient :=
    TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient (K := K) p hpm
  have hord : orderOf (p : ZMod m) ≤ k :=
    orderOf_le_of_pow_eq_one hk (hexp _ (ZMod.isUnit_prime_of_not_dvd Fact.out hpm))
  have hle : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard ≤
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard := by
    have hfin : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).Finite :=
      IsDedekindDomain.primesOver_finite _ _
    have hsub : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) ⊆
        Ideal.under (𝓞 K) '' (Ideal.span {(p : ℤ)}).primesOver (𝓞 E) := by
      intro Q hQ
      obtain ⟨hQ_prime, hQ_over⟩ := hQ
      have hQ_ne : Q ≠ ⊥ :=
        Ideal.ne_bot_of_mem_primesOver (by simp [Fact.out |> Nat.Prime.ne_zero]) ⟨hQ_prime, hQ_over⟩
      obtain ⟨P, hP⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 E) ⟨Q, hQ_prime, hQ_ne⟩
      have hP_overK : P.asIdeal.LiesOver Q := HeightOneSpectrum.under_eq_iff_liesOver.mp hP
      have hP_overZ : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
        Ideal.LiesOver.trans P.asIdeal Q (Ideal.span {(p : ℤ)})
      exact ⟨P.asIdeal, ⟨P.isPrime, hP_overZ⟩, congrArg HeightOneSpectrum.asIdeal hP⟩
    exact (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)
  calc m.totient = ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard * orderOf (p : ZMod m) :=
        hmul.symm
    _ ≤ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard * k := Nat.mul_le_mul hle hord

/-- **Splitting lower bound from `80`-th and `63`-th roots of unity.** If a number field `E`
contains a primitive `80`-th and a primitive `63`-th root of unity (for instance a primitive
`5040`-th root of unity), then every rational prime `p` has more than four primes of `𝓞 E` above
it. -/
theorem four_lt_ncard_primesOver_of_isPrimitiveRoot {E : Type*} [Field E] [NumberField E]
    {ζ₈₀ ζ₆₃ : E} (h₈₀ : IsPrimitiveRoot ζ₈₀ 80) (h₆₃ : IsPrimitiveRoot ζ₆₃ 63)
    {p : ℕ} (hp : p.Prime) :
    4 < ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h80 : p ∣ 80
  · have h63 : ¬ p ∣ 63 := fun h63 ↦ hp.not_dvd_one (Nat.dvd_gcd h80 h63)
    have h := totient_le_ncard_primesOver_mul (k := 6) (p := p) h₆₃ h63 (by decide)
      (by decide +kernel)
    have htot : Nat.totient 63 = 36 := by decide
    omega
  · have h := totient_le_ncard_primesOver_mul (k := 4) (p := p) h₈₀ h80 (by decide)
      (by decide +kernel)
    have htot : Nat.totient 80 = 32 := by decide
    omega

end SplittingBound

/-! ### Goodness of PEL data at safe places -/

section GoodAtSafe

variable {K₀ E : Type*} [Field K₀] [NumberField K₀] [IsCMField K₀]
  [Field E] [NumberField E] [IsCMField E] [Algebra K₀ E]

/-- Every nonzero prime ideal `u` of `𝓞 K` lies over `(p)` for a rational prime `p`. -/
private theorem exists_prime_under_int_eq_span {K : Type*} [Field K]
    (u : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ u.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
  have hu_ne : u.asIdeal.under ℤ ≠ ⊥ := fun h ↦ u.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
  obtain ⟨p₀, hp₀⟩ := IsPrincipalIdealRing.principal (u.asIdeal.under ℤ)
  have hp₀_eq : u.asIdeal.under ℤ = Ideal.span {p₀} := hp₀
  have hp₀_ne : p₀ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hp₀_eq
    exact hu_ne hp₀_eq
  have hp₀_prime : Prime p₀ := by
    have : (u.asIdeal.under ℤ).IsPrime := inferInstance
    rwa [← Ideal.span_singleton_prime hp₀_ne, ← hp₀_eq]
  refine ⟨p₀.natAbs, Int.prime_iff_natAbs_prime.mp hp₀_prime, ?_⟩
  rw [hp₀_eq, Ideal.span_singleton_eq_span_singleton]
  exact Int.associated_natAbs p₀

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
      rw [Ideal.liesOver_iff, hup]
      refine Ideal.IsMaximal.eq_of_le
        (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible)
        (Ideal.IsPrime.ne_top inferInstance) ?_
      rw [Ideal.span_singleton_le_iff_mem]
      simpa [Ideal.under, Ideal.mem_comap, P'] using hpP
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
  obtain ⟨p, hp, hup⟩ := exists_prime_under_int_eq_span u
  have hp_mem_u : (p : 𝓞 K₀) ∈ u.asIdeal := by
    have : (p : ℤ) ∈ u.asIdeal.under ℤ := hup ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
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

/-- If `D.xi = r ^ 2 * ξ` and `m * ξ = κ` with `m ∈ differentIdeal ℤ (𝓞 E)`, then `κ * r ^ 2`
kills `D.dualTorsion`, so `#D.dualTorsion` divides `(N(κ) * (r ^ 2) ^ [E : ℚ]) ^ #n`. -/
private theorem natCard_dualTorsion_dvd_of_mul_xi {Φ : CMType E} {φ₀ : Φ} {n : Type*} [Fintype n]
    (D : PELData E Φ φ₀ n) {ξ : E} {m κ : 𝓞 E} {r : ℕ} (hxi : D.xi = r ^ 2 * ξ)
    (hm : m ∈ differentIdeal ℤ (𝓞 E))
    (hκ : algebraMap (𝓞 E) E κ = algebraMap (𝓞 E) E m * ξ) :
    Nat.card D.dualTorsion ∣
      (Ideal.absNorm (Ideal.span {κ}) * (r ^ 2) ^ Module.finrank ℤ (𝓞 E)) ^ Fintype.card n := by
  have hkill : ∀ s ∈ D.dualTorsion, (κ * (r ^ 2 : ℕ)) • s = 0 := by
    intro s hs
    obtain ⟨y, rfl⟩ := (Submodule.Quotient.mk_surjective _).comp_left s
    have hy := (D.mem_dualTorsion_iff y).mp hs
    have hκ' : algebraMap (𝓞 E) 𝔸ᶠ[E] (κ * (r ^ 2 : ℕ)) =
        algebraMap (𝓞 E) 𝔸ᶠ[E] m * algebraMap E 𝔸ᶠ[E] D.xi := by
      rw [IsScalarTower.algebraMap_apply (𝓞 E) E 𝔸ᶠ[E],
        IsScalarTower.algebraMap_apply (𝓞 E) E 𝔸ᶠ[E] m, ← map_mul]
      congr 1
      rw [map_mul, hκ, hxi, map_natCast]
      push_cast
      ring
    refine funext fun k ↦ (Submodule.Quotient.mk_eq_zero _).mpr ?_
    have hk : ∀ u ∈ integralAdeles (𝓞 E) E,
        finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] D.xi * y k * u) = 1 := by
      classical
      intro u hu
      have h := hy (Pi.single k (star u)) fun l ↦ by
        rcases eq_or_ne l k with rfl | hl
        · simpa using star_mem_integralAdeles_iff.mpr hu
        · simp [hl]
      rw [← Pi.single_star, star_star, single_dotProduct, mul_comm u, ← mul_assoc] at h
      exact h
    have h := algebraMap_mul_mem_integralAdeles_of_mem_differentIdeal hk hm
    rwa [← mul_assoc, ← hκ', ← Algebra.smul_def] at h
  rw [← Ideal.absNorm_span_natCast, ← map_mul, Ideal.span_singleton_mul_span_singleton]
  exact natCard_dvd_absNorm_pow_of_forall_smul_eq_zero hkill

omit [IsCMField E] in
/-- For `s : ℕ`, `Ideal.absNorm (Ideal.span {s * c - 1})` is coprime to `s`. -/
private theorem coprime_absNorm_span_mul_sub_one (s : ℕ) (c : 𝓞 E) :
    s.Coprime (Ideal.absNorm (Ideal.span {(s : 𝓞 E) * c - 1})) := by
  refine Nat.coprime_of_dvd fun p hp hps hpN ↦ ?_
  obtain ⟨P, hP_max, hP_under, hP_dvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ hpN
  have hsP : (s : 𝓞 E) ∈ P := by
    have : (s : ℤ) ∈ P.under ℤ := by
      rw [hP_under, Ideal.mem_span_singleton]
      exact_mod_cast hps
    simpa [Ideal.under, Ideal.mem_comap] using this
  have hscP : (s : 𝓞 E) * c - 1 ∈ P := Ideal.dvd_span_singleton.mp hP_dvd
  have h1P : (1 : 𝓞 E) ∈ P := by
    have := P.sub_mem (P.mul_mem_right c hsP) hscP
    simpa using this
  exact hP_max.ne_top ((Ideal.eq_top_iff_one P).mpr h1P)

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

/-- If neither `r` nor `N(κ)` lies in `w.asIdeal`, and `D.xi = r ^ 2 * ξ` with `m * ξ = κ`
(`m ∈ differentIdeal ℤ (𝓞 E)`), then `#D.dualTorsion ∉ w.asIdeal`. -/
private theorem dualTorsion_natCard_notMem_of_mul_xi {Φ : CMType E} {φ₀ : Φ} {n : Type*}
    [Fintype n] (D : PELData E Φ φ₀ n) {ξ : E} {m κ : 𝓞 E} {r : ℕ} (hxi : D.xi = r ^ 2 * ξ)
    (hm : m ∈ differentIdeal ℤ (𝓞 E))
    (hκ : algebraMap (𝓞 E) E κ = algebraMap (𝓞 E) E m * ξ)
    {w : HeightOneSpectrum (𝓞 E)} (hwr : (r : 𝓞 E) ∉ w.asIdeal)
    (hwκ : (Ideal.absNorm (Ideal.span {κ}) : 𝓞 E) ∉ w.asIdeal) :
    (Nat.card D.dualTorsion : 𝓞 E) ∉ w.asIdeal := by
  intro hmem
  have hdvd := natCard_dualTorsion_dvd_of_mul_xi D hxi hm hκ
  have hprod_mem : ((Ideal.absNorm (Ideal.span {κ}) *
      (r ^ 2) ^ Module.finrank ℤ (𝓞 E)) ^ Fintype.card n : 𝓞 E) ∈ w.asIdeal := by
    exact_mod_cast w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast hdvd) hmem
  rcases w.isPrime.mem_or_mem (w.isPrime.mem_of_pow_mem _ hprod_mem) with h | h
  · exact hwκ h
  · exact hwr (w.isPrime.mem_of_pow_mem 2 (w.isPrime.mem_of_pow_mem _ h))

/-- If `s` is coprime to `a`, and every prime factor of `b > 0` divides `a`, then `s` is coprime to
`a * b`. -/
private theorem coprime_mul_of_primeFactors_subset {s a b : ℕ} (ha : s.Coprime a) (hb : 0 < b)
    (hpf : b.primeFactors ⊆ a.primeFactors) : s.Coprime (a * b) := by
  refine ha.mul_right (Nat.coprime_of_dvd fun p hp hps hpb ↦ ?_)
  have hdvd1 : p ∣ Nat.gcd s a :=
    Nat.dvd_gcd hps (Nat.dvd_of_mem_primeFactors (hpf (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb.ne'⟩)))
  rw [ha.gcd_eq_one] at hdvd1
  exact hp.not_dvd_one hdvd1

/-- If `N` is coprime to `s`, and `w.asIdeal.absNorm ∣ s`, then `(N : 𝓞 E) ∉ w.asIdeal`. -/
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
  have hκ_cop : s.Coprime (Ideal.absNorm (Ideal.span {κ})) := coprime_absNorm_span_mul_sub_one s c
  have hκ_odd : Odd (Ideal.absNorm (Ideal.span {κ})) := (hκ_cop.of_dvd_left h2_dvd_s).odd_of_left
  obtain ⟨N₀, hN₀_pos, hN₀_pf, hN₀_pel⟩ :=
    exists_forall_dvd_exists_pelData (Φ := Φ) (φ₀ := ⟨σ, hσ⟩) n hβ_conj hβΦ hβσ hξ_conj hξ_im
      hξ_int hm hmξ hκ_odd (by omega) ((hr_cop.of_dvd_left h2_dvd_s).odd_of_left)
      (hr₀ r (by omega)).1 (hr₀ r (by omega)).2
  let N : ℕ := r * Ideal.absNorm (Ideal.span {κ}) * N₀
  have hN_cop : s.Coprime N :=
    coprime_mul_of_primeFactors_subset (hr_cop.mul_right hκ_cop) hN₀_pos hN₀_pf
  refine ⟨Φ, hσ, hΦ_restrict, N, mul_pos (mul_pos (by omega) hκ_odd.pos) hN₀_pos,
    fun _ hwB ↦ natCast_notMem_of_coprime_factorial hN_cop hwB, fun 𝔑 h𝔑 hN𝔑 ↦ ?_⟩
  obtain ⟨D, hDβ, hDlev, hDxi, hDr⟩ :=
    hN₀_pel 𝔑 h𝔑 ((Nat.cast_dvd_cast (dvd_mul_left N₀ _)).trans hN𝔑)
  refine ⟨D, hDβ, hDlev, fun w hw ↦ ?_⟩
  have hwN : (N : 𝓞 E) ∉ w.asIdeal := fun hmem ↦
    hw.not_le ((Ideal.span_singleton_le_iff_mem _).mpr (w.asIdeal.mem_of_dvd hN𝔑 hmem))
  have hnot {a : ℕ} (ha : a ∣ N) : (a : 𝓞 E) ∉ w.asIdeal := fun hmem ↦
    hwN (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast ha) hmem)
  have hwr : (r : 𝓞 E) ∉ w.asIdeal := hnot ((dvd_mul_right r _).trans (dvd_mul_right _ _))
  have hwκ : (Ideal.absNorm (Ideal.span {κ}) : 𝓞 E) ∉ w.asIdeal :=
    hnot ((dvd_mul_left _ r).trans (dvd_mul_right _ _))
  obtain ⟨p, hp, hup⟩ := exists_prime_under_int_eq_span (w.under (𝓞 K₀))
  obtain ⟨v, hv_over, hv_ne, -⟩ := exists_liesOver_notMem_and_conjPlace_notMem hK₀
    (w.under (𝓞 K₀)) {w} (by rw [Finset.card_singleton, mul_one, hup]; exact hsplit p hp)
  exact D.isGoodAt_of_isSafePlace hK₀ hDβ (hDlev ▸ hw) (hDr ▸ hwr)
    (dualTorsion_natCard_notMem_of_mul_xi D hDxi hm hmξ hwr hwκ)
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
  have h₈₀ : IsPrimitiveRoot (ζ ^ 63) 80 := hζ.pow (by norm_num) (by norm_num)
  have h₆₃ : IsPrimitiveRoot (ζ ^ 80) 63 := hζ.pow (by norm_num) (by norm_num)
  exact exists_pelData_isGoodAt_of_isSafePlace hK₀ hβ₀ n
    (γ := ⟨ζ ^ 1260, h₄.isIntegral (by norm_num)⟩)
    (h₄.toInteger_isPrimitiveRoot.sq_eq_neg_one)
    (differentIdeal_eq_top_of_isPrimitiveRoot h₄ h₇)
    (fun p hp ↦ lt_trans (by decide) (four_lt_ncard_primesOver_of_isPrimitiveRoot h₈₀ h₆₃ hp))
    σ B

end Existence

end TauCeti
