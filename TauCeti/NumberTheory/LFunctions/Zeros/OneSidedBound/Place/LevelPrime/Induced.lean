/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# The places `Σ_N` induced at the level prime

Fix an embedding `ι : ℂ →+* F` into a normed division ring over `ℚ_[N]`, `N` the level prime.
For a cyclotomic place label `τ ∈ Φ`, the induced prime `w_τ` of the host `E` is the prime at
which `ι ∘ τ` is integral. The set `Σ_N := {conj w_τ : τ ∈ Φ}` collects their complex conjugates.

Since `N` splits completely in `E`, the Galois group acts simply transitively on the primes
above `N`, so `τ ↦ w_τ` is a bijection from the complex embeddings of `E` onto those primes.
The embeddings are the labels of `Φ` and their conjugates, and conjugating an embedding
conjugates its prime. Hence `Σ_N` contains one prime of each conjugate pair above `N`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.inducedLevelPlaces`: the set `Σ_N`.

## Main results

* `RingHom.padicPrime_comp_injective`: over a completely split prime `p` of a Galois number
  field, distinct complex embeddings `τ` give distinct primes of `ι ∘ τ`.
* `RingHom.exists_padicPrime_comp_eq`: every prime above `p` is the prime of some `ι ∘ τ`.
* `TauCeti.OneSidedBound.AdmissibleData.liesOver_of_mem_inducedLevelPlaces`,
  `absNorm_eq_of_mem_inducedLevelPlaces` and `valued_levelPrime_eq_exp_neg_one_of_mem`: every
  place of `Σ_N` lies above `N`, has residue field with `N` elements, and has `N` as
  uniformiser.
* `TauCeti.OneSidedBound.AdmissibleData.liesOver_iff_mem_or_conjPlace_mem` and
  `conjPlace_notMem_inducedLevelPlaces`: a place lies above `N` iff it or its conjugate lies in
  `Σ_N`, and `Σ_N` contains no conjugate pair.

## References

This is ShortGRH / CompositeThetaLiftsAndShortForms §4.4 (a) (the definition of `Σ_N`) and
§4.5 (a). It follows `New.Data.nonInducedPlaces` and `New.Data.isSplitLevel_nonInducedPlaces`
in `grh/src/New/UpperBound/Divisibility/SetupAtLevel.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.IsCMField MulAction
open scoped NumberField Pointwise NNReal

namespace RingHom

variable {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedDivisionRing F]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)

/-- The prime of `ι ∘ τ ∘ g` is the translate by `g⁻¹` of the prime of `ι ∘ τ`. -/
theorem asIdeal_padicPrime_comp_algEquiv (τ : E →+* ℂ) (g : Gal(E/ℚ)) :
    ((ι.comp (τ.comp (g : E →+* E))).padicPrime p).asIdeal =
      g⁻¹ • ((ι.comp τ).padicPrime p).asIdeal := by
  rw [← RingHom.comp_assoc, asIdeal_padicPrime_comp]
  ext x
  rw [Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  rfl

/-- The prime of `ι ∘ τ` lies above `p`. -/
theorem liesOver_padicPrime_comp (τ : E →+* ℂ) :
    ((ι.comp τ).padicPrime p).asIdeal.LiesOver (span {(p : ℤ)}) :=
  (TauCeti.NumberField.liesOver_span_natCast_iff (Ideal.IsPrime.ne_top inferInstance)).mpr
    ((ι.comp τ).natCast_p_mem_padicPrime p)

/-- **Distinct embeddings induce distinct primes.** If `p` splits completely in a Galois number
field `E`, then `τ ↦ v_{ι ∘ τ}` is injective on the complex embeddings of `E`. -/
theorem padicPrime_comp_injective [IsGalois ℚ E]
    (hp : ((span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E) :
    Function.Injective fun τ : E →+* ℂ ↦ (ι.comp τ).padicPrime p := by
  intro τ τ' h
  obtain ⟨σ, rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) τ τ'
    (Subsingleton.elim _ _)
  have := ι.liesOver_padicPrime_comp (p := p) τ
  have hstab := (ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot ℚ E (span {(p : ℤ)})
    ((ι.comp τ).padicPrime p).asIdeal).mp hp
  have hg : σ.symm⁻¹ ∈ stabilizer Gal(E/ℚ) ((ι.comp τ).padicPrime p).asIdeal := by
    rw [mem_stabilizer_iff, ← asIdeal_padicPrime_comp_algEquiv]
    exact congrArg HeightOneSpectrum.asIdeal h.symm
  rw [hstab, Subgroup.mem_bot, inv_eq_one] at hg
  change τ = τ.comp (σ.symm : E →+* E)
  rw [hg]
  rfl

/-- **Every prime above `p` is induced.** For a complex embedding `τ₀` of a Galois number field,
every prime above `p` is the prime of `ι ∘ τ` for some embedding `τ`. -/
theorem exists_padicPrime_comp_eq [IsGalois ℚ E] (τ₀ : E →+* ℂ) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver (span {(p : ℤ)})] : ∃ τ : E →+* ℂ, (ι.comp τ).padicPrime p = w := by
  have := ι.liesOver_padicPrime_comp (p := p) τ₀
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)})
    ((ι.comp τ₀).padicPrime p).asIdeal w.asIdeal Gal(E/ℚ)
  refine ⟨τ₀.comp ((g⁻¹ : Gal(E/ℚ)) : E →+* E), HeightOneSpectrum.ext ?_⟩
  rw [asIdeal_padicPrime_comp_algEquiv, inv_inv, hg]

end RingHom

namespace TauCeti.OneSidedBound.AdmissibleData

open HeightOneSpectrum

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)
  {F : Type*} [NormedDivisionRing F] [Fact D.N.Prime] [NormedAlgebra ℚ_[D.N] F]

local notation "E" => P.hostField (22 * D.e)

/-- The places `Σ_N = {conj w_τ : τ ∈ Φ}`: the complex conjugates of the primes above the level
prime `N` induced by `ι` at the cyclotomic place labels. -/
def inducedLevelPlaces (ι : ℂ →+* F) : Finset (HeightOneSpectrum (𝓞 E)) := by
  classical
  exact Finset.univ.image fun u ↦ (P.hostPadicPrime (22 * D.e) D.N ι u).conjPlace

variable {D}

/-- A place lies in `Σ_N` exactly when it is the conjugate of an induced prime. -/
theorem mem_inducedLevelPlaces_iff {ι : ℂ →+* F} {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ D.inducedLevelPlaces ι ↔ ∃ u, (P.hostPadicPrime (22 * D.e) D.N ι u).conjPlace = w := by
  classical
  simp [inducedLevelPlaces]

/-- The conjugate of an induced prime is the prime of the conjugate embedding. -/
theorem conjPlace_hostPadicPrime (ι : ℂ →+* F) (u : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    (P.hostPadicPrime (22 * D.e) D.N ι u).conjPlace =
      (ι.comp (ComplexEmbedding.conjugate (P.hostEmbedding (22 * D.e) u))).padicPrime D.N := by
  let : FiniteDimensional ℚ E := (P.instNumberFieldHostField _).to_finiteDimensional
  let : Algebra.IsIntegral ℚ E := Algebra.IsIntegral.of_finite ℚ E
  rw [show ComplexEmbedding.conjugate _ = _ from isConj_complexConj E _, ← RingHom.comp_assoc,
    RingHom.padicPrime_comp_complexConj, Parameters.hostPadicPrime_def]
  rfl

/-- **Every place of `Σ_N` lies above `N`.** -/
theorem liesOver_of_mem_inducedLevelPlaces {ι : ℂ →+* F} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.inducedLevelPlaces ι) : w.asIdeal.LiesOver (span {(D.N : ℤ)}) := by
  obtain ⟨u, rfl⟩ := mem_inducedLevelPlaces_iff.mp hw
  rw [conjPlace_hostPadicPrime]
  exact ι.liesOver_padicPrime_comp _

/-- **Every place of `Σ_N` has residue field with `N` elements.** -/
theorem absNorm_eq_of_mem_inducedLevelPlaces {ι : ℂ →+* F} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.inducedLevelPlaces ι) : absNorm w.asIdeal = D.N := by
  have := liesOver_of_mem_inducedLevelPlaces hw
  exact w.asIdeal.absNorm_eq_of_ncard_primesOver_eq_finrank D.ncard_primesOver_levelPrime

/-- **`N` is a uniformiser at every place of `Σ_N`.** -/
theorem valued_levelPrime_eq_exp_neg_one_of_mem {ι : ℂ →+* F} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.inducedLevelPlaces ι) :
    Valued.v (D.N : w.adicCompletion E) = WithZero.exp (-1) := by
  have := liesOver_of_mem_inducedLevelPlaces hw
  exact D.valued_levelPrime_eq_exp_neg_one w

/-- The induced prime of a label is not the conjugate of the induced prime of a label. -/
theorem hostPadicPrime_ne_conjPlace (ι : ℂ →+* F) (u u' : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    P.hostPadicPrime (22 * D.e) D.N ι u ≠ (P.hostPadicPrime (22 * D.e) D.N ι u').conjPlace := by
  intro h
  rw [conjPlace_hostPadicPrime, Parameters.hostPadicPrime_def] at h
  have := congrArg (P.hostEmbeddingSign (22 * D.e))
    (ι.padicPrime_comp_injective D.ncard_primesOver_levelPrime h)
  simp only [AlgHom.toRingHom_eq_coe, Parameters.hostEmbeddingSign_conjugate,
    Parameters.hostEmbeddingSign_hostEmbedding] at this
  exact absurd this (by decide)

/-- **`Σ_N` contains no conjugate pair.** -/
theorem conjPlace_notMem_inducedLevelPlaces {ι : ℂ →+* F} {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.inducedLevelPlaces ι) : w.conjPlace ∉ D.inducedLevelPlaces ι := by
  obtain ⟨u, rfl⟩ := mem_inducedLevelPlaces_iff.mp hw
  rintro hw'
  obtain ⟨u', hu'⟩ := mem_inducedLevelPlaces_iff.mp hw'
  rw [conjPlace_conjPlace] at hu'
  exact hostPadicPrime_ne_conjPlace ι u' u (by rw [← hu', conjPlace_conjPlace])

/-- **A place lies above `N` iff it or its conjugate lies in `Σ_N`.** -/
theorem liesOver_iff_mem_or_conjPlace_mem (ι : ℂ →+* F) (w : HeightOneSpectrum (𝓞 E)) :
    w.asIdeal.LiesOver (span {(D.N : ℤ)}) ↔
      w ∈ D.inducedLevelPlaces ι ∨ w.conjPlace ∈ D.inducedLevelPlaces ι := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · obtain ⟨τ, rfl⟩ := ι.exists_padicPrime_comp_eq (p := D.N)
      (P.hostEmbedding (22 * D.e) 1 : E →+* ℂ) w
    rcases Int.units_eq_one_or (P.hostEmbeddingSign (22 * D.e) τ) with h | h
    · refine Or.inr (mem_inducedLevelPlaces_iff.mpr
      ⟨P.hostPlaceEquiv (22 * D.e) (InfinitePlace.mk τ), ?_⟩)
      conv_rhs => rw [P.eq_hostEmbedding_of_hostEmbeddingSign_eq_one _ τ h]
      rw [Parameters.hostPadicPrime_def]
      rfl
    · refine Or.inl (mem_inducedLevelPlaces_iff.mpr
      ⟨P.hostPlaceEquiv (22 * D.e) (InfinitePlace.mk τ), ?_⟩)
      rw [conjPlace_hostPadicPrime]
      conv_rhs => rw [P.eq_conjugate_hostEmbedding_of_hostEmbeddingSign_eq_neg_one _ τ h]
  · rintro (hw | hw)
    · exact liesOver_of_mem_inducedLevelPlaces hw
    · obtain ⟨u, hu⟩ := mem_inducedLevelPlaces_iff.mp hw
      rw [← conjPlace_conjPlace w, ← hu, conjPlace_conjPlace, Parameters.hostPadicPrime_def]
      exact ι.liesOver_padicPrime_comp _

end TauCeti.OneSidedBound.AdmissibleData
