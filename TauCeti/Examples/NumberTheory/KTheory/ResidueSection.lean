/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.KTheory.TateFiltration.ResidueSection
import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.CongruenceLattice

/-!
# Examples: the residue section at a large prime

The inequalities for the residue section can be checked from the degree and the discriminant.

* Over `ℚ` the constant of Minkowski's theorem is `1`. Two small fractions with bounds `t` and `t'`
  and the same residue modulo a prime of norm `q` are equal modulo Tate's group `U₁` as soon as
  `2 * t * t' < q ^ 2`, and the residue section is multiplicative at every prime of norm at
  least `3`.
* Over `ℚ(√5)` the constant is less than `3 / 2`. The step of Tate's filtration at every prime of
  norm at least `2` is principal, and the residue section is multiplicative at every prime of norm
  at least `14`.
-/

open IsDedekindDomain Module NumberField Polynomial
open TauCeti.NumberField.mixedEmbedding

namespace TauCeti.Examples.ResidueSection

open TauCeti.AlgebraicK2

/-- Over `ℚ`, small fractions with the same residue at `v` are equal modulo Tate's group `U₁` if
`2 * (t * t') < N(v) ^ 2`. At the prime `5` this applies to `2 / 1` and `1 / 3`, with `t = 2` and
`t' = 3`. -/
example {S : Set (HeightOneSpectrum (𝓞 ℚ))} {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ S)
    (hS : ∀ w : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm w.asIdeal < Ideal.absNorm v.asIdeal → w ∈ S)
    {π : ℚˣ} (hπ : π ∈ (insert v S).unit ℚ) (hπv : (v.valuation ℚ).ord (π : ℚ) = 1)
    {t t' : ℝ} {u u' : S.unit ℚ} (hu : u ∈ smallFractions S t) (hu' : u' ∈ smallFractions S t')
    (h : Set.unitResidue hv u = Set.unitResidue hv u')
    (ht : 2 * (t * t') < (Ideal.absNorm v.asIdeal : ℝ) ^ 2) : u / u' ∈ tateUnitSubgroup S π :=
  div_mem_tateUnitSubgroup_of_mem_smallFractions hv hS hπ hπv hu hu' h (by simpa using ht)

/-- Over `ℚ`, the residue section is multiplicative at every prime of norm at least `3`. -/
example {S : Set (HeightOneSpectrum (𝓞 ℚ))} {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ S)
    (hS : ∀ w : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm w.asIdeal < Ideal.absNorm v.asIdeal → w ∈ S)
    (hq : 3 ≤ Ideal.absNorm v.asIdeal) :
    ∃ π ∈ (insert v S).unit ℚ, (v.valuation ℚ).ord (π : ℚ) = 1 ∧
      ∃ γ : (IsLocalRing.ResidueField (v.valuation ℚ).valuationSubring)ˣ →*
          S.unit ℚ ⧸ tateUnitSubgroup S π,
        ∀ c, ∃ u : S.unit ℚ, γ c = u ∧ Set.unitResidue hv u = c := by
  have hq' : (3 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast hq
  have hv' : NumberField.minkowskiClassBound ℚ < Ideal.absNorm v.asIdeal := by simp; linarith
  obtain ⟨π, hπ, hπv⟩ := NumberField.exists_mem_unit_insert_and_ord_eq_one_of_lt_absNorm
    (fun w hw ↦ hS w (by exact_mod_cast hw.trans_lt hv')) hv'
  have h : (2 ^ finrank ℚ ℚ * convexBodySumSqConst ℚ ^ 2) ^ 6 < (Ideal.absNorm v.asIdeal : ℝ) ^ 5 :=
    calc _ = (2 : ℝ) ^ 6 := by simp
      _ < 3 ^ 5 := by norm_num
      _ ≤ _ := by gcongr
  refine ⟨π, hπ, hπv, residueSectionHom π hv hS hπ hπv (by simp; linarith) h, fun c ↦ ?_⟩
  obtain ⟨u, -, hu, hc⟩ := exists_mem_smallFractions_residueSection_eq (π := π) hv hS
    (sq_convexBodySumSqConst_lt_of_pow_lt h) c
  exact ⟨u, by simpa using hc, hu⟩

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- Over `ℚ(√5)`, the step of Tate's filtration at every prime is principal. -/
example (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {S : Set (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)}
    (hS : ∀ w : HeightOneSpectrum (𝓞 K),
      Ideal.absNorm w.asIdeal < Ideal.absNorm v.asIdeal → w ∈ S) :
    ∃ π ∈ (insert v S).unit K, (v.valuation K).ord (π : K) = 1 := by
  have h : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top
  have hv : NumberField.minkowskiClassBound K < Ideal.absNorm v.asIdeal := by
    linarith [NumberField.minkowskiClassBound_le_convexBodySumSqConst K,
      NumberField.Sqrt5.convexBodySumSqConst_lt hmin hgen]
  exact NumberField.exists_mem_unit_insert_and_ord_eq_one_of_lt_absNorm
    (fun w hw ↦ hS w (by exact_mod_cast hw.trans_lt hv)) hv

/-- Over `ℚ(√5)`, the residue section is multiplicative at every prime of norm at least `14`. -/
example (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {S : Set (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    (hS : ∀ w : HeightOneSpectrum (𝓞 K), Ideal.absNorm w.asIdeal < Ideal.absNorm v.asIdeal → w ∈ S)
    {π : Kˣ} (hπ : π ∈ (insert v S).unit K) (hπv : (v.valuation K).ord (π : K) = 1)
    (hq : 14 ≤ Ideal.absNorm v.asIdeal) :
    ∃ h : convexBodySumSqConst K ^ 2 < Ideal.absNorm v.asIdeal, ∀ c c',
      residueSection π hv hS h (c * c') =
        residueSection π hv hS h c * residueSection π hv hS h c' := by
  have hd := convexBodySumSqConst_pos K
  have hd' := NumberField.Sqrt5.convexBodySumSqConst_lt hmin hgen
  have hq' : (14 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast hq
  refine ⟨_, residueSection_mul hv hS hπ hπv ?_ ?_⟩
  · calc convexBodySumSqConst K ^ 3 < (3 / 2) ^ 3 := by gcongr
      _ < 14 := by norm_num
      _ ≤ _ := hq'
  · rw [NumberField.Sqrt5.finrank_eq_two hmin hgen]
    calc (2 ^ 2 * convexBodySumSqConst K ^ 2) ^ 6 < (2 ^ 2 * (3 / 2) ^ 2) ^ 6 := by gcongr
      _ < (14 : ℝ) ^ 5 := by norm_num
      _ ≤ _ := by gcongr

end TauCeti.Examples.ResidueSection
