/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CosetSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Sum
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Summability of the vacuum coefficients over the cosets of any level

If the CM field `E` contains roots of `X² + X + 1` and `X² + 1` and `2n < M`, the moduli `[L : L ∩
r(q)⁻¹L]^{-M/2}` of the vacuum coefficients are summable over `G_f/K_A` for every set `A` of finite
places (`summable_vacuumCoeffNorm_cosetRep`), via `induction_on_stepWeight`. For any `M`, if `E`
contains these roots and the step weights at the places of `A ∪ conj A` add up to at most `1/3`,
the moduli add up to at most `3/2` (`tsum_ofReal_vacuumCoeffNorm_cosetRep_le_of_roots` in `ℝ≥0∞`,
`summable_and_tsum_vacuumCoeffNorm_cosetRep_le_of_roots` in `ℝ`). If the sums at the
pairs `{w, conj w}` with `w ∈ A` are the products over the pairs of numbers `loc w`, equal to `1`
for `w ∉ A`, that have the unconditional product `P`, then the sum over `G_f/K_A` is `P`
(`cosetSum_vacuumCoeffNorm_eq_of_hasProd`).

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.SiegelWeil.summable_norm_vacuumCoeff`, `New.SiegelWeil.vacuumCoeff_mul_of_disjoint` and
`New.SiegelWeil.summable_norm_vacuumCoeff_union` of `src/Lib/SiegelWeil/UnramifiedSeries/`.
`cosetSum_vacuumCoeffNorm_eq_of_hasProd` is adapted from `New.SiegelWeil.vacuumSum_eq_of_hasProd` in
`src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean` of leanprover-community/riemann-hypothesis
at bc0e48a9c6, which descends from the same source.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open Matrix.GeneralLinearGroup
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- **Summability at a union.** For `A₂` disjoint from `A₁ ∪ conj A₁`, summability of the moduli
over `G_f/K_{A₁}` and over `G_f/K_{A₂}` gives summability over `G_f/K_{A₁ ∪ A₂}`. -/
theorem summable_vacuumCoeffNorm_cosetRep_union {A₁ A₂ : Set (HeightOneSpectrum (𝓞 E))}
    (h : Disjoint (A₁ ∪ conjPlace ⁻¹' A₁) A₂) {M : ℕ}
    (h₁ : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₁ ↦
      vacuumCoeffNorm M (cosetRep q))
    (h₂ : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A₂ ↦
      vacuumCoeffNorm M (cosetRep q)) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι (A₁ ∪ A₂) ↦
      vacuumCoeffNorm M (cosetRep q) := by
  have h_prod := h₁.mul_of_nonneg h₂ (fun _ ↦ (vacuumCoeffNorm_pos _ _).le)
    fun _ ↦ (vacuumCoeffNorm_pos _ _).le
  have h_disj :=
    Function.Involutive.disjoint_union_preimage_union_preimage conjPlace_conjPlace h
  rw [summable_comp_cosetRep_union_iff (f := vacuumCoeffNorm M) h
    fun u _ k hk ↦ vacuumCoeffNorm_mul_right_of_mem hk.1 M u]
  exact h_prod.congr fun p ↦ (vacuumCoeffNorm_mul_of_mem_supportedOn_compl M
    (cosetRep_mem_supportedOn _)
    (supportedOn_mono h_disj.subset_compl_left (cosetRep_mem_supportedOn _))).symm

/-- **The vacuum coefficients over a level of small step weight, from roots of unity.** If `E`
contains roots `ω` of `X² + X + 1` and `i` of `X² + 1`, `ϖ_w` has valuation `exp (-1)` at each
place of `A ∪ conj A`, and the step weights on `A ∪ conj A` sum to at most `1/3`, then the moduli
`[L : L ∩ r(q)⁻¹L]^{-M/2}` over `G_f/K_A` sum to at most `3/2`. -/
theorem tsum_ofReal_vacuumCoeffNorm_cosetRep_le_of_roots {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0)
    (hi : i ^ 2 + 1 = 0) {A : Set (HeightOneSpectrum (𝓞 E))}
    {ϖ : (w : HeightOneSpectrum (𝓞 E)) → w.adicCompletion E}
    (hϖ : ∀ w ∈ A ∪ conjPlace ⁻¹' A, Valued.v (ϖ w) = WithZero.exp (-1 : ℤ)) {M : ℕ}
    (hA : ∑' w : ↥(A ∪ conjPlace ⁻¹' A),
      ENNReal.ofReal ((w : HeightOneSpectrum (𝓞 E)).stepWeight ι M (ϖ w)) ≤ 1 / 3) :
    ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      ENNReal.ofReal (vacuumCoeffNorm M (cosetRep q)) ≤ 3 / 2 := by
  have hi' := ringOfIntegersComplexConj_eq_neg_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hi)
  have hω' := ringOfIntegersComplexConj_eq_neg_one_sub_of_sq_add_add_one hω
  let ι' := algebraMap (𝓞 E) (FiniteAdeleRing.integralAdeles (𝓞 E) E)
  have hc₀ : ((ι' (-ω) : _) : 𝔸ᶠ[E]) + star ((ι' (-ω) : _) : 𝔸ᶠ[E]) = 1 := by
    have h : -ω + ringOfIntegersComplexConj E (-ω) = 1 := by rw [map_neg, hω']; ring
    rw [← coe_star_integralAdeles, ← AddMemClass.coe_add, star_algebraMap_integralAdeles, ← map_add,
      h, map_one, OneMemClass.coe_one]
  have h_mul : i * -i = 1 := by linear_combination -hi
  let ν := Units.mkOfMulEqOne (ι' i) (ι' (-i)) (by rw [← map_mul, h_mul, map_one])
  have hν : star ν = -ν := Units.ext (by simp [ν, ι', hi'])
  exact tsum_ofReal_vacuumCoeffNorm_cosetRep_le (ι' (-ω)).property hc₀ hν hϖ hA

/-- Real-valued form of `tsum_ofReal_vacuumCoeffNorm_cosetRep_le_of_roots`: under the same
hypotheses, the moduli `[L : L ∩ r(q)⁻¹L]^{-M/2}` are summable and sum to at most `3/2`. -/
theorem summable_and_tsum_vacuumCoeffNorm_cosetRep_le_of_roots {ω i : 𝓞 E}
    (hω : ω ^ 2 + ω + 1 = 0) (hi : i ^ 2 + 1 = 0) {A : Set (HeightOneSpectrum (𝓞 E))}
    {ϖ : (w : HeightOneSpectrum (𝓞 E)) → w.adicCompletion E}
    (hϖ : ∀ w ∈ A ∪ conjPlace ⁻¹' A, Valued.v (ϖ w) = WithZero.exp (-1 : ℤ)) {M : ℕ}
    (hA : ∑' w : ↥(A ∪ conjPlace ⁻¹' A),
      ENNReal.ofReal ((w : HeightOneSpectrum (𝓞 E)).stepWeight ι M (ϖ w)) ≤ 1 / 3) :
    (Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      vacuumCoeffNorm M (cosetRep q)) ∧
    ∑' q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A,
      vacuumCoeffNorm M (cosetRep q) ≤ 3 / 2 := by
  have h_enn := tsum_ofReal_vacuumCoeffNorm_cosetRep_le_of_roots hω hi hϖ hA
  have h_sum : Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      vacuumCoeffNorm M (cosetRep q) :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top (by finiteness) h_enn)).congr fun q ↦
      ENNReal.toReal_ofReal (vacuumCoeffNorm_pos _ _).le
  refine ⟨h_sum, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3 / 2),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (vacuumCoeffNorm_pos _ _).le) h_sum]
  exact h_enn.trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])

/-- **The vacuum coefficients are summable over the cosets of any level.** Let `E` contain roots
`ω` of `X² + X + 1` and `i` of `X² + 1`. If `2n < M` (`n = Nat.card ι`), then for every `A` the
moduli `[L : L ∩ r(q)⁻¹L]^{-M/2}` are summable over `G_f/K_A`. -/
theorem summable_vacuumCoeffNorm_cosetRep {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0)
    (hi : i ^ 2 + 1 = 0) {M : ℕ} (hM : 2 * Nat.card ι < M) (A : Set (HeightOneSpectrum (𝓞 E))) :
    Summable fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι A ↦
      vacuumCoeffNorm M (cosetRep q) := by
  choose π hπ using fun w : HeightOneSpectrum (𝓞 E) ↦ w.valuation_exists_uniformizer E
  have hϖ (w) : Valued.v (π w : adicCompletion E w) = WithZero.exp (-1 : ℤ) := by
    rw [valuedAdicCompletion_eq_valuation', hπ]
  exact induction_on_stepWeight ι A hM hϖ hω hi
    (fun _ hA ↦ (summable_and_tsum_vacuumCoeffNorm_cosetRep_le_of_roots hω hi
      (fun w _ ↦ hϖ w) hA).1)
    fun _ _ h ↦ summable_vacuumCoeffNorm_cosetRep_union h

/-- **The sum of the moduli of the vacuum coefficients over the places.** Let `E` contain roots `ω`
of `X² + X + 1` and `i` of `X² + 1`, and let `2n < M` (`n = Nat.card ι`). Let the numbers `loc w` be
`1` for `w ∉ A` and have the unconditional product `P`. If for each `w ∈ A` the sum of `[L : L ∩
r(q)⁻¹L]^{-M/2}` over the cosets of the level at `{w, conj w}` is the product of `loc` over the
pair, then the sum over `G_f/K_A` is `P`. -/
theorem cosetSum_vacuumCoeffNorm_eq_of_hasProd [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {ω i : 𝓞 E} (hω : ω ^ 2 + ω + 1 = 0) (hi : i ^ 2 + 1 = 0) {M : ℕ} (hM : 2 * Nat.card ι < M)
    {A : Set (HeightOneSpectrum (𝓞 E))} {loc : HeightOneSpectrum (𝓞 E) → ℝ}
    (h_off : ∀ w ∉ A, loc w = 1)
    (h_pair : ∀ w ∈ A, cosetSum (vacuumCoeffNorm (E := E) (ι := ι) M) {w, w.conjPlace} =
      ∏ u ∈ ({w, w.conjPlace} : Finset (HeightOneSpectrum (𝓞 E))), loc u)
    {P : ℝ} (h_prod : HasProd loc P) :
    cosetSum (vacuumCoeffNorm (E := E) (ι := ι) M) A = P := by
  exact cosetSum_eq_of_hasProd (fun u _ k hk ↦ vacuumCoeffNorm_mul_right_of_mem hk.1 M u)
    (vacuumCoeffNorm_one M)
    (fun S _ T _ h u hu v hv ↦ vacuumCoeffNorm_mul_of_mem_supportedOn_compl M hu
      (supportedOn_mono h.subset_compl_left hv))
    ((summable_vacuumCoeffNorm_cosetRep hω hi hM A).congr fun q ↦
      (Real.norm_of_nonneg (vacuumCoeffNorm_pos _ _).le).symm) h_off h_pair h_prod

end TauCeti.finiteAdelicUnitaryGroup

end
