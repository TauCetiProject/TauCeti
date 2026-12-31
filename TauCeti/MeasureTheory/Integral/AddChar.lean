/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Group.Convolution.Power
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals and Fourier coefficients of additive characters

An additive character `χ` that is nontrivial on an additive subgroup `H` has integral zero over
every coset `x₀ + H`, for any right-invariant measure: translating by an element `v ∈ H` with
`χ v ≠ 1` multiplies the integral by `χ v` and leaves the coset unchanged. No finiteness of the
measure or integrability of `χ` is needed, because the Bochner integral is totalized.

Testing an absolutely summable character series against the inverse of a character selects all
terms with that character, including when the coefficients are themselves integrals.

Characters are multiplicative, so the integral of a character against a convolution of measures is
the product of its integrals.

## Main results

* `AddChar.setIntegral_vadd_addSubgroup_eq_zero`: integrals of a character over cosets of a
  subgroup on which it is nontrivial vanish.
* `AddChar.integral_eq_ite`: orthogonality of a `Circle`-valued additive character against any
  right-invariant probability measure.
* `AddChar.integral_norm_sum_mul_sq`: Parseval's identity for a finite sum of characters.
* `AddChar.tsum_eq_integral_tsum_smul`: term-by-term extraction of the trivial-character sub-sum
  of an absolutely summable Banach-space series.
* `AddChar.integral_inv_smul_tsum_coe_circle_smul`: extraction at a tested character.
* `AddChar.integral_inv_smul_integral_tsum_coe_circle_smul`: extraction when the coefficients
  are integrals over another measure space.
* `AddChar.integral_smul_eq_zero_of_smul_comp_add`: vanishing of `∫ y, (ψ y : ℂ) • f y ∂μ` when
  `f` has a quasi-period `c • f (x + a) = f x` with `(ψ a : ℂ) ≠ c`.
* `AddChar.prod_setIntegral_mul_eq_single`: a product of integrals of `ψ(t_j w) f_j(w)` over a set
  of mass one in which all but one factor are trivial.
* `AddChar.integral_conv`, `AddChar.integral_convolutionPower`: the integral of a character against
  a convolution and against a convolution power.

## References

This is a step of the Weyl differencing bound for class Gauss sums, whose plan follows
`New.Floors.IntegralPlace.enorm_classGaussSum_sq_le` in
`grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
`AddChar.integral_eq_ite`, `AddChar.tsum_eq_integral_tsum_smul`, and
`AddChar.integral_smul_eq_zero_of_smul_comp_add` are adapted from
`New.IsDualFamily.quotMean_eq_ite`, `New.IsDualFamily.tsum_coeff_eq_quotMean`, and
`New.IsDualFamily.eq_zero_of_quotMean_mul_eq_zero` in
`src/Lib/General/Analysis/FourierTransforms.lean` of the same repository.
-/

public section

open MeasureTheory
open scoped ComplexConjugate Pointwise

namespace AddChar

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
  (χ : AddChar G Circle) (μ : Measure G) [μ.IsAddRightInvariant]

/-- **Orthogonality on cosets.** If the character `χ` is nontrivial on the additive subgroup `H`,
as witnessed by `v ∈ H` with `χ v ≠ 1`, then its integral over every coset `x₀ + H` vanishes for
a right-invariant measure. -/
theorem setIntegral_vadd_addSubgroup_eq_zero (H : AddSubgroup G) (x₀ : G) {v : G} (hv : v ∈ H)
    (hχ : χ v ≠ 1) : ∫ x in x₀ +ᵥ (H : Set G), (χ x : ℂ) ∂μ = 0 := by
  -- right translation by `v` is the action of `op v`, which fixes the coset since `-v ∈ H`
  have hpre : (· + v) ⁻¹' (x₀ +ᵥ (H : Set G)) = x₀ +ᵥ (H : Set G) := by
    change (fun y ↦ AddOpposite.op v +ᵥ y) ⁻¹' _ = _
    rw [Set.preimage_vadd, ← AddOpposite.op_neg, leftAddCoset_rightAddCoset,
      rightAddCoset_mem_rightAddCoset H (H.neg_mem hv)]
  have key := setIntegral_map_equiv (μ := μ) (MeasurableEquiv.addRight v) (fun x ↦ (χ x : ℂ))
    (x₀ +ᵥ (H : Set G))
  rw [MeasurableEquiv.coe_addRight, map_add_right_eq_self, hpre] at key
  simp only [map_add_eq_mul, Circle.coe_mul, integral_mul_const] at key
  refine ((mul_eq_mul_left_iff.1 ((mul_one _).trans key)).resolve_left fun h ↦ hχ ?_)
  exact Circle.coe_inj.1 (h.symm.trans Circle.coe_one.symm)

/-- **Orthogonality of additive characters.** For any `Circle`-valued additive character `χ` on a
measurable additive group `G` with a right-invariant probability measure `μ`, the integral of `χ`
is `1` if `χ = 1` and `0` otherwise. -/
theorem integral_eq_ite [IsProbabilityMeasure μ] :
    ∫ x, (χ x : ℂ) ∂μ = if χ = 1 then 1 else 0 := by
  split_ifs with hχ
  · simp [hχ]
  · obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hχ
    have h0 := χ.setIntegral_vadd_addSubgroup_eq_zero μ ⊤ 0 (AddSubgroup.mem_top a) ha
    simpa [Set.vadd_set_univ] using h0

/-- **Term-by-term extraction of trivial-character terms.** Let `ψ : ι → AddChar G Circle` be a
measurable family of characters on `G` with a right-invariant probability measure `μ`, trivial
precisely on `S`. For an absolutely summable family `c : ι → E` in a complex Banach space `E`,
integrating `x ↦ ∑' i, (ψ i x : ℂ) • c i` against `μ` recovers `∑' i : S, c i`. -/
theorem tsum_eq_integral_tsum_smul [IsProbabilityMeasure μ] {ι E : Type*}
    {ψ : ι → AddChar G Circle}
    (hmeas : ∀ i : ι, AEStronglyMeasurable (fun x : G ↦ (ψ i x : ℂ)) μ)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ι → E} (hc : Summable fun i ↦ ‖c i‖) {S : Set ι}
    (hS : ∀ i : ι, ψ i = 1 ↔ i ∈ S) :
    ∑' i : S, c i = ∫ x, ∑' i : ι, (ψ i x : ℂ) • c i ∂μ := by
  classical
  let T : Set ι := Function.support fun i ↦ ‖c i‖
  have : Countable T := Set.countable_coe_iff.mpr hc.countable_support
  have hT_eq : T = Function.support c := Set.ext fun i ↦ norm_ne_zero_iff
  have hterm (i : ι) : (∫ x, (ψ i x : ℂ) ∂μ) • c i = S.indicator c i := by
    rw [(ψ i).integral_eq_ite μ]
    simp [Set.indicator, hS i]
  have hsupp_ind : Function.support (S.indicator c) ⊆ T := by
    rw [hT_eq, Set.support_indicator]
    exact Set.inter_subset_right
  have hsupp_f (x : G) : Function.support (fun i : ι ↦ (ψ i x : ℂ) • c i) ⊆ T := by
    rw [hT_eq]
    exact Function.support_smul_subset_right (fun i : ι ↦ (ψ i x : ℂ)) c
  have hint (i : T) : Integrable (fun x : G ↦ (ψ i x : ℂ) • c i) μ :=
    Integrable.of_bound ((hmeas i).smul_const (c i)) ‖c i‖
      (Filter.Eventually.of_forall fun x ↦ by rw [norm_smul, Circle.norm_coe, one_mul])
  have hsum_T : Summable fun i : T ↦ ∫ x, ‖(ψ i x : ℂ) • c i‖ ∂μ := by
    have hcT : Summable fun i : T ↦ ‖c i‖ := hc.comp_injective Subtype.val_injective
    simpa [norm_smul, integral_const] using hcT
  calc ∑' i : S, c i
      = ∑' i : ι, S.indicator c i := tsum_subtype S c
    _ = ∑' i : T, S.indicator c i := (tsum_subtype_eq_of_support_subset hsupp_ind).symm
    _ = ∑' i : T, ∫ x, (ψ i x : ℂ) • c i ∂μ := by
        simp only [integral_smul_const, hterm]
    _ = ∫ x, ∑' i : T, (ψ i x : ℂ) • c i ∂μ :=
        integral_tsum_of_summable_integral_norm hint hsum_T
    _ = ∫ x, ∑' i : ι, (ψ i x : ℂ) • c i ∂μ := by
        congr 1
        funext x
        exact tsum_subtype_eq_of_support_subset (hsupp_f x)

section FourierCoefficients

variable {G E ι : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  {μ : Measure G} [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A Fourier coefficient of an absolutely summable character series with values in a complex
Banach space is the sum of the coefficients with the tested character `ψ`. -/
theorem integral_inv_smul_tsum_coe_circle_smul [CompleteSpace E]
    (ψ : AddChar G Circle) (χ : ι → AddChar G Circle) (c : ι → E)
    (hχ : ∀ i, AEStronglyMeasurable (fun x ↦ ((χ i - ψ : AddChar G Circle) x : ℂ)) μ)
    (hc : Summable fun i ↦ ‖c i‖) :
    ∫ x, (ψ x : ℂ)⁻¹ • (∑' i, (χ i x : ℂ) • c i) ∂μ =
      ∑' i : ↑({i | χ i = ψ} : Set ι), c i := by
  have hsum (x : G) : (ψ x : ℂ)⁻¹ • (∑' i, (χ i x : ℂ) • c i) =
      ∑' i, ((χ i - ψ : AddChar G Circle) x : ℂ) • c i := by
    rw [← tsum_const_smul'']
    apply tsum_congr
    intro i
    simp only [smul_smul, sub_apply, map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv]
    rw [mul_comm]
  simp_rw [hsum]
  exact (tsum_eq_integral_tsum_smul μ hχ hc (S := {i | χ i = ψ}) (fun _ ↦ sub_eq_zero)).symm

/-- Fourier extraction for a countable series whose terms are absolutely integrable in total
norm over a second measure space. Only the character factor depends on the outer variable. -/
theorem integral_inv_smul_integral_tsum_coe_circle_smul {X : Type*}
    [Countable ι] [MeasurableSpace X] {ν : Measure X}
    (ψ : AddChar G Circle) (χ : ι → AddChar G Circle) (k : ι → X → E)
    (hχ : ∀ i, AEStronglyMeasurable (fun x ↦ ((χ i - ψ : AddChar G Circle) x : ℂ)) μ)
    (hk : ∀ i, Integrable (k i) ν) (hs : Summable fun i ↦ ∫ x, ‖k i x‖ ∂ν) :
    ∫ y, (ψ y : ℂ)⁻¹ • (∫ x, ∑' i, (χ i y : ℂ) • k i x ∂ν) ∂μ =
      ∑' i : ↑({i | χ i = ψ} : Set ι), ∫ x, k i x ∂ν := by
  by_cases hE : CompleteSpace E
  · have hintegral (y : G) : (∫ x, ∑' i, (χ i y : ℂ) • k i x ∂ν) =
        ∑' i, (χ i y : ℂ) • ∫ x, k i x ∂ν := by
      calc
        _ = ∑' i, ∫ x, (χ i y : ℂ) • k i x ∂ν :=
          (integral_tsum_of_summable_integral_norm (F := fun i x ↦ (χ i y : ℂ) • k i x)
            (fun i ↦ (hk i).smul (χ i y : ℂ)) (by simpa [norm_smul] using hs)).symm
        _ = _ := by simp only [integral_smul]
    simp_rw [hintegral]
    exact ψ.integral_inv_smul_tsum_coe_circle_smul χ _ hχ
      (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm _))
  · simp [integral_of_not_completeSpace hE]

/-- **Parseval's identity for a finite character sum.** Distinct characters are orthonormal in
`L²(μ)` for an invariant probability measure `μ`, so
`∫ x, ‖∑ ψ ∈ s, c ψ * ψ x‖ ^ 2 ∂μ = ∑ ψ ∈ s, ‖c ψ‖ ^ 2`. -/
theorem integral_norm_sum_mul_sq {s : Finset (AddChar G Circle)}
    (hs : ∀ ψ ∈ s, AEStronglyMeasurable (fun x ↦ (ψ x : ℂ)) μ) (c : AddChar G Circle → ℂ) :
    ∫ x, ‖∑ ψ ∈ s, c ψ * ψ x‖ ^ 2 ∂μ = ∑ ψ ∈ s, ‖c ψ‖ ^ 2 := by
  have hchar (ψ χ : AddChar G Circle) (x : G) :
      c ψ * ψ x * conj (c χ * χ x) = c ψ * conj (c χ) * ((ψ - χ : AddChar G Circle) x : ℂ) := by
    rw [sub_apply', Circle.coe_div, map_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    ring
  have hint {ψ χ : AddChar G Circle} (hψ : ψ ∈ s) (hχ : χ ∈ s) :
      Integrable (fun x ↦ c ψ * ψ x * conj (c χ * χ x)) μ :=
    .of_bound (((hs ψ hψ).const_mul _).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable ((hs χ hχ).const_mul _)))
      (‖c ψ‖ * ‖c χ‖) (.of_forall fun x ↦ by simp)
  refine Complex.ofReal_injective ?_
  calc ((∫ x, ‖∑ ψ ∈ s, c ψ * ψ x‖ ^ 2 ∂μ : ℝ) : ℂ)
      = ∫ x, ∑ ψ ∈ s, ∑ χ ∈ s, c ψ * ψ x * conj (c χ * χ x) ∂μ := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    _ = ∑ ψ ∈ s, ∑ χ ∈ s, if ψ = χ then c ψ * conj (c χ) else 0 := by
        rw [integral_finsetSum _ fun ψ hψ ↦ integrable_finsetSum _ fun χ hχ ↦ hint hψ hχ]
        refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
        rw [integral_finsetSum _ fun χ hχ ↦ hint hψ hχ]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        simp_rw [hchar, integral_const_mul, integral_eq_ite, one_eq_zero, sub_eq_zero, mul_ite,
          mul_one, mul_zero]
    _ = ((∑ ψ ∈ s, ‖c ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun ψ hψ ↦ by simp [hψ, Complex.mul_conj']

end FourierCoefficients

/-- If `f : G → E` satisfies the quasi-periodicity relation `∀ x, c • f (x + a) = f x` and
`(ψ a : ℂ) ≠ c`, then `∫ y, (ψ y : ℂ) • f y ∂μ = 0`. -/
theorem integral_smul_eq_zero_of_smul_comp_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (ψ : AddChar G Circle) {f : G → E} {a : G} {c : ℂ}
    (hper : ∀ x : G, c • f (x + a) = f x) (hψ : (ψ a : ℂ) ≠ c) :
    ∫ y, (ψ y : ℂ) • f y ∂μ = 0 := by
  have hshift : (ψ a : ℂ) • ∫ y, (ψ y : ℂ) • f (y + a) ∂μ = ∫ y, (ψ y : ℂ) • f y ∂μ := by
    rw [← integral_smul, ← integral_add_right_eq_self (fun y : G ↦ (ψ y : ℂ) • f y) a]
    congr 1
    funext y
    rw [AddChar.map_add_eq_mul, Circle.coe_mul, smul_smul, mul_comm]
  have hcmul : (ψ a : ℂ) • ∫ y, (ψ y : ℂ) • f y ∂μ = c • ∫ y, (ψ y : ℂ) • f y ∂μ := by
    calc (ψ a : ℂ) • ∫ y, (ψ y : ℂ) • f y ∂μ
        = (ψ a : ℂ) • ∫ y, c • ((ψ y : ℂ) • f (y + a)) ∂μ := by
          congr 2
          funext y
          rw [smul_comm, hper y]
      _ = c • ((ψ a : ℂ) • ∫ y, (ψ y : ℂ) • f (y + a) ∂μ) := by
          rw [integral_smul, smul_comm]
      _ = c • ∫ y, (ψ y : ℂ) • f y ∂μ := by rw [hshift]
  have hsub : ((ψ a : ℂ) - c) • ∫ y, (ψ y : ℂ) • f y ∂μ = 0 := by
    rw [sub_smul, hcmul, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hψ)

/-- **A product of integrals with one nontrivial factor.** Let `μ` give a set `s` of a ring `F`
mass one and let `ψ` be an additive character of `F`. For finitely many `t_j ∈ F` and functions
`f_j` on `F` with `t_j = 0` and `f_j = 1` for `j ≠ j₀`, the product over `j` of
`∫_s ψ(t_j w) f_j(w) dμ(w)` is `∫_s f_{j₀}(w) ψ(t_{j₀} w) dμ(w)`. -/
theorem prod_setIntegral_mul_eq_single {F : Type*} [Ring F] [MeasurableSpace F] {μ : Measure F}
    {s : Set F} (hμ : μ s = 1) (ψ : AddChar F Circle) {ι : Type*} [Fintype ι] (j₀ : ι)
    {t : ι → F} {f : ι → F → ℂ} (ht : ∀ j ≠ j₀, t j = 0) (hf : ∀ j ≠ j₀, f j = 1) :
    ∏ j, ∫ w in s, (ψ (t j * w) : ℂ) * f j w ∂μ = ∫ w in s, f j₀ w * (ψ (t j₀ * w) : ℂ) ∂μ := by
  rw [Fintype.prod_eq_single j₀ fun j hj ↦ by simp [ht j hj, hf j hj, measureReal_def, hμ]]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ mul_comm _ _)

section Convolution

variable {M 𝕜 : Type*} [AddMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M] [RCLike 𝕜]
  {ψ : AddChar M 𝕜}

/-- The integral of a measurable additive character against a convolution of measures is the product
of its integrals. The character need not be integrable. -/
protected theorem integral_conv (hψ : Measurable ψ) (μ ν : Measure M) [SFinite μ] [SFinite ν] :
    ∫ x, ψ x ∂(μ ∗ ν) = (∫ x, ψ x ∂μ) * ∫ x, ψ x ∂ν := by
  rw [Measure.conv, integral_map measurable_add.aemeasurable hψ.aestronglyMeasurable]
  simp only [map_add_eq_mul, integral_prod_mul]

/-- The integral of a measurable additive character against a convolution power of a measure is the
power of its integral. -/
theorem integral_convolutionPower (hψ : Measurable ψ) (μ : Measure M) [SFinite μ] (t : ℕ) :
    ∫ x, ψ x ∂(μ.convolutionPower t) = (∫ x, ψ x ∂μ) ^ t := by
  induction t with
  | zero => simp [integral_dirac' _ _ hψ.stronglyMeasurable]
  | succ t ih => rw [Measure.convolutionPower_succ, AddChar.integral_conv hψ, ih, pow_succ]

end Convolution

end AddChar
