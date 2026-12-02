/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.AddChar

/-!
# Integrals of additive characters over cosets

An additive character `χ` that is nontrivial on an additive subgroup `H` has integral zero over
every coset `x₀ + H`, for any right-invariant measure: translating by an element `v ∈ H` with
`χ v ≠ 1` multiplies the integral by `χ v` and leaves the coset unchanged. No finiteness of the
measure or integrability of `χ` is needed, because the Bochner integral is totalized.

## Main results

* `AddChar.setIntegral_vadd_addSubgroup_eq_zero`: integrals of a character over cosets of a
  subgroup on which it is nontrivial vanish.
* `AddChar.integral_eq_ite` and `AddChar.integral_eq_ite_of_injective`: orthogonality of a
  `Circle`-valued additive character against any right-invariant probability measure.
* `AddChar.tsum_eq_integral_tsum_smul`: term-by-term extraction of the trivial-character sub-sum
  of an absolutely summable Banach-space series.
* `AddChar.integral_smul_eq_zero_of_smul_comp_add`: vanishing of `∫ y, (ψ y : ℂ) • f y ∂μ` when
  `f` has a quasi-period `c • f (x + a) = f x` with `(ψ a : ℂ) ≠ c`.
* `AddChar.isOpenPosMeasure_of_separates`: a nonzero right-invariant measure on a compact additive
  group with a point-separating family of continuous characters is open-positive.

## References

This is a step of the Weyl differencing bound for class Gauss sums, whose plan follows
`New.Floors.IntegralPlace.enorm_classGaussSum_sq_le` in
`grh/src/Lib/SiegelWeil/OneVector/ClassGaussSums.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open MeasureTheory
open scoped Pointwise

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
  · obtain ⟨a, ha⟩ : ∃ a : G, χ a ≠ 1 := by
      by_contra h
      push Not at h
      exact hχ (DFunLike.ext _ _ h)
    have h0 := χ.setIntegral_vadd_addSubgroup_eq_zero μ ⊤ 0 (AddSubgroup.mem_top a) ha
    simpa [Set.vadd_set_univ] using h0

/-- **Orthogonality for an injective character family.** If `χ : AddChar I (AddChar G Circle)` is
injective, then `∫ x, (χ i x : ℂ) ∂μ` equals `1` when `i = 0` and `0` otherwise. -/
theorem integral_eq_ite_of_injective [IsProbabilityMeasure μ] {I : Type*} [AddMonoid I]
    [DecidableEq I] {χ : AddChar I (AddChar G Circle)} (hinj : Function.Injective χ) (i : I) :
    ∫ x, (χ i x : ℂ) ∂μ = if i = 0 then 1 else 0 := by
  classical
  have hiff : χ i = 1 ↔ i = 0 := by
    rw [← AddChar.map_zero_eq_one (ψ := χ), hinj.eq_iff]
  rw [(χ i).integral_eq_ite μ, if_congr hiff rfl rfl]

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
  have hterm (i : ι) : (∫ x, (ψ i x : ℂ) ∂μ) • c i = S.indicator c i := by
    rw [(ψ i).integral_eq_ite μ]
    simp [Set.indicator, hS i]
  have hsupp_ind : Function.support (S.indicator c) ⊆ T := fun i hi ↦ by
    have hc_ne : c i ≠ 0 := fun h0 ↦ hi (by simp [Set.indicator, h0])
    exact norm_ne_zero_iff.mpr hc_ne
  have hsupp_f (x : G) : Function.support (fun i : ι ↦ (ψ i x : ℂ) • c i) ⊆ T :=
    fun i hi ↦ norm_ne_zero_iff.mpr fun h0 ↦ hi (by simp [h0])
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

/-- On a compact additive group `G` with a nonzero right-invariant measure `μ`, if a family of
continuous additive characters into a Hausdorff topological group `M` separates points of `G`,
then `μ` assigns positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_of_separates {I M : Type*} [TopologicalSpace G] [CompactSpace G]
    [Group M] [TopologicalSpace M] [T2Space M] [ContinuousMul M] [NeZero μ]
    {ψ : I → AddChar G M} (hcont : ∀ i : I, Continuous (ψ i))
    (hsep : ∀ x : G, (∀ i : I, ψ i x = 1) → x = 0) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hUne
  have hopen (x : G) : IsOpen ((· + (-x + x₀)) ⁻¹' U) :=
    hU.preimage (AddChar.continuous_add_right_of_separates hcont hsep (-x + x₀))
  have hcov : (Set.univ : Set G) ⊆ ⋃ x : G, (· + (-x + x₀)) ⁻¹' U := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by simpa [← add_assoc] using hx₀⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : G ↦ (· + (-x + x₀)) ⁻¹' U)
    hopen hcov
  intro hμU
  have h0 : μ Set.univ = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc μ Set.univ
        ≤ μ (⋃ x ∈ s, (· + (-x + x₀)) ⁻¹' U) := measure_mono hs
      _ ≤ ∑ x ∈ s, μ ((· + (-x + x₀)) ⁻¹' U) := measure_biUnion_finset_le s _
      _ = ∑ _x ∈ s, μ U := Finset.sum_congr rfl fun x _ ↦ measure_preimage_add_right μ (-x + x₀) U
      _ = 0 := by simp [hμU]
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp h0)

end AddChar
