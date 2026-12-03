/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.GroupTheory.Coset.Basic

/-!
# Averaging over cosets of a subgroup

Let `μ` be a right-invariant measure on an additive group and `M` a subgroup of positive finite
measure. If a set `S` is a union of cosets `v + M` and a measurable function integrable on `S` has
integral zero over every coset `v + M` with `v ∈ S`, then it has integral zero over `S`. The proof
averages the translates `v ↦ f (v + m)` over `m ∈ M`: each has the same integral over `S` by
invariance, and swapping the two integrals (Fubini) gives the integrals over the cosets.

When `L ≤ L'` are subgroups with `L' ⧸ L` finite and `f` is invariant under `L` on `L'`, cutting
`L'` into the cosets of `L` instead computes the integral over `L'` as a finite sum.

## Main results

* `MeasureTheory.setIntegral_eq_zero_of_forall_setIntegral_add_eq_zero`: the integral over `S`
  vanishes when the integral over every coset in `S` does.
* `MeasureTheory.setIntegral_addSubgroup_eq_smul_finsum`: for a right-invariant measure,
  subgroups `L ≤ L'` with finite quotient and a function invariant under `L` on `L'`,
  `∫_{L'} f = vol L • ∑_{L'/L} f`.
-/

public section

open Set Filter
open scoped ENNReal Pointwise

namespace MeasureTheory

variable {V E : Type*} [AddGroup V] [MeasurableSpace V] [MeasurableAdd₂ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure V) [μ.IsAddRightInvariant] [SFinite μ]

/-- **Averaging over a subgroup.** If `S` is a union of cosets of `M`, with `M` of positive finite
measure, and a strongly measurable `f`, integrable on `S`, has integral zero over every coset
`v + M` with `v ∈ S`, then `f` has integral zero over `S`. -/
theorem setIntegral_eq_zero_of_forall_setIntegral_add_eq_zero {M : AddSubgroup V} {S : Set V}
    (hM : MeasurableSet (M : Set V)) (hS : MeasurableSet S)
    (hSM : ∀ m ∈ M, ∀ v, v + m ∈ S ↔ v ∈ S) (hμM : μ M ≠ 0) (hμMfin : μ M ≠ ∞)
    {f : V → E} (hf : StronglyMeasurable f) (hfS : IntegrableOn f S μ)
    (h0 : ∀ v ∈ S, ∫ m in M, f (v + m) ∂μ = 0) :
    ∫ v in S, f v ∂μ = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  set g : V → E := S.indicator f with hg
  have hgint : Integrable g μ := (integrable_indicator_iff hS).mpr hfS
  have hgS : ∀ m ∈ M, ∀ v, g (v + m) = S.indicator (fun v ↦ f (v + m)) v := fun m hm v ↦ by
    by_cases hv : v ∈ S
    · rw [hg, indicator_of_mem ((hSM m hm v).2 hv), indicator_of_mem hv]
    · rw [hg, indicator_of_notMem (fun h ↦ hv ((hSM m hm v).1 h)), indicator_of_notMem hv]
  -- Each translate of `g` has the same integral as `g`, which is the integral of `f` over `S`.
  have htrans : ∀ m, ∫ v, g (v + m) ∂μ = ∫ v in S, f v ∂μ := fun m ↦ by
    rw [integral_add_right_eq_self (μ := μ) g m, hg, integral_indicator hS]
  -- Average over `M` and swap the integrals.
  have : IsFiniteMeasure (μ.restrict M) := isFiniteMeasure_restrict.mpr hμMfin
  have hF : Integrable (Function.uncurry fun (m v : V) ↦ g (v + m)) ((μ.restrict M).prod μ) := by
    refine (integrable_prod_iff ((hf.indicator hS).comp_measurable
      (measurable_snd.add measurable_fst)).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun m ↦ hgint.comp_add_right m, ?_⟩
    exact (integrable_const (∫ v, ‖g v‖ ∂μ)).congr (Eventually.of_forall fun m ↦
      (integral_add_right_eq_self (μ := μ) (fun v ↦ ‖g v‖) m).symm)
  have hswap := integral_integral_swap hF
  have hinner : ∀ v, ∫ m in M, g (v + m) ∂μ = 0 := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [← h0 v hv]
      exact setIntegral_congr_fun hM fun m hm ↦ by rw [hgS m hm, indicator_of_mem hv]
    · refine (setIntegral_congr_fun hM fun m hm ↦ ?_).trans (integral_zero V E)
      rw [hgS m hm, indicator_of_notMem hv]
  simp only [hinner, integral_zero, htrans, setIntegral_const] at hswap
  exact (smul_eq_zero.mp hswap).resolve_left (ENNReal.toReal_ne_zero.mpr ⟨hμM, hμMfin⟩)

section FiniteQuotient

variable {V E : Type*} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V] {μ : Measure V}
  [μ.IsAddRightInvariant] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Integrals over a finite union of cosets.** Let `μ` be a right-invariant measure and let
`L ≤ L'` be additive subgroups with `L` measurable of finite measure and `L' ⧸ L` finite. If
`f (x + l) = f x` for `x ∈ L'` and `l ∈ L`, then `∫_{L'} f = vol L • ∑_{c ∈ L' ⧸ L} f c.out`,
evaluating `f` at the chosen representative `c.out`; by the invariance of `f` any other
representative gives the same value. -/
theorem setIntegral_addSubgroup_eq_smul_finsum {L L' : AddSubgroup V} (hLL' : L ≤ L')
    [Finite (L' ⧸ L.addSubgroupOf L')] (hL : MeasurableSet (L : Set V)) (hμL : μ L ≠ ∞)
    {f : V → E} (hf : ∀ x ∈ L', ∀ l ∈ L, f (x + l) = f x) :
    ∫ x in L', f x ∂μ = μ.real L • ∑ᶠ c : L' ⧸ L.addSubgroupOf L', f (c.out : V) := by
  have := Fintype.ofFinite (L' ⧸ L.addSubgroupOf L')
  set s : L' ⧸ L.addSubgroupOf L' → Set V := fun c ↦ (c.out : V) +ᵥ (L : Set V)
  have hs : ∀ c, MeasurableSet (s c) := fun c ↦ hL.const_vadd (c.out : V)
  have hfs : ∀ c, ∀ x ∈ s c, f x = f (c.out : V) := by
    rintro c _ ⟨l, hl, rfl⟩
    simp only [vadd_eq_add]
    exact hf _ c.out.property l hl
  have hμs : ∀ c, μ (s c) = μ L := fun c ↦ by
    rw [← measure_preimage_add_right μ (-(c.out : V)) L]
    congr 1
    ext x
    rw [mem_preimage, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
  have hint : ∀ c, IntegrableOn f (s c) μ := fun c ↦
    (integrableOn_const (C := f (c.out : V)) (by rw [hμs]; exact hμL)).congr_fun
      (fun x hx ↦ (hfs c x hx).symm) (hs c)
  rw [← QuotientAddGroup.iUnion_out_vadd_addSubgroupOf_eq hLL',
    integral_iUnion_fintype hs QuotientAddGroup.pairwise_disjoint_out_vadd_addSubgroupOf hint,
    finsum_eq_sum_of_fintype, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [setIntegral_congr_fun (hs c) (hfs c), setIntegral_const, measureReal_def, hμs,
    ← measureReal_def]

end FiniteQuotient

end MeasureTheory
