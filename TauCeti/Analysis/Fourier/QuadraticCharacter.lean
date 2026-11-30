/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Algebra.Group.AddSubgroup.CharacterAnnihilator

/-!
# Integrals of a character of a quadratic map over growing subgroups

Let `ψ : AddChar R Circle`, let `Q : QuadraticMap R V R` with polar form
`B = QuadraticMap.polarBilin Q`, so that `Q (v + m) = Q v + Q m + B v m`, and let `μ` be a
translation-invariant measure on `V`. This file shows that the integral of `ψ ∘ Q` over a
subgroup `L` stops changing once `L` contains the character annihilator of a subgroup `M` on
which `ψ ∘ Q` is trivial.

The reason is that on a coset `v + M` the phase is `ψ (Q (v + m)) = ψ (Q v) ψ (B v m)`, and the
character `m ↦ ψ (B v m)` of `M` is nontrivial, so has integral zero over `M`, as soon as `v` lies
outside the annihilator `M⊥ = {w | ψ (B m w) = 1 for all m ∈ M}`. Averaging over `M` therefore
kills the integral of `ψ ∘ Q` over `L₂ \ L₁` whenever `M ≤ L₁ ≤ L₂` and `M⊥ ≤ L₁`.

Over a nonarchimedean local field this is the stabilization of the quadratic Gauss integrals
`∫_L ψ (Q x) dx` for large lattices `L`, whose limit defines the Weil index of `Q`
(`TauCeti/NumberTheory/LocalField/AddChar/WeilIndex.lean`). No topology, nondegeneracy or Haar
normalization is assumed here beyond what each statement uses.

## Main results

* `QuadraticMap.setIntegral_char_polar_eq_zero`: `∫_M ψ (B v m) dm = 0` for `v ∉ M⊥`.
* `QuadraticMap.setIntegral_char_add_eq_zero`: `∫_{v + M} ψ ∘ Q = 0` for `v ∉ M⊥` when `ψ ∘ Q`
  is trivial on `M`.
* `QuadraticMap.setIntegral_char_eq_of_le`: `∫_{L₂} ψ ∘ Q = ∫_{L₁} ψ ∘ Q` for `M ≤ L₁ ≤ L₂`
  with `ψ ∘ Q = 1` on `M` and `M⊥ ≤ L₁`.

-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace QuadraticMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [MeasurableSpace V]
  (ψ : AddChar R Circle) (Q : QuadraticMap R V R) (μ : Measure V)

omit [MeasurableSpace V] in
/-- The character of a quadratic map at a sum: `ψ (Q (v + m)) = ψ (Q v) ψ (Q m) ψ (B v m)`. -/
theorem char_apply_add (v m : V) :
    (ψ (Q (v + m)) : ℂ) = ψ (Q v) * ψ (Q m) * ψ (polar Q v m) := by
  have h : Q (v + m) = Q v + Q m + polar Q v m := by rw [polar]; ring
  rw [h, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  push_cast
  ring

variable [MeasurableAdd V] [μ.IsAddRightInvariant]

/-- **A nontrivial character integrates to zero.** If `v` lies outside the annihilator of `M`
for the polar form of `Q`, the character `m ↦ ψ (B v m)` of `M` has integral zero over `M`. -/
theorem setIntegral_char_polar_eq_zero {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    {v : V} (hv : v ∉ M.characterAnnihilator ψ (polarBilin Q)) :
    ∫ m in M, (ψ (polar Q v m) : ℂ) ∂μ = 0 := by
  simp only [AddSubgroup.mem_characterAnnihilator, not_forall] at hv
  obtain ⟨m₀, hm₀, hne⟩ := hv
  rw [polarBilin_apply_apply, polar_comm] at hne
  set f : V → ℂ := (M : Set V).indicator fun m ↦ (ψ (polar Q v m) : ℂ) with hf
  have hshift : ∀ m, f (m + m₀) = ψ (polar Q v m₀) * f m := fun m ↦ by
    by_cases hm : m ∈ M
    · rw [hf, indicator_of_mem (show m + m₀ ∈ (M : Set V) from M.add_mem hm hm₀),
        indicator_of_mem (show m ∈ (M : Set V) from hm), polar_add_right,
        AddChar.map_add_eq_mul]
      push_cast
      ring
    · rw [hf, indicator_of_notMem (show m + m₀ ∉ (M : Set V) from fun h ↦ hm (by
        simpa using M.sub_mem h hm₀)), indicator_of_notMem (show m ∉ (M : Set V) from hm),
        mul_zero]
  have h := integral_add_right_eq_self (μ := μ) f m₀
  simp only [hshift, integral_const_mul] at h
  rw [← integral_indicator hM]
  have hc : (ψ (polar Q v m₀) : ℂ) ≠ 1 := fun h1 ↦ hne (Circle.coe_eq_one.mp h1)
  have : ((ψ (polar Q v m₀) : ℂ) - 1) * ∫ m, f m ∂μ = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc)

/-- On a coset `v + M` with `v` outside the annihilator of `M`, `ψ ∘ Q` has integral zero when
it is trivial on `M`. -/
theorem setIntegral_char_add_eq_zero {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    (hQM : ∀ m ∈ M, ψ (Q m) = 1) {v : V} (hv : v ∉ M.characterAnnihilator ψ (polarBilin Q)) :
    ∫ m in M, (ψ (Q (v + m)) : ℂ) ∂μ = 0 := by
  calc ∫ m in M, (ψ (Q (v + m)) : ℂ) ∂μ = ∫ m in M, (ψ (Q v) : ℂ) * ψ (polar Q v m) ∂μ := by
        refine setIntegral_congr_fun hM fun m hm ↦ ?_
        rw [char_apply_add, hQM m hm]
        simp
    _ = 0 := by rw [integral_const_mul, setIntegral_char_polar_eq_zero ψ Q μ hM hv, mul_zero]

/-- **Averaging over a subgroup.** If `S ⊆ L` is a union of cosets of `M`, with `L` of finite and
`M` of positive measure, and a bounded measurable `f` has integral zero over every coset `v + M`
with `v ∈ S`, then `f` has integral zero over `S`. -/
private theorem setIntegral_eq_zero_of_coset [MeasurableAdd₂ V] [SFinite μ] {M : AddSubgroup V}
    {S L : Set V} (hM : MeasurableSet (M : Set V)) (hS : MeasurableSet S) (hL : MeasurableSet L)
    (hSL : S ⊆ L) (hSM : ∀ m ∈ M, ∀ v, v + m ∈ S ↔ v ∈ S) (hμM : μ M ≠ 0) (hμMfin : μ M ≠ ∞)
    (hμL : μ L ≠ ∞) {f : V → ℂ} (hf : Measurable f) (hb : ∀ v, ‖f v‖ ≤ 1)
    (h0 : ∀ v ∈ S, ∫ m in M, f (v + m) ∂μ = 0) :
    ∫ v in S, f v ∂μ = 0 := by
  set g : V → ℂ := S.indicator f with hg
  have hgS : ∀ m ∈ M, ∀ v, g (v + m) = S.indicator (fun v ↦ f (v + m)) v := fun m hm v ↦ by
    by_cases hv : v ∈ S
    · rw [hg, indicator_of_mem ((hSM m hm v).2 hv), indicator_of_mem hv]
    · rw [hg, indicator_of_notMem (fun h ↦ hv ((hSM m hm v).1 h)), indicator_of_notMem hv]
  -- Each translate of `g` by `m ∈ M` has the same integral over `L`.
  have htrans : ∀ m ∈ M, ∫ v in L, g (v + m) ∂μ = ∫ v in S, f v ∂μ := fun m hm ↦ by
    have hLall : ∫ v in L, g (v + m) ∂μ = ∫ v, g (v + m) ∂μ := by
      rw [← integral_indicator hL]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ L
      · rw [indicator_of_mem hv]
      · rw [indicator_of_notMem hv]
        exact ((hgS m hm v).trans (indicator_of_notMem (fun h ↦ hv (hSL h)) _)).symm
    rw [hLall, integral_add_right_eq_self (μ := μ) g m, hg, integral_indicator hS]
  -- Average over `M` and swap the integrals.
  have : IsFiniteMeasure (μ.restrict M) := isFiniteMeasure_restrict.mpr hμMfin
  have : IsFiniteMeasure (μ.restrict L) := isFiniteMeasure_restrict.mpr hμL
  have hF : Integrable (Function.uncurry fun (m v : V) ↦ g (v + m))
      ((μ.restrict M).prod (μ.restrict L)) :=
    Integrable.of_bound (C := 1)
      ((hf.indicator hS).comp (measurable_snd.add measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ (norm_indicator_le_norm_self f (p.2 + p.1)).trans (hb _))
  have hswap := integral_integral_swap hF
  have hinner : ∀ v, ∫ m in M, g (v + m) ∂μ = 0 := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [← h0 v hv]
      exact setIntegral_congr_fun hM fun m hm ↦ by rw [hgS m hm, indicator_of_mem hv]
    · refine (setIntegral_congr_fun hM fun m hm ↦ ?_).trans (integral_zero V ℂ)
      rw [hgS m hm, indicator_of_notMem hv]
  simp only [hinner, integral_zero] at hswap
  rw [setIntegral_congr_fun hM (fun m hm ↦ htrans m hm), setIntegral_const,
    Complex.real_smul] at hswap
  have hreal : μ.real M ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμM, hμMfin⟩
  exact (mul_eq_zero.mp hswap).resolve_left (by exact_mod_cast hreal)

/-- **Stabilization of quadratic Gauss integrals.** Let `M ≤ L₁ ≤ L₂` be measurable subgroups with
`ψ ∘ Q` trivial on `M`, the annihilator of `M` for the polar form contained in `L₁`, `M` of
positive measure and `L₂` of finite measure. Then `ψ ∘ Q` has the same integral over `L₁` and
over `L₂`. -/
theorem setIntegral_char_eq_of_le [MeasurableAdd₂ V] [SFinite μ] {M L₁ L₂ : AddSubgroup V}
    (hM : MeasurableSet (M : Set V)) (hL₁ : MeasurableSet (L₁ : Set V))
    (hL₂ : MeasurableSet (L₂ : Set V)) (hML₁ : M ≤ L₁) (hL₁₂ : L₁ ≤ L₂)
    (hQM : ∀ m ∈ M, ψ (Q m) = 1) (hann : M.characterAnnihilator ψ (polarBilin Q) ≤ L₁)
    (hμM : μ M ≠ 0) (hμL₂ : μ L₂ ≠ ∞) (hmeas : Measurable fun v ↦ (ψ (Q v) : ℂ)) :
    ∫ v in L₂, (ψ (Q v) : ℂ) ∂μ = ∫ v in L₁, (ψ (Q v) : ℂ) ∂μ := by
  have hint : IntegrableOn (fun v ↦ (ψ (Q v) : ℂ)) L₂ μ :=
    Measure.integrableOn_of_bounded (M := 1) hμL₂ hmeas.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by simp)
  rw [← union_sdiff_cancel (show (L₁ : Set V) ⊆ L₂ from hL₁₂), setIntegral_union
    disjoint_sdiff_right (hL₂.diff hL₁) (hint.mono_set (by exact hL₁₂))
    (hint.mono_set sdiff_subset), add_eq_left]
  refine setIntegral_eq_zero_of_coset μ hM (hL₂.diff hL₁) hL₂ sdiff_subset (fun m hm v ↦ ?_) hμM
    (ne_top_of_le_ne_top hμL₂ (measure_mono (hML₁.trans hL₁₂))) hμL₂ hmeas (fun v ↦ by simp)
    fun v hv ↦ setIntegral_char_add_eq_zero ψ Q μ hM hQM fun h ↦ hv.2 (hann h)
  simp only [Set.mem_sdiff, SetLike.mem_coe]
  rw [L₂.add_mem_cancel_right (hL₁₂ (hML₁ hm)), L₁.add_mem_cancel_right (hML₁ hm)]

end QuadraticMap
