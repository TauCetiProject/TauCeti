/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Algebra.Group.AddSubgroup.CharacterAnnihilator
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.MeasureTheory.Group.CosetAverage
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic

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

* `QuadraticMap.le_characterAnnihilator_polarBilin`: `L ≤ L⊥` when `ψ ∘ Q` is trivial on `L`.
* `QuadraticMap.char_apply_add_of_mem_characterAnnihilator`: `ψ ∘ Q` is invariant under `L` on `L⊥`
  when it is trivial on `L`.
* `QuadraticMap.setIntegral_char_polar_eq_zero`: `∫_M ψ (B v m) dm = 0` for `v ∉ M⊥`.
* `QuadraticMap.setIntegral_char_polar_eq_indicator`: `∫_M ψ (B v m) dm` is `vol M` for `v ∈ M⊥`
  and `0` otherwise.
* `QuadraticMap.setIntegral_char_add_eq_zero`: `∫_{v + M} ψ ∘ Q = 0` for `v ∉ M⊥` when `ψ ∘ Q`
  is trivial on `M`.
* `QuadraticMap.setIntegral_char_eq_of_le`: `∫_{L₂} ψ ∘ Q = ∫_{L₁} ψ ∘ Q` for `M ≤ L₁ ≤ L₂`
  with `ψ ∘ Q = 1` on `M` and `M⊥ ≤ L₁`.
* `QuadraticMap.normSq_setIntegral_char_eq`: `|∫_L ψ ∘ Q|² = vol L · vol L⊥` when `L⊥ ≤ L` and
  `ψ ∘ Q = 1` on `L⊥`.

-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace QuadraticMap

section CommGroup

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [CommGroup M]
  {ψ : AddChar R M} {Q : QuadraticMap R V R} {L : AddSubgroup V}

/-- If `ψ ∘ Q` is trivial on a subgroup `L`, then `L` lies in its annihilator for `ψ ∘ B_Q`. -/
theorem le_characterAnnihilator_polarBilin (hQL : ∀ x ∈ L, ψ (Q x) = 1) :
    L ≤ L.characterAnnihilator ψ (polarBilin Q) := fun x hx ↦ by
  refine AddSubgroup.mem_characterAnnihilator.mpr fun u hu ↦ ?_
  simp [polar, AddChar.map_sub_eq_div, hQL _ (L.add_mem hu hx), hQL u hu, hQL x hx]

/-- If `ψ ∘ Q` is trivial on a subgroup `L`, then on the annihilator of `L` for the polar form,
`ψ ∘ Q` is invariant under translation by `L`. -/
theorem char_apply_add_of_mem_characterAnnihilator (hQL : ∀ l ∈ L, ψ (Q l) = 1) {x l : V}
    (hx : x ∈ L.characterAnnihilator ψ (polarBilin Q)) (hl : l ∈ L) :
    ψ (Q (x + l)) = ψ (Q x) := by
  have hlx := AddSubgroup.mem_characterAnnihilator.mp hx l hl
  rw [polarBilin_apply_apply, polar_comm] at hlx
  rw [QuadraticMap.map_add Q x l, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hQL l hl, hlx,
    mul_one, mul_one]

end CommGroup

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

/-- The character `m ↦ ψ (B v m)` of `M` integrates over `M` to the volume of `M` when `v` lies in
the annihilator of `M` for the polar form of `Q`, and to zero otherwise. -/
theorem setIntegral_char_polar_eq_indicator {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    (v : V) :
    ∫ m in M, (ψ (polar Q v m) : ℂ) ∂μ =
      (M.characterAnnihilator ψ (polarBilin Q) : Set V).indicator (fun _ ↦ (μ.real M : ℂ)) v := by
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup ψ μ (polarBilin Q) hM
    (1 : ℂ)) (-v)
  have hneg : (-v ∈ (M.characterAnnihilator ψ (polarBilin Q) : Set V)) ↔
      v ∈ (M.characterAnnihilator ψ (polarBilin Q) : Set V) := neg_mem_iff
  rw [VectorFourier.fourierIntegral] at h
  rw [← integral_indicator hM]
  convert h using 1
  · congr 1 with m
    by_cases hm : m ∈ (M : Set V)
    · rw [indicator_of_mem hm, indicator_of_mem hm, polarBilin_apply_apply, polar_neg_right,
        neg_neg, polar_comm, Circle.smul_def, smul_eq_mul, mul_one]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, smul_zero]
  · by_cases hv : v ∈ (M.characterAnnihilator ψ (polarBilin Q) : Set V)
    · rw [indicator_of_mem hv, indicator_of_mem (hneg.mpr hv), Complex.real_smul, mul_one]
    · rw [indicator_of_notMem hv, indicator_of_notMem (hneg.not.mpr hv)]

/-- **A nontrivial character integrates to zero.** If `v` lies outside the annihilator of `M`
for the polar form of `Q`, the character `m ↦ ψ (B v m)` of `M` has integral zero over `M`. -/
theorem setIntegral_char_polar_eq_zero {M : AddSubgroup V} (hM : MeasurableSet (M : Set V))
    {v : V} (hv : v ∉ M.characterAnnihilator ψ (polarBilin Q)) :
    ∫ m in M, (ψ (polar Q v m) : ℂ) ∂μ = 0 := by
  rw [setIntegral_char_polar_eq_indicator ψ Q μ hM, indicator_of_notMem hv]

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
  have hL₁₂' : (L₁ : Set V) ⊆ L₂ := SetLike.coe_subset_coe.mpr hL₁₂
  rw [← union_sdiff_cancel hL₁₂', setIntegral_union disjoint_sdiff_right (hL₂.diff hL₁)
    (hint.mono_set hL₁₂') (hint.mono_set sdiff_subset), add_eq_left]
  refine setIntegral_eq_zero_of_forall_setIntegral_add_eq_zero μ hM (hL₂.diff hL₁)
    (fun m hm v ↦ ?_) hμM (ne_top_of_le_ne_top hμL₂ (measure_mono (hML₁.trans hL₁₂)))
    hmeas.stronglyMeasurable (hint.mono_set sdiff_subset)
    fun v hv ↦ setIntegral_char_add_eq_zero ψ Q μ hM hQM fun h ↦ hv.2 (hann h)
  simp only [Set.mem_sdiff, SetLike.mem_coe]
  rw [L₂.add_mem_cancel_right (hL₁₂ (hML₁ hm)), L₁.add_mem_cancel_right (hML₁ hm)]


omit [μ.IsAddRightInvariant] in
/-- **The squared integral of `ψ ∘ Q` as a double integral.** For a subgroup `L` of finite measure,
`|∫_L ψ (Q x) dx|² = ∫_L ψ (Q z) ∫_L ψ (B z y) dy dz`. -/
private theorem normSq_setIntegral_char_eq_setIntegral [MeasurableAdd₂ V] [μ.IsAddLeftInvariant]
    {L : AddSubgroup V} (hL : MeasurableSet (L : Set V)) (hμL : μ L ≠ ∞)
    (hmeas : Measurable fun v ↦ (ψ (Q v) : ℂ)) :
    Complex.normSq (∫ x in L, (ψ (Q x) : ℂ) ∂μ) =
      (∫ z in L, (ψ (Q z) : ℂ) * ∫ y in L, (ψ (polar Q z y) : ℂ) ∂μ ∂μ).re := by
  set S : Set V := (L : Set V)
  set f : V → ℂ := fun x ↦ (ψ (Q x) : ℂ)
  set G := ∫ x in S, f x ∂μ
  -- `conj (f y) * f (y + z) = f z * ψ (B z y)`, since `|f y| = 1`.
  have hf (y z : V) : (starRingEnd ℂ) (f y) * f (y + z) = f z * ψ (polar Q z y) := by
    have hy1 : (starRingEnd ℂ) (f y) * f y = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [f]
    simp only [f, char_apply_add, polar_comm Q y z]
    linear_combination (f z * ψ (polar Q z y)) * hy1
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμL.lt_top⟩
  have hint : Integrable (Function.uncurry fun y z ↦ f z * ψ (polar Q z y))
      ((μ.restrict S).prod (μ.restrict S)) := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun p ↦ ?_)
    · have hm : Measurable fun p : V × V ↦ (starRingEnd ℂ) (f p.1) * f (p.1 + p.2) :=
        (Complex.continuous_conj.measurable.comp (hmeas.comp measurable_fst)).mul
          (hmeas.comp (measurable_fst.add measurable_snd))
      rw [show (Function.uncurry fun y z ↦ f z * ψ (polar Q z y)) = _ from
        funext fun p ↦ (hf p.1 p.2).symm]
      exact hm.aestronglyMeasurable
    · simp [f, Function.uncurry]
  calc Complex.normSq G = ((starRingEnd ℂ) G * G).re := by
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    _ = (∫ y in S, (starRingEnd ℂ) (f y) * G ∂μ).re := by
        rw [← integral_conj, integral_mul_const]
    _ = (∫ y in S, ∫ z in S, f z * ψ (polar Q z y) ∂μ ∂μ).re := by
        congr 1
        refine setIntegral_congr_fun hL fun y hy ↦ ?_
        rw [show G = _ from (setIntegral_add_left_eq_self_of_mem (μ := μ) f hy).symm,
          ← integral_const_mul]
        congr 1 with z
        exact hf y z
    _ = _ := by
        rw [integral_integral_swap hint]
        simp_rw [integral_const_mul]
        simp only [f]

omit [μ.IsAddRightInvariant] in
/-- **The squared integral of `ψ ∘ Q` over a large subgroup.** Let `L` be a measurable subgroup of
finite measure whose annihilator `L⊥` for the polar form of `Q` is measurable and lies in `L`, with
`ψ ∘ Q` trivial on `L⊥`. Then `|∫_L ψ ∘ Q|² = vol L · vol L⊥`. -/
theorem normSq_setIntegral_char_eq [MeasurableAdd₂ V] [μ.IsAddLeftInvariant] {L : AddSubgroup V}
    (hL : MeasurableSet (L : Set V))
    (hN : MeasurableSet (L.characterAnnihilator ψ (polarBilin Q) : Set V)) (hμL : μ L ≠ ∞)
    (hann : L.characterAnnihilator ψ (polarBilin Q) ≤ L)
    (hQ : ∀ z ∈ L.characterAnnihilator ψ (polarBilin Q), ψ (Q z) = 1)
    (hmeas : Measurable fun v ↦ (ψ (Q v) : ℂ)) :
    Complex.normSq (∫ x in L, (ψ (Q x) : ℂ) ∂μ) =
      μ.real L * μ.real (L.characterAnnihilator ψ (polarBilin Q)) := by
  set S : Set V := (L : Set V)
  set N := L.characterAnnihilator ψ (polarBilin Q)
  rw [normSq_setIntegral_char_eq_setIntegral ψ Q μ hL hμL hmeas]
  simp_rw [setIntegral_char_polar_eq_indicator ψ Q μ hL]
  calc (∫ z in S, (ψ (Q z) : ℂ) * (N : Set V).indicator (fun _ ↦ ((μ.real S : ℝ) : ℂ)) z ∂μ).re =
        (∫ _ in (N : Set V), ((μ.real S : ℝ) : ℂ) ∂μ).re := by
        congr 1
        rw [← integral_indicator hL, ← integral_indicator hN]
        congr 1 with z
        by_cases hz : z ∈ (N : Set V)
        · rw [indicator_of_mem (hann hz), indicator_of_mem hz, hQ z hz, Circle.coe_one, one_mul]
        · rw [indicator_of_notMem hz]
          by_cases hzS : z ∈ S
          · rw [indicator_of_mem hzS, indicator_of_notMem hz, mul_zero]
          · rw [indicator_of_notMem hzS]
    _ = μ.real S * μ.real N := by
        rw [setIntegral_const, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re,
          mul_comm]

end QuadraticMap
