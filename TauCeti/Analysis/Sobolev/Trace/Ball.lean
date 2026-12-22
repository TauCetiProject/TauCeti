/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Analysis.Sobolev.Trace.Cube

/-!
# A pointwise `L²` Sobolev inequality on a ball

Let `V` be a real normed space with a finite basis `b`, and give `V` the measure `ν` that is
Lebesgue measure in the coordinates of `b`. This file bounds the squared
`L²` norm in a parameter `ω` of a function at the center of a ball of `V` by the integrals over the
ball and over `ω` of the squared norms of the function and of its iterated derivatives in the
directions of `b`, taken in any order, for all words of length at most the dimension `|D|`.

The derivatives are given by a family of functions indexed by words in a finite alphabet: a
derivative of the function for the word `i` is bounded by the functions for the words `l :: i`. The
ball is assumed to contain a cube in the coordinates of `b` with a corner at the center; the proof
reads the ball in these coordinates and applies the inequality on the cube
(`TauCeti.lintegral_eNorm_sq_le_ofReal_pow_mul_of_mem_Icc`). The cube of side `ε` lies in the ball
of radius `ρ` when the vectors of `b` have norm at most `1` and `ε |D| < ρ`.

## Main results

* `TauCeti.lintegral_eNorm_sq_le_ofReal_pow_mul_of_ball`: the inequality at the center of a ball.
* `Module.Basis.norm_equivFun_symm_lt`: the cube of side `ε` lies in the ball of radius `ρ` for a
  basis of vectors of norm at most `1` when `ε |D| < ρ`.

## References

* Generalized from a step of the proof of `New.RealPlace.lintegral_gramSection_le_of_hasDerivWords`
  in `src/New/Spanning/Bessel/SobolevBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC). There `V` is a space of complex matrices and the function is a composite with the Gram
  section of a unitary group.
-/

public section

open MeasureTheory Function Set Metric
open scoped ENNReal

namespace TauCeti

/-- The points `∑ d, z d • b d` with `0 ≤ z d ≤ ε` have norm less than `ρ`, if the vectors `b d`
have norm at most `1` and `ε` times their number is less than `ρ`. -/
theorem _root_.Module.Basis.norm_equivFun_symm_lt {D V : Type*} [Fintype D]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (b : Module.Basis D ℝ V)
    (hb_norm : ∀ d, ‖b d‖ ≤ 1) {ρ ε : ℝ} (hρ : ε * Fintype.card D < ρ)
    {z : D → ℝ} (hz : z ∈ Icc 0 fun _ ↦ ε) :
    ‖b.equivFun.symm z‖ < ρ := by
  rw [Module.Basis.equivFun_symm_apply]
  refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ ↦ ε)
    fun d _ ↦ ?_) (by simpa [mul_comm] using hρ))
  have h0 : 0 ≤ z d := hz.1 d
  rw [norm_smul, Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_right h0 (hb_norm d)).trans (hz.2 d)

/-- **Pointwise `L²` Sobolev inequality on a ball.** Let `b` be a basis of `V`, indexed by `D`,
and let `ν` be Lebesgue measure in the coordinates of `b`. Let `f i`,
for the words `i` in a finite alphabet `L`, be measurable functions of `x ∈ V` and `ω ∈ Ω`. Suppose
that for almost every `ω`, at every `x` in the ball of radius `ρ` at `x₀` and in every direction
`b d`, the function `f i` has a derivative of norm at most `Λ ∑ l, ‖f (l :: i) x ω‖`, for the words
`i` shorter than `|D|`. If the integrals of `‖f i‖²` over the ball and `Ω` are at most `K` for the
words of length at most `|D|`, then for `0 < ε` such that the points `∑ d, z d • b d` with
`0 ≤ z d ≤ ε` have norm less than `ρ` (see `Module.Basis.norm_equivFun_symm_lt`),
`∫ ‖f [] x₀ ω‖² dω ≤ (2 / ε * (1 + (ε |L| Λ) ^ 2)) ^ |D| * K`. -/
theorem lintegral_eNorm_sq_le_ofReal_pow_mul_of_ball {Ω E L D V : Type*} [MeasurableSpace Ω]
    {σ : Measure Ω} [SFinite σ] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Fintype L] [Fintype D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {ν : Measure V}
    (b : Module.Basis D ℝ V) (hb : MeasurePreserving b.equivFun.symm volume ν)
    (f : List L → V → Ω → E)
    (hmeas : ∀ i : List L, i.length ≤ Fintype.card D → Measurable ↿(f i))
    {x₀ : V} {ρ ε Λ : ℝ} {K : ℝ≥0∞} (hε : 0 < ε)
    (hcube : ∀ z ∈ Icc (0 : D → ℝ) fun _ ↦ ε, ‖b.equivFun.symm z‖ < ρ)
    (hderiv : ∀ᵐ ω ∂σ, ∀ i : List L, i.length < Fintype.card D → ∀ x ∈ ball x₀ ρ, ∀ d,
      ∃ f' : E, HasDerivAt (fun r : ℝ ↦ f i (x + r • b d) ω) f' 0 ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) x ω‖)
    (hball : ∀ i : List L, i.length ≤ Fintype.card D →
      ∫⁻ x in ball x₀ ρ, ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ ∂ν ≤ K) :
    ∫⁻ ω, ‖f [] x₀ ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal ((2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) ^ Fintype.card D) * K := by
  classical
  let T : (D → ℝ) → V := fun z ↦ x₀ + b.equivFun.symm z
  have hT : MeasurePreserving T volume ν := by
    convert hb.comp (measurePreserving_add_left volume (b.equivFun x₀)) using 1
    ext z
    simp only [T, Function.comp_apply, map_add, LinearEquiv.symm_apply_apply]
  have hmem {z : D → ℝ} (hz : z ∈ Icc (0 : D → ℝ) fun j ↦ (0 : D → ℝ) j + ε) :
      T z ∈ ball x₀ ρ := by
    simpa [T, mem_ball_iff_norm] using hcube z (by simpa using hz)
  have hline (z : D → ℝ) (d : D) (t r : ℝ) :
      T (update z d r) = T (update z d t) + (r - t) • b d := by
    have h : update z d r = update z d t + (r - t) • Pi.single d 1 := by
      ext j
      rcases eq_or_ne j d with rfl | hj <;> simp [*]
    rw [← Basis.equivFun_symm_single b d, ← map_smul, add_assoc, ← map_add, ← h]
  have hderiv' : ∀ᵐ ω ∂σ, ∀ i : List L, i.length < Fintype.card D → ∀ (d : D) (z : D → ℝ) (t : ℝ),
      T (update z d t) ∈ ball x₀ ρ → ∃ f' : E,
        HasDerivAt (fun r : ℝ ↦ f i (T (update z d r)) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (T (update z d t)) ω‖ := by
    filter_upwards [hderiv] with ω hω i hi d z t hzt
    obtain ⟨f', hf', hle⟩ := hω i hi _ hzt d
    refine ⟨f', ?_, hle⟩
    have h0 : HasDerivAt (fun r : ℝ ↦ f i (T (update z d t) + r • b d) ω) f' (t - t) := by
      simpa using hf'
    have h := (h0.hasFDerivAt.comp (f := fun r : ℝ ↦ r - t) t (hasFDerivAt_sub_const t)).hasDerivAt
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
    simpa only [Function.comp_def, ← hline z d t] using h
  have hupdate {z : D → ℝ} (hz : z ∈ Icc (0 : D → ℝ) fun j ↦ (0 : D → ℝ) j + ε) (d : D) {t : ℝ}
      (ht : t ∈ Icc ((0 : D → ℝ) d) ((0 : D → ℝ) d + ε)) : T (update z d t) ∈ ball x₀ ρ :=
    hmem ⟨le_update_iff.2 ⟨ht.1, fun j _ ↦ hz.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ ↦ hz.2 j⟩⟩
  have h := lintegral_eNorm_sq_le_ofReal_pow_mul_of_mem_Icc (σ := σ) (fun i z ω ↦ f i (T z) ω)
    (fun i hi ↦ (hmeas i hi).comp ((hT.measurable.comp measurable_fst).prodMk measurable_snd))
    (x₀ := 0) (x := 0) (Λ := Λ) (K := K) hε ⟨le_rfl, fun _ ↦ by simp [hε.le]⟩ ?_ fun i hi ↦ ?_
  · simpa [T] using h
  · filter_upwards [hderiv'] with ω hω i hi d z hz
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ hω i hi d z t (hupdate hz d (Ioo_subset_Icc_self ht))⟩
    obtain ⟨f', hf', -⟩ := hω i hi d z t (hupdate hz d ht)
    exact hf'.hasFDerivAt.continuousAt.continuousWithinAt
  · have hg : Measurable fun x ↦ ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ :=
      ((hmeas i hi).eNorm.pow_const 2).lintegral_prod_right'
    calc
      _ ≤ ∫⁻ z in T ⁻¹' ball x₀ ρ, ∫⁻ ω, ‖f i (T z) ω‖ₑ ^ 2 ∂σ :=
        lintegral_mono_set fun z hz ↦ hmem hz
      _ = ∫⁻ x in ball x₀ ρ, ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ ∂ν :=
        hT.setLIntegral_comp_preimage measurableSet_ball hg
      _ ≤ K := hball i hi

end TauCeti
