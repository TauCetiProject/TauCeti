/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
public import TauCeti.Analysis.CStarAlgebra.Trace.LowerSemicontinuous
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.RCLike.Extend
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Cutdown

/-!
# Combes's theorem for traces

A trace `τ` on a C⋆-algebra `B` (`TauCeti.IsTrace`) is lower semicontinuous on `B₊` iff it is the
supremum of the positive functionals below it:
`τ(x) = sup{ω(x) : ω ∈ B →P[ℂ] ℂ, ω ≤ τ on B₊}` for every `x ∈ B₊`
(`TauCeti.IsTrace.lowerSemicontinuousOn_iff`). The functionals `ω` are not tracial in general:
on the compact operators of an infinite-dimensional Hilbert space the canonical trace has no
nonzero positive tracial functional below it, yet it is the supremum of the functionals
`x ↦ Tr(ρx)` with `0 ≤ ρ ≤ 1` of finite rank.

A supremum of continuous functions is lower semicontinuous, which gives the reverse implication
for any `τ : B → ℝ≥0∞` (`TauCeti.lowerSemicontinuousOn_of_forall_eq_iSup`). For the forward
implication (`TauCeti.IsTrace.eq_iSup_of_lowerSemicontinuousOn`), fix `x ∈ B₊` and `0 < r < τ(x)`
and separate `x` by Hahn–Banach from the closure of the convex set
`C = {y : y ≤ z for some z ∈ B₊ with τ(z) ≤ r}`. As `C` contains `-B₊`, the separating real
functional is positive, and as it is bounded on `{z ∈ B₊ : τ(z) ≤ r}`, a multiple of it lies below
`τ`; its hermitian part, extended complex-linearly, is the required `ω`.

That `x` lies outside the closure of `C` is where lower semicontinuity and the trace property
enter (`TauCeti.IsTrace.exists_nonneg_norm_sub_le_map_le`): if `y ≤ z` with `z ∈ B₊` and
`‖x - y‖ ≤ ε`, then some `w ∈ B₊` with `‖w - x‖ ≤ 2ε` has `τ(w) ≤ τ(z)`. Indeed, with
`c = k(x)` for a continuous cut-off `0 ≤ k ≤ 1` vanishing on `[0, ε]` and equal to `1` on
`[2ε, ∞)`, the element `w = cxc - εc²` satisfies `w ≤ czc` and
`τ(czc) = τ(z^{1/2}c²z^{1/2}) ≤ τ(z)`. Lower semicontinuity at `x` then keeps `τ > r` on the
elements `w` built from points `y ∈ C` close to `x`, while `τ(w) ≤ τ(z) ≤ r`.

## Main results

* `TauCeti.IsTrace.exists_nonneg_norm_sub_le_map_le`: a positive element within `ε` of an
  element below `z ∈ B₊` lies within `2ε` of a positive element of trace at most `τ(z)`.
* `TauCeti.IsTrace.eq_iSup_of_lowerSemicontinuousOn`: a lower semicontinuous trace is the supremum
  of the positive functionals below it.
* `TauCeti.lowerSemicontinuousOn_of_forall_eq_iSup`: such a supremum is lower semicontinuous.
* `TauCeti.IsTrace.lowerSemicontinuousOn_iff`: Combes's theorem for traces.

## References

* François Combes, *Poids sur une C*-algèbre*, J. Math. Pures Appl. (9) 47 (1968), 57–100.
* Klaus Thomsen, *An introduction to KMS weights*, arXiv:2204.01125, version of December 2023:
  Theorem 1.1.1.
* Johan Kustermans and Stefaan Vaes, *Weight theory for C*-algebraic quantum groups*,
  arXiv:math/9901063: Theorem 1.6.
-/

public section

open scoped ENNReal NNReal ComplexOrder
open Filter Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

/-- The cut-off `t ↦ min 1 ((t - ε)₊ / ε)`; for `ε > 0` it vanishes on `(-∞, ε]` and equals `1`
on `[2ε, ∞)`. -/
private noncomputable def cutoff (ε : ℝ) (t : ℝ) : ℝ :=
  min 1 (max (t - ε) 0 / ε)

private theorem continuous_cutoff (ε : ℝ) : Continuous (cutoff ε) :=
  continuous_const.min (((continuous_id.sub continuous_const).max continuous_const).div_const ε)

/-- For `ε > 0` and `t ≥ 0`, the cut-off `k = cutoff ε` takes its value in `[0, 1]`, and
`k(t)² (t - ε)` is nonnegative and lies between `t - 2ε` and `t`. -/
private theorem cutoff_spec {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cutoff ε t ∧ cutoff ε t ≤ 1 ∧ 0 ≤ cutoff ε t ^ 2 * (t - ε) ∧
      t - 2 * ε ≤ cutoff ε t ^ 2 * (t - ε) ∧ cutoff ε t ^ 2 * (t - ε) ≤ t := by
  have h0 : 0 ≤ cutoff ε t := le_min zero_le_one (div_nonneg (le_max_right _ _) hε.le)
  have h1 : cutoff ε t ≤ 1 := min_le_left _ _
  have hk2 : cutoff ε t ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rcases le_total t ε with htε | htε
  · -- Below `ε` the cut-off vanishes.
    have hk : cutoff ε t = 0 := by
      simp [cutoff, max_eq_right (sub_nonpos.2 htε)]
    simp only [hk]
    refine ⟨le_rfl, zero_le_one, by simp, by rw [zero_pow two_ne_zero, zero_mul]; linarith,
      by simpa using ht⟩
  · refine ⟨h0, h1, mul_nonneg (sq_nonneg _) (sub_nonneg.2 htε), ?_, ?_⟩
    · rcases le_total t (2 * ε) with ht2 | ht2
      · nlinarith [sq_nonneg (cutoff ε t)]
      · -- Above `2ε` the cut-off is `1`.
        have hk : cutoff ε t = 1 := by
          refine min_eq_left ?_
          rw [max_eq_left (sub_nonneg.2 htε), le_div_iff₀ hε]
          linarith
        simp only [hk]
        linarith
    · nlinarith [mul_le_of_le_one_left (sub_nonneg.2 htε) hk2]

/-- For `x ∈ B₊` and `c = k(x)` with `k = cutoff ε`, the element `cxc - εc² = h(x)`, where
`h(t) = k(t)² (t - ε)`, is positive and within `2ε` of `x`, and `‖c²‖ ≤ 1`. -/
private theorem cfcₙ_cutoff_spec {x : B} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ cfcₙ (cutoff ε) x * x * cfcₙ (cutoff ε) x - ε • (cfcₙ (cutoff ε) x * cfcₙ (cutoff ε) x) ∧
      ‖cfcₙ (cutoff ε) x * x * cfcₙ (cutoff ε) x -
        ε • (cfcₙ (cutoff ε) x * cfcₙ (cutoff ε) x) - x‖ ≤ 2 * ε ∧
      ‖cfcₙ (cutoff ε) x * cfcₙ (cutoff ε) x‖ ≤ 1 := by
  set k := cutoff ε
  have hk : Continuous k := continuous_cutoff ε
  have hk0 : k 0 = 0 := by simp [k, cutoff, hε.le]
  have hσ : ∀ t ∈ quasispectrum ℝ x, 0 ≤ t := quasispectrum_nonneg_of_nonneg x hx
  have hkx : cfcₙ (fun t ↦ k t * t * k t) x = cfcₙ k x * x * cfcₙ k x :=
    cfcₙ_mul_id_mul k x hk.continuousOn hk0
  have hkk : cfcₙ (fun t ↦ k t * k t) x = cfcₙ k x * cfcₙ k x :=
    cfcₙ_mul k k x hk.continuousOn hk0 hk.continuousOn hk0
  have hcont : Continuous fun t ↦ k t ^ 2 * (t - ε) := (hk.pow 2).mul (continuous_sub_right ε)
  have hw : cfcₙ k x * x * cfcₙ k x - ε • (cfcₙ k x * cfcₙ k x) =
      cfcₙ (fun t ↦ k t ^ 2 * (t - ε)) x := by
    rw [← hkx, ← hkk, ← cfcₙ_const_mul ε (fun t ↦ k t * k t) x (hk.mul hk).continuousOn
        (by simp [hk0]),
      ← cfcₙ_sub (fun t ↦ k t * t * k t) (fun t ↦ ε * (k t * k t)) x
        ((hk.mul continuous_id).mul hk).continuousOn (by simp [hk0])
        (continuous_const.mul (hk.mul hk)).continuousOn (by simp [hk0])]
    congr 1
    ext t
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hw]
    exact cfcₙ_nonneg fun t ht ↦ (cutoff_spec hε (hσ t ht)).2.2.1
  · have hsub : cfcₙ (fun t ↦ k t ^ 2 * (t - ε)) x - x =
        cfcₙ (fun t ↦ k t ^ 2 * (t - ε) - t) x := by
      rw [cfcₙ_sub _ (fun t ↦ t) x hcont.continuousOn (by simp [hk0]), cfcₙ_id' ℝ x]
    rw [hw, hsub]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    obtain ⟨-, -, -, h₁, h₂⟩ := cutoff_spec hε (hσ t ht)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [← hkk]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    obtain ⟨h₀, h₁, -⟩ := cutoff_spec hε (hσ t ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h₀ h₀)]
    nlinarith

/-- A real functional `f` that is nonnegative on `B₊` is the real part of a positive complex
functional `ω` agreeing with `f` on self-adjoint elements: `ω` is the complex-linear extension of
the hermitian part `(f + f ∘ star) / 2` of `f`. -/
private theorem exists_positiveContinuousLinearMap_of_real {f : StrongDual ℝ B}
    (hf : ∀ p : B, 0 ≤ p → 0 ≤ f p) :
    ∃ ω : B →P[ℂ] ℂ, ∀ p : B, IsSelfAdjoint p → ω p = (f p : ℂ) := by
  set g : StrongDual ℝ B :=
    (1 / 2 : ℝ) • (f + f.comp (starL' ℝ : B ≃L[ℝ] B).toContinuousLinearMap)
  have hg : ∀ p : B, IsSelfAdjoint p → g p = f p := by
    intro p hp
    simp only [g, one_div, smul_add, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, starL'_apply, hp.star_eq]
    ring
  have hgI : ∀ p : B, IsSelfAdjoint p → g ((RCLike.I : ℂ) • p) = 0 := by
    intro p hp
    simp [g, star_smul, hp.star_eq]
  have hω₀ : ∀ p : B, IsSelfAdjoint p → StrongDual.extendRCLike (𝕜 := ℂ) g p = (f p : ℂ) := by
    intro p hp
    rw [StrongDual.extendRCLike_apply, hgI p hp, hg p hp]
    simp
  refine ⟨PositiveContinuousLinearMap.mk₀ (StrongDual.extendRCLike g) fun p hp ↦ ?_,
    fun p hp ↦ ?_⟩
  · rw [hω₀ p hp.isSelfAdjoint]
    exact Complex.zero_le_real.2 (hf p hp)
  · rw [PositiveContinuousLinearMap.mk₀_apply, hω₀ p hp]

namespace IsTrace

/-- **Approximate domination.** If `y ≤ z` with `z ∈ B₊` and `x ∈ B₊` lies within `ε` of `y`,
then some `w ∈ B₊` within `2ε` of `x` satisfies `τ(w) ≤ τ(z)`. -/
theorem exists_nonneg_norm_sub_le_map_le (hτ : IsTrace τ) {x y z : B} (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hyz : y ≤ z) {ε : ℝ} (hxy : ‖x - y‖ ≤ ε) :
    ∃ w, 0 ≤ w ∧ ‖w - x‖ ≤ 2 * ε ∧ τ w ≤ τ z := by
  rcases ((norm_nonneg _).trans hxy).eq_or_lt with rfl | hε
  · -- For `ε = 0`, `x = y` is itself below `z`.
    obtain rfl : x = y := sub_eq_zero.1 (norm_le_zero_iff.1 hxy)
    exact ⟨x, hx, by simp, hτ.mono hx hyz⟩
  set c := cfcₙ (cutoff ε) x
  obtain ⟨hw0, hwx, hc1⟩ := cfcₙ_cutoff_spec hx hε
  refine ⟨c * x * c - ε • (c * c), hw0, hwx, ?_⟩
  have hc : IsSelfAdjoint c := cfcₙ_predicate (cutoff ε) x
  have hcc : 0 ≤ c * c := by simpa [hc.star_eq] using star_mul_self_nonneg c
  -- `cxc - εc² ≤ czc`, since `c(x - z)c ≤ c(x - y)c ≤ ‖x - y‖ c² ≤ εc²`.
  have hd : IsSelfAdjoint (x - y) := by
    simpa using (IsSelfAdjoint.of_nonneg hx).sub
      ((IsSelfAdjoint.of_nonneg hz).sub (IsSelfAdjoint.of_nonneg (sub_nonneg.2 hyz)))
  have hwle : c * x * c - ε • (c * c) ≤ c * z * c := by
    have h₁ : c * (x - z) * c ≤ c * (x - y) * c := by
      simpa [hc.star_eq] using star_left_conjugate_le_conjugate (sub_le_sub_left hyz x) c
    have h₂ : c * (x - y) * c ≤ ‖x - y‖ • (c * c) := by
      simpa [hc.star_eq] using CStarAlgebra.star_left_conjugate_le_norm_smul c (x - y) hd
    have h := (h₁.trans h₂).trans (smul_le_smul_of_nonneg_right hxy hcc)
    rwa [mul_sub, sub_mul, sub_le_comm] at h
  -- `τ(czc) = τ((sc)⋆(sc)) = τ((cs)⋆(cs)) ≤ ‖c⋆c‖ τ(s⋆s) ≤ τ(z)` for `s = z^{1/2}`.
  set s := CFC.sqrt z
  have hs : IsSelfAdjoint s := (CFC.sqrt_nonneg z).isSelfAdjoint
  have hss : s * s = z := CFC.sqrt_mul_sqrt_self z hz
  calc τ (c * x * c - ε • (c * c)) ≤ τ (c * z * c) := hτ.mono hw0 hwle
    _ = τ (star (s * c) * (s * c)) := by
      simp only [star_mul, hc.star_eq, hs.star_eq, ← hss, mul_assoc]
    _ = τ (star (c * s) * (c * s)) := by
      rw [hτ.map_star_mul_self]
      simp only [star_mul, hc.star_eq, hs.star_eq, mul_assoc]
    _ ≤ ‖star c * c‖₊ * τ (star s * s) := hτ.map_star_mul_mul_le c s
    _ ≤ τ z := by
      rw [hs.star_eq, hss, hc.star_eq]
      refine mul_le_of_le_one_left zero_le (ENNReal.coe_le_one_iff.2 ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact hc1

/-- The set `{y : y ≤ z for some z ∈ B₊ with τ(z) ≤ r}` is convex. -/
private theorem convex_setOf_le (hτ : IsTrace τ) (r : ℝ≥0∞) :
    Convex ℝ {y : B | ∃ z, 0 ≤ z ∧ τ z ≤ r ∧ y ≤ z} := by
  rintro y₁ ⟨z₁, hz₁, hτ₁, h₁⟩ y₂ ⟨z₂, hz₂, hτ₂, h₂⟩ a b ha hb hab
  refine ⟨a • z₁ + b • z₂, add_nonneg (smul_nonneg ha hz₁) (smul_nonneg hb hz₂), ?_,
    add_le_add (smul_le_smul_of_nonneg_left h₁ ha) (smul_le_smul_of_nonneg_left h₂ hb)⟩
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hab' : (a : ℝ≥0∞) + b = 1 := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_one, ENNReal.coe_inj]
    exact NNReal.coe_injective (by simpa using hab)
  -- `Convex ℝ` and `IsTrace` reach `Module ℝ B` along different instance paths, so the
  -- equalities are applied as terms rather than rewritten.
  calc τ ((a : ℝ) • z₁ + (b : ℝ) • z₂) = a * τ z₁ + b * τ z₂ :=
        (hτ.map_add_of_nonneg (smul_nonneg a.property hz₁) (smul_nonneg b.property hz₂)).trans
          (congrArg₂ (· + ·) (hτ.map_nnreal_smul_of_nonneg a hz₁)
            (hτ.map_nnreal_smul_of_nonneg b hz₂))
    _ ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab', one_mul]

/-- A real functional below `u > 0` on `{y : y ≤ z for some z ∈ B₊ with τ(z) ≤ r}` is at most
`(u / r) τ` on `B₊`, since `(r / s) p` lies in that set whenever `τ(p) ≤ s`. -/
private theorem ofReal_div_mul_le (hτ : IsTrace τ) {f : StrongDual ℝ B} {r : ℝ≥0} {u : ℝ}
    (hu : 0 < u) (hf : ∀ y ∈ {y : B | ∃ z, 0 ≤ z ∧ τ z ≤ r ∧ y ≤ z}, f y < u) {p : B}
    (hp : 0 ≤ p) : ENNReal.ofReal (r / u * f p) ≤ τ p := by
  rcases eq_or_ne (τ p) ∞ with htop | htop
  · rw [htop]
    exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_gt fun s hs ↦ ?_)
  lift s to ℝ≥0 using ENNReal.toReal_nonneg.trans hs.le
  have hs₀ : 0 < s := NNReal.coe_pos.1 (ENNReal.toReal_nonneg.trans_lt hs)
  have hps : τ p ≤ s := by
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hs.le
  have hlt := hf (((r / s : ℝ≥0) : ℝ) • p) ⟨_, smul_nonneg (r / s).property hp, ?_, le_rfl⟩
  · rw [map_smul, smul_eq_mul] at hlt
    push_cast at hlt
    field_simp at hlt ⊢
    linarith
  calc τ (((r / s : ℝ≥0) : ℝ) • p) = ((r / s : ℝ≥0) : ℝ≥0∞) * τ p :=
        hτ.map_nnreal_smul_of_nonneg _ hp
    _ ≤ ((r / s : ℝ≥0) : ℝ≥0∞) * s := by gcongr
    _ = r := by rw [← ENNReal.coe_mul, div_mul_cancel₀ _ hs₀.ne']

/-- For a lower semicontinuous trace, `x ∈ B₊` lies outside the norm closure of
`{y : y ≤ z for some z ∈ B₊ with τ(z) ≤ r}` whenever `r < τ(x)`. -/
private theorem notMem_closure_le_of_lt (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) {x : B} (hx : 0 ≤ x) {r : ℝ≥0∞}
    (hrx : r < τ x) : x ∉ closure {y : B | ∃ z, 0 ≤ z ∧ τ z ≤ r ∧ y ≤ z} := by
  intro hmem
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hlsc x hx r hrx))
  obtain ⟨y, ⟨z, hz, hzr, hyz⟩, hxy⟩ := Metric.mem_closure_iff.1 hmem (δ / 4) (by positivity)
  obtain ⟨w, hw, hwx, hwz⟩ := hτ.exists_nonneg_norm_sub_le_map_le hx hz hyz (ε := δ / 4)
    (by rw [← dist_eq_norm]; exact hxy.le)
  have hrw : r < τ w := hball (by rw [dist_eq_norm]; linarith) hw
  exact (hrw.trans_le (hwz.trans hzr)).false

/-- **Separation by a positive functional.** For a lower semicontinuous trace, `x ∈ B₊` and
`0 < r < τ(x)`, some positive functional `ω ≤ τ` on `B₊` has `r < ω(x)`. -/
private theorem exists_positiveFunctional_lt (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) {x : B} (hx : 0 ≤ x) {r : ℝ≥0} (hr : 0 < r)
    (hrx : (r : ℝ≥0∞) < τ x) :
    ∃ ω : B →P[ℂ] ℂ, (∀ y : B, 0 ≤ y → ENNReal.ofReal (ω y).re ≤ τ y) ∧ (r : ℝ) < (ω x).re := by
  set C : Set B := {y | ∃ z, 0 ≤ z ∧ τ z ≤ r ∧ y ≤ z}
  have h0C : ∀ p : B, p ≤ 0 → p ∈ C := fun p hp ↦ ⟨0, le_rfl, by simp [hτ.map_zero], hp⟩
  obtain ⟨f, u, hfC, hux⟩ := geometric_hahn_banach_closed_point
    (hτ.convex_setOf_le r).closure isClosed_closure (notMem_closure_le_of_lt hτ hlsc hx hrx)
  have hfC' : ∀ y ∈ C, f y < u := fun y hy ↦ hfC y (subset_closure hy)
  have hu : 0 < u := by simpa using hfC' 0 (h0C 0 le_rfl)
  -- `f` is positive, since `C ⊇ -B₊`.
  have hf₀ : ∀ p : B, 0 ≤ p → 0 ≤ f p := by
    intro p hp
    by_contra! h
    have := hfC' (-((u / -f p) • p)) (h0C _ (neg_nonpos.2 (smul_nonneg
      (div_nonneg hu.le (neg_nonneg.2 h.le)) hp)))
    have key : -(u / -f p * f p) = u := by field_simp [h.ne]
    rw [map_neg, map_smul, smul_eq_mul, key] at this
    exact this.false
  -- A positive complex functional agreeing with `(r / u) f` on self-adjoint elements.
  obtain ⟨ω, hω⟩ := exists_positiveContinuousLinearMap_of_real (f := ((r : ℝ) / u) • f)
    fun p hp ↦ by
      rw [smul_apply, smul_eq_mul]
      exact mul_nonneg (div_nonneg r.property hu.le) (hf₀ p hp)
  refine ⟨ω, fun p hp ↦ ?_, ?_⟩
  · simpa [hω p hp.isSelfAdjoint] using hτ.ofReal_div_mul_le hu hfC' hp
  · rw [hω x hx.isSelfAdjoint, Complex.ofReal_re, smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      lt_div_iff₀ hu]
    exact mul_lt_mul_of_pos_left hux (NNReal.coe_pos.2 hr)

/-- A lower semicontinuous trace is the supremum of the positive functionals below it on `B₊`. -/
theorem eq_iSup_of_lowerSemicontinuousOn (hτ : IsTrace τ)
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) {x : B} (hx : 0 ≤ x) :
    τ x = ⨆ (ω : B →P[ℂ] ℂ) (_ : ∀ y : B, 0 ≤ y → ENNReal.ofReal (ω y).re ≤ τ y),
      ENNReal.ofReal (ω x).re := by
  refine le_antisymm (le_of_forall_lt fun t ht ↦ ?_) (iSup₂_le fun ω hω ↦ hω x hx)
  obtain ⟨r, htr, hrx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  obtain ⟨ω, hω, hωx⟩ := hτ.exists_positiveFunctional_lt hlsc hx
    (ENNReal.coe_pos.1 (zero_le.trans_lt htr)) hrx
  refine htr.trans_le (le_iSup₂_of_le ω hω ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hωx.le

end IsTrace

omit [StarOrderedRing B] in
/-- A map `τ : B → ℝ≥0∞` that is, on `B₊`, the supremum of the positive functionals below it is
lower semicontinuous on `B₊`. -/
theorem lowerSemicontinuousOn_of_forall_eq_iSup
    (h : ∀ x : B, 0 ≤ x → τ x = ⨆ (ω : B →P[ℂ] ℂ)
      (_ : ∀ y : B, 0 ≤ y → ENNReal.ofReal (ω y).re ≤ τ y), ENNReal.ofReal (ω x).re) :
    LowerSemicontinuousOn τ {x | 0 ≤ x} := by
  have hF : LowerSemicontinuous fun x : B ↦ ⨆ (ω : B →P[ℂ] ℂ)
      (_ : ∀ y : B, 0 ≤ y → ENNReal.ofReal (ω y).re ≤ τ y), ENNReal.ofReal (ω x).re :=
    lowerSemicontinuous_biSup fun ω _ ↦
      (ENNReal.continuous_ofReal.comp (Complex.continuous_re.comp (map_continuous ω)))
        |>.lowerSemicontinuous
  intro x hx t ht
  rw [h x hx] at ht
  filter_upwards [hF.lowerSemicontinuousWithinAt _ x t ht, self_mem_nhdsWithin] with y hy hy₀
  rwa [h y hy₀]

/-- **Combes's theorem for traces.** A trace is lower semicontinuous on `B₊` iff it is the
supremum of the positive functionals below it:
`τ(x) = sup{ω(x) : ω ∈ B →P[ℂ] ℂ, ω ≤ τ on B₊}` for every `x ∈ B₊` (Thomsen [KMS],
Theorem 1.1.1; Kustermans–Vaes, Theorem 1.6). -/
theorem IsTrace.lowerSemicontinuousOn_iff (hτ : IsTrace τ) :
    LowerSemicontinuousOn τ {x : B | 0 ≤ x} ↔
      ∀ x : B, 0 ≤ x → τ x = ⨆ (ω : B →P[ℂ] ℂ)
        (_ : ∀ y : B, 0 ≤ y → ENNReal.ofReal (ω y).re ≤ τ y), ENNReal.ofReal (ω x).re :=
  ⟨fun hlsc _ hx ↦ hτ.eq_iSup_of_lowerSemicontinuousOn hlsc hx,
    lowerSemicontinuousOn_of_forall_eq_iSup⟩

end TauCeti
