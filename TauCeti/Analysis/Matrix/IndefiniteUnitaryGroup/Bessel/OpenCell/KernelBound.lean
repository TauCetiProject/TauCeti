/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.OpenCell.Contraction
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.OpenCell.Tube
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.OpenCell.Mass

/-!
# The open cell bound at the Gram section

The frame box `TauCeti.besselFrameBox ϱ κ ρ` is the set of `y` whose moved frame vectors `y⁻¹ f_a`
have norm at most `ρ`. A kernel bound (`TauCeti.BesselSystem.IsKernelBound`) for the kernels
`W(g(x) z) ⊗ conj W(t(x) z)` is a compact set `A`, a probability measure `m` on the parameters and
a finite measure `ν` such that the kernels on `A` are an `L²` contraction from `L²(ν)` to `L²(m)`,
`ν` has mass at most a given constant, and almost surely `A` contains the points of the frame box
with short translates. At the Gram section such a bound exists: `A` is a tube over a base
`Ω ⊆ U⁰`, `m` is the Haar measure of `U⁰ × U(κ)` conditioned on `Ω × U(κ)`, and `ν` is a multiple
of `‖W‖²` on `A`; the volume of `Ω` cancels in the mass.

## Main results

* `TauCeti.BesselSystem.IsKernelBound`: the bound.
* `TauCeti.BesselSystem.exists_isKernelBound_besselGramSection`: existence at the Gram section.

## References

* Adapted from `New.BesselSystem.IsKernelBound`, `New.scale_mul_le_pow`,
  `New.toReal_inv_mul_mul_le` and `New.BesselSystem.exists_isKernelBound_gramSection`
  in `src/New/Spanning/Bessel/OpenCellBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC). There the tube constant is its size `T`; here main's
  `TauCeti.IsBesselTube` gives `3`.
-/

public section

open Matrix Matrix.unitaryGroupOf MeasureTheory TauCeti.Matrix ComplexConjugate ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "G" => unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

variable (ϱ κ) in
/-- The **frame box** of size `ρ`: the `y` such that every vector `y⁻¹ f_a` of the moved frame
(`TauCeti.besselFrameVector`) has norm at most `ρ`. -/
def besselFrameBox (ρ : ℝ) : Set G :=
  {y | ∀ a, ‖besselFrameVector y a‖ ≤ ρ}

/-- Membership in the frame box, unfolded. -/
theorem mem_besselFrameBox {ρ : ℝ} {y : G} :
    y ∈ besselFrameBox ϱ κ ρ ↔ ∀ a, ‖besselFrameVector y a‖ ≤ ρ :=
  Iff.rfl

/-- Membership in the frame box is invariant under left translation by the frame fixer. -/
theorem mul_mem_besselFrameBox_iff {ρ : ℝ} {t : G}
    (ht : t ∈ frameFixingSubgroup ϱ (middleGram 1)) (z : G) :
    t * z ∈ besselFrameBox ϱ κ ρ ↔ z ∈ besselFrameBox ϱ κ ρ := by
  simp only [mem_besselFrameBox, besselFrameVector_mul_of_mem_frameFixingSubgroup ht]

/-- For `3 ≤ M`, `M₀ = M ^ (9 n)` and `P = (M₀ ^ 5) ^ n` with `1 ≤ n`, the number
`3 P ^ (2000 n²) (2 P ^ 40) ^ (2 n²)` is at most `M ^ (10⁵ n⁴)`. -/
private theorem three_mul_pow_mul_pow_le {M : ℝ} {n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) :
    3 * (((M ^ (9 * n)) ^ 5) ^ n) ^ (2000 * n ^ 2) *
        (2 * ((((M ^ (9 * n)) ^ 5) ^ n) ^ 20 * (((M ^ (9 * n)) ^ 5) ^ n) ^ 20)) ^ (2 * n ^ 2) ≤
      M ^ (10 ^ 5 * n ^ 4) := by
  have hM1 : 1 ≤ M := by linarith
  have h1 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc _ ≤ M * (((M ^ (9 * n)) ^ 5) ^ n) ^ (2000 * n ^ 2) *
        (M * ((((M ^ (9 * n)) ^ 5) ^ n) ^ 20 * (((M ^ (9 * n)) ^ 5) ^ n) ^ 20)) ^ (2 * n ^ 2) := by
        gcongr
        linarith
    _ = M ^ (93600 * n ^ 4 + 2 * n ^ 2 + 1) := by ring
    _ ≤ M ^ (10 ^ 5 * n ^ 4) := pow_le_pow_right₀ hM1 (by omega)

/-- The volume `ω` cancels: if `m ≤ 3 ω b d` with `ω` finite and nonzero, `b, p, q ≥ 0` and
`c > 0`, then `(c ω)⁻¹ (p q) m ≤ 3 p b (q d / c)` as reals. -/
private theorem toReal_inv_mul_mul_le_three {m ω : ℝ≥0∞} {b c p q : ℝ} {d : ℕ} (hb : 0 ≤ b)
    (hc : 0 < c) (hp : 0 ≤ p) (hq : 0 ≤ q) (hω0 : ω ≠ 0) (hωt : ω ≠ ∞)
    (hm : m ≤ 3 * ω * ENNReal.ofReal b * d) :
    ((ENNReal.ofReal c * ω)⁻¹ * (ENNReal.ofReal p * ENNReal.ofReal q) * m).toReal ≤
      3 * p * b * (q * d / c) := by
  have h_ne_top : 3 * ω * ENNReal.ofReal b * d ≠ ∞ := by finiteness
  rw [ENNReal.toReal_mul]
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono h_ne_top hm)
    ENNReal.toReal_nonneg).trans_eq ?_
  have hω_pos : 0 < ω.toReal := ENNReal.toReal_pos hω0 hωt
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hb,
    ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  field_simp

/-- The constants of the open cell bound: if `3 ≤ M` and `m ≤ 3 ω b d` with
`b = (2 P ^ 40) ^ (2 n²)` and `P = ((M ^ (9 n)) ^ 5) ^ n`, then
`(c ω)⁻¹ (P ^ (2000 n²) q) m ≤ M ^ (10⁵ n⁴) (q d / c)` as reals. -/
private theorem toReal_inv_mul_mul_le_pow {m ω : ℝ≥0∞} {M c q : ℝ} {n d : ℕ} (hM : 3 ≤ M)
    (hn : 1 ≤ n) (hc : 0 < c) (hq : 0 ≤ q) (hω0 : ω ≠ 0) (hωt : ω ≠ ∞)
    (hm : m ≤ 3 * ω * ENNReal.ofReal ((2 * ((((M ^ (9 * n)) ^ 5) ^ n) ^ 20 *
      (((M ^ (9 * n)) ^ 5) ^ n) ^ 20)) ^ (2 * n ^ 2)) * d) :
    ((ENNReal.ofReal c * ω)⁻¹ * (ENNReal.ofReal ((((M ^ (9 * n)) ^ 5) ^ n) ^ (2000 * n ^ 2)) *
      ENNReal.ofReal q) * m).toReal ≤ M ^ (10 ^ 5 * n ^ 4) * (q * d / c) := by
  exact (toReal_inv_mul_mul_le_three (by positivity) hc (by positivity) hq hω0 hωt hm).trans
    (mul_le_mul_of_nonneg_right (three_mul_pow_mul_pow_le hM hn) (by positivity))

/-- For `8 |I| ≤ M` there is a tube of size `(M ^ (9 n)) ^ 5` whose points and base points have
norm at most `P ^ 20`, `P = ((M ^ (9 n)) ^ 5) ^ n`, `n = ϱ + 1`. -/
private theorem exists_isBesselTube_norm_le
    [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))] {M : ℝ}
    (hM : 8 * (Fintype.card (BesselIndex ϱ κ) : ℝ) ≤ M) :
    ∃ (A : Set G) (Ω : Set (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))),
      IsBesselTube ϱ κ ((M ^ (9 * (ϱ + 1))) ^ 5) A Ω ∧
      (∀ y ∈ A, ‖mat(y)‖ ≤ (((M ^ (9 * (ϱ + 1))) ^ 5) ^ (ϱ + 1)) ^ 20) ∧
      ∀ v ∈ Ω, ‖mat(v.val)‖ ≤ (((M ^ (9 * (ϱ + 1))) ^ 5) ^ (ϱ + 1)) ^ 20 := by
  have hc : (1 : ℝ) ≤ Fintype.card (BesselIndex ϱ κ) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨BesselIndex.z ϱ κ⟩)
  have hM1 : 1 ≤ M := by linarith
  have hMM₀ : M ≤ M ^ (9 * (ϱ + 1)) := le_self_pow₀ hM1 (by omega)
  have hM₀5 : M ^ (9 * (ϱ + 1)) ≤ (M ^ (9 * (ϱ + 1))) ^ 5 :=
    le_self_pow₀ (hM1.trans hMM₀) (by norm_num)
  have h5P : (M ^ (9 * (ϱ + 1))) ^ 5 ≤ ((M ^ (9 * (ϱ + 1))) ^ 5) ^ (ϱ + 1) :=
    le_self_pow₀ (hM1.trans (hMM₀.trans hM₀5)) (by omega)
  obtain ⟨A, Ω, h_tube⟩ := exists_isBesselTube (ϱ := ϱ) (κ := κ)
    (T := (M ^ (9 * (ϱ + 1))) ^ 5) (by linarith)
  have hA : ∀ y ∈ A, ‖mat(y)‖ ≤ (((M ^ (9 * (ϱ + 1))) ^ 5) ^ (ϱ + 1)) ^ 20 := fun y hy ↦
    (h_tube.norm_le y hy).trans ((pow_le_pow_left₀ (by linarith) h5P 10).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num)))
  refine ⟨A, Ω, h_tube, hA, fun v hv ↦ hA _ ?_⟩
  simpa using h_tube.mul_mem v hv 1 (by simp; linarith)

section Mass

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  {b : ℝ} {f : ℕ} (X : BesselSystem ϱ 1 μ μq b f)

namespace BesselSystem

include X in
/-- The parameter `b` of a Bessel system is at least `8 n`, `n = ϱ + 1`; hence so is every
`M ≥ b`. -/
theorem eight_mul_add_one_le {M : ℝ} (hbM : b ≤ M) : 8 * ((ϱ : ℝ) + 1) ≤ M := by
  have hb8 : 8 * (Fintype.card (BesselIndex ϱ κ) : ℝ) ≤ b := X.eight_mul_card_le
  have hr : ((ϱ : ℝ) + 1) ≤ Fintype.card (BesselIndex ϱ κ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ _)]
  linarith

/-- The mass of the measure of the open cell bound at the Gram section: the volume `ω` of the
base of the tube cancels. -/
private theorem measureReal_univ_le_of_lintegral_le {ω : ℝ≥0∞} {A : Set G} {M c : ℝ} (hM : 3 ≤ M)
    (hc : 0 < c) (hω0 : ω ≠ 0) (hωt : ω ≠ ∞)
    (h_mass : ∫⁻ y, A.indicator 1 y * ‖X.full y‖ₑ ^ 2 ∂μ ≤
      3 * ω * ENNReal.ofReal ((2 * ((((M ^ (9 * (ϱ + 1))) ^ 5) ^ (ϱ + 1)) ^ 20 *
        (((M ^ (9 * (ϱ + 1))) ^ 5) ^ (ϱ + 1)) ^ 20)) ^ (2 * (ϱ + 1) ^ 2)) * Fintype.card X.Index) :
    (((ENNReal.ofReal c * ω)⁻¹ *
      (ENNReal.ofReal ((((M ^ (9 * (ϱ + 1))) ^ 5) ^ (ϱ + 1)) ^ (2000 * (ϱ + 1) ^ 2)) *
        ENNReal.ofReal (Fintype.card X.Index / X.deg))) •
      μ.withDensity fun y ↦ A.indicator 1 y * ‖X.full y‖ₑ ^ 2).real Set.univ ≤
      M ^ (10 ^ 5 * (ϱ + 1) ^ 4) * (Fintype.card X.Index ^ 2 / (X.deg * c)) := by
  rw [Measure.real_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hdeg := X.deg_pos
  refine (toReal_inv_mul_mul_le_pow hM (by omega) hc
    (div_nonneg (Nat.cast_nonneg _) hdeg.le) hω0 hωt h_mass).trans_eq ?_
  field_simp

end BesselSystem

end Mass

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]
  [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]

namespace BesselSystem

variable {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  {b : ℝ} {f : ℕ} (X : BesselSystem ϱ 1 μ μq b f)

/-- A mean `L²` bound for the kernels `W(g(x) z) ⊗ conj W(t(x) z)`, `W = X.full`, with `x` drawn
from `m` and `z` in `A`: the bounding measure `ν` has mass at most `C`, and almost surely `A`
contains every `z` in the frame box of size `M` such that `g(x) z` has right coset length at most
`M` for the Bessel subgroup. -/
structure IsKernelBound {T : Type*} [MeasurableSpace T] (g t : T → G) (M C : ℝ) (A : Set G)
    (ν : Measure G) (m : Measure T) : Prop where
  /-- The domain `A` is compact. -/
  isCompact : IsCompact A
  /-- The kernels on `A` form an `L²` contraction from `L²(ν)` to `L²(m)`. -/
  isL2Contraction : IsL2Contraction m (μ.restrict A) ν
    fun (i : X.Index × X.Index) (x : T) (z : G) ↦ X.full (g x * z) i.1 * conj (X.full (t x * z) i.2)
  /-- The parameters are drawn from a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure m
  /-- The bounding measure is finite. -/
  isFiniteMeasure : IsFiniteMeasure ν
  /-- The bounding measure has mass at most `C`. -/
  measureReal_univ_le : ν.real Set.univ ≤ C
  /-- Almost surely `A` contains the points of the frame box of size `M` whose translate by
  `g(x)` has right coset length at most `M`. -/
  ae_mem : ∀ᵐ x ∂m, ∀ z ∈ besselFrameBox ϱ κ M,
    (besselS ϱ (middleGram 1)).rightCosetLength (g x * z) ≤ M → z ∈ A

/-- **The open cell bound at the Gram section.** Let `μ` be the Haar measure of `G` normalized by
the Cayley measure, `μq` its quotient by `U`, and `μU` a Haar probability measure on `U(κ)`. Let
`b ≤ M`, `M⁻¹ ≤ gramDisc 1 Z`, let the entries of `Z` have norm at most `M ^ 2`, and let `s` and
all `t x` lie in the Bessel subgroup. For `x = (u, h) ∈ U⁰ × U(κ)` put `g(x) = s γ_Z (u ι(h))⁻¹`.
Then there are a compact `A`, a finite measure `ν` and a probability measure `m` that bound the
kernels `W(g(x) z) ⊗ conj W(t(x) z)` (`IsKernelBound`), with mass at most
`M ^ (10⁵ n⁴) |I|² / (deg · besselOpenCellConstant · (gramDisc 1 Z / 2) ^ (|κ| - 1))`,
`n = ϱ + 1`. -/
theorem exists_isKernelBound_besselGramSection [μ.IsHaarMeasure] {N : ℕ}
    (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
    (μU : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μU] [μU.IsHaarMeasure]
    (hμ : μ = (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ •
      cayleyMeasure (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))
        ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)))
    (hμq : μq = μ.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ (middleGram 1)).subtype)
    {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ} {M : ℝ} (hbM : b ≤ M)
    (h_disc : M⁻¹ ≤ gramDisc 1 Z) (hZ : ∀ a c, ‖Z a c‖ ≤ M ^ 2)
    {s : G} (hs : s ∈ besselS ϱ (middleGram 1))
    {t : besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ → G}
    (ht : ∀ x, t x ∈ besselS ϱ (middleGram 1)) :
    ∃ (A : Set G) (ν : Measure G)
      (m : Measure (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ)),
      X.IsKernelBound
        (fun x ↦ s * (besselGramSection k Z * (x.1.val * splitInclusion ϱ 1 x.2)⁻¹)) t M
        (M ^ (10 ^ 5 * (ϱ + 1) ^ 4) * (Fintype.card X.Index ^ 2 / (X.deg *
          besselOpenCellConstant ϱ (Fintype.card κ) * (gramDisc 1 Z / 2) ^ (Fintype.card κ - 1))))
        A ν m := by
  have hM8 := X.eight_mul_add_one_le hbM
  have hb8 : 8 * (Fintype.card (BesselIndex ϱ κ) : ℝ) ≤ b := X.eight_mul_card_le
  have hM3 : 3 ≤ M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hgd : 0 < gramDisc 1 Z / 2 := half_pos ((inv_pos.2 (by linarith)).trans_le h_disc)
  set M₀ : ℝ := M ^ (9 * (ϱ + 1))
  set P : ℝ := (M₀ ^ 5) ^ (ϱ + 1)
  have hMM₀ : M ≤ M₀ := le_self_pow₀ hM1 (by omega)
  have hM₀5 : M₀ ≤ M₀ ^ 5 := le_self_pow₀ (hM1.trans hMM₀) (by norm_num)
  have h5P : M₀ ^ 5 ≤ P := le_self_pow₀ (hM1.trans (hMM₀.trans hM₀5)) (by omega)
  obtain ⟨A, Ω, h_tube, hA_norm, hΩ_norm⟩ := exists_isBesselTube_norm_le (ϱ := ϱ) (κ := κ)
    (M := M) (by linarith)
  have h_mass := X.lintegral_indicator_mul_eNorm_sq_le_of_isBesselTube hμq h_tube hA_norm
  set c : ℝ := besselOpenCellConstant ϱ (Fintype.card κ) * (gramDisc 1 Z / 2) ^ (Fintype.card κ - 1)
  have hc : 0 < c := mul_pos (besselOpenCellConstant_pos _ _) (pow_pos hgd _)
  have hball (Y : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) (hY : Y ∈ Metric.ball Z (P ^ 6)⁻¹) :=
    gramDisc_div_two_le_and_isBoundedInCell hZ h_disc (by linarith) (by linarith)
      (hM₀5.trans h5P) (by rw [Metric.mem_ball, dist_eq_norm] at hY; exact hY.le)
  have h_contr := X.isL2Contraction_besselGramSection e k μU hμ hμq (P := P)
    (c := gramDisc 1 Z / 2) (by linarith) ((pow_le_pow_left₀ (by linarith) hbM 5).trans
      ((pow_le_pow_left₀ (by linarith) hMM₀ 5).trans h5P)) hgd.le (fun Y hY ↦ (hball Y hY).1)
    (fun Y hY ↦ (hball Y hY).2) h_tube.isCompact hA_norm hΩ_norm hs ht
  set m := ENNReal.ofReal c • (besselU0Volume ϱ κ 1).prod μU with hm_def
  have hmS : m (Ω ×ˢ Set.univ) = ENNReal.ofReal c * besselU0Volume ϱ κ 1 Ω := by
    rw [hm_def, smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one]
  have hΩ0 : besselU0Volume ϱ κ 1 Ω ≠ 0 := h_tube.measure_pos.ne'
  have hΩt : besselU0Volume ϱ κ 1 Ω ≠ ⊤ := h_tube.measure_lt_top.ne
  have hmS0 : m (Ω ×ˢ Set.univ) ≠ 0 := hmS ▸ mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' hΩ0
  have hmSt : m (Ω ×ˢ Set.univ) ≠ ⊤ := hmS ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩt
  set K : ℝ≥0∞ := ENNReal.ofReal (P ^ (2000 * (ϱ + 1) ^ 2)) *
    ENNReal.ofReal (Fintype.card X.Index / X.deg)
  set ν₀ : Measure G := μ.withDensity fun y ↦ A.indicator 1 y * ‖X.full y‖ₑ ^ 2
  have hν₀t : ν₀ Set.univ ≠ ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ne_top_of_le_ne_top (by finiteness) h_mass
  refine ⟨A, ((m (Ω ×ˢ Set.univ))⁻¹ * K) • ν₀, m[|Ω ×ˢ Set.univ],
    { isCompact := h_tube.isCompact
      isL2Contraction := h_contr
      isProbabilityMeasure := cond_isProbabilityMeasure_of_finite hmS0 hmSt
      isFiniteMeasure := ?_
      measureReal_univ_le := ?_
      ae_mem := ?_ }⟩
  · have : IsFiniteMeasure ν₀ := ⟨hν₀t.lt_top⟩
    exact Measure.smul_finite ν₀ (by finiteness)
  · rw [hmS]
    exact (X.measureReal_univ_le_of_lintegral_le hM3 hc hΩ0 hΩt h_mass).trans_eq (by ring)
  · filter_upwards [ae_cond_mem (h_tube.measurableSet.prod MeasurableSet.univ)] with x hx z hz hgz
    exact h_tube.mem_of_rightCosetLength_le k (by linarith) h_disc hZ hs hx.1 x.2 hz hgz

end BesselSystem

end TauCeti
