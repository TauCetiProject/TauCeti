/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import TauCeti.Analysis.SpecialFunctions.Pow.Lipschitz
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Sobolev–Slobodeckij spaces on open sets

For an open set `Ω` of a finite-dimensional real inner product space `F` of dimension `d`, an
order `s > 0` and an exponent `1 ≤ p < ∞`, the space `W^{s,p}(Ω)` of order `0 < s < 1` consists of
the classes `u ∈ Lᵖ(Ω)` of finite Gagliardo–Slobodeckij energy

`[u]_{s,p,Ω}ᵖ = ∫_{Ω × Ω} |u x - u y|ᵖ / ‖x - y‖ ^ (d + s p) d(x, y)`

(`TauCeti.fractionalSobolevSet`), and for `s = m + 1 + τ`, `0 < τ < 1`, of the `u ∈ W^{m+1,p}(Ω)`
whose derivatives of order `m + 1` have finite energy of order `τ`
(`TauCeti.higherFractionalSobolevSet`). The energy is `TauCeti.slobodeckijEnergy` for Lebesgue
measure restricted to `Ω`.

For `0 < s < 1`, `W^{s,p}(Ω)` is the image in `Lᵖ(Ω)` of the Banach space
`TauCeti.FractionalSobolev ℝ ℝ (volume.restrict Ω) s p`, normed by `‖u‖ₚ + [u]_{s,p,Ω}`
(`TauCeti.fractionalSobolevSet_eq_range_toLp`); likewise for the higher orders through the highest
derivative (`TauCeti.mem_higherFractionalSobolevSet_iff_mem_range_toLp`).

Restriction to an open `U ⊆ Ω` maps `W^{s,p}(Ω)` into `W^{s,p}(U)` and decreases both the `Lᵖ`
norm (`MeasureTheory.Lp.norm_restrictOfSubsetL_le`) and the energy
(`TauCeti.slobodeckijEnergy_restrictOfSubsetL_le`), because the energy is monotone in the measure
(`TauCeti.slobodeckijEnergy_mono_measure`).

For `0 < s < 1`, multiplication by a function `χ` bounded by `M` and `K`-Lipschitz is bounded:
`[χ f]ᵖ ≤ C ([f]ᵖ + ‖f‖ₚᵖ)` with `C` independent of `Ω`, `χ` and `f`
(`TauCeti.exists_slobodeckijEnergy_smul_le`). The proof splits
`χ x f x - χ y f y = (χ x - χ y) f x + χ y (f x - f y)` and uses
`|χ x - χ y| ≤ min (K ‖x - y‖) (2 M)` and the finiteness of
`∫ min (K ‖h‖, 2 M)ᵖ ‖h‖ ^ (-d - s p) dh`.

## Main definitions

* `TauCeti.fractionalSobolevSet Ω s p`: the classes in `Lᵖ(Ω)` of finite energy of order `s`.
* `TauCeti.higherFractionalSobolevSet Ω m τ p`: the `u ∈ W^{m+1,p}(Ω)` whose derivatives of
  order `m + 1` have finite energy of order `τ`.

## Main statements

* `TauCeti.fractionalSobolevSet_eq_range_toLp`: `W^{s,p}(Ω)` is the image of the Banach space
  `FractionalSobolev ℝ ℝ (volume.restrict Ω) s p`.
* `TauCeti.restrictOfSubsetL_mem_fractionalSobolevSet`: restriction to an open subset.
* `TauCeti.exists_slobodeckijEnergy_smul_le` and `TauCeti.mem_fractionalSobolevSet_of_ae_eq_mul`:
  bounded Lipschitz multipliers.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, §2 and Lemma 5.3 (the Lipschitz multiplier).
-/

public section

noncomputable section

open MeasureTheory Metric Module TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-! ### The spaces -/

/-- **`W^{s,p}(Ω)` for `0 < s < 1`**: the classes in `Lᵖ(Ω)` of finite Gagliardo–Slobodeckij
energy of order `s` on `Ω`. -/
def fractionalSobolevSet (Ω : Opens F) (s : ℝ) (p : ℝ≥0∞) :
    Set (Lp ℝ p (volume.restrict (Ω : Set F))) :=
  {u | slobodeckijEnergy (volume.restrict (Ω : Set F)) s p ⇑u ≠ ⊤}

/-- Unfolding `TauCeti.fractionalSobolevSet`. -/
@[simp]
theorem mem_fractionalSobolevSet_iff {Ω : Opens F} {s : ℝ} {p : ℝ≥0∞}
    {u : Lp ℝ p (volume.restrict (Ω : Set F))} :
    u ∈ fractionalSobolevSet Ω s p ↔ slobodeckijEnergy (volume.restrict (Ω : Set F)) s p ⇑u ≠ ⊤ :=
  Iff.rfl

/-- **`W^{m+1+τ,p}(Ω)`**: the `u ∈ W^{m+1,p}(Ω)` whose derivatives of order `m + 1` have finite
Gagliardo–Slobodeckij energy of order `τ` on `Ω`. -/
def higherFractionalSobolevSet (Ω : Opens F) (m : ℕ) (τ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set (Wkp volume Ω p (m + 1)) :=
  {u | slobodeckijEnergy (volume.restrict (Ω : Set F)) τ p ⇑(Wkp.iteratedGradient m u) ≠ ⊤}

/-- Unfolding `TauCeti.higherFractionalSobolevSet`. -/
@[simp]
theorem mem_higherFractionalSobolevSet_iff {Ω : Opens F} {m : ℕ} {τ : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : Wkp volume Ω p (m + 1)} :
    -- Index on the set itself, since unfolding the recursive Wkp type can hide the simp match.
    @Membership.mem (no_index (Wkp volume Ω p (m + 1))) (no_index (Set (Wkp volume Ω p (m + 1))))
      _ (higherFractionalSobolevSet Ω m τ p) u ↔
      slobodeckijEnergy (volume.restrict (Ω : Set F)) τ p ⇑(Wkp.iteratedGradient m u) ≠ ⊤ :=
  Iff.rfl

/-- **`W^{s,p}(Ω)` as the image of `FractionalSobolev`**. The set is the range of the injective
inclusion into `Lᵖ(Ω)`. Its source `FractionalSobolev ℝ ℝ (volume.restrict Ω) s p` is complete
for the norm `‖u‖ₚ + [u]_{s,p,Ω}`. -/
theorem fractionalSobolevSet_eq_range_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (Ω : Opens F)
    (s : ℝ) : fractionalSobolevSet Ω s p = LinearMap.range
      (FractionalSobolev.toLp ℝ ℝ (volume.restrict (Ω : Set F)) s p).toLinearMap := by
  ext u
  rw [SetLike.mem_coe, FractionalSobolev.mem_range_toLp_iff hp, lt_top_iff_ne_top]
  rfl

/-- The higher-order space `W^{m+1+τ,p}(Ω)` consists of the `u ∈ W^{m+1,p}(Ω)` whose highest
derivative lies in the image of the Banach space `FractionalSobolev` of order `τ` of
`IteratedGradient`-valued functions on `Ω`. -/
theorem mem_higherFractionalSobolevSet_iff_mem_range_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Ω : Opens F} {m : ℕ} {τ : ℝ} {u : Wkp volume Ω p (m + 1)} :
    u ∈ higherFractionalSobolevSet Ω m τ p ↔
      Wkp.iteratedGradient m u ∈ LinearMap.range (FractionalSobolev.toLp ℝ (IteratedGradient F m)
        (volume.restrict (Ω : Set F)) τ p).toLinearMap := by
  rw [FractionalSobolev.mem_range_toLp_iff hp, lt_top_iff_ne_top]
  rfl

/-! ### Restriction -/

/-- Restricting a class on `Ω` to `U ⊆ Ω` does not increase its energy. -/
theorem slobodeckijEnergy_restrictOfSubsetL_le {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U Ω : Set E} [SFinite (μ.restrict Ω)]
    (hUΩ : U ⊆ Ω) (s : ℝ) (u : Lp X p (μ.restrict Ω)) :
    slobodeckijEnergy (μ.restrict U) s p (Lp.restrictOfSubsetL hUΩ u) ≤
      slobodeckijEnergy (μ.restrict Ω) s p u := by
  rw [slobodeckijEnergy_congr_ae (Lp.coeFn_restrictOfSubsetL hUΩ u)]
  exact slobodeckijEnergy_mono_measure (Measure.restrict_mono hUΩ le_rfl) _ _ _

/-- **Restriction**: for open `U ⊆ Ω`, restriction maps `W^{s,p}(Ω)` into `W^{s,p}(U)`. It does not
increase the `Lᵖ` norm (`MeasureTheory.Lp.norm_restrictOfSubsetL_le`) or the energy
(`TauCeti.slobodeckijEnergy_restrictOfSubsetL_le`). -/
theorem restrictOfSubsetL_mem_fractionalSobolevSet {p : ℝ≥0∞} [Fact (1 ≤ p)] {U Ω : Opens F}
    (hUΩ : U ≤ Ω) {s : ℝ} {u : Lp ℝ p (volume.restrict (Ω : Set F))}
    (hu : u ∈ fractionalSobolevSet Ω s p) :
    Lp.restrictOfSubsetL (μ := volume) (SetLike.coe_subset_coe.2 hUΩ) u ∈
      fractionalSobolevSet U s p :=
  ne_top_of_le_ne_top hu (slobodeckijEnergy_restrictOfSubsetL_le _ s u)

/-! ### Lipschitz multipliers -/

/-- **Lipschitz multipliers**: for `0 < s < 1` there is a constant `C`, depending only on the
ambient space `E`, the Haar measure `μ`, the scalars `𝕜`, the target space `X`, `s`, `p`, `K` and
`M`, such that on every set `Ω`, for every `K`-Lipschitz `χ : E → 𝕜` bounded by `M` and every a.e.
strongly measurable `f : E → X`, `[χ • f]_{s,p,Ω}ᵖ ≤ C ([f]_{s,p,Ω}ᵖ + ‖f‖_{Lᵖ(Ω)}ᵖ)`. The powers
have exponent `p.toReal`, which is `0` for `p = ∞`. -/
theorem exists_slobodeckijEnergy_smul_le {E 𝕜 X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SeminormedRing 𝕜]
    [NormedAddCommGroup X] [Module 𝕜 X] [IsBoundedSMul 𝕜 X] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (p : ℝ≥0∞) (hs0 : 0 < s) (hs1 : s < 1) (K M : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (Ω : Set E) (χ : E → 𝕜) (f : E → X),
      LipschitzWith K χ → (∀ x, ‖χ x‖ₑ ≤ M) →
      AEStronglyMeasurable f (μ.restrict Ω) →
        slobodeckijEnergy (μ.restrict Ω) s p (fun x ↦ χ x • f x) ≤
          C * (slobodeckijEnergy (μ.restrict Ω) s p f + ∫⁻ x in Ω, ‖f x‖ₑ ^ p.toReal ∂μ) := by
  rcases ENNReal.toReal_nonneg.eq_or_lt with hq | hq
  · -- For the exponent `0` the energy does not depend on the function.
    refine ⟨1, ENNReal.one_ne_top, fun Ω χ f _ _ _ ↦ ?_⟩
    rw [one_mul, slobodeckijEnergy_eq_of_toReal_eq_zero hq.symm (g := f)]
    exact le_self_add
  set q := p.toReal
  set k : E → ℝ≥0∞ := fun h ↦
    min ((K : ℝ≥0∞) * ‖h‖ₑ) (2 * M) ^ q / ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * q) with hk
  have hk0 : ∫⁻ h, k h ∂μ < ∞ := lintegral_min_rpow_div_lt_top hs0 hs1 hq K (2 * M)
  have hMq : (M : ℝ≥0∞) ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top
  set A : ℝ≥0∞ := max 1 (2 ^ (q - 1))
  have hA : A ≠ ∞ := max_ne_top ENNReal.one_ne_top
    (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top)
  refine ⟨A * ((∫⁻ h, k h ∂μ) + M ^ q),
    ENNReal.mul_ne_top hA (ENNReal.add_ne_top.2 ⟨hk0.ne, hMq⟩), fun Ω χ f hχ hM hf ↦ ?_⟩
  set ν := μ.restrict Ω
  have hmeas : AEMeasurable (fun z : E × E ↦ k (z.2 - z.1) * ‖f z.1‖ₑ ^ q) (ν.prod ν) :=
    ((by fun_prop : Measurable k).comp (measurable_snd.sub measurable_fst)).aemeasurable.mul
      (hf.comp_fst.eNorm.pow_const q)
  have hcross := lintegral_prod_kernel_sub_mul_le Ω hk0.ne (g := fun x ↦ ‖f x‖ₑ ^ q) fun x ↦
    ENNReal.rpow_ne_top_of_nonneg hq.le eNorm_ne_top
  calc slobodeckijEnergy ν s p (fun x ↦ χ x • f x)
      ≤ ∫⁻ z, A * (k (z.2 - z.1) * ‖f z.1‖ₑ ^ q + M ^ q *
          (‖f z.1 - f z.2‖ₑ ^ q / ‖z.1 - z.2‖ₑ ^ ((finrank ℝ E : ℝ) + s * q))) ∂ν.prod ν := by
        rw [slobodeckijEnergy_def]
        -- The kernel `k` is even.
        simp only [hk, eNorm_sub_rev (_ : E × E).2]
        exact lintegral_mono fun z ↦ hχ.eNorm_smul_sub_smul_rpow_div_le hM hq.le _ z.1 z.2
    _ = A * (∫⁻ z, k (z.2 - z.1) * ‖f z.1‖ₑ ^ q ∂ν.prod ν +
          M ^ q * slobodeckijEnergy ν s p f) := by
        rw [lintegral_const_mul' _ _ hA, lintegral_add_left' hmeas, lintegral_const_mul' _ _ hMq,
          slobodeckijEnergy_def]
    _ ≤ A * ((∫⁻ h, k h ∂μ) * (∫⁻ x in Ω, ‖f x‖ₑ ^ q ∂μ) +
          M ^ q * slobodeckijEnergy ν s p f) := by
        gcongr _ * (?_ + _)
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr _ * ?_
      calc _ ≤ (∫⁻ h, k h ∂μ) * slobodeckijEnergy ν s p f +
            (∫⁻ h, k h ∂μ) * (∫⁻ x in Ω, ‖f x‖ₑ ^ q ∂μ) +
            (M ^ q * slobodeckijEnergy ν s p f + M ^ q * (∫⁻ x in Ω, ‖f x‖ₑ ^ q ∂μ)) :=
            add_le_add le_add_self le_self_add
        _ = _ := by ring

/-- **Lipschitz multipliers on `W^{s,p}(Ω)`**: for `0 < s < 1`, if `χ` is Lipschitz and bounded,
then every class `v` that is a.e. equal to `χ u` with `u ∈ W^{s,p}(Ω)` lies in `W^{s,p}(Ω)`. -/
theorem mem_fractionalSobolevSet_of_ae_eq_mul {s : ℝ} {p : ℝ≥0∞} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens F} {K M : ℝ≥0} {χ : F → ℝ} (hχ : LipschitzWith K χ)
    (hM : ∀ x, ‖χ x‖ₑ ≤ M) {u v : Lp ℝ p (volume.restrict (Ω : Set F))}
    (hu : u ∈ fractionalSobolevSet Ω s p)
    (hv : v =ᵐ[volume.restrict (Ω : Set F)] fun x ↦ χ x * u x) :
    v ∈ fractionalSobolevSet Ω s p := by
  rw [mem_fractionalSobolevSet_iff] at hu ⊢
  rcases ENNReal.toReal_nonneg.eq_or_lt with hq | hq
  · rwa [slobodeckijEnergy_eq_of_toReal_eq_zero hq.symm]
  obtain ⟨hp0, hp⟩ := ENNReal.toReal_pos_iff.1 hq
  obtain ⟨C, hC, hCb⟩ :=
    exists_slobodeckijEnergy_smul_le (𝕜 := ℝ) (X := ℝ) (volume : Measure F) p hs0 hs1 K M
  rw [slobodeckijEnergy_congr_ae hv]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨hu,
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0.ne' hp.ne
      (Lp.eLpNorm_lt_top u)).ne⟩)) (hCb _ χ u hχ hM (Lp.aestronglyMeasurable u))

end TauCeti
