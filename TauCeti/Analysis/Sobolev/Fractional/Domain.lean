/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Sobolev–Slobodeckij spaces on open sets

For an open set `Ω` of a finite-dimensional real inner product space `F` of dimension `d`, an
order `s > 0` and an exponent `1 ≤ p < ∞`, the space `W^{s,p}(Ω)` of order `0 < s < 1` consists of
the classes `u ∈ Lᵖ(Ω)` of finite Gagliardo–Slobodeckij energy

`[u]_{s,p,Ω}ᵖ = ∫_Ω ∫_Ω |u x - u y|ᵖ / ‖x - y‖ ^ (d + s p) dx dy`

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
`[χ f]ᵖ ≤ C ([f]ᵖ + ‖f‖ₚᵖ)` with `C` depending only on `F`, `s`, `p`, `K`, `M`
(`TauCeti.exists_slobodeckijEnergy_mul_le`). The proof splits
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
* `TauCeti.exists_slobodeckijEnergy_mul_le` and `TauCeti.mem_fractionalSobolevSet_of_ae_eq_mul`:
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

/-- The Gagliardo–Slobodeckij energy is monotone in the measure. -/
theorem slobodeckijEnergy_mono_measure {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup X] {μ ν : Measure E} [SFinite ν] (h : μ ≤ ν)
    (s : ℝ) (p : ℝ≥0∞) (f : E → X) :
    slobodeckijEnergy μ s p f ≤ slobodeckijEnergy ν s p f := by
  rw [slobodeckijEnergy_def, slobodeckijEnergy_def]
  exact lintegral_mono' (Measure.prod_mono h h) le_rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-! ### The spaces -/

/-- **`W^{s,p}(Ω)` for `0 < s < 1`**: the classes in `Lᵖ(Ω)` of finite Gagliardo–Slobodeckij
energy of order `s` on `Ω`. -/
def fractionalSobolevSet (Ω : Opens F) (s : ℝ) (p : ℝ≥0∞) :
    Set (Lp ℝ p (volume.restrict (Ω : Set F))) :=
  {u | slobodeckijEnergy (volume.restrict (Ω : Set F)) s p ⇑u ≠ ⊤}

/-- Unfolding `TauCeti.fractionalSobolevSet`. -/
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
theorem mem_higherFractionalSobolevSet_iff {Ω : Opens F} {m : ℕ} {τ : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u : Wkp volume Ω p (m + 1)} :
    u ∈ higherFractionalSobolevSet Ω m τ p ↔
      slobodeckijEnergy (volume.restrict (Ω : Set F)) τ p ⇑(Wkp.iteratedGradient m u) ≠ ⊤ :=
  Iff.rfl

/-- **`W^{s,p}(Ω)` is a Banach space**: it is the image in `Lᵖ(Ω)` of the complete space
`FractionalSobolev ℝ ℝ (volume.restrict Ω) s p`, normed by `‖u‖ₚ + [u]_{s,p,Ω}`, under its injective
inclusion. -/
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
theorem slobodeckijEnergy_restrictOfSubsetL_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {U Ω : Set F}
    (hUΩ : U ⊆ Ω) (s : ℝ) (u : Lp ℝ p (volume.restrict Ω)) :
    slobodeckijEnergy (volume.restrict U) s p (Lp.restrictOfSubsetL hUΩ u) ≤
      slobodeckijEnergy (volume.restrict Ω) s p u := by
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

/-- For `0 < s < 1` and `q > 0` the kernel `min (K ‖h‖, 2 M) ^ q / ‖h‖ ^ (d + s q)` has finite
integral: it is at most `K ^ q ‖h‖ ^ (q - d - s q)` and at most `(2 M) ^ q ‖h‖ ^ (-d - s q)`, the
first integrable near `0` and the second at infinity. -/
private theorem lintegral_min_rpow_div_lt_top [Nontrivial F] {s q : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hq : 0 < q) (K M : ℝ≥0) :
    ∫⁻ h : F, min ((K : ℝ≥0∞) * ‖h‖ₑ) (2 * M) ^ q / ‖h‖ₑ ^ ((finrank ℝ F : ℝ) + s * q) < ∞ := by
  have hne : ∀ᵐ h : F, h ≠ 0 := (Set.countable_singleton (0 : F)).ae_notMem _
  -- off the origin, a constant times `‖h‖ₑ ^ r / ‖h‖ₑ ^ (d + s q)` is a real power of the norm
  have hdiv {h : F} (hh : h ≠ 0) (c : ℝ≥0∞) (r : ℝ) :
      c * ‖h‖ₑ ^ r / ‖h‖ₑ ^ ((finrank ℝ F : ℝ) + s * q) =
        c * ENNReal.ofReal (‖h‖ ^ (r - ((finrank ℝ F : ℝ) + s * q))) := by
    rw [mul_div_assoc, ← ENNReal.rpow_sub _ _ (eNorm_ne_zero.2 hh) eNorm_ne_top,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hh)]
  have hc {c : ℝ≥0∞} (h : c ≠ ∞) : c ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le h
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : F)) (ε := 1))]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · calc _ ≤ ∫⁻ h in ball (0 : F) 1, (K : ℝ≥0∞) ^ q *
          ENNReal.ofReal (‖h‖ ^ (q - ((finrank ℝ F : ℝ) + s * q))) := by
          refine lintegral_mono_ae (ae_restrict_of_ae (hne.mono fun h hh ↦ ?_))
          calc _ ≤ ((K : ℝ≥0∞) * ‖h‖ₑ) ^ q / ‖h‖ₑ ^ ((finrank ℝ F : ℝ) + s * q) := by
                gcongr; exact min_le_left _ _
            _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, hdiv hh]
      _ < ∞ := by
        rw [lintegral_const_mul' _ _ (hc ENNReal.coe_ne_top)]
        exact ENNReal.mul_lt_top (hc ENNReal.coe_ne_top).lt_top
          (integrableOn_norm_rpow_ball (by nlinarith)).setLIntegral_lt_top
  · calc _ ≤ ∫⁻ h in (ball (0 : F) 1)ᶜ, (2 * (M : ℝ≥0∞)) ^ q *
          ENNReal.ofReal (‖h‖ ^ (0 - ((finrank ℝ F : ℝ) + s * q))) := by
          refine lintegral_mono_ae (ae_restrict_of_ae (hne.mono fun h hh ↦ ?_))
          calc _ ≤ (2 * (M : ℝ≥0∞)) ^ q * ‖h‖ₑ ^ (0 : ℝ) /
                ‖h‖ₑ ^ ((finrank ℝ F : ℝ) + s * q) := by
                rw [ENNReal.rpow_zero, mul_one]; gcongr; exact min_le_right _ _
            _ = _ := hdiv hh _ _
      _ ≤ ∫⁻ h in (closedBall (0 : F) 2⁻¹)ᶜ, (2 * (M : ℝ≥0∞)) ^ q *
          ENNReal.ofReal (‖h‖ ^ (0 - ((finrank ℝ F : ℝ) + s * q))) :=
        lintegral_mono_set (Set.compl_subset_compl.2 (closedBall_subset_ball (by norm_num)))
      _ < ∞ := by
        rw [lintegral_const_mul' _ _ (hc (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top))]
        exact ENNReal.mul_lt_top (hc (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)).lt_top
          (((integrableOn_norm_rpow_compl_closedBall_iff (by norm_num)).2
            (by nlinarith)).setLIntegral_lt_top)

/-- The pointwise bound behind the Lipschitz multiplier estimate:
`χ x f x - χ y f y = (χ x - χ y) f x + χ y (f x - f y)` with `|χ x - χ y| ≤ min (K ‖x - y‖, 2 M)`,
raised to the power `q ≥ 1` and divided by `‖x - y‖ ^ c`. -/
private theorem enorm_mul_sub_mul_rpow_div_le {G : Type*} [NormedAddCommGroup G] {K M : ℝ≥0}
    {χ f : G → ℝ} (hχ : LipschitzWith K χ) (hM : ∀ x, ‖χ x‖ₑ ≤ M) {q : ℝ} (hq : 1 ≤ q) (c : ℝ)
    (x y : G) :
    ‖χ x * f x - χ y * f y‖ₑ ^ q / ‖x - y‖ₑ ^ c ≤ 2 ^ (q - 1) *
      (min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) ^ q / ‖x - y‖ₑ ^ c * ‖f x‖ₑ ^ q +
        M ^ q * (‖f x - f y‖ₑ ^ q / ‖x - y‖ₑ ^ c)) := by
  have hχd : ‖χ x - χ y‖ₑ ≤ min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) :=
    le_min (by simpa [eDist_eq_eNorm_sub] using hχ.edist_le_mul x y)
      (eNorm_sub_le.trans (by rw [two_mul]; exact add_le_add (hM _) (hM _)))
  have h1 : ‖χ x * f x - χ y * f y‖ₑ ≤
      min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ + M * ‖f x - f y‖ₑ :=
    calc _ = ‖(χ x - χ y) * f x + χ y * (f x - f y)‖ₑ := by ring_nf
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add (by rw [eNorm_mul]; gcongr)
        (by rw [eNorm_mul]; gcongr; exact hM _))
  calc _ ≤ (min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ + M * ‖f x - f y‖ₑ) ^ q /
        ‖x - y‖ₑ ^ c := by gcongr
    _ ≤ 2 ^ (q - 1) * ((min ((K : ℝ≥0∞) * ‖x - y‖ₑ) (2 * M) * ‖f x‖ₑ) ^ q +
        (M * ‖f x - f y‖ₑ) ^ q) / ‖x - y‖ₑ ^ c := by
      gcongr; exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
        ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
      simp only [div_eq_mul_inv]
      ring

/-- The cross term of the Lipschitz multiplier estimate: for an even kernel `k` of finite
integral, `∫_Ω ∫_Ω k (x - y) g x dy dx ≤ (∫ k) ∫_Ω g`, by translation invariance. -/
private theorem lintegral_prod_kernel_sub_mul_le (Ω : Set F) {k : F → ℝ≥0∞}
    (hk : ∀ h, k (-h) = k h) (hk0 : ∫⁻ h, k h ≠ ∞) {g : F → ℝ≥0∞} (hg : ∀ x, g x ≠ ∞) :
    ∫⁻ z, k (z.1 - z.2) * g z.1 ∂(volume.restrict Ω).prod (volume.restrict Ω) ≤
      (∫⁻ h, k h) * ∫⁻ x in Ω, g x :=
  calc _ ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, k (x - y) * g x := lintegral_prod_le _
    _ ≤ ∫⁻ x in Ω, (∫⁻ h, k h) * g x := lintegral_mono fun x ↦ by
        rw [lintegral_mul_const' _ _ (hg x)]
        gcongr ?_ * _
        calc ∫⁻ y in Ω, k (x - y) ≤ ∫⁻ y, k (x - y) :=
              lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ∫⁻ y, k (y - x) := lintegral_congr fun y ↦ by rw [← neg_sub y x, hk]
          _ = ∫⁻ h, k h := lintegral_sub_right_eq_self k x
    _ = _ := lintegral_const_mul' _ _ hk0

/-- **Lipschitz multipliers**: for `0 < s < 1` and `1 ≤ p < ∞` there is a constant `C`, depending
only on `F`, `s`, `p`, `K` and `M`, such that on every set `Ω`, for every `K`-Lipschitz `χ`
bounded by `M` and every `f`, `[χ f]_{s,p,Ω}ᵖ ≤ C ([f]_{s,p,Ω}ᵖ + ‖f‖_{Lᵖ(Ω)}ᵖ)`. -/
theorem exists_slobodeckijEnergy_mul_le {s : ℝ} {p : ℝ≥0∞} (hs0 : 0 < s) (hs1 : s < 1)
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) (K M : ℝ≥0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (Ω : Set F) (χ f : F → ℝ), LipschitzWith K χ → (∀ x, ‖χ x‖ₑ ≤ M) →
      AEStronglyMeasurable f (volume.restrict Ω) →
        slobodeckijEnergy (volume.restrict Ω) s p (fun x ↦ χ x * f x) ≤
          C * (slobodeckijEnergy (volume.restrict Ω) s p f + ∫⁻ x in Ω, ‖f x‖ₑ ^ p.toReal) := by
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  rcases subsingleton_or_nontrivial F with hF | hF
  · refine ⟨0, ENNReal.zero_ne_top, fun Ω χ f _ _ _ ↦ ?_⟩
    rw [slobodeckijEnergy_eq_zero_of_subsingleton (by linarith)]
    exact bot_le
  set q := p.toReal
  set k : F → ℝ≥0∞ := fun h ↦
    min ((K : ℝ≥0∞) * ‖h‖ₑ) (2 * M) ^ q / ‖h‖ₑ ^ ((finrank ℝ F : ℝ) + s * q) with hk
  have hk0 : ∫⁻ h, k h < ∞ := lintegral_min_rpow_div_lt_top hs0 hs1 (by linarith) K M
  have hMq : (M : ℝ≥0∞) ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.coe_ne_top
  have h2q : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  refine ⟨2 ^ (q - 1) * ((∫⁻ h, k h) + M ^ q),
    ENNReal.mul_ne_top h2q (ENNReal.add_ne_top.2 ⟨hk0.ne, hMq⟩), fun Ω χ f hχ hM hf ↦ ?_⟩
  set μ := volume.restrict Ω
  have hmeas : AEMeasurable (fun z : F × F ↦ k (z.1 - z.2) * ‖f z.1‖ₑ ^ q) (μ.prod μ) :=
    ((by fun_prop : Measurable k).comp (measurable_fst.sub measurable_snd)).aemeasurable.mul
      (hf.comp_fst.eNorm.pow_const q)
  have hcross := lintegral_prod_kernel_sub_mul_le Ω (k := k) (fun h ↦ by simp only [hk, eNorm_neg])
    hk0.ne (g := fun x ↦ ‖f x‖ₑ ^ q)
    fun x ↦ ENNReal.rpow_ne_top_of_nonneg (by linarith) eNorm_ne_top
  calc slobodeckijEnergy μ s p (fun x ↦ χ x * f x)
      ≤ ∫⁻ z, 2 ^ (q - 1) * (k (z.1 - z.2) * ‖f z.1‖ₑ ^ q + M ^ q *
          (‖f z.1 - f z.2‖ₑ ^ q / ‖z.1 - z.2‖ₑ ^ ((finrank ℝ F : ℝ) + s * q))) ∂μ.prod μ := by
        rw [slobodeckijEnergy_def]
        exact lintegral_mono fun z ↦ enorm_mul_sub_mul_rpow_div_le hχ hM hq _ z.1 z.2
    _ = 2 ^ (q - 1) * (∫⁻ z, k (z.1 - z.2) * ‖f z.1‖ₑ ^ q ∂μ.prod μ +
          M ^ q * slobodeckijEnergy μ s p f) := by
        rw [lintegral_const_mul' _ _ h2q, lintegral_add_left' hmeas, lintegral_const_mul' _ _ hMq,
          slobodeckijEnergy_def]
    _ ≤ 2 ^ (q - 1) * ((∫⁻ h, k h) * (∫⁻ x in Ω, ‖f x‖ₑ ^ q) +
          M ^ q * slobodeckijEnergy μ s p f) := by
        gcongr _ * (?_ + _)
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr _ * ?_
      calc _ ≤ (∫⁻ h, k h) * slobodeckijEnergy μ s p f + (∫⁻ h, k h) * (∫⁻ x in Ω, ‖f x‖ₑ ^ q) +
            (M ^ q * slobodeckijEnergy μ s p f + M ^ q * (∫⁻ x in Ω, ‖f x‖ₑ ^ q)) :=
            add_le_add le_add_self le_self_add
        _ = _ := by ring

/-- **Lipschitz multipliers on `W^{s,p}(Ω)`**: for `0 < s < 1` and `1 ≤ p < ∞`, if `χ` is
Lipschitz and bounded, then every class `v` that is a.e. equal to `χ u` with `u ∈ W^{s,p}(Ω)` lies
in `W^{s,p}(Ω)`. -/
theorem mem_fractionalSobolevSet_of_ae_eq_mul {s : ℝ} {p : ℝ≥0∞} (hs0 : 0 < s) (hs1 : s < 1)
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) {Ω : Opens F} {K M : ℝ≥0} {χ : F → ℝ} (hχ : LipschitzWith K χ)
    (hM : ∀ x, ‖χ x‖ₑ ≤ M) {u v : Lp ℝ p (volume.restrict (Ω : Set F))}
    (hu : u ∈ fractionalSobolevSet Ω s p)
    (hv : v =ᵐ[volume.restrict (Ω : Set F)] fun x ↦ χ x * u x) :
    v ∈ fractionalSobolevSet Ω s p := by
  obtain ⟨C, hC, hCb⟩ := exists_slobodeckijEnergy_mul_le (F := F) hs0 hs1 hp1 hp K M
  rw [mem_fractionalSobolevSet_iff, slobodeckijEnergy_congr_ae hv]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨hu,
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (zero_lt_one.trans_le hp1).ne' hp
      (Lp.eLpNorm_lt_top u)).ne⟩)) (hCb _ χ u hχ hM (Lp.aestronglyMeasurable u))

end TauCeti
