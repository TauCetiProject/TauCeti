/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Mixed norms of `L²`-valued functions

Let `Φ : β → L²(X, μ)` be a family of square integrable functions, for instance the orbit
`t ↦ U(t) f` of a unitary group. Its mixed norm `L^q_b L^r_x` is

`‖Φ‖_{L^q L^r} = ‖b ↦ ‖Φ b‖_{L^r(μ)}‖_{L^q(ρ)}`,

which is meaningful because `b ↦ ‖Φ b‖_{L^r(μ)}` is measurable
(`MeasureTheory.AEStronglyMeasurable.aemeasurable_eLpNorm_Lp`). For Hölder conjugate pairs
`(q, q')` and `(r, r')`, Hölder's inequality in `x` and then in `b` bounds the pairings
`∫ ⟪Φ b, G b⟫ dρ` by `‖Φ‖_{L^q L^r} ‖G‖_{L^{q'} L^{r'}}`.

This file proves the testing step of the converse bound
(`MeasureTheory.eLpNorm_le_of_enorm_rpow_le_re_inner`): for `f ∈ L^q(ρ)` with `q < ∞`, a test
function `G` with `‖f b‖ ^ q ≤ re ⟪Φ b, G b⟫` and `‖G b‖_{r'} ≤ ‖f b‖ ^ (q - 1)` turns a bound
`|∫ ⟪Φ b, G b⟫ dρ| ≤ M ‖G‖_{L^{q'} L^{r'}}` into `‖f‖_q ≤ M`. The converse bound itself, at all
exponents, is proved in `TauCeti.MeasureTheory.Function.Lp.MixedNorm.Bounded`.

The file also records six elementary properties of mixed norms of families of `Lᵖ` functions:
Minkowski's inequality `‖Φ + Ψ‖_{L^q L^r} ≤ ‖Φ‖_{L^q L^r} + ‖Ψ‖_{L^q L^r}` for `1 ≤ q, r`
(`MeasureTheory.eLpNorm_eLpNorm_add_le`), vanishing for families that are zero almost everywhere
(`MeasureTheory.eLpNorm_eLpNorm_eq_zero_of_ae_eq_zero`), homogeneity
`‖a • Φ‖_{L^q L^r} = ‖a‖ ‖Φ‖_{L^q L^r}` for `q ≠ 0` (`MeasureTheory.eLpNorm_eLpNorm_const_smul`),
the bound `‖T ∘ Φ‖_{L^q L^s} ≤ K ‖Φ‖_{L^q L^r}` for a continuous map `T` of `Lᵖ` spaces with
`‖T f‖_s ≤ K ‖f‖_r` (`MeasureTheory.eLpNorm_eLpNorm_apply_le`), the identity
`‖T ∘ (1_s Φ)‖_{L^q(ρ) L^r} = ‖T ∘ Φ‖_{L^q(ρ|_s) L^r}` for a map `T` with `T 0 = 0`
(`MeasureTheory.eLpNorm_eLpNorm_apply_indicator`), and invariance under the reflection `b ↦ -b` of
the parameter when `ρ` is invariant under negation (`ρ.IsNegInvariant`), as Lebesgue measure on the
time line is (`MeasureTheory.AEStronglyMeasurable.eLpNorm_eLpNorm_comp_neg`); the latter reverses
time in such estimates. A family continuous at a point `b₀` of the support of `ρ` has
`‖u b₀‖_{L^r} ≤ ‖u‖_{L^∞ L^r}` (`MeasureTheory.eLpNorm_le_eLpNorm_top_eLpNorm_of_continuousAt`),
since the `L^r` norm is lower semicontinuous on `Lᵖ`.

Finitely many families `B k i : β → Lᵖ(μ)`, `k ∈ s`, converging in `L^q_b L^r_x` to `U k` along a
countably generated filter have a sum converging to `∑ k ∈ s, U k`, whose mixed norm is at most the
sum of the `‖U k‖_{L^q L^r}` (`MeasureTheory.tendsto_eLpNorm_eLpNorm_sum_sub`). The `L^r` distances
from `∑ k ∈ s, U k b` to the sums are at most the sum of the distances
(`MeasureTheory.eLpNorm_sum_sub_sum_le`), and are measurable in `b` because the families converge
at almost every `b` along a sequence.

A family `u : β → Lᵖ(μ)` representing an element `Φ` of the Bochner space `L^q(ρ; L^r(μ))` has
mixed norm `‖u‖_{L^q L^r} = ‖Φ‖` (`MeasureTheory.eLpNorm_eLpNorm_eq_eNorm_of_ae_eq`), so bounds in
mixed norms of `L²`-valued families are bounds in the Bochner norm.

## References

* G. B. Folland, *Real Analysis*, second edition, Theorem 6.14 (norming `Lᵖ` by test functions).
* A. Benedek and R. Panzone, *The space `Lᴾ`, with mixed norm*, Duke Math. J. 28 (1961), 301–324.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

variable {β X 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {mβ : MeasurableSpace β} {ρ : Measure β} {mX : MeasurableSpace X} {μ : Measure X}

/-! ### The testing step -/

/-- **The testing step for mixed norms.** Let `f ∈ L^q(ρ)` with `q < ∞`, and let `G` be a test
function with integrable pairing such that `‖f b‖ ^ q ≤ re ⟪Φ b, G b⟫` almost everywhere and
`‖G b‖_{r'} ≤ ‖f b‖ ^ (q - 1)`. If `|∫ ⟪Φ b, G b⟫ dρ| ≤ M ‖G‖_{L^{q'} L^{r'}}`, then
`‖f‖_q ^ q ≤ M ‖f‖_q ^ (q - 1)`, so `‖f‖_q ≤ M`. -/
theorem eLpNorm_le_of_enorm_rpow_le_re_inner {q q' r' : ℝ≥0∞} [q.HolderConjugate q']
    (hq : q ≠ ∞) {Φ G : β → Lp E 2 μ} {M : ℝ≥0∞} {f : β → ℝ} (hf : MemLp f q ρ)
    (hG : AEStronglyMeasurable G ρ) (hpair : Integrable (fun b ↦ ⟪Φ b, G b⟫_𝕜) ρ)
    (hre : ∀ᵐ b ∂ρ, 0 ≤ RCLike.re ⟪Φ b, G b⟫_𝕜)
    (hle : ∀ᵐ b ∂ρ, ‖f b‖ₑ ^ q.toReal ≤ ENNReal.ofReal (RCLike.re ⟪Φ b, G b⟫_𝕜))
    (hGf : ∀ b, eLpNorm (G b) r' μ ≤ ‖‖f b‖ ^ (q.toReal - 1)‖ₑ)
    (hM : ‖∫ b, ⟪Φ b, G b⟫_𝕜 ∂ρ‖ₑ ≤ M * eLpNorm (fun b ↦ eLpNorm (G b) r' μ) q' ρ) :
    eLpNorm f q ρ ≤ M := by
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q q'
  refine ENNReal.le_of_rpow_le_mul_rpow_sub_one (r := q.toReal) hf.eLpNorm_ne_top ?_
  calc eLpNorm f q ρ ^ q.toReal = ∫⁻ b, ‖f b‖ₑ ^ q.toReal ∂ρ :=
        (lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq hf.aestronglyMeasurable).symm
    _ ≤ ∫⁻ b, ENNReal.ofReal (RCLike.re ⟪Φ b, G b⟫_𝕜) ∂ρ := lintegral_mono_ae hle
    _ = ENNReal.ofReal (∫ b, RCLike.re ⟪Φ b, G b⟫_𝕜 ∂ρ) :=
        (ofReal_integral_eq_lintegral_ofReal hpair.re hre).symm
    _ ≤ ‖∫ b, ⟪Φ b, G b⟫_𝕜 ∂ρ‖ₑ := by
        rw [integral_re hpair, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (RCLike.re_le_norm _)
    _ ≤ M * eLpNorm (fun b ↦ eLpNorm (G b) r' μ) q' ρ := hM
    _ ≤ M * eLpNorm (fun b ↦ ‖f b‖ ^ (q.toReal - 1)) q' ρ := by
        gcongr
        exact eLpNorm_mono_eNorm
          (hG.aemeasurable_eLpNorm_Lp .rfl r').aestronglyMeasurable
          fun b ↦ by rw [eNorm_eq_self]; exact hGf b
    _ ≤ M * eLpNorm f q ρ ^ (q.toReal - 1) := by
        gcongr
        exact TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one hq
          (hf.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
          (ae_of_all _ fun b ↦ (Real.norm_of_nonneg (by positivity)).le)

/-! ### Minkowski's inequality -/

section Elementary

variable {F : Type*} [NormedAddCommGroup F] {p q r : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Minkowski's inequality for mixed norms.** For `1 ≤ q` and `1 ≤ r`, the `L^q_b L^r_x` mixed
norm of the sum of two almost everywhere strongly measurable families of `Lᵖ` functions is at most
the sum of their mixed norms. -/
theorem eLpNorm_eLpNorm_add_le {u v : β → Lp F p μ} (hu : AEStronglyMeasurable u ρ)
    (hv : AEStronglyMeasurable v ρ) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    eLpNorm (fun b ↦ eLpNorm (u b + v b) r μ) q ρ ≤
      eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ + eLpNorm (fun b ↦ eLpNorm (v b) r μ) q ρ :=
  calc _ ≤ eLpNorm (fun b ↦ eLpNorm (u b) r μ + eLpNorm (v b) r μ) q ρ :=
        eLpNorm_mono_eNorm ((hu.add hv).aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable
          fun b ↦ by
            simp only [eNorm_eq_self, Pi.add_apply]
            rw [eLpNorm_congr_ae (Lp.coeFn_add _ _)]
            exact eLpNorm_add_le hr
    _ ≤ _ := eLpNorm_add_le hq

/-! ### Finite sums of families converging in mixed norm -/

omit [Fact (1 ≤ p)] in
/-- The `Lʳ` distance from a finite sum `∑ₖ uₖ ∈ Lʳ` to a finite sum `∑ₖ aₖ ∈ Lᵖ` is at most the
sum of the distances from `uₖ` to `aₖ`. -/
theorem eLpNorm_sum_sub_sum_le [Fact (1 ≤ r)] {κ : Type*} (s : Finset κ) (u : κ → Lp F r μ)
    (a : κ → Lp F p μ) :
    eLpNorm (⇑(∑ k ∈ s, u k) - ⇑(∑ k ∈ s, a k)) r μ ≤ ∑ k ∈ s, eLpNorm (⇑(u k) - ⇑(a k)) r μ := by
  have hsplit : ⇑(∑ k ∈ s, u k) - ⇑(∑ k ∈ s, a k) =ᵐ[μ] ∑ k ∈ s, (⇑(u k) - ⇑(a k)) := by
    filter_upwards [Lp.coeFn_finsetSum s u, Lp.coeFn_finsetSum s a] with x h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂, Finset.sum_apply, Finset.sum_sub_distrib]
  rw [eLpNorm_congr_ae hsplit]
  exact eLpNorm_sum_le Fact.out

/-- **Adding finitely many families converging in mixed norm.** Let `A i = ∑ k ∈ s, B k i`
almost everywhere on `ρ`, simultaneously for all indices `i`, with each `A i` almost everywhere
strongly measurable, and let `B k i → U k` in `L^q(ρ; L^r(μ))` along a countably generated filter
for every `k ∈ s`, `1 ≤ q`. Then `A i → ∑ k ∈ s, U k` in `L^q(ρ; L^r(μ))`, and
`‖∑ k ∈ s, U k‖_{L^q(ρ; L^r(μ))}` is at most the sum of the `‖U k‖_{L^q(ρ; L^r(μ))}`. -/
theorem tendsto_eLpNorm_eLpNorm_sum_sub [Fact (1 ≤ r)] (hq : 1 ≤ q) {ι κ : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {s : Finset κ} {A : ι → β → Lp F p μ}
    {B : κ → ι → β → Lp F p μ} (hAm : ∀ i, AEStronglyMeasurable (A i) ρ)
    (hA : ∀ᵐ b ∂ρ, ∀ i, A i b = ∑ k ∈ s, B k i b) {U : κ → β → Lp F r μ}
    (h : ∀ k ∈ s,
      Tendsto (fun i ↦ eLpNorm (fun b ↦ eLpNorm (⇑(U k b) - ⇑(B k i b)) r μ) q ρ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun b ↦ eLpNorm (⇑(∑ k ∈ s, U k b) - ⇑(A i b)) r μ) q ρ) l
        (𝓝 0) ∧
      eLpNorm (fun b ↦ ‖∑ k ∈ s, U k b‖ₑ) q ρ ≤ ∑ k ∈ s, eLpNorm (fun b ↦ ‖U k b‖ₑ) q ρ := by
  -- The distances to the `B k i` dominate the distance to `A i`.
  have hle : ∀ᵐ b ∂ρ, ∀ i, eLpNorm (⇑(∑ k ∈ s, U k b) - ⇑(A i b)) r μ ≤
      ∑ k ∈ s, eLpNorm (⇑(U k b) - ⇑(B k i b)) r μ := by
    filter_upwards [hA] with b hb i
    rw [hb i]
    exact eLpNorm_sum_sub_sum_le s _ _
  -- Along a sequence the families converge at almost every `b`, so the distances to the
  -- `A i b` and the norms are measurable.
  obtain ⟨ns, -, hae⟩ := exists_seq_tendsto_ae_zero_of_le_sum (zero_lt_one.trans_le hq).ne' hle h
  have hem := TauCeti.aemeasurable_eLpNorm_sub_of_ae_tendsto hAm hae
  refine ⟨tendsto_eLpNorm_of_le_sum hq hem (fun i ↦ hle.mono fun b hb ↦ hb i) h, ?_⟩
  -- The norm is the distance to the zero member of the family extended by `0`.
  have hUm : AEMeasurable (fun b ↦ ‖∑ k ∈ s, U k b‖ₑ) ρ := by
    refine (TauCeti.aemeasurable_eLpNorm_sub_of_ae_tendsto (A := fun o : Option ι ↦ o.elim 0 A)
      (ns := some ∘ ns) (fun o ↦ o.casesOn aestronglyMeasurable_const hAm) hae none).congr
      (.of_forall fun b ↦ ?_)
    simp only [Option.elim_none, Pi.zero_apply, Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_zero F p μ] with x hx
    rw [Pi.sub_apply, hx, Pi.zero_apply, sub_zero]
  calc eLpNorm (fun b ↦ ‖∑ k ∈ s, U k b‖ₑ) q ρ
      ≤ eLpNorm (∑ k ∈ s, fun b ↦ ‖U k b‖ₑ) q ρ :=
        eLpNorm_mono_eNorm hUm.aestronglyMeasurable fun b ↦ by
          simpa only [eNorm_eq_self, Finset.sum_apply] using eNorm_sum_le s fun k ↦ U k b
    _ ≤ _ := eLpNorm_sum_le hq

omit [Fact (1 ≤ p)] in
/-- The mixed norm of a family of `Lᵖ` functions vanishing almost everywhere in the parameter is
zero. -/
theorem eLpNorm_eLpNorm_eq_zero_of_ae_eq_zero {u : β → Lp F p μ} (hu : ∀ᵐ b ∂ρ, u b = 0) :
    eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ = 0 := by
  have h0 : (fun b ↦ eLpNorm (u b) r μ) =ᵐ[ρ] 0 := by
    filter_upwards [hu] with b hb
    rw [hb, eLpNorm_congr_ae (Lp.coeFn_zero F p μ), eLpNorm_zero, Pi.zero_apply]
  rw [eLpNorm_congr_ae h0, eLpNorm_zero]

omit [Fact (1 ≤ p)] in
/-- A constant scalar `a` comes out of every mixed norm `L^q_b L^r_x` with `q ≠ 0`:
`‖a • u‖_{L^q L^r} = ‖a‖ ‖u‖_{L^q L^r}`. -/
theorem eLpNorm_eLpNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (a : 𝕜) (u : β → Lp F p μ) (hq : q ≠ 0) :
    eLpNorm (fun b ↦ eLpNorm (a • u b) r μ) q ρ =
      ‖a‖ₑ * eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ := by
  have hsmul (b : β) : eLpNorm (a • u b) r μ = ‖a‖ₑ * eLpNorm (u b) r μ := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul]
  simp_rw [hsmul]
  exact eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq)

/-! ### Bounded operators -/

/-- **Bounded operators in mixed norms.** A continuous map `T` from `Lᵖ(μ)` to `Lᵖ'(ν)` with
`‖T f‖_{L^s(ν)} ≤ K ‖f‖_{L^r(μ)}` costs at most the factor `K` in every mixed norm: for an almost
everywhere strongly measurable `u : β → Lᵖ(μ)`, `‖T ∘ u‖_{L^q_b L^s_y} ≤ K ‖u‖_{L^q_b L^r_x}`. -/
theorem eLpNorm_eLpNorm_apply_le {Y G : Type*} {mY : MeasurableSpace Y} {ν : Measure Y}
    [NormedAddCommGroup G] {p' : ℝ≥0∞} [Fact (1 ≤ p')] {T : Lp F p μ → Lp G p' ν}
    (hTc : Continuous T) {K s : ℝ≥0∞} (hT : ∀ f, eLpNorm (T f) s ν ≤ K * eLpNorm f r μ)
    {u : β → Lp F p μ} (hu : AEStronglyMeasurable u ρ) :
    eLpNorm (fun b ↦ eLpNorm (T (u b)) s ν) q ρ ≤
      K * eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ := by
  have hTu := ((hTc.comp_aestronglyMeasurable hu).aemeasurable_eLpNorm_Lp .rfl
    s).aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq
  · simp [eLpNorm_exponent_zero hTu]
  calc _ ≤ eLpNorm (fun b ↦ K * eLpNorm (u b) r μ) q ρ :=
        eLpNorm_mono_eNorm hTu fun b ↦ by simpa only [eNorm_eq_self] using hT (u b)
    _ = _ := eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq)

omit [Fact (1 ≤ p)] in
/-- **Cut-off families in mixed norms.** For a map `T` from `Lᵖ(μ)` to `Lᵖ'(ν)` with `T 0 = 0`,
such as a linear map, and a null measurable set `s`, the mixed norm `L^q_b L^r_y` of `T` applied
to `u : β → Lᵖ(μ)` cut off to `s` and extended by zero is the mixed norm of `T ∘ u` over `s`. -/
theorem eLpNorm_eLpNorm_apply_indicator {Y G : Type*} {mY : MeasurableSpace Y} {ν : Measure Y}
    [NormedAddCommGroup G] {p' : ℝ≥0∞} {T : Lp F p μ → Lp G p' ν} (hT : T 0 = 0) {s : Set β}
    (hs : NullMeasurableSet s ρ) (u : β → Lp F p μ) :
    eLpNorm (fun b ↦ eLpNorm (T (s.indicator u b)) r ν) q ρ =
      eLpNorm (fun b ↦ eLpNorm (T (u b)) r ν) q (ρ.restrict s) := by
  have hind : (fun b ↦ eLpNorm (T (s.indicator u b)) r ν) =
      s.indicator fun b ↦ eLpNorm (T (u b)) r ν := by
    funext b
    by_cases hb : b ∈ s
    · simp [hb]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, hT,
        eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
  rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict hs]

/-! ### Values at points of continuity -/

/-- **Values at points of continuity are bounded by the `L^∞` mixed norm.** If `u : β → Lᵖ(μ)` is
continuous at a point `b₀` of the support of `ρ`, then for every exponent `r` and every measure
`ν ≪ μ`, `‖u b₀‖_{L^r(ν)} ≤ ‖u‖_{L^∞_b L^r_x}`, the mixed norm taken over `ρ`. For instance, the
datum of an evolution that is continuous in `Lᵖ` at the initial time is bounded in every `L^r` by
the `L^∞_t L^r_x` norm of the evolution. -/
theorem eLpNorm_le_eLpNorm_top_eLpNorm_of_continuousAt [TopologicalSpace β] {ν : Measure X}
    (hν : ν ≪ μ) {u : β → Lp F p μ} {b₀ : β} (hu : ContinuousAt u b₀) (hb₀ : b₀ ∈ ρ.support) :
    eLpNorm (u b₀) r ν ≤ eLpNorm (fun b ↦ eLpNorm (u b) r ν) ∞ ρ := by
  refine le_trans ?_ eLpNormEssSup_le_eLpNorm_top
  simp only [eLpNormEssSup, eNorm_eq_self]
  exact TauCeti.le_essSup_of_lowerSemicontinuousAt
    (((TauCeti.lowerSemicontinuous_eLpNorm_Lp hν r).lowerSemicontinuousAt (u b₀)).comp hu) hb₀

/-! ### Representatives of Bochner-space elements -/

omit [Fact (1 ≤ p)] in
/-- The mixed norm `‖b ↦ ‖u b‖_{L^r(μ)}‖_{L^q(ρ)}` of a family `u` of `Lᵖ` functions representing
an element `Φ` of the Bochner space `L^q(ρ; L^r(μ))`, `Φ(b) = u(b)` almost everywhere for almost
every `b`, is the norm of `Φ`. -/
theorem eLpNorm_eLpNorm_eq_eNorm_of_ae_eq [Fact (1 ≤ r)] {Φ : Lp (Lp F r μ) q ρ}
    {u : β → Lp F p μ} (hΦu : ∀ᵐ b ∂ρ, (Φ b : X → F) =ᵐ[μ] u b) :
    eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ = ‖Φ‖ₑ := by
  rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable Φ)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hΦu] with b hb
  rw [Lp.eNorm_def, eLpNorm_congr_ae hb]

end Elementary

/-! ### Reflection of the parameter -/

/-- Reflecting the parameter, `b ↦ -b`, preserves mixed norms when the measure `ρ` is invariant
under negation, as Lebesgue measure on the time line is. -/
theorem AEStronglyMeasurable.eLpNorm_eLpNorm_comp_neg [InvolutiveNeg β] [MeasurableNeg β]
    [ρ.IsNegInvariant] {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : β → Lp F p μ} (hΦ : AEStronglyMeasurable Φ ρ) {q r : ℝ≥0∞} :
    eLpNorm (fun b ↦ eLpNorm (Φ (-b)) r μ) q ρ = eLpNorm (fun b ↦ eLpNorm (Φ b) r μ) q ρ :=
  eLpNorm_comp_measurePreserving (g := fun b ↦ eLpNorm (Φ b) r μ)
    (hΦ.aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable (Measure.measurePreserving_neg ρ)

end MeasureTheory
