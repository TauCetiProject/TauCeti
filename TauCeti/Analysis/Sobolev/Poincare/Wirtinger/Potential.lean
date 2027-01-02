/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Poincare.Potential
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.RieszPotential.Logarithmic

/-!
# Pointwise bounds for the deviation of a Sobolev function from its mean

Let `Ω` be a bounded convex open subset of a real inner product space of finite dimension `n`, let
`μ` be an additive Haar measure with `ω = μ(B(0, 1))`, and let `S ⊆ Ω` have positive measure. This
file bounds the deviation of `u ∈ W^{1,p}(Ω)` from its mean over `S` at almost every point `x`
of `Ω`, by the Riesz potential of order one of the norm of the weak gradient,

`|u x - ⨍_S u| ≤ (diam Ω)ⁿ / (n μ(S)) ∫_Ω ‖∇u y‖ ‖x - y‖ ^ (1 - n) dμ(y)`,

written with `TauCeti.rieszPotential`. For `C¹` functions this is
`TauCeti.enorm_sub_setAverage_le_of_convex`. It passes to `W^{1,p}(Ω)` by the Meyers–Serrin
theorem, because the potential is bounded from `L¹(Ω)` to `L¹(Ω)`.

In the borderline case `p = n`, the gradient norm in `Lⁿ` does not bound the supremum of `u` when
`n ≥ 2`. The logarithmic bound for the potential shows that it does so up to a power of a
logarithm: for `n < r ≤ ∞`, with `K = TauCeti.rieszDiamConst μ 1 r ∞`, and for `0 < ε ≤ diam Ω`,

`|u x - ⨍_S u| ≤ (diam Ω)ⁿ / (n μ(S)) (K ε ^ (1 - n/r) ‖∇u‖_{Lʳ(Ω)}
    + (n ω log (diam Ω / ε)) ^ (1 - 1/n) ‖∇u‖_{Lⁿ(Ω)})`.

This is an inequality of Brezis–Gallouet type. The formal statement allows every `ε > 0`. For
`ε > diam Ω > 0` the logarithm is negative, the coefficient of `‖∇u‖_{Lⁿ(Ω)}` is only the
`ENNReal.ofReal` of a real power of a negative number, and the first term alone is a bound. If
`diam Ω = 0`, then `n = 0` and both sides vanish. For finite element functions on a mesh of size
`h > 0`, an inverse estimate bounds the first term with `ε = h` by the norm in `Lⁿ`, which gives the
discrete Sobolev inequality.

## Main declarations

* `TauCeti.W1p.ae_enorm_value_sub_setAverage_le_of_convex`: the bound by the potential.
* `TauCeti.W1p.ae_enorm_value_sub_setAverage_le_log_of_convex`: the logarithmic bound.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.16.
* H. Brezis and T. Gallouet, *Nonlinear Schrödinger evolution equations*, Nonlinear Anal. 4
  (1980), 677–681.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set E}

/-- The potential bound for the elements of `W^{1,p}(Ω)` with a representative that is `C¹` on
`Ω`. -/
private theorem W1p.ae_enorm_value_sub_setAverage_le_of_contDiffOn
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (hS : S ⊆ (Omega : Set E)) (hS0 : mu S ≠ 0) (w : W1p mu Omega p) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f Omega) (hwf : W1p.value w =ᵐ[mu.restrict Omega] f) :
    ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value w x - ⨍ y in S, W1p.value w y ∂mu‖ₑ ≤
      ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S *
        rieszPotential (mu.restrict Omega) 1 (W1p.gradient w) x := by
  have havg : ⨍ y in S, W1p.value w y ∂mu = ⨍ y in S, f y ∂mu :=
    average_congr (hwf.filter_mono (ae_mono (Measure.restrict_mono hS le_rfl)))
  filter_upwards [hwf, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxO
  rw [hx, havg]
  refine (enorm_sub_setAverage_le_of_convex Omega.isOpen hconv hb hf hxO hS hS0).trans_eq ?_
  rw [rieszPotential_def]
  congr 1
  refine lintegral_congr_ae ((W1p.gradient_ae_eq_of_contDiffOn w hf hwf).mono fun y hy => ?_)
  simp only [hy, ← ofReal_norm (∇ f y), norm_gradient_eq_norm_fderiv, ofReal_norm, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- If `w` satisfies the potential bound with constant `c`, then the excess of `u` in the same bound
is controlled pointwise by the difference `w - u`. -/
private theorem W1p.ae_enorm_value_sub_setAverage_tsub_le {c : ℝ≥0∞} (hS : S ⊆ (Omega : Set E))
    {u w : W1p mu Omega 1}
    (hw : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value w x - ⨍ y in S, W1p.value w y ∂mu‖ₑ ≤
      c * rieszPotential (mu.restrict Omega) 1 (W1p.gradient w) x) :
    ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value u x - ⨍ y in S, W1p.value u y ∂mu‖ₑ -
        c * rieszPotential (mu.restrict Omega) 1 (W1p.gradient u) x ≤
      ‖W1p.value (w - u) x‖ₑ + ‖⨍ y in S, W1p.value (w - u) y ∂mu‖ₑ +
        c * rieszPotential (mu.restrict Omega) 1 (W1p.gradient (w - u)) x := by
  have hint (v : W1p mu Omega 1) : IntegrableOn (W1p.value v) S mu :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.1 (Lp.memLp (W1p.value v))) hS
  have hsub := W1p.value_sub_ae w u
  have havg : ⨍ y in S, W1p.value w y ∂mu - ⨍ y in S, W1p.value u y ∂mu =
      ⨍ y in S, W1p.value (w - u) y ∂mu := by
    rw [average_congr (hsub.filter_mono (ae_mono (Measure.restrict_mono hS le_rfl)))]
    exact (setAverage_sub (hint w) (hint u)).symm
  filter_upwards [hsub, hw] with x hx hwx
  have hP : rieszPotential (mu.restrict Omega) 1 (W1p.gradient w) x ≤
      rieszPotential (mu.restrict Omega) 1 (W1p.gradient u) x +
        rieszPotential (mu.restrict Omega) 1 (W1p.gradient (w - u)) x := by
    refine (rieszPotential_mono_ae ((W1p.gradient_sub_ae w u).mono fun y hy => ?_)).trans
      (rieszPotential_add_le (Lp.aestronglyMeasurable (W1p.gradient u)).eNorm x)
    rw [Pi.add_apply, hy, Pi.sub_apply, add_sub_cancel]
  rw [tsub_le_iff_right]
  calc
    _ = ‖-W1p.value (w - u) x + ⨍ y in S, W1p.value (w - u) y ∂mu +
          (W1p.value w x - ⨍ y in S, W1p.value w y ∂mu)‖ₑ := by
        rw [← havg, hx, Pi.sub_apply]
        congr 1
        ring
    _ ≤ ‖W1p.value (w - u) x‖ₑ + ‖⨍ y in S, W1p.value (w - u) y ∂mu‖ₑ + _ := by
        refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans_eq ?_)
          (hwx.trans (mul_le_mul_right hP c)))
        rw [eNorm_neg]
    _ = _ := by ring

/-- The integral of the excess of `u ∈ W^{1,1}(Ω)` in the potential bound is at most a multiple of
the distance of `u` to the functions that satisfy the bound. -/
private theorem W1p.exists_setLIntegral_enorm_value_sub_setAverage_tsub_le
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hb : Bornology.IsBounded (Omega : Set E))
    (hS : S ⊆ (Omega : Set E)) (hS0 : mu S ≠ 0) (u : W1p mu Omega 1) :
    ∃ T : ℝ≥0∞, T ≠ ∞ ∧ ∀ w : W1p mu Omega 1,
      (∀ᵐ x ∂mu.restrict Omega, ‖W1p.value w x - ⨍ y in S, W1p.value w y ∂mu‖ₑ ≤
        c * rieszPotential (mu.restrict Omega) 1 (W1p.gradient w) x) →
      ∫⁻ x in Omega, (‖W1p.value u x - ⨍ y in S, W1p.value u y ∂mu‖ₑ -
        c * rieszPotential (mu.restrict Omega) 1 (W1p.gradient u) x) ∂mu ≤ T * ‖w - u‖ₑ := by
  have hOfin : mu Omega ≠ ∞ := hb.measure_lt_top.ne
  have hSfin : mu S ≠ ∞ := measure_ne_top_of_subset hS hOfin
  refine ⟨1 + (mu S)⁻¹ * mu Omega + c * ENNReal.ofReal
    ((finrank ℝ E : ℝ) * mu.real (ball 0 1) / 1 * diam (Omega : Set E) ^ (1 : ℝ)),
    by finiteness, fun w hw => ?_⟩
  have hval : ∫⁻ x in Omega, ‖W1p.value (w - u) x‖ₑ ∂mu ≤ ‖w - u‖ₑ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), ← Lp.eNorm_def]
    exact W1p.enorm_value_le _
  have hpot : ∫⁻ x in Omega, rieszPotential (mu.restrict Omega) 1 (W1p.gradient (w - u)) x ∂mu ≤
      ENNReal.ofReal ((finrank ℝ E : ℝ) * mu.real (ball 0 1) / 1 * diam (Omega : Set E) ^ (1 : ℝ)) *
        ‖w - u‖ₑ := by
    refine lintegral_eNorm_le_eLpNorm_one.trans ((eLpNorm_rieszPotential_restrict_le hb one_pos
      le_rfl (W1p.gradient (w - u))).trans ?_)
    rw [← Lp.eNorm_def]
    gcongr
    exact W1p.enorm_gradient_le _
  have hmean : ‖⨍ y in S, W1p.value (w - u) y ∂mu‖ₑ ≤ (mu S)⁻¹ * ‖w - u‖ₑ := by
    rw [← ENNReal.mul_le_iff_le_inv hS0 hSfin]
    exact (measure_mul_enorm_setAverage_le _ _ _).trans ((lintegral_mono_set hS).trans hval)
  refine (lintegral_mono_ae (W1p.ae_enorm_value_sub_setAverage_tsub_le hS hw)).trans ?_
  have hm := (Lp.aestronglyMeasurable (W1p.value (w - u))).eNorm
  rw [lintegral_add_left' (hm.add_const _),
    lintegral_add_right _ measurable_const, setLIntegral_const, lintegral_const_mul' _ _ hc]
  refine (add_le_add (add_le_add hval (mul_le_mul_left hmean _)) (mul_le_mul_right hpot c)).trans_eq
    ?_
  ring

/-- **Gilbarg–Trudinger, Lemma 7.16, for Sobolev functions.** Let `Ω` be a bounded convex open set
in a real inner product space of finite dimension `n`, and let `S ⊆ Ω` have positive measure. For
every `u ∈ W^{1,p}(Ω)`, the deviation of `u` from its mean over `S` is bounded almost everywhere on
`Ω` by `(diam Ω) ^ n / (n μ(S))` times the Riesz potential of order one of the norm of the weak
gradient. -/
theorem W1p.ae_enorm_value_sub_setAverage_le_of_convex (hconv : Convex ℝ (Omega : Set E))
    (hb : Bornology.IsBounded (Omega : Set E)) (hS : S ⊆ (Omega : Set E)) (hS0 : mu S ≠ 0)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value u x - ⨍ y in S, W1p.value u y ∂mu‖ₑ ≤
      ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S *
        rieszPotential (mu.restrict Omega) 1 (W1p.gradient u) x := by
  have hOfin : mu Omega ≠ ∞ := hb.measure_lt_top.ne
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hOfin
  -- It suffices to treat `p = 1`.
  wlog hp : p = 1 generalizing p
  · simpa only [W1p.coeFn_value_ofExponentLE, W1p.coeFn_gradient_ofExponentLE] using
      this (W1p.ofExponentLE (Fact.out : 1 ≤ p) u) rfl
  subst hp
  obtain ⟨T, hT, hTw⟩ := W1p.exists_setLIntegral_enorm_value_sub_setAverage_tsub_le
    (ENNReal.div_ne_top (ENNReal.ofReal_ne_top (r := diam (Omega : Set E) ^ finrank ℝ E /
      finrank ℝ E)) hS0) hb hS hS0 u
  -- By Meyers–Serrin the integral of the excess vanishes.
  obtain ⟨v, f, hf, hvf, hv⟩ : ∃ (v : ℕ → W1p mu Omega 1) (f : ℕ → E → ℝ),
      (∀ j, ContDiffOn ℝ 1 (f j) Omega) ∧ (∀ j, W1p.value (v j) =ᵐ[mu.restrict Omega] f j) ∧
        Tendsto v atTop (𝓝 u) := by
    -- `Wkp mu Omega 1 1` is the first Sobolev stage, which is `W1p mu Omega 1` by definition but
    -- not reducibly, because `sobolevStage` is a recursive definition. The type ascription makes
    -- `u` an element of the order-one space, to which the Meyers–Serrin theorem applies.
    obtain ⟨v, f, hf, hvf, hv⟩ := Wkp.exists_contDiffOn_approximation ENNReal.one_ne_top 1
      (show Wkp mu Omega 1 1 from u)
    exact ⟨v, f, fun j => (hf j).of_le (by simp),
      fun j => by simpa only [Wkp.value_one] using hvf j, hv⟩
  have hlim : Tendsto (fun j => T * ‖v j - u‖ₑ) atTop (𝓝 0) := by
    have h : Tendsto (fun j => ‖v j - u‖ₑ) atTop (𝓝 0) := by
      simpa only [eDist_eq_eNorm_sub] using tendsto_iff_edist_tendsto_0.1 hv
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hT)
  have hzero := le_antisymm (ge_of_tendsto' hlim fun j => hTw (v j)
    (W1p.ae_enorm_value_sub_setAverage_le_of_contDiffOn hconv hb hS hS0 _ (hf j) (hvf j))) bot_le
  have hPm := aemeasurable_rieszPotential (α := 1)
    (Lp.aestronglyMeasurable (W1p.gradient u)).eNorm
  rw [lintegral_eq_zero_iff' (by
    have := (Lp.aestronglyMeasurable (W1p.value u)).aemeasurable
    fun_prop)] at hzero
  exact hzero.mono fun x hx => tsub_eq_zero_iff_le.1 hx

/-- **The borderline Sobolev bound with a logarithm.** Let `Ω` be a bounded convex open set in a
real inner product space of finite dimension `n`, let `ω = μ(B(0, 1))`, let `S ⊆ Ω` have positive
measure, and let `n < r ≤ ∞` and `K = TauCeti.rieszDiamConst μ 1 r ∞`. For `0 < ε ≤ diam Ω`, every
`u ∈ W^{1,p}(Ω)` satisfies almost everywhere on `Ω`

`|u - ⨍_S u| ≤ (diam Ω)ⁿ / (n μ(S)) (K ε ^ (1 - n/r) ‖∇u‖_{Lʳ(Ω)}
    + (n ω log (diam Ω / ε)) ^ (1 - 1/n) ‖∇u‖_{Lⁿ(Ω)})`.

The statement also holds for `ε > diam Ω > 0`, where the logarithm is negative and the coefficient
of `‖∇u‖_{Lⁿ(Ω)}` is only the `ENNReal.ofReal` of a real power of a negative number; there the first
term alone is a bound. If `diam Ω = 0`, then `n = 0` and both sides vanish. -/
theorem W1p.ae_enorm_value_sub_setAverage_le_log_of_convex (hconv : Convex ℝ (Omega : Set E))
    (hb : Bornology.IsBounded (Omega : Set E)) (hS : S ⊆ (Omega : Set E)) (hS0 : mu S ≠ 0)
    {r : ℝ≥0∞} (hr : (finrank ℝ E : ℝ≥0∞) < r) {ε : ℝ} (hε : 0 < ε) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value u x - ⨍ y in S, W1p.value u y ∂mu‖ₑ ≤
      ENNReal.ofReal (diam (Omega : Set E) ^ finrank ℝ E / finrank ℝ E) / mu S *
        (ENNReal.ofReal (rieszDiamConst mu 1 r ∞ * ε ^ (1 - finrank ℝ E * r.toReal⁻¹)) *
            eLpNorm (W1p.gradient u) r (mu.restrict Omega) +
          ENNReal.ofReal ((finrank ℝ E * mu.real (ball 0 1) *
              Real.log (diam (Omega : Set E) / ε)) ^ (1 - (finrank ℝ E : ℝ)⁻¹)) *
            eLpNorm (W1p.gradient u) (finrank ℝ E) (mu.restrict Omega)) := by
  filter_upwards [W1p.ae_enorm_value_sub_setAverage_le_of_convex hconv hb hS hS0 u,
    ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxO
  refine hx.trans ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton]
  have hn : 1 ≤ finrank ℝ E := finrank_pos
  have hnr : (finrank ℝ E : ℝ) * r.toReal⁻¹ < 1 := by
    simpa [div_eq_mul_inv] using sub_pos.1 (ENNReal.one_sub_toReal_div_toReal_pos hr)
  have hn0 : (finrank ℝ E : ℝ) ≠ 0 := by positivity
  have hn' : (1 : ℝ≥0∞) ≤ finrank ℝ E := by exact_mod_cast hn
  gcongr
  simpa using rieszPotential_restrict_le_add_log_of_subset_closedBall (μ := mu)
    (p := (finrank ℝ E : ℝ≥0∞)) hε
    (fun y hy => mem_closedBall.2 (dist_le_diam_of_mem hb hy hxO)) hn'
    (by rw [ENNReal.toReal_natCast, mul_inv_cancel₀ hn0])
    (hn'.trans hr.le) hnr (W1p.gradient u)

end TauCeti
