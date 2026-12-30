/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.RandomMeasure.Determination

/-!
# The ancestral pair laws of the stable height process

Fix `1 < α < 2`. The *ancestral exponent* `TauCeti.ancestralExponent α u v` is
`(u ^ α - v ^ α) / (u - v)`, extended by `α u ^ (α - 1)` on the diagonal. It is the Laplace
exponent of a bivariate subordinator `(U¹, U²)` whose marginals both have exponent `λ ^ (α - 1)`
(`TauCeti.ancestralExponent_zero_right`, `TauCeti.ancestralExponent_zero_left`) and whose sum
`U¹ + U²` has exponent `α λ ^ (α - 1)`, the derivative of `ψ(λ) = λ ^ α`.

For `a ≥ 0`, the *ancestral pair law* `M_a` is the law of the pair of random measures
`(1_{[0,a]} dU¹, 1_{[0,a]} dU²)` on heights. The predicate `TauCeti.IsAncestralPairLaw α a M` says
that `M`, a measure on pairs of measures on `ℝ`, is carried by pairs of finite measures and has
the Laplace functional
`∫ exp (-⟨μ, f⟩ - ⟨ν, g⟩) M(dμ dν) = exp (-∫_0^a ancestralExponent α (f r) (g r) dr)`
for bounded measurable `f, g ≥ 0`. In Duquesne and Le Gall's theory of the height process of a
stable process without negative jumps, the first marginal of `M_a` gives the occupation law of the
exploration process under the excursion measure (their Proposition 1.2.5), and `M_a` is the law of
the pair formed by the exploration process and its dual at a time chosen according to the local
time at level `a` of the height process (their §3.1).

The main results are:

* `TauCeti.ancestralExponent_eq_integral`:
  `ancestralExponent α u v = ∫_0^1 α (w u + (1 - w) v) ^ (α - 1) dw`;
* `TauCeti.isAncestralPairLaw_ancestralPairLaw`: **existence**. The measure
  `TauCeti.ancestralPairLaw α a` is an ancestral pair law. It is built from a Poisson random
  measure with points `(s, w, ℓ)` and intensity `1_{(0,a]}(s) ds 1_{(0,1]}(w) dw ℓ π(dℓ)`, where
  `π(dℓ) = ℓ ^ (-1 - α) / Γ(-α) dℓ` is the Lévy measure of the spectrally positive stable process
  with `ψ(λ) = λ ^ α`: each point gives an atom of mass `w ℓ` at height `s` to the first measure,
  and the complementary mass `(1 - w) ℓ` to the second. The jump `ℓ` is split uniformly, which is
  Duquesne and Le Gall's intensity `ds π(dℓ) 1_{[0,ℓ]}(x) dx` in the coordinates `x = w ℓ`;
* `TauCeti.IsAncestralPairLaw.unique`, `TauCeti.isAncestralPairLaw_iff`: **uniqueness**. The
  Laplace functional determines the law, so `M` is an ancestral pair law exactly when
  `M = ancestralPairLaw α a`.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, Proposition 1.2.5, p. 30, and §3.1, p. 75.
* T. Duquesne and J.-F. Le Gall, *Probabilistic and fractal aspects of Lévy trees*, Probab.
  Theory Related Fields 131 (2005), §3.3, p. 17.
-/

public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {α a u v : ℝ}

/-! ### The ancestral exponent -/

/-- The **ancestral exponent** `(u ^ α - v ^ α) / (u - v)`, extended by `α u ^ (α - 1)` on the
diagonal `u = v`. For `1 < α < 2` it is the Laplace exponent of the bivariate subordinator whose
increments are the ancestral pair laws (`TauCeti.IsAncestralPairLaw`). -/
def ancestralExponent (α u v : ℝ) : ℝ :=
  if u = v then α * u ^ (α - 1) else (u ^ α - v ^ α) / (u - v)

@[simp]
theorem ancestralExponent_self (α u : ℝ) : ancestralExponent α u u = α * u ^ (α - 1) := by
  simp [ancestralExponent]

theorem ancestralExponent_of_ne (h : u ≠ v) :
    ancestralExponent α u v = (u ^ α - v ^ α) / (u - v) := by
  simp [ancestralExponent, h]

theorem ancestralExponent_comm (α u v : ℝ) : ancestralExponent α u v = ancestralExponent α v u := by
  rcases eq_or_ne u v with rfl | h
  · rfl
  · rw [ancestralExponent_of_ne h, ancestralExponent_of_ne h.symm, ← neg_sub (v ^ α) (u ^ α),
      ← neg_sub v u, neg_div_neg_eq]

/-- The first marginal of the ancestral exponent is the Laplace exponent `u ^ (α - 1)` of the
ladder height subordinator. -/
theorem ancestralExponent_zero_right (hα : α ≠ 0) (u : ℝ) :
    ancestralExponent α u 0 = u ^ (α - 1) := by
  rcases eq_or_ne u 0 with rfl | hu
  · rcases eq_or_ne α 1 with rfl | hα1
    · simp
    · simp [zero_rpow (sub_ne_zero.2 hα1)]
  · rw [ancestralExponent_of_ne hu, zero_rpow hα, sub_zero, sub_zero, rpow_sub_one hu]

/-- The second marginal of the ancestral exponent is the Laplace exponent `v ^ (α - 1)` of the
ladder height subordinator. -/
theorem ancestralExponent_zero_left (hα : α ≠ 0) (v : ℝ) :
    ancestralExponent α 0 v = v ^ (α - 1) := by
  rw [ancestralExponent_comm, ancestralExponent_zero_right hα v]

/-- **The ancestral exponent as an average**: it is the mean of the derivative `α x ^ (α - 1)` of
`x ^ α` over the segment from `v` to `u`. -/
theorem ancestralExponent_eq_integral (hα : 0 ≤ α) (u v : ℝ) :
    ancestralExponent α u v = ∫ w in (0 : ℝ)..1, α * (w * u + (1 - w) * v) ^ (α - 1) := by
  rcases hα.eq_or_lt with rfl | hα
  · simp [ancestralExponent]
  rcases eq_or_ne u v with rfl | h
  · simp_rw [show ∀ w : ℝ, w * u + (1 - w) * u = u from fun w ↦ by ring]
    simp
  have hline : ∀ w : ℝ, w * u + (1 - w) * v = (u - v) * w + v := fun w ↦ by ring
  simp_rw [hline]
  rw [intervalIntegral.integral_comp_mul_add (fun x ↦ α * x ^ (α - 1)) (sub_ne_zero.2 h),
    mul_zero, zero_add, mul_one, sub_add_cancel, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, ancestralExponent_of_ne h, smul_eq_mul]
  field_simp

theorem ancestralExponent_nonneg (hα : 0 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ ancestralExponent α u v := by
  rw [ancestralExponent_eq_integral hα]
  refine intervalIntegral.integral_nonneg zero_le_one fun w hw ↦ ?_
  have : 0 ≤ w * u + (1 - w) * v := by nlinarith [hw.1, hw.2]
  exact mul_nonneg hα (rpow_nonneg this _)

@[fun_prop]
theorem measurable_ancestralExponent :
    Measurable fun p : ℝ × ℝ ↦ ancestralExponent α p.1 p.2 :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) (by fun_prop) (by fun_prop)

/-- On `[0, M]²`, the ancestral exponent is at most the value `α M ^ (α - 1)` of its integrand at
the top. -/
private theorem ancestralExponent_le (hα : 1 ≤ α) {M : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huM : u ≤ M)
    (hvM : v ≤ M) : ancestralExponent α u v ≤ α * M ^ (α - 1) := by
  rw [ancestralExponent_eq_integral (by linarith)]
  have hc : Continuous fun w : ℝ ↦ α * (w * u + (1 - w) * v) ^ (α - 1) :=
    continuous_const.mul ((continuous_rpow_const (by linarith)).comp (by fun_prop))
  calc ∫ w in (0 : ℝ)..1, α * (w * u + (1 - w) * v) ^ (α - 1)
      ≤ ∫ _ in (0 : ℝ)..1, α * M ^ (α - 1) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
          intervalIntegrable_const fun w hw ↦ ?_
        have h0 : 0 ≤ w * u + (1 - w) * v := by nlinarith [hw.1, hw.2]
        have h1 : w * u + (1 - w) * v ≤ M := by nlinarith [hw.1, hw.2]
        gcongr
    _ = α * M ^ (α - 1) := by simp

/-! ### Ancestral pair laws -/

/-- `M` is an **ancestral pair law** at height `a`: the law of the pair of random measures
`(1_{[0,a]} dU¹, 1_{[0,a]} dU²)` on heights, for the bivariate subordinator `(U¹, U²)` with Laplace
exponent `TauCeti.ancestralExponent α`. It is carried by pairs of finite measures, and for bounded
measurable `f, g ≥ 0`,
`∫ exp (-⟨μ, f⟩ - ⟨ν, g⟩) M(dμ dν) = exp (-∫_0^a ancestralExponent α (f r) (g r) dr)`.

Finiteness pins the law down: without it, at `a = 0` the point mass at `(∞ • volume, 0)` would
qualify, since every Bochner integral against `∞ • volume` is `0`. -/
def IsAncestralPairLaw (α a : ℝ) (M : Measure (Measure ℝ × Measure ℝ)) : Prop :=
  (∀ᵐ p ∂M, p.1 univ < ∞ ∧ p.2 univ < ∞) ∧
  ∀ f g : ℝ → ℝ, Measurable f → Measurable g → (∀ r, 0 ≤ f r) → (∀ r, 0 ≤ g r) →
    BddAbove (range f) → BddAbove (range g) →
    ∫⁻ p, ENNReal.ofReal (exp (-(∫ r, f r ∂p.1 + ∫ r, g r ∂p.2))) ∂M =
      ENNReal.ofReal (exp (-∫ r in (0 : ℝ)..a, ancestralExponent α (f r) (g r)))

/-- For a pair of finite measures, the Laplace integrand in `ℝ≥0∞`, with `exp (-∞) = 0`, is the
real one. -/
private theorem coe_expNeg_lintegral_add {p : Measure ℝ × Measure ℝ}
    (hp : p.1 univ < ∞ ∧ p.2 univ < ∞) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r) (hfb : BddAbove (range f))
    (hgb : BddAbove (range g)) :
    (ENNReal.expNeg (∫⁻ r, ENNReal.ofReal (f r) ∂p.1 + ∫⁻ r, ENNReal.ofReal (g r) ∂p.2) : ℝ≥0∞) =
      ENNReal.ofReal (exp (-(∫ r, f r ∂p.1 + ∫ r, g r ∂p.2))) := by
  have hfin {μ : Measure ℝ} (hμ : μ univ < ∞) {h : ℝ → ℝ} (hb : BddAbove (range h)) :
      ∫⁻ r, ENNReal.ofReal (h r) ∂μ ≠ ∞ := by
    obtain ⟨C, hC⟩ := hb
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal C ∂μ) ?_
      (lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal (hC (mem_range_self r)))
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ.ne
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable,
    ← ENNReal.coe_expNeg_ofReal (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin hp.1 hfb),
    ENNReal.ofReal_toReal (hfin hp.2 hgb)]

/-- The Laplace functional of an ancestral pair law in `ℝ≥0∞`, with `exp (-∞) = 0`. -/
theorem IsAncestralPairLaw.lintegral_expNeg {M : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r) (hfb : BddAbove (range f))
    (hgb : BddAbove (range g)) :
    ∫⁻ p, (ENNReal.expNeg (∫⁻ r, ENNReal.ofReal (f r) ∂p.1 +
        ∫⁻ r, ENNReal.ofReal (g r) ∂p.2) : ℝ≥0∞) ∂M =
      ENNReal.ofReal (exp (-∫ r in (0 : ℝ)..a, ancestralExponent α (f r) (g r))) := by
  rw [← hM.2 f g hf hg hf0 hg0 hfb hgb]
  exact lintegral_congr_ae (hM.1.mono fun p hp ↦
    coe_expNeg_lintegral_add hp hf hg hf0 hg0 hfb hgb)

/-! ### Existence -/

/-- The measure `ℓ π(dℓ) = ℓ ^ (-α) / Γ(-α) dℓ` on `(0, ∞)`, for the Lévy measure `π` of the
spectrally positive stable process with Laplace exponent `λ ^ α`. -/
private def jumpMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun ℓ ↦ ENNReal.ofReal (ℓ ^ (-α) / Gamma (-α))

private instance (α : ℝ) : SigmaFinite (jumpMeasure α) := by
  unfold jumpMeasure
  infer_instance

/-- The intensity `1_{(0,a]}(s) ds 1_{(0,1]}(w) dw ℓ π(dℓ)` of the points `(s, w, ℓ)`. -/
private def pairIntensity (α a : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ioc 0 a)).prod ((volume.restrict (Ioc 0 1)).prod (jumpMeasure α))

private instance (α a : ℝ) : SigmaFinite (pairIntensity α a) := by
  unfold pairIntensity
  infer_instance

/-- The measure on heights giving each point `p = (s, w, ℓ)` of `ξ` an atom of mass `h p` at its
height `s`. -/
private def weightMap (h : ℝ × ℝ × ℝ → ℝ) (ξ : Measure (ℝ × ℝ × ℝ)) : Measure ℝ :=
  (ξ.withDensity fun p ↦ ENNReal.ofReal (h p)).map Prod.fst

private theorem lintegral_weightMap {h : ℝ × ℝ × ℝ → ℝ} (hh : Measurable h)
    (ξ : Measure (ℝ × ℝ × ℝ)) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ r, φ r ∂weightMap h ξ = ∫⁻ p, ENNReal.ofReal (h p) * φ p.1 ∂ξ := by
  rw [weightMap, lintegral_map hφ measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply]

private theorem measurable_weightMap {h : ℝ × ℝ × ℝ → ℝ} (hh : Measurable h) :
    Measurable (weightMap h) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hB' := (measurable_fst : Measurable (Prod.fst : ℝ × ℝ × ℝ → ℝ)) hB
  simp_rw [weightMap, Measure.map_apply measurable_fst hB, withDensity_apply _ hB',
    ← lintegral_indicator hB']
  exact Measure.measurable_lintegral
    ((by fun_prop : Measurable fun p ↦ ENNReal.ofReal (h p)).indicator hB')

/-- The pair of measures on heights carried by the points `(s, w, ℓ)` of `ξ`: the first gets an
atom of mass `w ℓ` at `s`, the second the complementary mass `(1 - w) ℓ`. -/
private def pairMap (ξ : Measure (ℝ × ℝ × ℝ)) : Measure ℝ × Measure ℝ :=
  (weightMap (fun p ↦ p.2.1 * p.2.2) ξ, weightMap (fun p ↦ (1 - p.2.1) * p.2.2) ξ)

private theorem measurable_pairMap : Measurable pairMap :=
  (measurable_weightMap (by fun_prop)).prodMk (measurable_weightMap (by fun_prop))

/-- The **ancestral pair law** at height `a`: the law of the pair of random measures
`(∑ w_i ℓ_i δ_{s_i}, ∑ (1 - w_i) ℓ_i δ_{s_i})` on heights, for the points `(s_i, w_i, ℓ_i)` of a
Poisson random measure with intensity `1_{(0,a]}(s) ds 1_{(0,1]}(w) dw ℓ π(dℓ)`, where
`π(dℓ) = ℓ ^ (-1 - α) / Γ(-α) dℓ` on `(0, ∞)`. For `1 < α < 2` and `a ≥ 0` it is the unique
ancestral pair law (`TauCeti.isAncestralPairLaw_iff`). -/
def ancestralPairLaw (α a : ℝ) : Measure (Measure ℝ × Measure ℝ) :=
  (pairIntensity α a).poissonLaw.map pairMap

/-- The `ℓ`-integral of the Poisson exponent: `∫ (1 - e^{-c ℓ}) ℓ π(dℓ) = α c ^ (α - 1)`. -/
private theorem setLIntegral_Ioi_one_sub_exp (hα : α ∈ Ioo 1 2) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ ℓ in Ioi 0, ENNReal.ofReal (ℓ ^ (-α) / Gamma (-α)) * ENNReal.ofReal (1 - exp (-(c * ℓ))) =
      ENNReal.ofReal (α * c ^ (α - 1)) := by
  -- `Γ(2 - α) = α (α - 1) Γ(-α)`, by the functional equation twice
  have hΓ2 : Gamma (2 - α) = α * (α - 1) * Gamma (-α) := by
    rw [show 2 - α = (-α + 1) + 1 by ring, Gamma_add_one (by linarith [hα.1]),
      Gamma_add_one (by linarith [hα.1])]
    ring
  have hΓ : 0 < Gamma (-α) := by
    have h2 : 0 < Gamma (2 - α) := Gamma_pos_of_pos (by linarith [hα.2])
    rw [hΓ2] at h2
    have : 0 < α * (α - 1) := mul_pos (by linarith [hα.1]) (by linarith [hα.1])
    exact pos_of_mul_pos_right h2 this.le
  have key := integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow (p := 1) (q := α - 1) hc
    (by linarith [hα.1]) (by linarith [hα.2])
  have hint := integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow (p := 1) (q := α - 1) hc
    (by linarith [hα.1]) (by linarith [hα.2])
  simp only [rpow_one, sub_add_cancel, div_one] at key hint
  have hnn : ∀ ℓ ∈ Ioi (0 : ℝ), 0 ≤ ℓ ^ (-α) / Gamma (-α) * (1 - exp (-(c * ℓ))) := by
    intro ℓ hℓ
    have : 0 ≤ c * ℓ := mul_nonneg hc (le_of_lt hℓ)
    have : exp (-(c * ℓ)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have : 0 ≤ ℓ ^ (-α) := rpow_nonneg (le_of_lt hℓ) _
    positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi fun ℓ hℓ ↦
      (ENNReal.ofReal_mul (div_nonneg (rpow_nonneg (le_of_lt hℓ) _) hΓ.le)).symm,
    ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    simp_rw [div_mul_eq_mul_div]
    have hα1 : α - 1 ≠ 0 := by linarith [hα.1]
    rw [integral_div, key, show 1 - (α - 1) = 2 - α by ring, hΓ2]
    field_simp
  · simp_rw [div_mul_eq_mul_div]
    exact hint.div_const _
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnn)

/-- The `w`-integral of the Poisson exponent is the ancestral exponent. -/
private theorem setLIntegral_Ioc_eq_ancestralExponent (hα : 1 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∫⁻ w in Ioc 0 1, ENNReal.ofReal (α * (w * u + (1 - w) * v) ^ (α - 1)) =
      ENNReal.ofReal (ancestralExponent α u v) := by
  have hc : Continuous fun w : ℝ ↦ α * (w * u + (1 - w) * v) ^ (α - 1) :=
    continuous_const.mul ((continuous_rpow_const (by linarith)).comp (by fun_prop))
  rw [ancestralExponent_eq_integral (by linarith),
    intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun w hw ↦ ?_)
  have : 0 ≤ w * u + (1 - w) * v := by nlinarith [hw.1, hw.2]
  dsimp only [Pi.zero_apply]
  positivity

/-- At a fixed height, the `(w, ℓ)`-integral of the Poisson exponent is the ancestral exponent. -/
private theorem lintegral_one_sub_expNeg_prod_jumpMeasure (hα : α ∈ Ioo 1 2) (hu : 0 ≤ u)
    (hv : 0 ≤ v) :
    ∫⁻ q, 1 - (ENNReal.expNeg (ENNReal.ofReal (q.1 * q.2) * ENNReal.ofReal u +
        ENNReal.ofReal ((1 - q.1) * q.2) * ENNReal.ofReal v) : ℝ≥0∞)
        ∂(volume.restrict (Ioc 0 1)).prod (jumpMeasure α) =
      ENNReal.ofReal (ancestralExponent α u v) := by
  rw [lintegral_prod _ (by fun_prop), ← setLIntegral_Ioc_eq_ancestralExponent hα.1.le hu hv]
  refine setLIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
  have hc : 0 ≤ w * u + (1 - w) * v := by nlinarith [hw.1, hw.2]
  rw [← setLIntegral_Ioi_one_sub_exp hα hc, jumpMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ℓ hℓ ↦ ?_
  have hw0 : 0 ≤ w * ℓ := mul_nonneg hw.1.le (le_of_lt hℓ)
  have hw1 : 0 ≤ (1 - w) * ℓ := mul_nonneg (by linarith [hw.2]) (le_of_lt hℓ)
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_add
    (mul_nonneg hw0 hu) (mul_nonneg hw1 hv), ENNReal.coe_expNeg_ofReal
    (add_nonneg (mul_nonneg hw0 hu) (mul_nonneg hw1 hv)), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (exp_pos _).le,
    show w * ℓ * u + (1 - w) * ℓ * v = (w * u + (1 - w) * v) * ℓ by ring]

/-- The Poisson exponent of `pairMap` is the integrated ancestral exponent. -/
private theorem lintegral_one_sub_expNeg_pairIntensity (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ r, 0 ≤ f r)
    (hg0 : ∀ r, 0 ≤ g r) (hfb : BddAbove (range f)) (hgb : BddAbove (range g)) :
    ∫⁻ p, 1 - (ENNReal.expNeg (ENNReal.ofReal (p.2.1 * p.2.2) * ENNReal.ofReal (f p.1) +
        ENNReal.ofReal ((1 - p.2.1) * p.2.2) * ENNReal.ofReal (g p.1)) : ℝ≥0∞)
        ∂pairIntensity α a =
      ENNReal.ofReal (∫ s in (0 : ℝ)..a, ancestralExponent α (f s) (g s)) := by
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have hα0 : 0 ≤ α := by linarith [hα.1]
  rw [pairIntensity, lintegral_prod _ (by fun_prop), setLIntegral_congr_fun measurableSet_Ioc
      fun s _ ↦ lintegral_one_sub_expNeg_prod_jumpMeasure hα (hf0 s) (hg0 s),
    intervalIntegral.integral_of_le ha, ofReal_integral_eq_lintegral_ofReal _
      (ae_of_all _ fun s ↦ ancestralExponent_nonneg hα0 (hf0 s) (hg0 s))]
  refine Measure.integrableOn_of_bounded (M := α * (max Cf Cg) ^ (α - 1))
    measure_Ioc_lt_top.ne ((by fun_prop : Measurable fun s ↦
      ancestralExponent α (f s) (g s)).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ancestralExponent_nonneg hα0 (hf0 s) (hg0 s))]
  exact ancestralExponent_le hα.1.le (hf0 s) (hg0 s)
    ((hCf (mem_range_self s)).trans (le_max_left _ _))
    ((hCg (mem_range_self s)).trans (le_max_right _ _))

/-- The Laplace functional of `ancestralPairLaw`, before restricting to finite measures. -/
private theorem lintegral_expNeg_pairMap (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r)
    (hfb : BddAbove (range f)) (hgb : BddAbove (range g)) :
    ∫⁻ ξ, (ENNReal.expNeg (∫⁻ r, ENNReal.ofReal (f r) ∂(pairMap ξ).1 +
        ∫⁻ r, ENNReal.ofReal (g r) ∂(pairMap ξ).2) : ℝ≥0∞) ∂(pairIntensity α a).poissonLaw =
      ENNReal.ofReal (exp (-∫ s in (0 : ℝ)..a, ancestralExponent α (f s) (g s))) := by
  have hF : Measurable fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (p.2.1 * p.2.2) *
      ENNReal.ofReal (f p.1) := by fun_prop
  simp_rw [pairMap, lintegral_weightMap (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ p.2.1 * p.2.2)
      _ (by fun_prop : Measurable fun r ↦ ENNReal.ofReal (f r)),
    lintegral_weightMap (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ ↦ (1 - p.2.1) * p.2.2)
      _ (by fun_prop : Measurable fun r ↦ ENNReal.ofReal (g r)),
    ← lintegral_add_left hF]
  have hL := (pairIntensity α a).laplaceFunctional_poissonLaw (f := fun p ↦
    ENNReal.ofReal (p.2.1 * p.2.2) * ENNReal.ofReal (f p.1) +
      ENNReal.ofReal ((1 - p.2.1) * p.2.2) * ENNReal.ofReal (g p.1)) (by fun_prop)
  rw [Measure.laplaceFunctional_def] at hL
  simp only [id_eq] at hL
  rw [hL, lintegral_one_sub_expNeg_pairIntensity hα ha hf hg hf0 hg0 hfb hgb,
    ENNReal.coe_expNeg_ofReal (intervalIntegral.integral_nonneg ha fun s _ ↦
      ancestralExponent_nonneg (by linarith [hα.1]) (hf0 s) (hg0 s))]

/-- The pair measures of the Poisson configuration are almost surely finite: their total mass `X`
has `E e^{-t X} = e^{-a α t ^ (α - 1)}`, which tends to `1` as `t ↓ 0`. -/
private theorem ae_lt_top_pairMap (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a) :
    ∀ᵐ ξ ∂(pairIntensity α a).poissonLaw, (pairMap ξ).1 univ < ∞ ∧ (pairMap ξ).2 univ < ∞ := by
  set P := (pairIntensity α a).poissonLaw
  set X : Measure (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun ξ ↦ (pairMap ξ).1 univ + (pairMap ξ).2 univ
  have hS : MeasurableSet {ξ | X ξ < ∞} := measurableSet_lt
    (((Measure.measurable_coe MeasurableSet.univ).comp (measurable_fst.comp measurable_pairMap)).add
      ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_snd.comp measurable_pairMap)))
    measurable_const
  have hb (c : ℝ) : BddAbove (range fun _ : ℝ ↦ c) := ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  -- `P {X < ∞}` is at least `E e^{-t X} = e^{-a α t ^ (α - 1)}` for every `t > 0`
  have hle (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (exp (-(a * (α * t ^ (α - 1))))) ≤ P {ξ | X ξ < ∞} := by
    have h := lintegral_expNeg_pairMap hα ha (f := fun _ ↦ t) (g := fun _ ↦ t) measurable_const
      measurable_const (fun _ ↦ ht.le) (fun _ ↦ ht.le) (hb t) (hb t)
    simp only [lintegral_const, ancestralExponent_self, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, ← mul_add] at h
    rw [← h, ← lintegral_indicator_one hS]
    refine lintegral_mono fun ξ ↦ ?_
    by_cases hξ : X ξ < ∞
    · rw [indicator_of_mem (show ξ ∈ {ξ | X ξ < ∞} from hξ), Pi.one_apply]
      exact ENNReal.coe_le_one_iff.2 (ENNReal.expNeg_le_one _)
    · rw [not_lt, top_le_iff] at hξ
      simp [hξ, X, ENNReal.mul_top (ENNReal.ofReal_pos.2 ht).ne']
  have hφ : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (exp (-(a * (α * t ^ (α - 1))))))
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hcont : Continuous fun t : ℝ ↦ ENNReal.ofReal (exp (-(a * (α * t ^ (α - 1))))) :=
      ENNReal.continuous_ofReal.comp (continuous_exp.comp (continuous_const.mul
        (continuous_const.mul (continuous_rpow_const (by linarith [hα.1])))).neg)
    simpa [zero_rpow (by linarith [hα.1] : α - 1 ≠ 0)] using hcont.tendsto 0
  have h1 : P {ξ | X ξ < ∞} = 1 := le_antisymm prob_le_one
    (le_of_tendsto hφ (eventually_nhdsWithin_of_forall hle))
  have hX : ∀ᵐ ξ ∂P, X ξ < ∞ := by
    rw [ae_iff, ← compl_ofPred, prob_compl_eq_one_sub hS, h1, tsub_self]
  filter_upwards [hX] with ξ hξ
  exact ⟨lt_of_le_of_lt le_self_add hξ, lt_of_le_of_lt le_add_self hξ⟩

/-- **The ancestral pair laws exist**: for `1 < α < 2` and `a ≥ 0`, `ancestralPairLaw α a` is an
ancestral pair law at height `a`. -/
theorem isAncestralPairLaw_ancestralPairLaw (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a) :
    IsAncestralPairLaw α a (ancestralPairLaw α a) := by
  have hfin : ∀ᵐ p ∂ancestralPairLaw α a, p.1 univ < ∞ ∧ p.2 univ < ∞ := by
    refine (ae_map_iff measurable_pairMap.aemeasurable ?_).2 (ae_lt_top_pairMap hα ha)
    exact (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp measurable_fst)
      measurable_const).inter (measurableSet_lt ((Measure.measurable_coe
        MeasurableSet.univ).comp measurable_snd) measurable_const)
  refine ⟨hfin, fun f g hf hg hf0 hg0 hfb hgb ↦ ?_⟩
  rw [← lintegral_expNeg_pairMap hα ha hf hg hf0 hg0 hfb hgb, ← lintegral_congr_ae
    (hfin.mono fun p hp ↦ coe_expNeg_lintegral_add hp hf hg hf0 hg0 hfb hgb), ancestralPairLaw,
    lintegral_map _ measurable_pairMap]
  exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
    ((Measure.measurable_lintegral (by fun_prop)).comp measurable_fst |>.add
      ((Measure.measurable_lintegral (by fun_prop)).comp measurable_snd)))

/-- **The ancestral pair laws exist** at every height `a ≥ 0`. -/
theorem exists_isAncestralPairLaw (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a) :
    ∃ M : Measure (Measure ℝ × Measure ℝ), IsAncestralPairLaw α a M :=
  ⟨_, isAncestralPairLaw_ancestralPairLaw hα ha⟩

/-! ### Uniqueness -/

/-- A pair of measures on `ℝ`, as one measure on `ℝ ⊕ ℝ`. -/
private def sumEncode (p : Measure ℝ × Measure ℝ) : Measure (ℝ ⊕ ℝ) :=
  p.1.map Sum.inl + p.2.map Sum.inr

/-- The two restrictions of a measure on `ℝ ⊕ ℝ`, a left inverse of `sumEncode`. -/
private def sumDecode (ξ : Measure (ℝ ⊕ ℝ)) : Measure ℝ × Measure ℝ :=
  (ξ.comap Sum.inl, ξ.comap Sum.inr)

private theorem sumDecode_comp_sumEncode : sumDecode ∘ sumEncode = id := by
  funext p
  refine Prod.ext (Measure.ext fun B hB ↦ ?_) (Measure.ext fun B hB ↦ ?_) <;>
    simp only [Function.comp_apply, sumDecode, sumEncode, id_eq]
  · rw [Measure.comap_apply _ Sum.inl_injective (fun _ ↦ MeasurableSet.inl_image) _ hB,
      add_apply, Measure.map_apply measurable_inl hB.inl_image,
      Measure.map_apply measurable_inr hB.inl_image,
      preimage_image_eq _ Sum.inl_injective, preimage_inr_image_inl, measure_empty, add_zero]
  · rw [Measure.comap_apply _ Sum.inr_injective (fun _ ↦ MeasurableSet.inr_image) _ hB,
      add_apply, Measure.map_apply measurable_inl hB.inr_image,
      Measure.map_apply measurable_inr hB.inr_image,
      preimage_image_eq _ Sum.inr_injective, preimage_inl_image_inr, measure_empty, zero_add]

private theorem measurable_sumEncode : Measurable sumEncode := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  simp only [sumEncode, add_apply, Measure.map_apply measurable_inl hB,
    Measure.map_apply measurable_inr hB]
  exact ((Measure.measurable_coe (measurable_inl hB)).comp measurable_fst).add
    ((Measure.measurable_coe (measurable_inr hB)).comp measurable_snd)

private theorem measurable_sumDecode : Measurable sumDecode := by
  refine Measurable.prodMk (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_)
    (Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_)
  · simp_rw [Measure.comap_apply _ Sum.inl_injective (fun _ ↦ MeasurableSet.inl_image) _ hB]
    exact Measure.measurable_coe hB.inl_image
  · simp_rw [Measure.comap_apply _ Sum.inr_injective (fun _ ↦ MeasurableSet.inr_image) _ hB]
    exact Measure.measurable_coe hB.inr_image

/-- **Uniqueness of the ancestral pair law**: its Laplace functional determines it. -/
theorem IsAncestralPairLaw.unique {M M' : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) (hM' : IsAncestralPairLaw α a M') : M = M' := by
  have hb (c : ℝ) : BddAbove (range fun _ : ℝ ↦ c) := ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have : IsFiniteMeasure M := by
    have h := hM.2 0 0 measurable_const measurable_const (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (hb 0) (hb 0)
    simp only [Pi.zero_apply, integral_zero, add_zero, neg_zero, exp_zero, ENNReal.ofReal_one,
      lintegral_one] at h
    exact ⟨h ▸ ENNReal.ofReal_lt_top⟩
  -- the Laplace functionals of the encoded laws agree on natural combinations of indicators
  have henc : M.map sumEncode = M'.map sumEncode := by
    refine Measure.map_eq_of_laplaceFunctional_sum_indicator_eq
      measurable_sumEncode.aemeasurable measurable_sumEncode.aemeasurable fun k A hA _ c ↦ ?_
    set h : ℝ ⊕ ℝ → ℝ≥0∞ := fun x ↦ ∑ i, (A i).indicator (fun _ ↦ (c i : ℝ≥0∞)) x
    have hh : Measurable h := Finset.measurable_fun_sum _ fun i _ ↦
      measurable_const.indicator (hA i)
    have hle (x : ℝ ⊕ ℝ) : h x ≤ ∑ i, (c i : ℝ≥0∞) :=
      Finset.sum_le_sum fun i _ ↦ indicator_le_self' (fun _ _ ↦ bot_le) x
    have hne (x : ℝ ⊕ ℝ) : h x ≠ ∞ := ne_top_of_le_ne_top (by simp) (hle x)
    have hbdd (j : ℝ → ℝ ⊕ ℝ) : BddAbove (range fun r ↦ (h (j r)).toReal) :=
      ⟨(∑ i, (c i : ℝ≥0∞)).toReal, by
        rintro _ ⟨r, rfl⟩
        exact ENNReal.toReal_mono (by simp) (hle _)⟩
    have hL {N : Measure (Measure ℝ × Measure ℝ)} (hN : IsAncestralPairLaw α a N) :
        N.laplaceFunctional sumEncode h = ENNReal.ofReal (exp (-∫ r in (0 : ℝ)..a,
          ancestralExponent α (h (Sum.inl r)).toReal (h (Sum.inr r)).toReal)) := by
      rw [Measure.laplaceFunctional_def]
      refine (lintegral_congr fun p ↦ ?_).trans (hN.lintegral_expNeg
        (hh.comp measurable_inl).ennreal_toReal (hh.comp measurable_inr).ennreal_toReal
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) (hbdd _) (hbdd _))
      simp only [ENNReal.ofReal_toReal (hne _)]
      rw [sumEncode, lintegral_add_measure, lintegral_map hh measurable_inl,
        lintegral_map hh measurable_inr]
    rw [hL hM, hL hM']
  calc M = (M.map sumEncode).map sumDecode := by
        rw [Measure.map_map measurable_sumDecode measurable_sumEncode, sumDecode_comp_sumEncode,
          Measure.map_id]
    _ = (M'.map sumEncode).map sumDecode := by rw [henc]
    _ = M' := by
        rw [Measure.map_map measurable_sumDecode measurable_sumEncode, sumDecode_comp_sumEncode,
          Measure.map_id]

/-- For `1 < α < 2` and `a ≥ 0`, the ancestral pair law at height `a` is `ancestralPairLaw α a`. -/
theorem isAncestralPairLaw_iff (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a)
    {M : Measure (Measure ℝ × Measure ℝ)} : IsAncestralPairLaw α a M ↔ M = ancestralPairLaw α a :=
  ⟨fun hM ↦ hM.unique (isAncestralPairLaw_ancestralPairLaw hα ha),
    fun hM ↦ hM ▸ isAncestralPairLaw_ancestralPairLaw hα ha⟩

end TauCeti
