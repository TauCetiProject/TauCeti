/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.PointProcess.Poisson.Construction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.SumType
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
stable process without negative jumps, the pair formed by the exploration process and its dual has
occupation law `∫_0^∞ M_a da` under the excursion measure (their Proposition 3.1.3). The first
marginal of `∫_0^∞ M_a da` is the occupation law of the exploration process (their
Proposition 1.2.5).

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
* `TauCeti.ancestralPairIntensity`, `MeasureTheory.Measure.ancestralPairMap`: the intensity and the
  map from configurations to pairs of measures in this construction. The pair carried by any
  Poisson random measure with this intensity has law `ancestralPairLaw α a`
  (`TauCeti.Probability.IsPoissonRandomMeasure.map_ancestralPairMap`), and
  `TauCeti.lintegral_expNeg_ancestralPairMap` is its Laplace functional;
* `TauCeti.IsAncestralPairLaw.unique`, `TauCeti.isAncestralPairLaw_iff`: **uniqueness**. The
  Laplace functional determines the law, so `M` is an ancestral pair law exactly when
  `M = ancestralPairLaw α a`;
* `TauCeti.IsAncestralPairLaw.map_swap`: an ancestral pair law is invariant under exchanging the two
  measures.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, Proposition 1.2.5, p. 30, and Proposition 3.1.3, p. 75.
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
diagonal `u = v`. For `1 < α < 2` it is the Laplace exponent of the bivariate subordinator
`(U¹, U²)` for which the law of `(1_{[0,a]} dU¹, 1_{[0,a]} dU²)` is the ancestral pair law at
height `a` (`TauCeti.IsAncestralPairLaw`). -/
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
@[simp]
theorem ancestralExponent_zero_right (hα : α ≠ 0) (u : ℝ) :
    ancestralExponent α u 0 = u ^ (α - 1) := by
  rcases eq_or_ne u 0 with rfl | hu
  · rcases eq_or_ne α 1 with rfl | hα1
    · simp
    · simp [zero_rpow (sub_ne_zero.2 hα1)]
  · rw [ancestralExponent_of_ne hu, zero_rpow hα, sub_zero, sub_zero, rpow_sub_one hu]

/-- The second marginal of the ancestral exponent is the Laplace exponent `v ^ (α - 1)` of the
ladder height subordinator. -/
@[simp]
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
  have hpow : ∫ x in v..u, x ^ (α - 1) = (u ^ α - v ^ α) / α := by
    simpa only [sub_add_cancel] using
      integral_rpow (a := v) (b := u) (r := α - 1) (Or.inl (by linarith))
  simp only [hline, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (fun x ↦ x ^ (α - 1)) (sub_ne_zero.2 h),
    ancestralExponent_of_ne h, mul_zero, zero_add, mul_one, sub_add_cancel, hpow, smul_eq_mul]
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

/-- The defining property of an ancestral pair law: finiteness of both measures, and the Laplace
functional. -/
theorem isAncestralPairLaw_def {M : Measure (Measure ℝ × Measure ℝ)} :
    IsAncestralPairLaw α a M ↔
      (∀ᵐ p ∂M, p.1 univ < ∞ ∧ p.2 univ < ∞) ∧
      ∀ f g : ℝ → ℝ, Measurable f → Measurable g → (∀ r, 0 ≤ f r) → (∀ r, 0 ≤ g r) →
        BddAbove (range f) → BddAbove (range g) →
        ∫⁻ p, ENNReal.ofReal (exp (-(∫ r, f r ∂p.1 + ∫ r, g r ∂p.2))) ∂M =
          ENNReal.ofReal (exp (-∫ r in (0 : ℝ)..a, ancestralExponent α (f r) (g r))) :=
  Iff.rfl

/-- An ancestral pair law is carried by pairs of finite measures. -/
theorem IsAncestralPairLaw.ae_lt_top {M : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) : ∀ᵐ p ∂M, p.1 univ < ∞ ∧ p.2 univ < ∞ :=
  hM.1

/-- The Laplace functional of an ancestral pair law, on bounded measurable `f, g ≥ 0`. -/
theorem IsAncestralPairLaw.lintegral_exp {M : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r) (hfb : BddAbove (range f))
    (hgb : BddAbove (range g)) :
    ∫⁻ p, ENNReal.ofReal (exp (-(∫ r, f r ∂p.1 + ∫ r, g r ∂p.2))) ∂M =
      ENNReal.ofReal (exp (-∫ r in (0 : ℝ)..a, ancestralExponent α (f r) (g r))) :=
  hM.2 f g hf hg hf0 hg0 hfb hgb

/-- On pairs of finite measures, the Laplace functional in `ℝ≥0∞`, with `exp (-∞) = 0`, is the
real one. -/
private theorem lintegral_expNeg_eq_lintegral_exp {M : Measure (Measure ℝ × Measure ℝ)}
    (hM : ∀ᵐ p ∂M, p.1 univ < ∞ ∧ p.2 univ < ∞) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r) (hfb : BddAbove (range f))
    (hgb : BddAbove (range g)) :
    ∫⁻ p, (ENNReal.expNeg (∫⁻ r, ENNReal.ofReal (f r) ∂p.1 +
        ∫⁻ r, ENNReal.ofReal (g r) ∂p.2) : ℝ≥0∞) ∂M =
      ∫⁻ p, ENNReal.ofReal (exp (-(∫ r, f r ∂p.1 + ∫ r, g r ∂p.2))) ∂M := by
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  refine lintegral_congr_ae (hM.mono fun p hp ↦ ?_)
  have : IsFiniteMeasure p.1 := ⟨hp.1⟩
  have : IsFiniteMeasure p.2 := ⟨hp.2⟩
  exact (Integrable.of_mem_Icc 0 Cf hf.aemeasurable
    (ae_of_all _ fun r ↦ ⟨hf0 r, hCf (mem_range_self r)⟩)).coe_expNeg_lintegral_ofReal_add
      (ae_of_all _ hf0) (Integrable.of_mem_Icc 0 Cg hg.aemeasurable
        (ae_of_all _ fun r ↦ ⟨hg0 r, hCg (mem_range_self r)⟩)) (ae_of_all _ hg0)

/-- The Laplace functional of an ancestral pair law in `ℝ≥0∞`, with `exp (-∞) = 0`. -/
theorem IsAncestralPairLaw.lintegral_expNeg {M : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r) (hfb : BddAbove (range f))
    (hgb : BddAbove (range g)) :
    ∫⁻ p, (ENNReal.expNeg (∫⁻ r, ENNReal.ofReal (f r) ∂p.1 +
        ∫⁻ r, ENNReal.ofReal (g r) ∂p.2) : ℝ≥0∞) ∂M =
      ENNReal.ofReal (exp (-∫ r in (0 : ℝ)..a, ancestralExponent α (f r) (g r))) := by
  rw [lintegral_expNeg_eq_lintegral_exp hM.ae_lt_top hf hg hf0 hg0 hfb hgb,
    hM.lintegral_exp hf hg hf0 hg0 hfb hgb]

/-- The total mass of an ancestral pair law, from its Laplace functional at `f = g = 0`. -/
private theorem IsAncestralPairLaw.apply_univ {M : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) :
    M univ = ENNReal.ofReal (exp (-(α * (a * 0 ^ (α - 1))))) := by
  simpa using hM.lintegral_exp (f := fun _ ↦ 0) (g := fun _ ↦ 0) measurable_const measurable_const
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (by simp) (by simp)

/-- An ancestral pair law is a finite measure, for every `α` and `a`. -/
theorem IsAncestralPairLaw.isFiniteMeasure {M : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) : IsFiniteMeasure M :=
  ⟨hM.apply_univ ▸ ENNReal.ofReal_lt_top⟩

/-- For `α ≠ 1`, an ancestral pair law is a probability measure. At `α = 1` the ancestral exponent
is constantly `1`, so the total mass is `exp (-a)`. -/
theorem IsAncestralPairLaw.isProbabilityMeasure {M : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) (hα : α ≠ 1) : IsProbabilityMeasure M :=
  ⟨by simp [hM.apply_univ, zero_rpow (sub_ne_zero.2 hα)]⟩

/-! ### Existence -/

/-- The measure `ℓ π(dℓ) = ℓ ^ (-α) / Γ(-α) dℓ` on `(0, ∞)`, for the Lévy measure `π` of the
spectrally positive stable process with Laplace exponent `λ ^ α`: the intensity of the jumps `ℓ` in
the Poisson construction of the ancestral pair laws. -/
def ancestralJumpMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun ℓ ↦ ENNReal.ofReal (ℓ ^ (-α) / Gamma (-α))

theorem ancestralJumpMeasure_def (α : ℝ) :
    ancestralJumpMeasure α =
      (volume.restrict (Ioi 0)).withDensity fun ℓ ↦ ENNReal.ofReal (ℓ ^ (-α) / Gamma (-α)) :=
  (rfl)

instance (α : ℝ) : SigmaFinite (ancestralJumpMeasure α) := by
  unfold ancestralJumpMeasure
  infer_instance

/-- The intensity `1_{(0,a]}(s) ds 1_{(0,1]}(w) dw ℓ π(dℓ)` of the points `(s, w, ℓ)` in the Poisson
construction of the ancestral pair laws. In the coordinates `x = w ℓ` it is Duquesne and Le Gall's
`ds π(dℓ) 1_{[0,ℓ]}(x) dx`. -/
def ancestralPairIntensity (α a : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ioc 0 a)).prod ((volume.restrict (Ioc 0 1)).prod (ancestralJumpMeasure α))

theorem ancestralPairIntensity_def (α a : ℝ) :
    ancestralPairIntensity α a = (volume.restrict (Ioc 0 a)).prod
      ((volume.restrict (Ioc 0 1)).prod (ancestralJumpMeasure α)) :=
  (rfl)

instance (α a : ℝ) : SigmaFinite (ancestralPairIntensity α a) := by
  unfold ancestralPairIntensity
  infer_instance

/-- The pair of measures on heights carried by the points `(s, w, ℓ)` of `ξ`: the first gets an
atom of mass `w ℓ` at `s`, the second the complementary mass `(1 - w) ℓ`. -/
def _root_.MeasureTheory.Measure.ancestralPairMap (ξ : Measure (ℝ × ℝ × ℝ)) :
    Measure ℝ × Measure ℝ :=
  ((ξ.withDensity fun p ↦ ENNReal.ofReal (p.2.1 * p.2.2)).map Prod.fst,
    (ξ.withDensity fun p ↦ ENNReal.ofReal ((1 - p.2.1) * p.2.2)).map Prod.fst)

theorem _root_.MeasureTheory.Measure.ancestralPairMap_def (ξ : Measure (ℝ × ℝ × ℝ)) :
    ξ.ancestralPairMap = ((ξ.withDensity fun p ↦ ENNReal.ofReal (p.2.1 * p.2.2)).map Prod.fst,
      (ξ.withDensity fun p ↦ ENNReal.ofReal ((1 - p.2.1) * p.2.2)).map Prod.fst) :=
  (rfl)

@[fun_prop]
theorem _root_.MeasureTheory.Measure.measurable_ancestralPairMap :
    Measurable Measure.ancestralPairMap :=
  ((Measure.measurable_map _ measurable_fst).comp
      (Measure.measurable_withDensity_left (by fun_prop))).prodMk
    ((Measure.measurable_map _ measurable_fst).comp
      (Measure.measurable_withDensity_left (by fun_prop)))

/-- Integrals against the first measure of the pair weight the point `(s, w, ℓ)` by `w ℓ`. -/
theorem _root_.MeasureTheory.Measure.lintegral_ancestralPairMap_fst
    (ξ : Measure (ℝ × ℝ × ℝ)) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ r, φ r ∂ξ.ancestralPairMap.1 = ∫⁻ p, ENNReal.ofReal (p.2.1 * p.2.2) * φ p.1 ∂ξ := by
  rw [Measure.ancestralPairMap, lintegral_map hφ measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply]

/-- Integrals against the second measure of the pair weight the point `(s, w, ℓ)` by
`(1 - w) ℓ`. -/
theorem _root_.MeasureTheory.Measure.lintegral_ancestralPairMap_snd
    (ξ : Measure (ℝ × ℝ × ℝ)) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ r, φ r ∂ξ.ancestralPairMap.2 =
      ∫⁻ p, ENNReal.ofReal ((1 - p.2.1) * p.2.2) * φ p.1 ∂ξ := by
  rw [Measure.ancestralPairMap, lintegral_map hφ measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply]

/-- The **ancestral pair law** at height `a`: the law of the pair of random measures
`(∑ w_i ℓ_i δ_{s_i}, ∑ (1 - w_i) ℓ_i δ_{s_i})` on heights, for the points `(s_i, w_i, ℓ_i)` of a
Poisson random measure with intensity `1_{(0,a]}(s) ds 1_{(0,1]}(w) dw ℓ π(dℓ)`, where
`π(dℓ) = ℓ ^ (-1 - α) / Γ(-α) dℓ` on `(0, ∞)`. For `1 < α < 2` and `a ≥ 0` it is the unique
ancestral pair law (`TauCeti.isAncestralPairLaw_iff`). -/
def ancestralPairLaw (α a : ℝ) : Measure (Measure ℝ × Measure ℝ) :=
  (ancestralPairIntensity α a).poissonLaw.map Measure.ancestralPairMap

theorem ancestralPairLaw_def (α a : ℝ) :
    ancestralPairLaw α a = (ancestralPairIntensity α a).poissonLaw.map Measure.ancestralPairMap :=
  (rfl)

instance (α a : ℝ) : IsProbabilityMeasure (ancestralPairLaw α a) := by
  unfold ancestralPairLaw
  infer_instance

/-- The pair of measures carried by any Poisson random measure with intensity
`ancestralPairIntensity α a` has law `ancestralPairLaw α a`. -/
theorem Probability.IsPoissonRandomMeasure.map_ancestralPairMap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (ancestralPairIntensity α a)) :
    P.map (fun ω ↦ (N ω).ancestralPairMap) = ancestralPairLaw α a := by
  rw [ancestralPairLaw, ← hN.hasLaw_poissonLaw.map_eq,
    Measure.map_map Measure.measurable_ancestralPairMap hN.measurable, Function.comp_def]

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
private theorem lintegral_one_sub_expNeg_prod_ancestralJumpMeasure (hα : α ∈ Ioo 1 2) (hu : 0 ≤ u)
    (hv : 0 ≤ v) :
    ∫⁻ q, 1 - (ENNReal.expNeg (ENNReal.ofReal (q.1 * q.2) * ENNReal.ofReal u +
        ENNReal.ofReal ((1 - q.1) * q.2) * ENNReal.ofReal v) : ℝ≥0∞)
        ∂(volume.restrict (Ioc 0 1)).prod (ancestralJumpMeasure α) =
      ENNReal.ofReal (ancestralExponent α u v) := by
  rw [lintegral_prod _ (by fun_prop), ← setLIntegral_Ioc_eq_ancestralExponent hα.1.le hu hv]
  refine setLIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
  have hc : 0 ≤ w * u + (1 - w) * v := by nlinarith [hw.1, hw.2]
  rw [← lintegral_Ioi_rpow_neg_div_Gamma_mul_one_sub_exp hα hc, ancestralJumpMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ℓ hℓ ↦ ?_
  have hw0 : 0 ≤ w * ℓ := mul_nonneg hw.1.le (le_of_lt hℓ)
  have hw1 : 0 ≤ (1 - w) * ℓ := mul_nonneg (by linarith [hw.2]) (le_of_lt hℓ)
  have hsum : ENNReal.ofReal (w * ℓ) * ENNReal.ofReal u +
      ENNReal.ofReal ((1 - w) * ℓ) * ENNReal.ofReal v =
        ENNReal.ofReal ((w * u + (1 - w) * v) * ℓ) := by
    rw [← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw1,
      ← ENNReal.ofReal_add (mul_nonneg hw0 hu) (mul_nonneg hw1 hv)]
    congr 1
    ring
  simp only [Pi.mul_apply, hsum, ENNReal.coe_expNeg_ofReal (mul_nonneg hc (le_of_lt hℓ)),
    ENNReal.ofReal_sub 1 (exp_pos _).le, ENNReal.ofReal_one]

/-- The Poisson exponent of `MeasureTheory.Measure.ancestralPairMap` is the integrated ancestral
exponent. -/
private theorem lintegral_one_sub_expNeg_ancestralPairIntensity (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ r, 0 ≤ f r)
    (hg0 : ∀ r, 0 ≤ g r) (hfb : BddAbove (range f)) (hgb : BddAbove (range g)) :
    ∫⁻ p, 1 - (ENNReal.expNeg (ENNReal.ofReal (p.2.1 * p.2.2) * ENNReal.ofReal (f p.1) +
        ENNReal.ofReal ((1 - p.2.1) * p.2.2) * ENNReal.ofReal (g p.1)) : ℝ≥0∞)
        ∂ancestralPairIntensity α a =
      ENNReal.ofReal (∫ s in (0 : ℝ)..a, ancestralExponent α (f s) (g s)) := by
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have hα0 : 0 ≤ α := by linarith [hα.1]
  rw [ancestralPairIntensity, lintegral_prod _ (by fun_prop),
    setLIntegral_congr_fun measurableSet_Ioc
      fun s _ ↦ lintegral_one_sub_expNeg_prod_ancestralJumpMeasure hα (hf0 s) (hg0 s),
    intervalIntegral.integral_of_le ha, ofReal_integral_eq_lintegral_ofReal _
      (ae_of_all _ fun s ↦ ancestralExponent_nonneg hα0 (hf0 s) (hg0 s))]
  refine Measure.integrableOn_of_bounded (M := α * (max Cf Cg) ^ (α - 1))
    measure_Ioc_lt_top.ne ((by fun_prop : Measurable fun s ↦
      ancestralExponent α (f s) (g s)).aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ancestralExponent_nonneg hα0 (hf0 s) (hg0 s))]
  exact ancestralExponent_le hα.1.le (hf0 s) (hg0 s)
    ((hCf (mem_range_self s)).trans (le_max_left _ _))
    ((hCg (mem_range_self s)).trans (le_max_right _ _))

/-- The Laplace functional in `ℝ≥0∞` of the pair of measures carried by a Poisson random measure
with intensity `ancestralPairIntensity α a`, with `exp (-∞) = 0`. -/
theorem lintegral_expNeg_ancestralPairMap (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ r, 0 ≤ f r) (hg0 : ∀ r, 0 ≤ g r)
    (hfb : BddAbove (range f)) (hgb : BddAbove (range g)) :
    ∫⁻ ξ, (ENNReal.expNeg (∫⁻ r, ENNReal.ofReal (f r) ∂ξ.ancestralPairMap.1 +
        ∫⁻ r, ENNReal.ofReal (g r) ∂ξ.ancestralPairMap.2) : ℝ≥0∞)
        ∂(ancestralPairIntensity α a).poissonLaw =
      ENNReal.ofReal (exp (-∫ s in (0 : ℝ)..a, ancestralExponent α (f s) (g s))) := by
  have hF : Measurable fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal (p.2.1 * p.2.2) *
      ENNReal.ofReal (f p.1) := by fun_prop
  simp_rw [Measure.lintegral_ancestralPairMap_fst _ hf.ennreal_ofReal,
    Measure.lintegral_ancestralPairMap_snd _ hg.ennreal_ofReal, ← lintegral_add_left hF]
  have hL := (ancestralPairIntensity α a).laplaceFunctional_poissonLaw (f := fun p ↦
    ENNReal.ofReal (p.2.1 * p.2.2) * ENNReal.ofReal (f p.1) +
      ENNReal.ofReal ((1 - p.2.1) * p.2.2) * ENNReal.ofReal (g p.1)) (by fun_prop)
  rw [Measure.laplaceFunctional_def] at hL
  simp only [id_eq] at hL
  rw [hL, lintegral_one_sub_expNeg_ancestralPairIntensity hα ha hf hg hf0 hg0 hfb hgb,
    ENNReal.coe_expNeg_ofReal (intervalIntegral.integral_nonneg ha fun s _ ↦
      ancestralExponent_nonneg (by linarith [hα.1]) (hf0 s) (hg0 s))]

/-- The pair measures of the Poisson configuration are almost surely finite: their total mass `X`
has `E e^{-t X} = e^{-a α t ^ (α - 1)}`, which tends to `1` as `t ↓ 0`. -/
private theorem ae_lt_top_ancestralPairMap (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a) :
    ∀ᵐ ξ ∂(ancestralPairIntensity α a).poissonLaw,
      ξ.ancestralPairMap.1 univ < ∞ ∧ ξ.ancestralPairMap.2 univ < ∞ := by
  have hκ : Tendsto (fun c : ℝ≥0∞ ↦ ENNReal.ofReal (a * (α * c.toReal ^ (α - 1)))) (𝓝[>] 0)
      (𝓝 0) := by
    have hq : 0 < α - 1 := by linarith [hα.1]
    have hcont : Continuous fun t : ℝ ↦ ENNReal.ofReal (a * (α * t ^ (α - 1))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul
        (continuous_const.mul (continuous_rpow_const hq.le)))
    simpa [Function.comp_def, zero_rpow hq.ne'] using ((hcont.tendsto 0).comp
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top)).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ c in 𝓝[>] (0 : ℝ≥0∞),
      (ENNReal.expNeg (ENNReal.ofReal (a * (α * c.toReal ^ (α - 1)))) : ℝ≥0∞) ≤
        ∫⁻ ξ, (ENNReal.expNeg (c * (ξ.ancestralPairMap.1 univ + ξ.ancestralPairMap.2 univ)) :
          ℝ≥0∞) ∂(ancestralPairIntensity α a).poissonLaw := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ENNReal.zero_lt_top)] with c hc
    have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    have h := lintegral_expNeg_ancestralPairMap hα ha (f := fun _ ↦ c.toReal)
      (g := fun _ ↦ c.toReal) measurable_const measurable_const (fun _ ↦ hc0) (fun _ ↦ hc0)
      (by simp) (by simp)
    simp only [lintegral_const, ancestralExponent_self, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, ← mul_add, ENNReal.ofReal_toReal (ne_of_lt hc)] at h
    rw [h, ENNReal.coe_expNeg_ofReal (mul_nonneg ha
      (mul_nonneg (by linarith [hα.1]) (rpow_nonneg hc0 _)))]
  filter_upwards [hκ.ae_lt_top_of_frequently_expNeg_le_lintegral hle.frequently] with ξ hξ
  exact ENNReal.add_lt_top.1 hξ

/-- **The ancestral pair laws exist**: for `1 < α < 2` and `a ≥ 0`, `ancestralPairLaw α a` is an
ancestral pair law at height `a`. -/
theorem isAncestralPairLaw_ancestralPairLaw (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a) :
    IsAncestralPairLaw α a (ancestralPairLaw α a) := by
  have hfin : ∀ᵐ p ∂ancestralPairLaw α a, p.1 univ < ∞ ∧ p.2 univ < ∞ := by
    refine (ae_map_iff Measure.measurable_ancestralPairMap.aemeasurable ?_).2
      (ae_lt_top_ancestralPairMap hα ha)
    exact (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp measurable_fst)
      measurable_const).inter (measurableSet_lt ((Measure.measurable_coe
        MeasurableSet.univ).comp measurable_snd) measurable_const)
  refine ⟨hfin, fun f g hf hg hf0 hg0 hfb hgb ↦ ?_⟩
  rw [← lintegral_expNeg_ancestralPairMap hα ha hf hg hf0 hg0 hfb hgb,
    ← lintegral_expNeg_eq_lintegral_exp hfin hf hg hf0 hg0 hfb hgb, ancestralPairLaw,
    lintegral_map _ Measure.measurable_ancestralPairMap]
  exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
    ((Measure.measurable_lintegral (by fun_prop)).comp measurable_fst |>.add
      ((Measure.measurable_lintegral (by fun_prop)).comp measurable_snd)))

/-- **The ancestral pair laws exist** at every height `a ≥ 0`. -/
theorem exists_isAncestralPairLaw (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a) :
    ∃ M : Measure (Measure ℝ × Measure ℝ), IsAncestralPairLaw α a M :=
  ⟨_, isAncestralPairLaw_ancestralPairLaw hα ha⟩

/-! ### Uniqueness -/

/-- **Uniqueness of the ancestral pair law**: its Laplace functional determines it. -/
theorem IsAncestralPairLaw.unique {M M' : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) (hM' : IsAncestralPairLaw α a M') : M = M' := by
  have := hM.isFiniteMeasure
  -- the Laplace functionals of the encoded laws agree on natural combinations of indicators
  have henc :
      M.map Measure.prodMeasurableEquivSumType = M'.map Measure.prodMeasurableEquivSumType := by
    refine Measure.map_eq_of_laplaceFunctional_sum_indicator_eq
      Measure.prodMeasurableEquivSumType.measurable.aemeasurable
      Measure.prodMeasurableEquivSumType.measurable.aemeasurable fun k A hA _ c ↦ ?_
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
        N.laplaceFunctional Measure.prodMeasurableEquivSumType h =
          ENNReal.ofReal (exp (-∫ r in (0 : ℝ)..a,
            ancestralExponent α (h (Sum.inl r)).toReal (h (Sum.inr r)).toReal)) := by
      rw [Measure.laplaceFunctional_def]
      refine (lintegral_congr fun p ↦ ?_).trans (hN.lintegral_expNeg
        (hh.comp measurable_inl).ennreal_toReal (hh.comp measurable_inr).ennreal_toReal
        (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) (hbdd _) (hbdd _))
      simp only [ENNReal.ofReal_toReal (hne _)]
      rw [Measure.prodMeasurableEquivSumType_apply, lintegral_add_measure,
        lintegral_map hh measurable_inl, lintegral_map hh measurable_inr]
    rw [hL hM, hL hM']
  exact Measure.prodMeasurableEquivSumType.map_measurableEquiv_injective henc

/-- **Swap invariance**: an ancestral pair law is invariant under exchanging the two measures,
because the ancestral exponent is symmetric. -/
theorem IsAncestralPairLaw.map_swap {M : Measure (Measure ℝ × Measure ℝ)}
    (hM : IsAncestralPairLaw α a M) : M.map Prod.swap = M := by
  have hswap : MeasurableEmbedding (Prod.swap : Measure ℝ × Measure ℝ → Measure ℝ × Measure ℝ) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  refine IsAncestralPairLaw.unique (α := α) (a := a) ⟨?_, fun f g hf hg hf0 hg0 hfb hgb ↦ ?_⟩ hM
  · exact hswap.ae_map_iff.2 (hM.ae_lt_top.mono fun _ hp ↦ hp.symm)
  · simp_rw [hswap.lintegral_map, Prod.fst_swap, Prod.snd_swap, ancestralExponent_comm α (f _),
      ← hM.lintegral_exp hg hf hg0 hf0 hgb hfb, add_comm]

/-- For `1 < α < 2` and `a ≥ 0`, the ancestral pair law at height `a` is `ancestralPairLaw α a`. -/
theorem isAncestralPairLaw_iff (hα : α ∈ Ioo 1 2) (ha : 0 ≤ a)
    {M : Measure (Measure ℝ × Measure ℝ)} : IsAncestralPairLaw α a M ↔ M = ancestralPairLaw α a :=
  ⟨fun hM ↦ hM.unique (isAncestralPairLaw_ancestralPairLaw hα ha),
    fun hM ↦ hM ▸ isAncestralPairLaw_ancestralPairLaw hα ha⟩

end TauCeti
