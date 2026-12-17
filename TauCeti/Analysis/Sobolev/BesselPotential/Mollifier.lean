/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.FourierTruncation
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.Postcomposition
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.Analysis.Sobolev.BesselPotential.Friedrichs
import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Mollifiers on `Hˢ` and the Bona–Smith bounds

Let `θ` be a scalar Schwartz function on `E`. The **mollifier** `J_ε` is the Fourier multiplier with
symbol `θ(ε ξ)`. For `ε ≠ 0` it maps `Hˢ(E, F)` to `Hʳ(E, F)` for all real `r` and `s`, and for
`r ≤ s` this also makes sense at `ε = 0`, where `J_0` is multiplication by `θ 0`. This file defines
it as a bounded operator `BesselPotentialSpace.mollifierCLM θ ε r s : Hˢ → Hʳ`, and proves how much
it costs to gain derivatives and how fast `J_ε u` approaches `u` when derivatives are given up.

* **Smoothing.** For `j ≥ 0` and `|ε| ≤ 1`, `‖J_ε u‖_{H^{s+j}} ≤ C |ε| ^ (-j) ‖u‖_{Hˢ}`.
* **Approximation.** If `θ = 1` near `0`, then `‖J_ε u - u‖_{H^{s-j}} ≤ C |ε| ^ j ‖u‖_{Hˢ}` for
  `j ≥ 0`.
* **The little-o bounds.** For each `u ∈ Hˢ` both improve to
  `|ε| ^ j ‖J_ε u‖_{H^{s+j}} → 0` for `j > 0` and `|ε| ^ (-j) ‖J_ε u - u‖_{H^{s-j}} → 0` for
  `j ≥ 0`, as `ε → 0`, uniformly for `u` in a compact subset of `Hˢ`.

The constants depend only on `θ` and `j`, not on the orders `r` and `s`. The little-o bounds are
what the method of Bona and Smith needs: a quasilinear evolution equation is solved with the data
`J_ε u₀`, the loss `|ε| ^ (-j)` of the higher norms is compensated by the gain `o(|ε| ^ j)` in the
lower ones, and so the solution depends continuously on the data in `Hˢ` itself. Uniformity on
compact sets gives the convergence for all members of a convergent sequence of data at once.

The orders `r` and `s` are independent parameters, and the estimates take the hypothesis `r - s = j`
or `s - r = j`, so that they apply without transporting elements between `H^{(s+1)-1}` and `Hˢ`.

## The Fourier argument

On the weighted Fourier transforms `⟨ξ⟩ ^ s û(ξ)`, where `⟨ξ⟩ = (1 + ‖ξ‖²) ^ (1 / 2)`, the operator
`J_ε : Hˢ → Hʳ` multiplies by `⟨ξ⟩ ^ (r - s) θ(ε ξ)`. For `|ε| ≤ 1`, `|ε| ⟨ξ⟩ ≤ ⟨ε ξ⟩`, so
`|ε| ^ j ⟨ξ⟩ ^ j ‖θ(ε ξ)‖` is bounded by the supremum of `⟨·⟩ ^ j ‖θ‖`. If `θ = 1` on the ball of
radius `c`, then `1 - θ(ε ξ)` vanishes unless `‖ξ‖ ≥ c / |ε|`, where
`⟨ξ⟩ ^ (-j) ≤ (|ε| / c) ^ j`. At a fixed `ξ` the rescaled symbols tend to `0`, so the little-o
bounds are dominated convergence, and the uniform bounds on the operators make the convergence
uniform on compact sets.

## Main declarations

* `BesselPotentialSpace.mollifierCLM`, with the symbol `BesselPotentialSpace.mollifierSymbol`
  (`BesselPotentialSpace.coeFn_fourier_toLp_mollifierCLM`) and the action on tempered distributions
  `BesselPotentialSpace.toDistr_mollifierCLM`.
* `BesselPotentialSpace.exists_norm_mollifierCLM_apply_le`,
  `BesselPotentialSpace.exists_norm_mollifierCLM_sub_inclusion_le`: smoothing and approximation.
* `BesselPotentialSpace.tendstoUniformlyOn_rpow_mul_norm_mollifierCLM`,
  `BesselPotentialSpace.tendstoUniformlyOn_rpow_neg_mul_norm_mollifierCLM_sub_inclusion`: the
  little-o bounds, uniformly on compact sets.
* `BesselPotentialSpace.lineDerivCLM_mollifierCLM`,
  `BesselPotentialSpace.besselPotential_toDistr_mollifierCLM`,
  `BesselPotentialSpace.inner_mollifierCLM_left`, `BesselPotentialSpace.mollifierCLM_conjPostcomp`:
  `J_ε` commutes with derivatives and Bessel potentials, is self-adjoint for real `θ`, and
  preserves real-valuedness when `θ (-η) = conj (θ η)`.
* `BesselPotentialSpace.norm_mollifierCLM_apply_le`,
  `BesselPotentialSpace.tendsto_mollifierCLM_self`: `‖J_ε u‖_{Hˢ} ≤ ‖θ‖_∞ ‖u‖_{Hˢ}`, and
  `J_ε u → u` in `Hˢ`.

## References

* J. L. Bona and R. Smith, *The initial-value problem for the Korteweg–de Vries equation*, Phil.
  Trans. R. Soc. Lond. A 278 (1975), 555–601, Lemma 5, for integer `s ≥ 3` on the line.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution Filter Topology
open FourierTransform
open scoped ENNReal BesselPotentialSpace ComplexConjugate InnerProductSpace SchwartzMap

namespace BesselPotentialSpace

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The symbols -/

/-- The symbol `⟨ξ⟩ ^ a θ(ε ξ)` of the mollifier `J_ε` from `Hˢ` to `H^{s+a}`, acting on weighted
Fourier transforms. For `ε = 0` and `a > 0` the function `⟨ξ⟩ ^ a θ 0` is in general unbounded, so
it is not the symbol of a bounded operator, and the value is `0` instead. -/
def mollifierSymbol (θ : 𝓢(E, ℂ)) (ε a : ℝ) (ξ : E) : ℂ :=
  if ε = 0 ∧ 0 < a then 0 else (((1 + ‖ξ‖ ^ 2) ^ (a / 2) : ℝ) : ℂ) * θ (ε • ξ)

/-- Except for `ε = 0` and `a > 0`, the mollifier symbol is `⟨ξ⟩ ^ a θ(ε ξ)`. -/
theorem mollifierSymbol_of_ne_zero_or_nonpos (θ : 𝓢(E, ℂ)) {ε a : ℝ} (h : ε ≠ 0 ∨ a ≤ 0) (ξ : E) :
    mollifierSymbol θ ε a ξ = (((1 + ‖ξ‖ ^ 2) ^ (a / 2) : ℝ) : ℂ) * θ (ε • ξ) :=
  ite_eq_right fun h' ↦ h.elim (fun h₁ ↦ h₁ h'.1) h'.2.not_ge

/-- The mollifier symbol is `0` by convention for `ε = 0` and `a > 0`. -/
@[simp]
theorem mollifierSymbol_zero_of_pos (θ : 𝓢(E, ℂ)) {a : ℝ} (ha : 0 < a) (ξ : E) :
    mollifierSymbol θ 0 a ξ = 0 :=
  ite_eq_left ⟨rfl, ha⟩

/-- For `a ≤ 0` the mollifier symbol is bounded by `sup ‖θ‖`. -/
private theorem norm_mollifierSymbol_le (θ : 𝓢(E, ℂ)) (ε : ℝ) {a : ℝ} (ha : a ≤ 0) (ξ : E) :
    ‖mollifierSymbol θ ε a ξ‖ ≤ SchwartzMap.seminorm ℝ 0 0 θ := by
  rw [mollifierSymbol_of_ne_zero_or_nonpos θ (.inr ha), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (TauCeti.one_add_norm_sq_rpow_le_one ξ ha)).trans
    (SchwartzMap.norm_le_seminorm ℝ θ _)

/-- The symbol bound behind smoothing, in a form valid for every `ε`: the factor
`min 1 (|ε| ^ a)` is `|ε| ^ a` when `|ε| ≤ 1` and `a ≥ 0`. -/
private theorem exists_min_mul_norm_mollifierSymbol_le (θ : 𝓢(E, ℂ)) (a : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ ε ξ, min 1 (|ε| ^ a) * ‖mollifierSymbol θ ε a ξ‖ ≤ C := by
  have hw : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (a / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _
  -- The weight `⟨·⟩ ^ a θ` is a Schwartz function, so it is bounded.
  set θ' : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (a / 2) : ℝ) : ℂ)) θ
  have hθ' (η : E) : (1 + ‖η‖ ^ 2) ^ (a / 2) * ‖θ η‖ ≤ SchwartzMap.seminorm ℝ 0 0 θ' := by
    have h := SchwartzMap.norm_le_seminorm ℝ θ' η
    rwa [SchwartzMap.smulLeftCLM_apply_apply hw, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h
  refine ⟨max (SchwartzMap.seminorm ℝ 0 0 θ') (SchwartzMap.seminorm ℝ 0 0 θ),
    le_max_of_le_left (by positivity), fun ε ξ ↦ ?_⟩
  rcases eq_or_ne ε 0 with rfl | hε
  · rcases le_or_gt a 0 with ha | ha
    · exact (mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)).trans
        ((norm_mollifierSymbol_le θ 0 ha ξ).trans (le_max_right _ _))
    · simp [ha]
  · refine le_max_of_le_left (le_trans ?_ (hθ' (ε • ξ)))
    rw [mollifierSymbol_of_ne_zero_or_nonpos θ (.inl hε), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    gcongr
    exact TauCeti.min_mul_one_add_norm_sq_rpow_le_one_add_norm_smul_sq_rpow hε a ξ

/-- For `a ≥ 0` and `|ε| ≤ 1` the mollifier symbol is at most `C |ε| ^ (-a)`. -/
private theorem exists_norm_mollifierSymbol_le (θ : 𝓢(E, ℂ)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ C, 0 ≤ C ∧ ∀ ε, |ε| ≤ 1 → ∀ ξ, ‖mollifierSymbol θ ε a ξ‖ ≤ C * |ε| ^ (-a) := by
  obtain ⟨C, hC₀, hC⟩ := exists_min_mul_norm_mollifierSymbol_le θ a
  refine ⟨C, hC₀, fun ε hε ξ ↦ ?_⟩
  have h := hC ε ξ
  rw [min_eq_right (Real.rpow_le_one (abs_nonneg ε) hε ha)] at h
  rcases eq_or_ne ε 0 with rfl | hε₀
  · rcases ha.eq_or_lt with rfl | ha
    · simpa using h
    · rw [mollifierSymbol_zero_of_pos θ ha, norm_zero]
      positivity
  · have hpos : 0 < |ε| ^ a := Real.rpow_pos_of_pos (abs_pos.2 hε₀) a
    rwa [Real.rpow_neg (abs_nonneg ε), ← div_eq_mul_inv, le_div_iff₀' hpos]

/-- The symbol bound behind approximation: if `θ = 1` near `0`, then
`⟨ξ⟩ ^ (-j) ‖θ(ε ξ) - 1‖ ≤ C |ε| ^ j`. -/
private theorem exists_norm_sub_one_mul_rpow_le {θ : 𝓢(E, ℂ)} (hθ : ∀ᶠ η in 𝓝 0, θ η = 1) {j : ℝ}
    (hj : 0 ≤ j) :
    ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (ξ : E),
      (1 + ‖ξ‖ ^ 2) ^ (-j / 2) * ‖θ (ε • ξ) - 1‖ ≤ C * |ε| ^ j := by
  obtain ⟨c, hc, hcθ⟩ := Metric.eventually_nhds_iff.1 hθ
  refine ⟨(SchwartzMap.seminorm ℝ 0 0 θ + 1) * (c⁻¹) ^ j, by positivity, fun ε ξ ↦ ?_⟩
  by_cases h : ‖ε • ξ‖ < c
  · rw [hcθ (by simpa using h), sub_self, norm_zero, mul_zero]
    positivity
  · rw [not_lt, norm_smul, Real.norm_eq_abs] at h
    have hε : 0 < |ε| := (abs_nonneg ε).lt_of_ne fun h₀ ↦ by
      rw [← h₀, zero_mul] at h
      exact hc.not_ge h
    have hw : (1 + ‖ξ‖ ^ 2) ^ (-j / 2) ≤ (c⁻¹ * |ε|) ^ j := by
      have hξ : (c⁻¹ * |ε|)⁻¹ ≤ ‖ξ‖ := by
        rw [mul_inv, inv_inv, ← div_eq_mul_inv, div_le_iff₀' hε]
        exact h
      calc (1 + ‖ξ‖ ^ 2) ^ (-j / 2) ≤ (((c⁻¹ * |ε|)⁻¹) ^ 2) ^ (-j / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity)
              ((pow_le_pow_left₀ (by positivity) hξ 2).trans (by linarith)) (by linarith)
        _ = (c⁻¹ * |ε|) ^ j := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            congr 1
            push_cast
            ring
    have hb : ‖θ (ε • ξ) - 1‖ ≤ SchwartzMap.seminorm ℝ 0 0 θ + 1 :=
      (norm_sub_le _ _).trans (by simpa using SchwartzMap.norm_le_seminorm ℝ θ (ε • ξ))
    calc (1 + ‖ξ‖ ^ 2) ^ (-j / 2) * ‖θ (ε • ξ) - 1‖
        ≤ (c⁻¹ * |ε|) ^ j * (SchwartzMap.seminorm ℝ 0 0 θ + 1) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem memLp_mollifierSymbol (θ : 𝓢(E, ℂ)) (ε a : ℝ) :
    MemLp (mollifierSymbol θ ε a) ∞ volume := by
  by_cases h : ε = 0 ∧ 0 < a
  · rw [show mollifierSymbol θ ε a = 0 from funext fun ξ ↦ ite_eq_left h]
    exact MemLp.zero
  · have h' : ε ≠ 0 ∨ a ≤ 0 := by rwa [not_and_or, not_lt] at h
    obtain ⟨C, -, hC⟩ := exists_min_mul_norm_mollifierSymbol_le θ a
    refine memLp_top_of_bound ?_ (max (SchwartzMap.seminorm ℝ 0 0 θ) ((min 1 (|ε| ^ a))⁻¹ * C))
      (.of_forall fun ξ ↦ ?_)
    · rw [funext (mollifierSymbol_of_ne_zero_or_nonpos θ h')]
      exact ((TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _).1.continuous.mul
        (by fun_prop)).aestronglyMeasurable
    · rcases h' with hε | ha
      · refine le_max_of_le_right ?_
        rw [← div_eq_inv_mul, le_div_iff₀' (lt_min one_pos (Real.rpow_pos_of_pos (abs_pos.2 hε) a))]
        exact hC ε ξ
      · exact le_max_of_le_left (norm_mollifierSymbol_le θ ε ha ξ)

/-! ### The mollifiers -/

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] {r s t : ℝ}

/-- The **mollifier** `J_ε : Hˢ → Hʳ`, the Fourier multiplier with symbol `θ(ε ξ)` for a scalar
Schwartz function `θ` (`BesselPotentialSpace.toDistr_mollifierCLM`). It is defined for all real `ε`,
`r` and `s`; for `ε = 0` and `r > s`, where the multiplier does not map `Hˢ` to `Hʳ`, it is `0`. -/
def mollifierCLM (θ : 𝓢(E, ℂ)) (ε r s : ℝ) : H^{s}(E, F) →L[ℂ] H^{r}(E, F) :=
  fourierMultiplierLinftyCLM r s ((memLp_mollifierSymbol θ ε (r - s)).toLp _)

/-- The weighted Fourier transform of `J_ε u ∈ Hʳ` is `⟨ξ⟩ ^ (r - s) θ(ε ξ)` times that of
`u ∈ Hˢ`. -/
theorem coeFn_fourier_toLp_mollifierCLM (θ : 𝓢(E, ℂ)) (ε : ℝ) (u : H^{s}(E, F)) :
    ⇑(𝓕 (mollifierCLM θ ε r s u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ mollifierSymbol θ ε (r - s) ξ • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  filter_upwards [coeFn_fourier_toLp_fourierMultiplierLinftyCLM (r := r)
      ((memLp_mollifierSymbol θ ε (r - s)).toLp _) u,
    (memLp_mollifierSymbol θ ε (r - s)).coeFn_toLp] with ξ h₁ h₂
  rw [← h₂]
  exact h₁

/-- On tempered distributions `J_ε` is the Fourier multiplier with symbol `θ(ε ξ)`. -/
theorem toDistr_mollifierCLM (θ : 𝓢(E, ℂ)) {ε : ℝ} (h : ε ≠ 0 ∨ r ≤ s) (u : H^{s}(E, F)) :
    (mollifierCLM θ ε r s u).toDistr = fourierMultiplierCLM F (fun ξ ↦ θ (ε • ξ)) u.toDistr := by
  have hg : (fun ξ : E ↦ θ (ε • ξ)).HasTemperateGrowth := by fun_prop
  have hm : MemLp (fun ξ : E ↦ θ (ε • ξ)) ∞ volume :=
    memLp_top_of_bound hg.1.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 θ)
      (.of_forall fun ξ ↦ SchwartzMap.norm_le_seminorm ℝ θ _)
  -- Both sides are the element of `Hˢ` whose `L²` part is the multiplier applied to that of `u`.
  set v : H^{s}(E, F) := fourierMultiplierLinftyCLM s s (hm.toLp _) u
  have hv : v.toDistr = fourierMultiplierCLM F (fun ξ ↦ θ (ε • ξ)) u.toDistr := by
    rw [← besselPotential_neg_toLp_eq, toLp_fourierMultiplierLinftyCLM,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq (hg := hg) (hg' := hm),
      besselPotential_fourierMultiplierCLM hg, besselPotential_neg_toLp_eq]
  rw [← hv]
  refine (toDistr_eq_of_fourier_toLp_ae_eq ?_).symm
  filter_upwards [coeFn_fourier_toLp_mollifierCLM (r := r) θ ε u,
    coeFn_fourier_toLp_fourierMultiplierLinftyCLM (r := s) (hm.toLp _) u, hm.coeFn_toLp]
    with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_smul, mollifierSymbol_of_ne_zero_or_nonpos θ (h.imp_right sub_nonpos.2)]

/-! ### Structure -/

/-- The mollifiers `Hˢ → Hʳ` and `Hˢ → Hᵗ`, `t ≤ r`, agree. -/
theorem inclusion_mollifierCLM (θ : 𝓢(E, ℂ)) {ε : ℝ} (htr : t ≤ r) (h : ε ≠ 0 ∨ r ≤ s)
    (u : H^{s}(E, F)) :
    inclusion htr (mollifierCLM θ ε r s u) = mollifierCLM θ ε t s u :=
  ext (by rw [toDistr_inclusion, toDistr_mollifierCLM θ h,
    toDistr_mollifierCLM θ (h.imp_right htr.trans)])

/-- The mollifier `Hˢ → Hʳ` is the restriction of the mollifier `Hᵗ → Hʳ`, `t ≤ s`. -/
theorem mollifierCLM_inclusion (θ : 𝓢(E, ℂ)) {ε : ℝ} (hts : t ≤ s) (h : ε ≠ 0 ∨ r ≤ t)
    (u : H^{s}(E, F)) :
    mollifierCLM θ ε r t (inclusion hts u) = mollifierCLM θ ε r s u :=
  ext (by rw [toDistr_mollifierCLM θ h, toDistr_inclusion,
    toDistr_mollifierCLM θ (h.imp_right fun hrt ↦ hrt.trans hts)])

/-- Mollifiers commute with directional derivatives: `∂_v J_ε u = J_ε ∂_v u`. -/
theorem lineDerivCLM_mollifierCLM (θ : 𝓢(E, ℂ)) (ε : ℝ) (v : E) (u : H^{s + 1}(E, F)) :
    lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v (mollifierCLM θ ε (r + 1) (s + 1) u) =
      mollifierCLM θ ε r s (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v u) := by
  refine ext_of_fourier_toLp_ae_eq ?_
  filter_upwards [coeFn_fourier_toLp_lineDerivCLM v (mollifierCLM θ ε (r + 1) (s + 1) u),
    coeFn_fourier_toLp_mollifierCLM (r := r + 1) θ ε u,
    coeFn_fourier_toLp_mollifierCLM (r := r) θ ε
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top v u),
    coeFn_fourier_toLp_lineDerivCLM v u] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, add_sub_add_right_eq_sub, smul_comm]

/-- Mollifiers commute with the Bessel potentials: `Λᵗ J_ε u = J_ε Λᵗ u` for every real `t`. -/
theorem besselPotential_toDistr_mollifierCLM (θ : 𝓢(E, ℂ)) {ε : ℝ} (h : ε ≠ 0 ∨ r ≤ s) (t : ℝ)
    (u : H^{s}(E, F)) :
    besselPotential E F t (mollifierCLM θ ε r s u).toDistr =
      fourierMultiplierCLM F (fun ξ ↦ θ (ε • ξ)) (besselPotential E F t u.toDistr) := by
  rw [toDistr_mollifierCLM θ h, besselPotential_fourierMultiplierCLM (by fun_prop)]

/-- For real-valued `θ` the mollifier is self-adjoint on every `Hˢ`, in particular on `L² = H⁰`. -/
theorem inner_mollifierCLM_left {θ : 𝓢(E, ℂ)} (hθ : ∀ η, conj (θ η) = θ η) (ε : ℝ)
    (u v : H^{s}(E, F)) :
    ⟪mollifierCLM θ ε s s u, v⟫_ℂ = ⟪u, mollifierCLM θ ε s s v⟫_ℂ := by
  refine inner_fourierMultiplierLinftyCLM_left (Lp.ext ?_) u v
  filter_upwards [Lp.coeFn_star ((memLp_mollifierSymbol θ ε (s - s)).toLp _),
    (memLp_mollifierSymbol θ ε (s - s)).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.star_apply, h₂, mollifierSymbol_of_ne_zero_or_nonpos θ (.inr (sub_self s).le),
    Complex.star_def, map_mul, Complex.conj_ofReal, hθ]

/-- If `θ (-η) = conj (θ η)`, for instance if `θ` is real and even, the mollifier commutes with a
conjugate-linear map applied to the values. So it commutes with complex conjugation, and maps
real-valued functions to real-valued functions. -/
theorem mollifierCLM_conjPostcomp {θ : 𝓢(E, ℂ)} (hθ : ∀ η, conj (θ (-η)) = θ η) (ε : ℝ)
    (L : F →L⋆[ℂ] G) (u : H^{s}(E, F)) :
    mollifierCLM θ ε r s (conjPostcomp E s 2 L u) =
      conjPostcomp E r 2 L (mollifierCLM θ ε r s u) :=
  fourierMultiplierLinftyCLM_conjPostcomp
    (Lp.ae_eq_conj_neg_of_ae_eq (memLp_mollifierSymbol θ ε (r - s)).coeFn_toLp fun ξ ↦ by
      unfold mollifierSymbol
      split_ifs
      · rw [map_zero]
      · rw [norm_neg, map_mul, Complex.conj_ofReal, smul_neg, hθ]) L u

/-! ### Smoothing and approximation -/

/-- The mollifiers are bounded by `sup ‖θ‖` from `Hˢ` to `Hʳ`, `r ≤ s`, uniformly in `ε`. -/
theorem norm_mollifierCLM_apply_le (θ : 𝓢(E, ℂ)) (h : r ≤ s) (ε : ℝ) (u : H^{s}(E, F)) :
    ‖mollifierCLM θ ε r s u‖ ≤ SchwartzMap.seminorm ℝ 0 0 θ * ‖u‖ :=
  norm_le_of_fourier_toLp (by
    filter_upwards [coeFn_fourier_toLp_mollifierCLM (r := r) θ ε u] with ξ hξ
    rw [hξ, norm_smul]
    gcongr
    exact norm_mollifierSymbol_le θ ε (sub_nonpos.2 h) ξ)

variable (F) in
/-- **Smoothing.** For `j ≥ 0` there is `C`, depending only on `θ` and `j`, such that
`‖J_ε u‖_{H^{s+j}} ≤ C |ε| ^ (-j) ‖u‖_{Hˢ}` for every real `s` and `|ε| ≤ 1`. -/
theorem exists_norm_mollifierCLM_apply_le (θ : 𝓢(E, ℂ)) {j : ℝ} (hj : 0 ≤ j) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃r s : ℝ⦄, r - s = j → ∀ ⦃ε : ℝ⦄, |ε| ≤ 1 → ∀ u : H^{s}(E, F),
      ‖mollifierCLM θ ε r s u‖ ≤ C * |ε| ^ (-j) * ‖u‖ := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_mollifierSymbol_le θ hj
  refine ⟨C, hC₀, fun r s hrs ε hε u ↦ norm_le_of_fourier_toLp ?_⟩
  filter_upwards [coeFn_fourier_toLp_mollifierCLM (r := r) θ ε u] with ξ hξ
  rw [hξ, norm_smul, hrs]
  gcongr
  exact hC ε hε ξ

/-- The weighted Fourier transform of `J_ε u - u ∈ Hʳ`, for `r ≤ s`. -/
private theorem coeFn_fourier_toLp_mollifierCLM_sub_inclusion (θ : 𝓢(E, ℂ)) (h : r ≤ s) (ε : ℝ)
    (u : H^{s}(E, F)) :
    ⇑(𝓕 (mollifierCLM θ ε r s u - inclusion h u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ ((((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) * (θ (ε • ξ) - 1)) •
        (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ := by
  rw [toLp_sub, fourier_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 (mollifierCLM θ ε r s u).toLp : Lp F 2 (volume : Measure E))
      (𝓕 (inclusion h u).toLp), coeFn_fourier_toLp_inclusion h u,
    coeFn_fourier_toLp_mollifierCLM (r := r) θ ε u] with ξ h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃, ← sub_smul,
    mollifierSymbol_of_ne_zero_or_nonpos θ (.inr (sub_nonpos.2 h)), mul_sub_one]

variable (F) in
/-- **Approximation.** If `θ = 1` near `0`, then for every `j` there is `C`, depending only on `θ`
and `j`, such that `‖J_ε u - u‖_{H^{s-j}} ≤ C |ε| ^ j ‖u‖_{Hˢ}` for all real `s` and `ε`. The
hypotheses `r ≤ s` and `s - r = j` hold only for `j ≥ 0`. -/
theorem exists_norm_mollifierCLM_sub_inclusion_le {θ : 𝓢(E, ℂ)} (hθ : ∀ᶠ η in 𝓝 0, θ η = 1)
    (j : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃r s : ℝ⦄ (h : r ≤ s), s - r = j → ∀ (ε : ℝ) (u : H^{s}(E, F)),
      ‖mollifierCLM θ ε r s u - inclusion h u‖ ≤ C * |ε| ^ j * ‖u‖ := by
  rcases lt_or_ge j 0 with hj | hj
  · exact ⟨0, le_rfl, fun r s h hrs ↦ absurd (hrs ▸ sub_nonneg.2 h) hj.not_ge⟩
  obtain ⟨C, hC₀, hC⟩ := exists_norm_sub_one_mul_rpow_le hθ hj
  refine ⟨C, hC₀, fun r s h hrs ε u ↦ norm_le_of_fourier_toLp ?_⟩
  filter_upwards [coeFn_fourier_toLp_mollifierCLM_sub_inclusion θ h ε u] with ξ hξ
  rw [hξ, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show r - s = -j by linarith]
  exact mul_le_mul_of_nonneg_right (hC ε ξ) (norm_nonneg _)

/-- If `θ 0 = 1`, then `J_ε u → u` in `Hˢ` as `ε → 0`, for every `u ∈ Hˢ`. -/
theorem tendsto_mollifierCLM_self {θ : 𝓢(E, ℂ)} (hθ : θ 0 = 1) (u : H^{s}(E, F)) :
    Tendsto (fun ε ↦ mollifierCLM θ ε s s u) (𝓝 0) (𝓝 u) := by
  obtain ⟨w, hw, hlim⟩ := exists_besselPotential_fourierMultiplierCLM_eq_and_norm_le_and_tendsto s θ
    hθ u.bessel_toDistr_eq_toLp
  have h := ((toLpₗᵢ E F s 2).symm.continuous.tendsto _).comp hlim
  rw [toLpₗᵢ_symm_apply_eq_ofLp, ofLp_toLp] at h
  refine h.congr fun ε ↦ ext ?_
  rw [Function.comp_apply, toLpₗᵢ_symm_apply_eq_ofLp, toDistr_ofLp, ← (hw ε).1,
    toDistr_mollifierCLM θ (.inr le_rfl)]
  simp

/-! ### The little-o bounds -/

/-- Let the operators `T ε` multiply the weighted Fourier transforms by `σ ε`. If the symbols
`c ε σ ε` are uniformly bounded and tend to `0` pointwise as `ε → 0`, then `c ε ‖T ε u‖ → 0`
uniformly for `u` in a compact subset of `Hˢ`. -/
private theorem tendstoUniformlyOn_mul_norm_of_symbol {c : ℝ → ℝ} (hc : ∀ ε, 0 ≤ c ε)
    {T : ℝ → H^{s}(E, F) →L[ℂ] H^{r}(E, F)} {σ : ℝ → E → ℂ}
    (hσ : ∀ ε, AEStronglyMeasurable (σ ε) volume)
    (hT : ∀ ε u, ⇑(𝓕 (T ε u).toLp : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ σ ε ξ • (𝓕 u.toLp : Lp F 2 (volume : Measure E)) ξ)
    {C : ℝ} (hC : ∀ ε ξ, c ε * ‖σ ε ξ‖ ≤ C)
    (hlim : ∀ ξ, Tendsto (fun ε ↦ c ε * ‖σ ε ξ‖) (𝓝 0) (𝓝 0))
    {K : Set (H^{s}(E, F))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun ε u ↦ c ε * ‖T ε u‖) 0 (𝓝 0) K := by
  have hnorm (ε : ℝ) (ξ : E) : ‖(c ε : ℂ) * σ ε ξ‖ = c ε * ‖σ ε ξ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc ε)]
  have hC₀ : 0 ≤ C := (mul_nonneg (hc 0) (norm_nonneg _)).trans (hC 0 0)
  have hm (ε : ℝ) : MemLp (fun ξ ↦ (c ε : ℂ) * σ ε ξ) ∞ volume :=
    memLp_top_of_bound ((hσ ε).const_mul _) C (.of_forall fun ξ ↦ (hnorm ε ξ).trans_le (hC ε ξ))
  have hmC (ε : ℝ) : ‖(hm ε).toLp _‖ ≤ C := Lp.norm_le_of_ae_bound_top hC₀ (by
    filter_upwards [(hm ε).coeFn_toLp] with ξ hξ
    rw [hξ, hnorm]
    exact hC ε ξ)
  -- `c ε T ε` is the multiplier `A ε` with the bounded symbol `c ε σ ε`.
  set A : ℝ → H^{s}(E, F) →L[ℂ] H^{r}(E, F) := fun ε ↦
    fourierMultiplierLinftyCLM r s ((hm ε).toLp _)
  have hA (ε : ℝ) (u : H^{s}(E, F)) : A ε u = (c ε : ℂ) • T ε u := by
    refine ext_of_fourier_toLp_ae_eq ?_
    rw [toLp_smul, fourier_smul]
    filter_upwards [hT ε u, (hm ε).coeFn_toLp,
      coeFn_fourier_toLp_fourierMultiplierLinftyCLM (r := r) ((hm ε).toLp _) u,
      Lp.coeFn_smul (c ε : ℂ) (𝓕 (T ε u).toLp : Lp F 2 (volume : Measure E))] with ξ h₁ h₂ h₃ h₄
    rw [h₃, h₂, h₄, Pi.smul_apply, h₁, smul_smul]
  have h₀ (u : H^{s}(E, F)) : fourierMultiplierLinftyCLM r s (0 : Lp ℂ ∞ (volume : Measure E)) u =
      (0 : H^{s}(E, F) →L[ℂ] H^{r}(E, F)) u :=
    norm_le_zero_iff.1 ((norm_fourierMultiplierLinftyCLM_apply_le _ u).trans (by simp))
  have hu := ContinuousLinearMap.tendstoUniformlyOn_of_isCompact (A := A) (A₀ := 0) (l := 𝓝 0)
    (C := C) (fun ε ↦ ContinuousLinearMap.opNorm_le_bound _ hC₀ fun u ↦
      (norm_fourierMultiplierLinftyCLM_apply_le _ u).trans
        (mul_le_mul_of_nonneg_right (hmC ε) (norm_nonneg u)))
    (fun u ↦ by
      rw [← h₀]
      refine tendsto_fourierMultiplierLinftyCLM_apply (fun ε ↦ (hm ε).coeFn_toLp)
        (.of_forall hmC) ?_ u
      filter_upwards [Lp.coeFn_zero ℂ ∞ (volume : Measure E)] with ξ hξ
      rw [hξ, Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
      simpa only [hnorm] using hlim ξ) hK
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  simpa [hA, norm_smul, abs_of_nonneg (hc _)] using hu

/-- **The little-o bound for smoothing.** For `j > 0`, `|ε| ^ j ‖J_ε u‖_{H^{s+j}} → 0` as `ε → 0`,
uniformly for `u` in a compact subset of `Hˢ`. -/
theorem tendstoUniformlyOn_rpow_mul_norm_mollifierCLM (θ : 𝓢(E, ℂ)) {j : ℝ} (hj : 0 < j)
    (hrs : r - s = j) {K : Set (H^{s}(E, F))} (hK : IsCompact K) :
    TendstoUniformlyOn (fun ε u ↦ |ε| ^ j * ‖mollifierCLM θ ε r s u‖) 0 (𝓝 0) K := by
  subst hrs
  obtain ⟨C, -, hC⟩ := exists_min_mul_norm_mollifierSymbol_le θ (r - s)
  -- The factor `min 1 (|ε| ^ j)`, equal to `|ε| ^ j` for `|ε| ≤ 1`, gives a bound for all `ε`.
  refine (tendstoUniformlyOn_mul_norm_of_symbol (c := fun ε ↦ min 1 (|ε| ^ (r - s)))
    (fun ε ↦ by positivity) (fun ε ↦ (memLp_mollifierSymbol θ ε (r - s)).aestronglyMeasurable)
    (coeFn_fourier_toLp_mollifierCLM θ) hC (fun ξ ↦ ?_) hK).congr ?_
  · have h : Tendsto (fun ε : ℝ ↦ |ε| ^ (r - s) *
        ((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) * SchwartzMap.seminorm ℝ 0 0 θ)) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ ↦ |ε| ^ (r - s)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hj.ne'] using
          (continuous_abs.rpow_const fun _ ↦ .inr hj.le).tendsto (0 : ℝ)
      simpa using h.mul_const _
    refine squeeze_zero (fun ε ↦ by positivity) (fun ε ↦ ?_) h
    gcongr
    · exact min_le_right _ _
    · unfold mollifierSymbol
      split_ifs
      · rw [norm_zero]
        positivity
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact SchwartzMap.norm_le_seminorm ℝ θ _
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε u _
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hε
    simp only [min_eq_right (Real.rpow_le_one (abs_nonneg ε) hε.le hj.le)]

/-- For `j > 0` and `u ∈ Hˢ`, `‖J_ε u‖_{H^{s+j}} = o(|ε| ^ (-j))` as `ε → 0`. -/
theorem tendsto_rpow_mul_norm_mollifierCLM (θ : 𝓢(E, ℂ)) {j : ℝ} (hj : 0 < j) (hrs : r - s = j)
    (u : H^{s}(E, F)) :
    Tendsto (fun ε ↦ |ε| ^ j * ‖mollifierCLM θ ε r s u‖) (𝓝 0) (𝓝 0) :=
  tendstoUniformlyOn_singleton_iff_tendsto.1
    (tendstoUniformlyOn_rpow_mul_norm_mollifierCLM θ hj hrs isCompact_singleton)

/-- **The little-o bound for approximation.** If `θ = 1` near `0`, then for `j ≥ 0`
`|ε| ^ (-j) ‖J_ε u - u‖_{H^{s-j}} → 0` as `ε → 0`, uniformly for `u` in a compact subset of `Hˢ`. -/
theorem tendstoUniformlyOn_rpow_neg_mul_norm_mollifierCLM_sub_inclusion {θ : 𝓢(E, ℂ)}
    (hθ : ∀ᶠ η in 𝓝 0, θ η = 1) {j : ℝ} (h : r ≤ s) (hrs : s - r = j) {K : Set (H^{s}(E, F))}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun ε u ↦ |ε| ^ (-j) * ‖mollifierCLM θ ε r s u - inclusion h u‖) 0 (𝓝 0)
      K := by
  subst hrs
  obtain ⟨C, hC₀, hC⟩ := exists_norm_sub_one_mul_rpow_le hθ (sub_nonneg.2 h)
  refine (tendstoUniformlyOn_mul_norm_of_symbol (c := fun ε ↦ |ε| ^ (-(s - r)))
    (T := fun ε ↦ mollifierCLM θ ε r s - inclusion h)
    (σ := fun ε ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((r - s) / 2) : ℝ) : ℂ) * (θ (ε • ξ) - 1))
    (C := C) (fun ε ↦ by positivity)
    (fun ε ↦ ((TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _).1.continuous.mul
      (by fun_prop)).aestronglyMeasurable)
    (fun ε u ↦ by
      rw [_root_.sub_apply]
      exact coeFn_fourier_toLp_mollifierCLM_sub_inclusion θ h ε u)
    (fun ε ξ ↦ ?_) (fun ξ ↦ ?_) hK).congr (.of_forall fun ε u _ ↦ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (abs_nonneg ε), ← neg_sub s r]
    exact inv_mul_le_of_le_mul₀ (by positivity) hC₀ ((hC ε ξ).trans_eq (mul_comm _ _))
  · -- For fixed `ξ` the symbol vanishes as soon as `ε ξ` is close to `0`.
    have hε : Tendsto (fun ε : ℝ ↦ ε • ξ) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ ξ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε.eventually hθ] with ε hε
    rw [hε, sub_self, mul_zero, norm_zero, mul_zero]
  · simp only [_root_.sub_apply]

/-- If `θ = 1` near `0`, then `‖J_ε u - u‖_{H^{s-j}} = o(|ε| ^ j)` as `ε → 0`, for `j ≥ 0` and
`u ∈ Hˢ`. -/
theorem tendsto_rpow_neg_mul_norm_mollifierCLM_sub_inclusion {θ : 𝓢(E, ℂ)}
    (hθ : ∀ᶠ η in 𝓝 0, θ η = 1) {j : ℝ} (h : r ≤ s) (hrs : s - r = j) (u : H^{s}(E, F)) :
    Tendsto (fun ε ↦ |ε| ^ (-j) * ‖mollifierCLM θ ε r s u - inclusion h u‖) (𝓝 0) (𝓝 0) :=
  tendstoUniformlyOn_singleton_iff_tendsto.1
    (tendstoUniformlyOn_rpow_neg_mul_norm_mollifierCLM_sub_inclusion hθ h hrs isCompact_singleton)

/-! ### Band-limited functions -/

/-- If `θ = 1` on the ball of radius `c` and `u ∈ Hˢ` has only frequencies `‖ξ‖ ≤ N`, then
`J_ε u = u` as soon as `|ε| N ≤ c`. -/
theorem mollifierCLM_eq_self_of_truncationCLM_eq {θ : 𝓢(E, ℂ)} {c N ε : ℝ}
    (hθ : ∀ η ∈ Metric.closedBall (0 : E) c, θ η = 1) (hε : |ε| * N ≤ c) {u : H^{s}(E, F)}
    (hu : truncationCLM N s s u = u) : mollifierCLM θ ε s s u = u := by
  refine ext_of_fourier_toLp_ae_eq ?_
  have h := coeFn_fourier_toLp_truncationCLM (r := s) N u
  rw [hu] at h
  filter_upwards [coeFn_fourier_toLp_mollifierCLM (r := s) θ ε u, h] with ξ h₁ h₂
  rw [h₁]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : E) N
  · have hξc : ε • ξ ∈ Metric.closedBall (0 : E) c := by
      rw [mem_closedBall_zero_iff] at hξ ⊢
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hξ (abs_nonneg ε)).trans hε
    rw [mollifierSymbol_of_ne_zero_or_nonpos θ (.inr (sub_self s).le), hθ _ hξc]
    simp
  · rw [h₂, truncationSymbol_of_notMem hξ, zero_smul, smul_zero]

end BesselPotentialSpace
