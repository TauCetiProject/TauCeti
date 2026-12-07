/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Translate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Recentring
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing
import TauCeti.MeasureTheory.Group.Measure

/-!
# Uniformly bounded right inverses along the pair of pants pre-glued at a recentred output end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`φ_c(ζ) = φ'_∞(ζ) + (c, 0)` recentred at `c`. Let `u` solve the Floer equation there and converge
along the recentred output end to an orbit `x`, and let `v` be a Floer cylinder breaking off there.
Gluing the broken configuration starts from the map `w_R = preglueAffineEnd c 1 ∞ x u v R`
pre-glued at the recentred output end (`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the
height `R - 1` of the recentred end and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton
iteration that corrects `w_R` to a solution needs a right inverse of the linearized operator
`D_{w_R} : W^{1,2}_0(S) → L²(S)` of the cylindrical weight whose norm does not depend on `R`.

This file proves that if `D_u` and the linearized operator `D_v` of the end datum along `v` have
bounded right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd` in the
namespace `TauCeti.SymplecticForm`). This is the counterpart for a recentred output end of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`, in the same
namespace, and it is derived from it.

* **The recentred band chart.** The recentred end chart is the conformal band chart of the
  standard output end moved by `(c, 0)` (`TauCeti.ConformalBandChart.translate`). The linear gluing
  estimate for a cylinder glued into an end with a band chart,
  `TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`, applies
  to it, with the transfer along it cut off beyond the height `1` of the recentred end.
* **Reading the data in the standard chart.** The cut-off translation `ψ = Φ_c`
  (`TauCeti.Floer.exchangeMap`) maps `S` to itself, is the identity near the punctures `0`, `1` and
  the translation by `(c, 0)` far out on the output end. The data, `u` and the pre-glued map read
  through `ψ` are therefore pair-of-pants data, a solution far out on the standard output end and
  the pre-glued pair of pants of `u ∘ ψ` there, to which the gluing estimates of the pre-glued pair
  of pants apply
  (`TauCeti.SymplecticForm.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`).
* **The weight.** The weight `ρ` enters the coefficient field on conformal jets only through the
  factor `ρ^(-1/2)` of its zeroth-order part, and the jet coefficient of the transfer only through
  the factor `√ρ` of the value of a jet, so the coefficient field read along a chart does not depend
  on the weight
  (`firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq` in the namespace
  `TauCeti.ConformalBandChart`). Read in the recentred chart, the data are thus exactly the data
  read through `ψ` in the standard chart. Off the chart, translating the data changes their
  coefficient field only through the ratio of the weights
  (`norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le` in the namespace
  `TauCeti.SymplecticForm`), which tends to `1` far out
  (`TauCeti.Floer.tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the family
  behind the commutativity of the product.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_ofReal_add_one_mul)
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-! ### The cylindrical weight far out -/

/-- **Far out, a translation barely changes the cylindrical weight.** For every `v`, the ratio
`√ρ(z) / √ρ(z + v)` of the cylindrical weight tends to `1` as `z → ∞`: in complex notation both
`|z|² ρ(z)` and `|z|² ρ(z + v)` tend to `2`. -/
theorem tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add (v : ℝ × ℝ) :
    Tendsto (fun z ↦ √(cylindricalWeight z) / √(cylindricalWeight (z + v)))
      (cocompact (ℝ × ℝ)) (𝓝 1) := by
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have he : Tendsto e (cocompact (ℝ × ℝ)) (Bornology.cobounded ℂ) := by
    rw [Metric.cobounded_eq_cocompact, ← e.toHomeomorph.map_cocompact]
    exact tendsto_map
  have hinv : Tendsto (fun z ↦ (e z)⁻¹) (cocompact (ℝ × ℝ)) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp he
  have hne : ∀ᶠ z in cocompact (ℝ × ℝ), e z ≠ 0 :=
    he.eventually (Bornology.eventually_ne_cobounded 0)
  -- `|Z|² / |Z + a|² → 1`, since `Z + a = Z (1 + a / Z)`.
  have key (a : ℂ) : Tendsto (fun z ↦ Complex.normSq (e z) * (Complex.normSq (e z + a))⁻¹)
      (cocompact (ℝ × ℝ)) (𝓝 1) := by
    have hc : Continuous fun w : ℂ ↦ Complex.normSq (1 + a * w) :=
      Complex.continuous_normSq.comp (continuous_const.add (continuous_const.mul continuous_id))
    have h := ((hc.tendsto 0).comp hinv).inv₀ (by simp)
    simp only [mul_zero, add_zero, map_one, inv_one] at h
    refine h.congr' (hne.mono fun z hz ↦ ?_)
    have hz' : Complex.normSq (e z) ≠ 0 := by simpa using hz
    simp only [comp_apply]
    rw [show e z + a = e z * (1 + a * (e z)⁻¹) by field_simp, map_mul, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ hz', one_mul]
  -- `|Z|² ρ(z + w) → 2`.
  have hρ (w : ℝ × ℝ) : Tendsto (fun z ↦ Complex.normSq (e z) * cylindricalWeight (z + w))
      (cocompact (ℝ × ℝ)) (𝓝 2) := by
    have h := (key (e w)).add (key (e w - 1))
    rw [one_add_one_eq_two] at h
    refine h.congr fun z ↦ ?_
    have hzw : Complex.equivRealProdCLM.symm (z + w) = e z + e w := map_add e z w
    rw [cylindricalWeight_apply, hzw, mul_add, add_sub_assoc]
  have h0 := hρ 0
  simp only [add_zero] at h0
  have h2 : (0 : ℝ) < √2 := by positivity
  have hdiv := ((Real.continuous_sqrt.tendsto 2).comp h0).div
    ((Real.continuous_sqrt.tendsto 2).comp (hρ v)) h2.ne'
  rw [div_self h2.ne'] at hdiv
  refine hdiv.congr' (hne.mono fun z hz ↦ ?_)
  have hz' : √(Complex.normSq (e z)) ≠ 0 := Real.sqrt_ne_zero'.2 (Complex.normSq_pos.2 hz)
  simp only [Pi.div_apply, comp_apply]
  rw [Real.sqrt_mul (Complex.normSq_nonneg _), Real.sqrt_mul (Complex.normSq_nonneg _),
    mul_div_mul_left _ _ hz']

/-- Far out on the output end, the cylindrical weight and its translate by `(c, 0)` have a ratio
within `ε` of `1`, both ways. -/
private theorem exists_forall_abs_one_sub_sqrt_cylindricalWeight_div_le (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T : ℝ, ∀ z : ℝ × ℝ, Complex.equivRealProdCLM.symm z ≠ 0 → T < (positiveEndCoord inf z).1 →
      |1 - √(cylindricalWeight z) / √(cylindricalWeight (z + (c, 0)))| ≤ ε ∧
        |1 - √(cylindricalWeight (z + (c, 0))) / √(cylindricalWeight z)| ≤ ε := by
  have h₁ := tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add (c, 0)
  have h₂ := h₁.inv₀ one_ne_zero
  rw [inv_one] at h₂
  have hev := (Metric.tendsto_nhds.1 h₁ ε hε).and (Metric.tendsto_nhds.1 h₂ ε hε)
  obtain ⟨K, hK, hKs⟩ := (Filter.hasBasis_cocompact.eventually_iff).1 hev
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn
    (Complex.equivRealProdCLM.symm.continuous.continuousOn (s := K))
  refine ⟨r, fun z hz0 hz ↦ ?_⟩
  have hrz : r < ‖Complex.equivRealProdCLM.symm z‖ := by
    have h := (lt_fst_positiveEndCoord_inf_iff hz0).1 hz
    rcases le_or_gt r 0 with hr0 | hr0
    · linarith [Real.exp_pos (2 * Real.pi * r)]
    · nlinarith [Real.add_one_le_exp (2 * Real.pi * r), Real.two_le_pi]
  obtain ⟨h₁z, h₂z⟩ := hKs fun hzK ↦ (hr z hzK).not_gt hrz
  rw [Real.dist_eq, abs_sub_comm] at h₁z h₂z
  rw [inv_div] at h₂z
  exact ⟨h₁z.le, h₂z.le⟩

/-- Away from the disc `|w| < 2`, the translate by `(c, 0)`, `0 ≤ c ≤ 1`, of the cylindrical
weight is at most `9 / |w|²`. -/
private theorem sqrt_cylindricalWeight_add_le {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {z : ℝ × ℝ} (hz : 2 ≤ ‖Complex.equivRealProdCLM.symm z‖) :
    √(cylindricalWeight (z + (c, 0))) ≤ 3 / ‖Complex.equivRealProdCLM.symm z‖ := by
  set Z := Complex.equivRealProdCLM.symm z
  -- Both `Z + c` and `Z + c - 1` are at distance at least `|Z| / 2` from `0`.
  have h₁ : ‖Z‖ / 2 ≤ ‖Z + c‖ := by
    have h := norm_sub_norm_le Z (-(c : ℂ))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc₀] at h
    linarith
  have h₂ : ‖Z‖ / 2 ≤ ‖Z + c - 1‖ := by
    have h := norm_sub_norm_le Z (1 - (c : ℂ))
    rw [show Z - (1 - (c : ℂ)) = Z + c - 1 by ring,
      show (1 - (c : ℂ)) = ((1 - c : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at h
    linarith
  have hinv {W : ℂ} (hW : ‖Z‖ / 2 ≤ ‖W‖) : (Complex.normSq W)⁻¹ ≤ 4 / ‖Z‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, show 4 / ‖Z‖ ^ 2 = ((‖Z‖ / 2) ^ 2)⁻¹ by field_simp; ring]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hW 2)
  rw [cylindricalWeight_apply, TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero,
    show 3 / ‖Z‖ = √((3 / ‖Z‖) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  have := hinv h₁
  have := hinv h₂
  rw [div_pow]
  have : 4 / ‖Z‖ ^ 2 + 4 / ‖Z‖ ^ 2 ≤ 3 ^ 2 / ‖Z‖ ^ 2 := by
    rw [← add_div]
    gcongr
    norm_num
  linarith

/-- An almost everywhere statement on `S` holds almost everywhere on `S` at the translates
`z - (c, 0)` that lie in `S`. -/
private theorem ae_restrict_sub_of_ae_restrict {P : ℝ × ℝ → Prop} (c : ℝ)
    (h : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, P z) :
    ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      z - (c, 0) ∈ thricePuncturedSphereReal → P (z - (c, 0)) := by
  have h₁ := (ae_restrict_iff' isOpen_thricePuncturedSphereReal.measurableSet).1 h
  exact ae_restrict_of_ae
    ((measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) (c, 0)).quasiMeasurePreserving.ae h₁)


/-! ### Reading data through the cut-off translation -/

section Data

variable [FiniteDimensional ℝ V]

/-- The coefficient field on conformal jets at `y` of data and a map read through `f` only depends
on the germ of `f` at `y`. -/
private theorem floerConformalJetCoeff_comp_congr (ω : SymplecticForm V) (ρ : ℝ × ℝ → ℝ)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    {f g : ℝ × ℝ → ℝ × ℝ} {y : ℝ × ℝ} (h : f =ᶠ[𝓝 y] g) :
    ω.floerConformalJetCoeff ρ (fun z ↦ J (f z)) (fun z ↦ Ks (f z)) (fun z ↦ Kt (f z)) (u ∘ f) y =
      ω.floerConformalJetCoeff ρ (fun z ↦ J (g z)) (fun z ↦ Ks (g z)) (fun z ↦ Kt (g z))
        (u ∘ g) y := by
  have hy : f y = g y := h.eq_of_nhds
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ _ _ _ (h.fun_comp u)]
  exact ω.floerConformalJetCoeff_congr_data ρ _ (congrArg J hy) (congrArg Ks hy)
    (congrArg Kt hy)

/-- Where a map `f` agrees near `y` with the translation by `w`, the perturbed derivative at `y` of
data and a map read through `f` is the perturbed derivative of the data and the map at `y + w`. -/
private theorem perturbedFDeriv_comp_of_eventuallyEq_add (ω : SymplecticForm V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {f : ℝ × ℝ → ℝ × ℝ} {y w : ℝ × ℝ}
    (h : f =ᶠ[𝓝 y] (· + w)) :
    ω.perturbedFDeriv (fun z ↦ Ks (f z)) (fun z ↦ Kt (f z)) (u ∘ f) y =
      ω.perturbedFDeriv Ks Kt u (y + w) := by
  have hy : f y = y + w := h.eq_of_nhds
  have hd : fderiv ℝ (u ∘ f) y = fderiv ℝ u (y + w) :=
    (h.fun_comp u).fderiv_eq.trans (fderiv_comp_add_right w)
  refine ContinuousLinearMap.ext fun p ↦ ?_
  simp only [SymplecticForm.perturbedFDeriv_apply, hd, comp_apply, hy]


/-- **Translating the data at most doubles the coefficient field** where the ratio
`√ρ(z + v) / √ρ(z)` of the weights is within `1` of `1`. -/
private theorem norm_floerConformalJetCoeff_comp_add_le_two_mul (ω : SymplecticForm V)
    {ρ : ℝ × ℝ → ℝ} (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V)
    {v z : ℝ × ℝ} (hρ : 0 < √(ρ (z + v))) (hr : |1 - √(ρ (z + v)) / √(ρ z)| ≤ 1) :
    ‖ω.floerConformalJetCoeff ρ (fun z ↦ J (z + v)) (fun z ↦ Ks (z + v)) (fun z ↦ Kt (z + v))
        (fun z ↦ u (z + v)) z‖ ≤ 2 * ‖ω.floerConformalJetCoeff ρ J Ks Kt u (z + v)‖ := by
  have h := ω.norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le ρ J Ks Kt u
    (rfl : z + v = z + v) hρ
  have h' := mul_le_of_le_one_left (norm_nonneg (ω.floerConformalJetCoeff ρ J Ks Kt u (z + v))) hr
  have h'' := norm_le_norm_add_norm_sub' (ω.floerConformalJetCoeff ρ (fun z ↦ J (z + v))
    (fun z ↦ Ks (z + v)) (fun z ↦ Kt (z + v)) (fun z ↦ u (z + v)) z)
    (ω.floerConformalJetCoeff ρ J Ks Kt u (z + v))
  rw [norm_sub_rev] at h''
  linarith

/-- Data and a map read through the cut-off translation `ψ = Φ_c`, `|c| ≤ 1`, have a coefficient
field on conformal jets continuous on `S` when the data are smooth on `S` and the map is `C¹`. -/
private theorem continuousOn_floerConformalJetCoeff_comp_exchangeMap (ω : SymplecticForm V)
    {c : ℝ} (hc : |c| ≤ 1) {J : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1 (uncurry J) (z, y))
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) :
    ContinuousOn (ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
      (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c))
      thricePuncturedSphereReal := by
  have hψS (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      exchangeMap c z ∈ thricePuncturedSphereReal :=
    (exchangeMap_mem_thricePuncturedSphereReal_iff hc z).2 hz
  have hψ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (exchangeMap c p.1, p.2) :=
    ((contDiff_exchangeMap c).comp contDiff_fst).prodMk contDiff_snd
  exact ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (fun z hz ↦ ContDiffAt.comp (g := uncurry J) (z, _) (hJ _ (hψS z hz) _)
      (hψ.of_le one_le_two).contDiffAt)
    (fun z hz ↦ ContDiffAt.comp (g := uncurry Ks) (z, _) (hKs _ (hψS z hz) _) hψ.contDiffAt)
    (fun z hz ↦ ContDiffAt.comp (g := uncurry Kt) (z, _) (hKt _ (hψS z hz) _) hψ.contDiffAt)
    (hu.comp (contDiff_exchangeMap c).contDiffOn hψS)

/-- Off the disc `|z| ≤ 8`, where the cut-off translation `ψ = Φ_c`, `0 ≤ c ≤ 1`, is the translation
by `(c, 0)`, the point `z + (c, 0)` lies in `S`, and wherever the ratio `√ρ(z + (c, 0)) / √ρ(z)` is
within `1` of `1` the coefficient field of the data read through `ψ` at `z` is at most twice that
of the data at `z + (c, 0)`. -/
private theorem norm_floerConformalJetCoeff_comp_exchangeMap_le_two_mul (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {z : ℝ × ℝ} (h8 : 8 < ‖Complex.equivRealProdCLM.symm z‖)
    (hr : |1 - √(cylindricalWeight (z + (c, 0))) / √(cylindricalWeight z)| ≤ 1) :
    z + (c, 0) ∈ thricePuncturedSphereReal ∧
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
        2 * ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (z + (c, 0))‖ := by
  have hzc : z + (c, 0) ∈ thricePuncturedSphereReal := by
    rw [mem_thricePuncturedSphereReal_iff, TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
    have h := norm_sub_norm_le (Complex.equivRealProdCLM.symm z) (-(c : ℂ))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc₀] at h
    constructor <;> intro h0 <;> rw [h0] at h <;> norm_num at h <;> linarith
  refine ⟨hzc, ?_⟩
  rw [floerConformalJetCoeff_comp_congr ω cylindricalWeight J Ks Kt u
    (exchangeMap_eventuallyEq_add (c := c) h8)]
  exact norm_floerConformalJetCoeff_comp_add_le_two_mul ω J Ks Kt u
    (Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos _ hzc)) hr

/-- **Data read through the cut-off translation have an essentially bounded coefficient field.**
If the coefficient field on conformal jets of data `(J, K_s, K_t)` smooth on `S` along a map `u`
which is `C¹` on `S` is essentially bounded on `S`, then so is that of the data and the map read
through the cut-off translation `ψ = Φ_c`, `0 ≤ c ≤ 1`: near the punctures `0`, `1` they are the
data and the map themselves, over a compact part of `S` the field is continuous, and far out on the
output end they are the translates by `(c, 0)`, whose field is at most twice the original one. -/
private theorem memLp_floerConformalJetCoeff_comp_exchangeMap (ω : SymplecticForm V) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {J : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1 (uncurry J) (z, y))
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u) ∞
      (volume.restrict thricePuncturedSphereReal)) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
      (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c)) ∞
        (volume.restrict thricePuncturedSphereReal) := by
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hM'c := continuousOn_floerConformalJetCoeff_comp_exchangeMap ω hc hJ hKs hKt hu
  obtain ⟨BM, hBM⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  -- Off a compact set `K` the ratio `√ρ(z + (c, 0)) / √ρ(z)` is within `1` of `1`.
  have hev := Metric.tendsto_nhds.1 ((tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add
    (c, 0)).inv₀ one_ne_zero) 1 one_pos
  rw [inv_one] at hev
  obtain ⟨K, hK, hKr⟩ := Filter.hasBasis_cocompact.eventually_iff.1 hev
  -- The compact part `C` of `S` between the radii `3` and `max 8 K`.
  set C := (K ∪ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 8) ∩
    {z | 3 ≤ ‖Complex.equivRealProdCLM.symm z‖}
  have hC : IsCompact C := (hK.union
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall 0 8))).inter_right
      (isClosed_le continuous_const (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous))
  have hCS : C ⊆ thricePuncturedSphereReal := fun z hz ↦ by
    rw [mem_thricePuncturedSphereReal_iff]
    constructor <;> intro h <;> have h3 := hz.2 <;> simp only [mem_ofPred_eq, h] at h3 <;>
      norm_num at h3
  obtain ⟨BC, hBC⟩ := hC.exists_bound_of_continuousOn (hM'c.mono hCS)
  refine memLp_top_of_bound
    (hM'c.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet)
    (max (max BM BC) (2 * BM)) ?_
  filter_upwards [hBM, ae_restrict_sub_of_ae_restrict (-c) hBM] with z hzM hzM'
  have hzc : z - (-c, 0) = z + (c, 0) := by ext <;> simp
  rw [hzc] at hzM'
  rcases lt_or_ge ‖Complex.equivRealProdCLM.symm z‖ 3 with h3 | h3
  · -- Near the punctures `ψ` is the identity.
    have h := floerConformalJetCoeff_comp_congr ω cylindricalWeight J Ks Kt u
      (exchangeMap_eventuallyEq_id (c := c) h3)
    simp only [id_eq, comp_id] at h
    rw [h]
    exact le_max_of_le_left (le_max_of_le_left hzM)
  by_cases hzC : z ∈ C
  · exact le_max_of_le_left (le_max_of_le_right (hBC z hzC))
  -- Far out `ψ` is the translation by `(c, 0)`.
  have hzK : z ∉ K := fun h ↦ hzC ⟨Or.inl h, h3⟩
  have h8 : 8 < ‖Complex.equivRealProdCLM.symm z‖ := by
    by_contra h8
    exact hzC ⟨Or.inr (by simpa using not_lt.1 h8), h3⟩
  have hr := hKr hzK
  rw [Real.dist_eq, inv_div, abs_sub_comm] at hr
  obtain ⟨hzc', h⟩ := norm_floerConformalJetCoeff_comp_exchangeMap_le_two_mul ω J Ks Kt u hc₀ hc₁
    h8 hr.le
  exact le_max_of_le_right (h.trans (by linarith [hzM' hzc']))

/-- **Reading the data in the recentred chart is reading them through `ψ` in the standard chart.**
Let `ζ.1 > 1`, so that the cut-off translation `ψ = Φ_c` is the translation by `(c, 0)` near
`φ'_∞(ζ)`, and let `w` agree near `φ'_∞(ζ)` with `y ↦ u(y + (c, 0))`. Then the coefficient field on
conformal jets of the data read through `ψ` along `w`, read in the standard output end chart with
the cutoff `1`, is the coefficient field of the data along `u` read in the output end chart moved by
`(c, 0)`: the weight does not matter once read along a chart. -/
private theorem floerConformalJetCoeff_comp_exchangeMap_comp_transferCoeff (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u w : ℝ × ℝ → V} {c : ℝ}
    {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) (hw : w =ᶠ[𝓝 (positiveEndChart inf ζ)] fun y ↦ u (y + (c, 0)))
    (hρ : 0 < cylindricalWeight (positiveEndChart inf ζ + (c, 0))) :
    (ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) w
        (positiveEndChart inf ζ)).comp
      ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
    (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u
        (((positiveEndBandChart inf).translate (c, 0)).chart ζ)).comp
      (((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
        (fun _ ↦ 1) ζ) := by
  have hy : exchangeMap c (positiveEndChart inf ζ) = positiveEndChart inf ζ + (c, 0) :=
    (exchangeMap_eventuallyEq_add_of_one_lt
      (by rwa [fst_positiveEndCoord_positiveEndChart])).eq_of_nhds
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ hw,
    ω.floerConformalJetCoeff_congr_data _ _ (J := fun z ↦ J (exchangeMap c z))
      (Ks := fun z ↦ Ks (exchangeMap c z)) (Kt := fun z ↦ Kt (exchangeMap c z))
      (z := positiveEndChart inf ζ) (J' := fun z ↦ J (z + (c, 0)))
      (Ks' := fun z ↦ Ks (z + (c, 0))) (Kt' := fun z ↦ Kt (z + (c, 0))) (congrArg J hy)
      (congrArg Ks hy) (congrArg Kt hy),
    SymplecticForm.floerConformalJetCoeff_comp_add_right,
    ConformalBandChart.transferCoeff_translate, ConformalBandChart.translate_chart,
    positiveEndBandChart_chart,
    SymplecticForm.floerConformalJetCoeff_def]
  refine (positiveEndBandChart inf).firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq _ _
    ?_
  rw [positiveEndBandChart_chart,
    inv_mul_cancel₀ (sqrt_cylindricalWeight_positiveEndChart_pos inf ζ).ne',
    inv_mul_cancel₀ (Real.sqrt_pos.2 hρ).ne']

end Data

/-- Two pre-glued cylinders through the same loop agree at `z` when their first maps agree at the
point `z + (R, 0)` that the pre-gluing reads. -/
private theorem preglue_congr_left {x : ℝ → V} {u u' v : ℝ × ℝ → V} {R : ℝ} {z : ℝ × ℝ}
    (h : u (z + (R, 0)) = u' (z + (R, 0))) : preglue x u v R z = preglue x u' v R z := by
  have h₁ := preglue_sub x u v R z
  have h₂ := preglue_sub x u' v R z
  rw [h] at h₁
  exact sub_left_injective (h₁.trans h₂.symm)

/-- **Far out on the output end, the pre-glued pair of pants of a map read through `ψ` is the
translate of the map pre-glued at the recentred output end.** Beyond the height `1` of the output
end, where the cut-off translation `ψ = Φ_c` is the translation by `(c, 0)`, the pre-glued pair of
pants `preglueEnd ∞ x (u ∘ ψ) v R` agrees with `y ↦ w_R(y + (c, 0))` for the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the output end recentred at `c`. -/
private theorem preglueEnd_comp_exchangeMap_eventuallyEq {c R : ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V}
    {y : ℝ × ℝ} (hy : 1 < (positiveEndCoord inf y).1) :
    preglueEnd inf x (u ∘ exchangeMap c) v R =ᶠ[𝓝 y]
      fun y' ↦ preglueAffineEnd c 1 inf x u v R (y' + (c, 0)) := by
  have hA : (fun y' ↦ preglueAffineEnd c 1 inf x u v R (y' + (c, 0))) =
      preglueEnd inf x (u ∘ (· + (c, 0))) v R := by
    have h := preglueAffineEnd_comp_realChart_add_mul (c := (c : ℂ)) (q := inf) (x := x) (u := u)
      (v := v) (R := R) one_ne_zero
    rw [show realChart (fun w : ℂ ↦ (c : ℂ) + 1 * w) = (· + (c, 0)) from
      funext (realChart_ofReal_add_one_mul c)] at h
    exact h
  rw [hA]
  have hy0 : Complex.equivRealProdCLM.symm y ≠ inf.endCenter := fun h0 ↦ by
    rw [fst_positiveEndCoord, h0, re_endCoord_endCenter, mul_zero] at hy
    linarith
  filter_upwards [continuousAt_const.eventually_lt (continuousAt_fst_positiveEndCoord inf hy0) hy]
    with y' hy'
  have hpos : 0 < inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm y')).re := by
    rw [← fst_positiveEndCoord]
    linarith
  simp only [preglueEnd_def, hpos, ↓reduceIte]
  refine preglue_congr_left ?_
  simp only [comp_apply]
  rw [(exchangeMap_eventuallyEq_add_of_one_lt (c := c) ?_).eq_of_nhds]
  rw [fst_positiveEndCoord_positiveEndChart, Prod.fst_add, sub_add_cancel, ← fst_positiveEndCoord]
  exact hy'

/-! ### The transfer along the recentred output end -/

/-- Away from the center `0`, the end cutoff of the output end at the height `2` lives beyond the
height `1` of the output end. -/
private theorem one_le_fst_positiveEndCoord_of_mem_tsupport_endCutoff_two {w : ℝ × ℝ}
    (hw : w ∈ tsupport (endCutoff inf 2)) (h0 : Complex.equivRealProdCLM.symm w ≠ 0) :
    1 ≤ (positiveEndCoord inf w).1 := by
  by_contra h
  rw [not_le] at h
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hw
  have hc : Complex.equivRealProdCLM.symm w ≠ inf.endCenter := by rwa [endCenter_inf]
  filter_upwards [(continuousAt_fst_positiveEndCoord inf hc).eventually_lt continuousAt_const h,
    Complex.equivRealProdCLM.symm.continuous.continuousAt.eventually_ne h0] with y hy hy0
  rw [Pi.zero_apply, ← positiveEndChart_positiveEndCoord inf (by rwa [endCenter_inf] :
    Complex.equivRealProdCLM.symm y ≠ inf.endCenter)]
  exact endCutoff_positiveEndChart_eq_zero inf (by linarith)

/-- A point at distance more than `2` from `c`, `0 ≤ c ≤ 1`, lies in `S`. -/
private theorem mem_thricePuncturedSphereReal_of_two_lt_norm_sub {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {z : ℝ × ℝ} (h : 2 < ‖Complex.equivRealProdCLM.symm z - c‖) :
    z ∈ thricePuncturedSphereReal := by
  rw [mem_thricePuncturedSphereReal_iff]
  constructor <;> intro h0 <;> rw [h0] at h
  · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc₀] at h
    linarith
  · rw [show (1 : ℂ) - c = ((1 - c : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at h
    linarith

/-- Far out on the output end recentred at `c`, `0 ≤ c ≤ 1`, the points lie in `S`. -/
private theorem positiveEndChart_inf_add_mem_thricePuncturedSphereReal {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    positiveEndChart inf ζ + (c, 0) ∈ thricePuncturedSphereReal := by
  refine mem_thricePuncturedSphereReal_of_two_lt_norm_sub hc₀ hc₁ ?_
  rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero, add_sub_cancel_right]
  have h := norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter inf ζ
  rw [endCenter_inf, sub_zero, endScale_inf, endSign_inf, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  rw [h]
  have := Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos] : 0 < -(2 * Real.pi * (-1 * ζ.1)))
  linarith

/-- The end cutoff of the output end at the height `2`, moved by `(c, 0)` with `0 ≤ c ≤ 1`, is
supported in `S` away from the moved center `(c, 0)`. -/
private theorem mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff_two_sub {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℝ × ℝ}
    (hz : z ∈ tsupport fun z ↦ endCutoff inf 2 (z - (c, 0)))
    (hzc : z ≠ ((positiveEndBandChart inf).translate (c, 0)).center) :
    z ∈ thricePuncturedSphereReal := by
  have hw : z - (c, 0) ∈ tsupport (endCutoff inf 2) :=
    tsupport_comp_subset_preimage (endCutoff inf 2) (continuous_sub_right ((c, 0) : ℝ × ℝ)) hz
  rw [ConformalBandChart.translate_center, positiveEndBandChart_center, endCenter_inf, map_zero,
    zero_add] at hzc
  have h0 : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective, sub_eq_zero]
    exact hzc
  have h2 := (lt_fst_positiveEndCoord_inf_iff (r := 0) h0).1
    (by linarith [one_le_fst_positiveEndCoord_of_mem_tsupport_endCutoff_two hw h0])
  rw [mul_zero, Real.exp_zero, mul_one, TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
    at h2
  exact mem_thricePuncturedSphereReal_of_two_lt_norm_sub hc₀ hc₁ h2

/-- For a band chart of `S` and a continuous cutoff `β` supported in `S` away from the center of the
chart, `√ρ β` read along the chart is continuous, for the cylindrical weight `ρ`. -/
private theorem continuous_sqrt_cylindricalWeight_chart_mul
    (Φ : ConformalBandChart thricePuncturedSphereReal) {β : ℝ × ℝ → ℝ} (hβ : Continuous β)
    (hβS : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ thricePuncturedSphereReal) :
    Continuous fun ζ ↦ √(cylindricalWeight (Φ.chart ζ)) * β (Φ.chart ζ) := by
  refine continuous_iff_continuousAt.2 fun ζ ↦
    ContinuousAt.comp (g := fun w ↦ √(cylindricalWeight w) * β w) ?_ Φ.continuous_chart.continuousAt
  by_cases hw : Φ.chart ζ ∈ thricePuncturedSphereReal
  · exact (Real.continuous_sqrt.continuousAt.comp
      (isWeight_cylindricalWeight.continuousOn.continuousAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hw))).mul hβ.continuousAt
  · have hβw : Φ.chart ζ ∉ tsupport β := fun h ↦ hw (hβS _ h (Φ.chart_ne_center ζ))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hβw] with y hy
    simp [hy]

/-- **The transfer along the recentred output end is bounded.** The jet coefficient of the transfer
along the output end chart moved by `(c, 0)`, `0 ≤ c ≤ 1`, for the cylindrical weight and the end
cutoff at the height `2` moved by `(c, 0)`, is bounded. -/
private theorem exists_forall_norm_transferCoeff_translate_endCutoff_le {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) :
    ∃ τ : ℝ, ∀ ζ, ‖((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V)
      cylindricalWeight (fun z ↦ endCutoff inf 2 (z - (c, 0))) ζ‖ ≤ τ := by
  obtain ⟨B, -, hB⟩ := exists_endCutoff_bound inf
  refine ⟨6 * Real.pi + 2 * Real.pi * B + 2 * B, fun ζ ↦ ?_⟩
  rw [ConformalBandChart.transferCoeff_translate]
  simp only [add_sub_cancel_right]
  refine ((positiveEndBandChart inf).norm_transferCoeff_le _ _ ζ).trans ?_
  rw [positiveEndBandChart_chart, positiveEndBandChart_scale, positiveEndChartScale_apply,
    endCenter_inf, sub_zero]
  obtain ⟨h₁, -, h₃⟩ :=
    hB 2 one_le_two _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ)
  rw [endCenter_inf, sub_zero] at h₃
  set Z := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)
  -- The value term: `2π |Z| √ρ(φ(ζ) + (c, 0)) |β| ≤ 6π`, as `β` vanishes for `|Z| ≤ 2`.
  have hval : 2 * Real.pi * ‖Z‖ * (√(cylindricalWeight (positiveEndChart inf ζ + (c, 0))) *
      |endCutoff inf 2 (positiveEndChart inf ζ)|) ≤ 6 * Real.pi := by
    rcases le_or_gt ζ.1 1 with hζ | hζ
    · rw [endCutoff_positiveEndChart_eq_zero inf (by linarith), abs_zero, mul_zero, mul_zero]
      positivity
    · have hZ : 2 ≤ ‖Z‖ := by
        have h := norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter inf ζ
        rw [endCenter_inf, sub_zero, endScale_inf, endSign_inf] at h
        rw [h, show ‖(2 : ℂ)‖ = 2 by norm_num]
        nlinarith [Real.one_le_exp (by nlinarith [Real.pi_pos] : 0 ≤ -(2 * Real.pi * (-1 * ζ.1)))]
      have hρ := sqrt_cylindricalWeight_add_le hc₀ hc₁ hZ
      have hβ1 : |endCutoff inf 2 (positiveEndChart inf ζ)| ≤ 1 := by
        rw [abs_of_nonneg (endCutoff_nonneg _ _ _)]
        exact endCutoff_le_one _ _ _
      calc _ ≤ 2 * Real.pi * ‖Z‖ * (3 / ‖Z‖ * 1) := by gcongr
        _ = 6 * Real.pi := by field_simp; ring
  have hder : 2 * Real.pi * ‖Z‖ * ‖fderiv ℝ (endCutoff inf 2) (positiveEndChart inf ζ)‖ ≤
      2 * Real.pi * B := by
    rw [mul_assoc]
    gcongr
  linarith

end Floer

namespace SymplecticForm

open Floer ContinuousLinearMap

variable [FiniteDimensional ℝ V]

/-- **A far-end transfer along the recentred output end.** For `0 ≤ c ≤ 1`, along the output end
chart moved by `(c, 0)` there is a transfer `W^{1,2}(ℝ × S¹) → W^{1,2}_0(S)` for the cylindrical
weight, with a cutoff `β` whose jet coefficient is bounded and is that of the cutoff `1` beyond the
height `3`: the end cutoff of the output end at the height `2`, moved by `(c, 0)`. -/
private theorem exists_transferH1_translate_positiveEndBandChart_inf {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) :
    ∃ (β : ℝ × ℝ → ℝ) (τ : ℝ) (Tr : CylinderSobolev.H1 V →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight),
      (∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) =
        ((positiveEndBandChart inf).translate (c, 0)).transfer cylindricalWeight β
          (x : Lp (V × V × V) 2 StripSobolev.stripMeasure)) ∧
      MemLp (((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V)
        cylindricalWeight β) ∞ StripSobolev.stripMeasure ∧
      (∀ ζ, ‖((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V)
        cylindricalWeight β ζ‖ ≤ τ) ∧
      ∀ ζ : ℝ × ℝ, 3 ≤ ζ.1 →
        ((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V) cylindricalWeight β ζ =
          ((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
            (fun _ ↦ 1) ζ := by
  set Φc := (positiveEndBandChart inf).translate (c, 0) with hΦc
  have hβ : ContDiff ℝ 2 fun z ↦ endCutoff inf 2 (z - (c, 0)) :=
    (contDiff_endCutoff inf 2).comp (contDiff_id.sub contDiff_const)
  have hβS (z : ℝ × ℝ) (hz : z ∈ tsupport fun z ↦ endCutoff inf 2 (z - (c, 0)))
      (hzc : z ≠ Φc.center) : z ∈ thricePuncturedSphereReal :=
    mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff_two_sub hc₀ hc₁ hz hzc
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_translate_endCutoff_le (V := V) hc₀ hc₁
  have hβN : MemLp (Φc.transferCoeff (V := V) cylindricalWeight
      (fun z ↦ endCutoff inf 2 (z - (c, 0)))) ∞ StripSobolev.stripMeasure :=
    memLp_top_of_bound ((Φc.continuous_transferCoeff (hβ.of_le one_le_two)
      (continuous_sqrt_cylindricalWeight_chart_mul Φc hβ.continuous hβS)).aestronglyMeasurable)
      τ (.of_forall hτ)
  have hβ1 (ζ : ℝ × ℝ) (hζ : 3 ≤ ζ.1) :
      Φc.transferCoeff (V := V) cylindricalWeight (fun z ↦ endCutoff inf 2 (z - (c, 0))) ζ =
        Φc.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ := by
    rw [hΦc, ConformalBandChart.transferCoeff_translate, ConformalBandChart.transferCoeff_translate]
    simp only [add_sub_cancel_right]
    refine (positiveEndBandChart inf).transferCoeff_eq_of_eq_one ?_ ?_
    · rw [positiveEndBandChart_chart]
      exact endCutoff_positiveEndChart_eq_one inf (by linarith)
    · rw [positiveEndBandChart_chart]
      exact fderiv_endCutoff_positiveEndChart_eq_zero inf (Or.inr (by linarith))
  have hψT (ξ : ℝ × ℝ → V) (hξ : ContDiff ℝ 2 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t))
      (z : ℝ × ℝ) (hz : z ≠ Φc.center) : ContDiffAt ℝ 2 (ξ ∘ Φc.bandCoord) z := by
    have hz' : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ inf.endCenter :=
      ne_positiveEndBandChart_center_iff.1 fun h ↦ hz (by
        rw [hΦc, ConformalBandChart.translate_center, ← h, sub_add_cancel])
    refine ((contDiffAt_comp_endBandCoord inf hξ hξp hz').comp z
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    simp only [hΦc, comp_apply, ConformalBandChart.translate_bandCoord,
      positiveEndBandChart_bandCoord, id_eq]
  exact ⟨_, τ, Φc.transferH1 hψT hβ hβS hβN, Φc.coe_transferH1 hψT hβ hβS hβN, hβN, hτ, hβ1⟩

/-- **Comparing a map with its reading through `ψ`.** Let `z' = z - (c, 0)` be a point near which
the cut-off translation `ψ = Φ_c` is the translation by `(c, 0)`, and let `w'` agree near `z'` with
`y ↦ w(y + (c, 0))`. Then the coefficient field on conformal jets at `z'` of the data read through
`ψ` along `w'` and that at `z` of the data along `w` differ by at most `|1 - √ρ(z') / √ρ(z)|` times
the norm of the former: only the weight is read at a different point. -/
private theorem norm_floerConformalJetCoeff_comp_exchangeMap_sub_le (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {w w' : ℝ × ℝ → V} {c : ℝ}
    {z : ℝ × ℝ} (hψ : exchangeMap c =ᶠ[𝓝 (z - (c, 0))] (· + (c, 0)))
    (hw : w' =ᶠ[𝓝 (z - (c, 0))] fun y ↦ w (y + (c, 0)))
    (hρ : 0 < √(cylindricalWeight (z - (c, 0)))) :
    ‖ω.floerConformalJetCoeff cylindricalWeight (fun y ↦ J (exchangeMap c y))
        (fun y ↦ Ks (exchangeMap c y)) (fun y ↦ Kt (exchangeMap c y)) w' (z - (c, 0)) -
      ω.floerConformalJetCoeff cylindricalWeight J Ks Kt w z‖ ≤
    |1 - √(cylindricalWeight (z - (c, 0))) / √(cylindricalWeight z)| *
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun y ↦ J (exchangeMap c y))
        (fun y ↦ Ks (exchangeMap c y)) (fun y ↦ Kt (exchangeMap c y)) w' (z - (c, 0))‖ := by
  have hy := hψ.eq_of_nhds
  rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ hw,
    ω.floerConformalJetCoeff_congr_data _ _ (J := fun y ↦ J (exchangeMap c y))
      (Ks := fun y ↦ Ks (exchangeMap c y)) (Kt := fun y ↦ Kt (exchangeMap c y))
      (z := z - (c, 0)) (J' := fun y ↦ J (y + (c, 0))) (Ks' := fun y ↦ Ks (y + (c, 0)))
      (Kt' := fun y ↦ Kt (y + (c, 0))) (congrArg J hy) (congrArg Ks hy) (congrArg Kt hy)]
  have h := ω.norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le cylindricalWeight
    (fun y ↦ J (y + (c, 0))) (fun y ↦ Ks (y + (c, 0))) (fun y ↦ Kt (y + (c, 0)))
    (fun y ↦ w (y + (c, 0))) (v := -(c, 0)) (w := z) (sub_eq_add_neg z (c, 0)).symm hρ
  simp only [neg_add_cancel_right] at h
  exact h

/-- **Comparing the pre-glued map with its reading through `ψ`, almost everywhere.** Let `R` be
beyond `max T 1 + 2`, where `T` is a height of the output end beyond which the weights at `z'`
and `z' + (c, 0)` have a ratio within `η ≤ 1/2` of `1`. Suppose that, read through the cut-off
translation `ψ = Φ_c`, the coefficient field along the pre-glued pair of pants
`preglueEnd ∞ x (u ∘ ψ) v R` is essentially bounded by `B`, the one along `u ∘ ψ` by `B'`, and the
two are within `δ / 3` of each other below the height `R`, with `η B, η B' ≤ δ / 3`, and that
the coefficient field along `u` is essentially bounded by `B_u`. Then the coefficient field along
the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end is
essentially bounded by `max B_u (2 B)`, and within `δ` of the one along `u` below the height `R`
of the recentred end. -/
private theorem ae_norm_floerConformalJetCoeff_preglueAffineEnd_le (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {c : ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {R T η B Bu B' δ : ℝ} (hR : max T 1 + 2 ≤ R) (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (hηB : η * B ≤ δ / 3) (hηB' : η * B' ≤ δ / 3) (hδ : 0 ≤ δ)
    (hT : ∀ z : ℝ × ℝ, Complex.equivRealProdCLM.symm z ≠ 0 → T < (positiveEndCoord inf z).1 →
      |1 - √(cylindricalWeight z) / √(cylindricalWeight (z + (c, 0)))| ≤ η)
    (hBu : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ Bu)
    (hBR : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
        (preglueEnd inf x (u ∘ exchangeMap c) v R) z‖ ≤ B)
    (hB' : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤ B')
    (hcore : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord inf z).1 < R →
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R) z -
        ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
        δ / 3) :
    ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z‖ ≤
        max Bu (2 * B) ∧
      ((((positiveEndBandChart inf).translate (c, 0)).bandCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ δ) := by
  have hR1 : 1 ≤ R := by linarith [le_max_right T 1]
  filter_upwards [hBu, ae_restrict_sub_of_ae_restrict c hBR, ae_restrict_sub_of_ae_restrict c hB',
    ae_restrict_sub_of_ae_restrict c hcore] with z hzM hzBR hzB' hzcore
  rcases lt_or_ge (positiveEndCoord inf (z - (c, 0))).1 (R - 1) with h | h
  · -- Below the neck `w_R = u` near `z`.
    rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
      (preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt hR1 h), sub_self, norm_zero]
    exact ⟨le_max_of_le_left hzM, fun _ ↦ hδ⟩
  -- Beyond it, `z - (c, 0)` lies far out on the output end, where `ψ` is the translation.
  have h1 : 1 < (positiveEndCoord inf (z - (c, 0))).1 := by linarith [le_max_right T 1]
  have hz0 : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ 0 := fun h0 ↦ by
    rw [fst_positiveEndCoord, h0, ← endCenter_inf, re_endCoord_endCenter, mul_zero] at h1
    linarith
  have hzS : z - (c, 0) ∈ thricePuncturedSphereReal := by
    rw [← positiveEndChart_positiveEndCoord inf (z := z - (c, 0)) (by rwa [endCenter_inf])]
    exact positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  have hψz := exchangeMap_eventuallyEq_add_of_one_lt (c := c) h1
  have hρz := Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos _ hzS)
  have hr := hT _ hz0 (by linarith [le_max_left T 1])
  rw [sub_add_cancel] at hr
  -- The fields along `w_R` and along `u` are close to those read through `ψ` at `z - (c, 0)`.
  have hRz := norm_floerConformalJetCoeff_comp_exchangeMap_sub_le ω J Ks Kt hψz
    (preglueEnd_comp_exchangeMap_eventuallyEq h1) hρz (w := preglueAffineEnd c 1 inf x u v R)
  have hUz := norm_floerConformalJetCoeff_comp_exchangeMap_sub_le ω J Ks Kt hψz
    (hψz.fun_comp u) hρz
  have hBRz := hzBR hzS
  have e₁ := mul_le_mul hr hBRz (norm_nonneg _) hη.le
  have e₂ := mul_le_mul hr (hzB' hzS) (norm_nonneg _) hη.le
  set X := ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z
  set X' := ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
    (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
    (preglueEnd inf x (u ∘ exchangeMap c) v R) (z - (c, 0))
  set Y' := ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
    (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) (z - (c, 0))
  have t₃ := norm_sub_rev X X'
  refine ⟨le_max_of_le_right ?_, fun hzR ↦ ?_⟩
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans hBRz
    linarith [norm_le_norm_add_norm_sub' X X', mul_le_mul_of_nonneg_right hη1 hB0]
  · have hzR' : (positiveEndCoord inf (z - (c, 0))).1 < R := by
      simpa [ConformalBandChart.translate_bandCoord, positiveEndBandChart_bandCoord,
        endBandCoord_apply] using hzR
    linarith [hzcore hzS hzR', norm_sub_le_norm_sub_add_norm_sub X X'
      (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z),
      norm_sub_le_norm_sub_add_norm_sub X' Y'
        (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z)]

/-- **The comparison for every long neck.** If, read through the cut-off translation `ψ = Φ_c`, the
coefficient field along `u ∘ ψ` is essentially bounded by `B'`, and for every `δ > 0` and every
large `R` the coefficient field along the pre-glued pair of pants `preglueEnd ∞ x (u ∘ ψ) v R` is
essentially bounded by `B` and within `δ` of the one along `u ∘ ψ` below the height `R`, then for
every `δ > 0` and every large `R` the conclusions of
`ae_norm_floerConformalJetCoeff_preglueAffineEnd_le` hold for the map pre-glued at the recentred
output end. -/
private theorem eventually_ae_norm_floerConformalJetCoeff_preglueAffineEnd_le
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {c : ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {B Bu B' : ℝ}
    (hBu : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ Bu)
    (hB' : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤ B')
    (hglued : ∀ δ > 0, ∀ᶠ R in atTop,
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord inf z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
            (preglueEnd inf x (u ∘ exchangeMap c) v R) z -
          ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
          δ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z‖ ≤
        max Bu (2 * B) ∧
      ((((positiveEndBandChart inf).translate (c, 0)).bandCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ δ) := by
  -- Far out the weights at `z` and `z - (c, 0)` have a ratio within `η` of `1`.
  set Bp := max B 0 + max B' 0 + 1
  have hBp : 0 < Bp := by positivity
  set η := min (1 / 2) (δ / (3 * Bp))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηB : η * Bp ≤ δ / 3 := by
    rw [← le_div_iff₀ hBp, div_div]
    exact min_le_right _ _
  obtain ⟨T, hT⟩ := exists_forall_abs_one_sub_sqrt_cylindricalWeight_div_le c hη
  filter_upwards [hglued (δ / 3) (by positivity), eventually_ge_atTop (max T 1 + 2)]
    with R hR hRT
  exact ae_norm_floerConformalJetCoeff_preglueAffineEnd_le ω J Ks Kt hRT hη (min_le_left _ _)
    (by linarith [mul_le_mul_of_nonneg_left (show B ≤ Bp by
      linarith [le_max_left B 0, le_max_right B' 0]) hη.le])
    (by linarith [mul_le_mul_of_nonneg_left (show B' ≤ Bp by
      linarith [le_max_left B' 0, le_max_right B 0]) hη.le])
    hδ.le (fun z hz0 hz ↦ (hT z hz0 hz).1) hBu hR.1 hB' hR.2

/-- The coefficient field on conformal jets along the map pre-glued at the recentred output end is
continuous on `S`, so it is essentially bounded once it is bounded almost everywhere. -/
private theorem memLp_floerConformalJetCoeff_preglueAffineEnd_of_ae_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1 (uncurry J) (z, y))
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y)) {c : ℝ}
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R B : ℝ} (hR : 1 ≤ R)
    (hB : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z‖ ≤
        B) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R))
      ∞ (volume.restrict thricePuncturedSphereReal) :=
  memLp_top_of_bound ((ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (fun z hz ↦ hJ z hz _) (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _)
    (contDiffOn_preglueAffineEnd_inf one_ne_zero hx hxp hv hvp hR
      isOpen_thricePuncturedSphereReal hu)).aestronglyMeasurable
        isOpen_thricePuncturedSphereReal.measurableSet) _ hB

/-- **The data read in the recentred chart converge to the end model** if the data read through
`ψ = Φ_c`, `0 ≤ c ≤ 1`, converge to it in the standard chart. -/
private theorem tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff_translate
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    {u : ℝ × ℝ → V} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z ↦ J (exchangeMap c z)) (fun z ↦ Ks (exchangeMap c z))
        (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) (positiveEndChart inf (s, t))).comp
          ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u
        (((positiveEndBandChart inf).translate (c, 0)).chart (s, t))).comp
          (((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
            (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1) :=
  hMG.congr (by
    filter_upwards [eventually_gt_atTop 1] with s hs t _
    exact floerConformalJetCoeff_comp_exchangeMap_comp_transferCoeff ω J Ks Kt hs
      ((exchangeMap_eventuallyEq_add_of_one_lt
        (by rwa [fst_positiveEndCoord_positiveEndChart])).fun_comp u)
      (isWeight_cylindricalWeight.pos _
        (positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc₀ hc₁ (by linarith))))

/-- **Far out on the recentred end, the pre-glued map is the pre-glued pair of pants read through
`ψ`.** For `R ≥ 2`, if beyond the height `R` of the standard output end the coefficient field along
`preglueEnd ∞ x (u ∘ ψ) v R` of the data read through `ψ = Φ_c`, read in the standard chart, is
within `δ` of `N(s - 2R, t)`, then so is the coefficient field along the map
`preglueAffineEnd c 1 ∞ x u v R` read in the recentred chart. -/
private theorem ae_norm_floerConformalJetCoeff_preglueAffineEnd_comp_transferCoeff_sub_le
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x : ℝ → V} {u v : ℝ × ℝ → V}
    (N : ℝ × ℝ → V × V × V →L[ℝ] V) {R δ : ℝ} (hR : 2 ≤ R)
    (hend : ∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
      ‖(ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R) (positiveEndChart inf ζ)).comp
            ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) :
    ∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
      ‖(ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R)
          (((positiveEndBandChart inf).translate (c, 0)).chart ζ)).comp
            (((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
              (fun _ ↦ 1) ζ) -
        N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ := by
  filter_upwards [hend] with ζ hζ hRζ
  have hζ1 : 1 < ζ.1 := by linarith
  rw [← floerConformalJetCoeff_comp_exchangeMap_comp_transferCoeff ω J Ks Kt hζ1
    (preglueEnd_comp_exchangeMap_eventuallyEq (by rwa [fst_positiveEndCoord_positiveEndChart]))
    (isWeight_cylindricalWeight.pos _
      (positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc₀ hc₁ (by linarith)))]
  exact hζ hRζ

/-- **The data read through `ψ` satisfy the gluing hypotheses at the standard output end.** Under
the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`, without its
right inverses, the data, `u` and the pre-glued pair of pants read through the cut-off translation
`ψ = Φ_c` satisfy the conclusions of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued` at the output end, and the
coefficient field along `u ∘ ψ` is essentially bounded. -/
private theorem exists_forall_pos_eventually_floerConformalJetCoeff_comp_exchangeMap_glued
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal)) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
    MemLp (fun ζ ↦ (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c)
        (positiveEndChart inf (s, t))).comp
          ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff inf (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ))
      (fun t ↦ endModelCoeff inf (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord inf z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
            (preglueEnd inf x (u ∘ exchangeMap c) v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
          δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
            (preglueEnd inf x (u ∘ exchangeMap c) v R) (positiveEndChart inf ζ)).comp
              ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation inf (fun t ↦ Je t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤
            δ) := by
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hψS (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      exchangeMap c z ∈ thricePuncturedSphereReal :=
    (exchangeMap_mem_thricePuncturedSphereReal_iff hc z).2 hz
  have hψ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (exchangeMap c p.1, p.2) :=
    ((contDiff_exchangeMap c).comp contDiff_fst).prodMk contDiff_snd
  have hψζ (ζ : ℝ × ℝ) (hζ : 1 < ζ.1) :
      exchangeMap c =ᶠ[𝓝 (positiveEndChart inf ζ)] (· + (c, 0)) :=
    exchangeMap_eventuallyEq_add_of_one_lt (by rwa [fst_positiveEndCoord_positiveEndChart])
  -- Read through `ψ`, the data and `u` are pair-of-pants data and a solution far out on the
  -- standard output end, and the gluing estimates of the pre-glued pair of pants apply.
  have hM' := memLp_floerConformalJetCoeff_comp_exchangeMap ω hc₀ hc₁
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) hJ hKs hKt hu hM
  refine ⟨hM', ?_⟩
  exact exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH inf hHs hJe hJep
      (J := fun z ↦ J (exchangeMap c z)) (Ks := fun z ↦ Ks (exchangeMap c z))
      (Kt := fun z ↦ Kt (exchangeMap c z)) (u := u ∘ exchangeMap c)
      (fun z hz y ↦ ContDiffAt.comp
        (g := fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y)
        (hJ _ (hψS z hz) y) (hψ.of_le one_le_two).contDiffAt) hT₀
      (fun ζ hζ ↦ by rw [(hψζ ζ (by linarith)).eq_of_nhds]; exact hJeq ζ hζ)
      (fun z hz y ↦ ContDiffAt.comp (g := uncurry Ks) (z, y) (hKs _ (hψS z hz) y) hψ.contDiffAt)
      (fun z hz y ↦ ContDiffAt.comp (g := uncurry Kt) (z, y) (hKt _ (hψS z hz) y) hψ.contDiffAt)
      (fun ζ hζ ↦ by simp only [(hψζ ζ (by linarith)).eq_of_nhds]; exact hK ζ hζ) hx hxp
      (hu.comp (contDiff_exchangeMap c).contDiffOn hψS)
      (fun ζ hζ ↦ by
        rw [perturbedFDeriv_comp_of_eventuallyEq_add ω Ks Kt u (hψζ ζ (by linarith)), comp_apply,
          (hψζ ζ (by linarith)).eq_of_nhds]
        exact hF ζ hζ)
      hv hvp hvF hvB hκ
      (by
        filter_upwards [hux', eventually_gt_atTop 1] with s hs hs1 t ht
        rw [comp_apply, comp_apply, (hψζ (s, t) hs1).eq_of_nhds]
        exact hs t ht)
      (by
        filter_upwards [hdux', eventually_gt_atTop 1] with s hs hs1 t ht
        have he : (u ∘ exchangeMap c) ∘ positiveEndChart inf =ᶠ[𝓝 (s, t)]
            fun ζ ↦ u (positiveEndChart inf ζ + (c, 0)) := by
          filter_upwards [(continuous_fst.tendsto (s, t)).eventually (lt_mem_nhds hs1)] with ζ hζ
          exact congrArg u (hψζ ζ hζ).eq_of_nhds
        rw [he.fderiv_eq]
        exact hs t ht)
      hvx' hdvx' hM'

/-- **Uniformly bounded right inverses along the pair of pants pre-glued at a recentred output
end.** Let `0 ≤ c ≤ 1`, and let `u` be a map of the pair of pants `S = ℂ ∖ {0, 1}`, `C¹` on `S`,
which beyond the height `T₀ ≥ 2` of the output end recentred at `c`, in the chart
`ζ ↦ φ'_∞(ζ) + (c, 0)`, solves the Floer equation for structures `J_∞(t)` and the translate by
`(c, 0)` of the pair-of-pants perturbation of period-one `C²` Hamiltonians `H_q`. Let `v` be a `C¹`
Floer cylinder of the end datum `H'_∞(t) dt`, of period one in `t`, with bounded coefficients.
Suppose that `u` read in the recentred chart converges to an orbit `x` in `C¹` at the exponential
rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the linearized operators
`D_u : W^{1,2}_0(S) → L²(S)` of the cylindrical weight and `D_v : W^{1,2}(ℝ × S¹) → L²` have
bounded right inverses, then there is a constant `C₁` such that for every large gluing parameter
`R` the linearized operator along the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the
recentred output end has a right inverse of norm at most `C₁`. The perturbation of the member `c`
of the input-exchange family has such components far out on the output end
(`TauCeti.Floer.exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord`). -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ C₁ := by
  -- Read through `ψ`, the data and `u` are pair-of-pants data and a solution far out on the
  -- standard output end, and the gluing estimates of the pre-glued pair of pants apply.
  obtain ⟨hM', hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_comp_exchangeMap_glued ω hH hHs hc₀ hc₁
      hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  -- The transfer along the recentred output end, cut off beyond its height `1`.
  set Φc := (positiveEndBandChart inf).translate (c, 0) with hΦc
  obtain ⟨β, τ, Tr, hTr, hβN, hτ, hβ1⟩ := exists_transferH1_translate_positiveEndBandChart_inf
    (V := V) hc₀ hc₁
  -- The coefficient field of `D_u`, read in the recentred chart, converges to the end model.
  have hMGc := tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff_translate ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt hc₀ hc₁ hMG
  -- The linear gluing estimate along the recentred chart.
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  obtain ⟨BM, hBM⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  obtain ⟨BM', hBM'⟩ : ∃ BM' : ℝ, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
          BM' :=
    ⟨_, ae_le_lpNorm_exponent_top hM'⟩
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := Φc.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (Tr := Tr) hTr hβN hτ hβ1 hM hN hMGc
    hNG (Q₁ := Qu) (by rwa [floerConformalSobolevOperator_def] at hQu)
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ)
      (by rwa [floerSobolevOperator_def] at hQv)) (max BM (2 * B))
  -- For every long neck, the coefficient field along `w_R` is glued from those along `u` and `v`.
  refine ⟨Cg, ?_⟩
  filter_upwards [eventually_ae_norm_floerConformalJetCoeff_preglueAffineEnd_le ω
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt hBM hBM'
      (fun δ hδ ↦ (hglued δ hδ).mono fun _ h ↦ ⟨h.2.1, h.2.2.1⟩) hδ,
    hglued δ hδ, eventually_ge_atTop R₀, eventually_ge_atTop 2] with R hcb hgR hR₀ hR2
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR₀ _
    (memLp_floerConformalJetCoeff_preglueAffineEnd_of_ae_le ω
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) hJ hKs hKt
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
        ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le one_le_two) hx) hxp hu hv hvp
      (by linarith) (hcb.mono fun _ h ↦ h.1))
    (hcb.mono fun _ h ↦ h.1) (hcb.mono fun _ h ↦ h.2)
    -- Far out, the field along `w_R` read in the recentred chart is the one read through `ψ`.
    (ae_norm_floerConformalJetCoeff_preglueAffineEnd_comp_transferCoeff_sub_le ω
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt hc₀ hc₁
      (fun ζ ↦ (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)) hR2 hgR.2.2.2)
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

end SymplecticForm

end TauCeti
