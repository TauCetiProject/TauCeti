/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CurvatureComparison
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Limit
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.FlatChart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Mass
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Wedge

/-!
# Limits of large-parameter solutions losing the mass of their cutoff currents

Consider solutions of the large-parameter Seiberg–Witten equations at parameters `r_k → ∞`,
written in a flat chart `E` of dimension four with an orthogonal complex structure `J`, a
positively oriented unitary frame `e` and Kähler form `ω`. The normalized spinor is
`α_k u₀ + β_k` with `u₀` a unit canonical spinor, the connection is `a_k = i b_k`, and the real
curvature `i F_{a_k} = -d b_k` satisfies

`i F_a + ⋆ i F_a = (r / 4) ω - q(√r (α u₀ + β)) - η`.

The cutoff currents `Θ_k = i F_{a_k} + d(χ(|α_k|²) τ_k)` (`TauCeti.SeibergWitten.cutoffCurrent`)
converge to the current of the limiting curve. This file shows that when their mass `∫_K |Θ_k|`
tends to `0` on every compact set `K`, the zero sets of the `α_k` have no limit points.

* **The defect energy is controlled by the curvature.** The curvature equation bounds the defect
  density `δ = (r / 4) |1 - |α|² - |β|²|` by the Kähler component of `i F_a`,
  `δ ≤ ⟪ω, i F_a⟫ + K / 2 + √2 ‖η‖ / 2`
  (`TauCeti.SeibergWitten.div_mul_abs_one_sub_sub_le_inner_add`),
  and `⟪ω, i F_a⟫ vol = i F_a ∧ ω`. So for a test function `ψ ≥ 0`,
  `∫ ψ δ ≤ ∫ i F_a ∧ ψ ω + (K / 2 + √2 N / 2) ∫ ψ`
  (`TauCeti.SeibergWitten.integral_defectMeasure_le_integral_wedge_add`).
* **Loss of mass bounds the limit defect measure.** The curvature current `i F_a` and the cutoff
  current `Θ` have the same limits against test forms
  (`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero`), and
  `∫ Θ_k ∧ ψ ω → 0` when the mass of `Θ_k` tends to `0`. Hence every vague limit `ν` of the defect
  measures satisfies `∫ ψ dν ≤ (K / 2 + √2 N / 2) ∫ ψ dμ`
  (`TauCeti.SeibergWitten.integral_le_mul_integral_of_tendsto_setIntegral_norm_cutoffCurrent`),
  and testing with bump functions gives the quartic upper density `ν (B_s(y)) ≤ M s⁴`
  (`TauCeti.SeibergWitten.exists_forall_measure_closedBall_le_ofReal_mul_pow_four`).
* **The limit of the zero sets is empty.** Taubes's monotonicity inequality gives the limit
  defect measure quadratic lower density `ν (B_s(y)) ≥ c s²` at the points `y` of the
  Kuratowski limit `Z₀` of the zero sets (`TauCeti.SeibergWitten.`
  `exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall`).
  For small `s` this contradicts the quartic upper bound, so `Z₀ = ∅`
  (`TauCeti.SeibergWitten.eq_empty_of_isKuratowskiLimit_of_tendsto_setIntegral_norm_cutoffCurrent`).

This reaches the conclusion of `TauCeti.SeibergWitten.eq_empty_of_tendsto_setIntegral_norm`
without its hypothesis that the limit zero charges are positive on pseudoholomorphic discs; the
inputs are instead the curvature equation and Taubes's coarse bounds and monotonicity inequality.
On a closed symplectic four-manifold the mass of the cutoff current exceeds its area
`2π ⟨c₁(E) ∪ [ω], [X]⟩` by `O(r^(-1/2))`
(`TauCeti.SeibergWitten.integral_norm_le_integral_inner_kahlerForm_add_div`), so the mass tends to
`0` for a label of area zero, such as a torsion label.

## Main results

* `TauCeti.SeibergWitten.integral_defectMeasure_le_integral_wedge_add`: the defect energy against a
  test function is bounded by the pairing of the curvature with `ψ ω`.
* `TauCeti.SeibergWitten.integral_le_mul_integral_of_tendsto_setIntegral_norm_cutoffCurrent`: a
  limit of defect measures is bounded by a multiple of Lebesgue measure when the cutoff currents
  lose their mass.
* `TauCeti.SeibergWitten.exists_forall_measure_closedBall_le_ofReal_mul_pow_four`: such a limit
  has quartic upper density.
* `TauCeti.SeibergWitten.eq_empty_of_isKuratowskiLimit_of_tendsto_setIntegral_norm_cutoffCurrent`:
  the limit of the zero sets is then empty.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 3 and 5.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra ContinuousAlternatingMap Filter Module Metric MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace ENNReal NNReal Topology CompactlySupported

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 4)]
  [MeasurableSpace E] [BorelSpace E]
  {Q : QuadraticForm ℝ E} {o : Orientation ℝ E (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ E} {J : AlmostComplexStructure E}
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hkl : 2 + 2 = finrank ℝ E) (he : e.toBasis.orientation = o)

attribute [local instance] finiteDimensional_of_finrank_four

omit [MeasurableSpace E] [BorelSpace E] in
include h₀ h₂₃ hQ he in
/-- Pointwise form of `integral_defectMeasure_le_integral_wedge_add`. -/
private theorem mul_div_mul_abs_le_wedge_add {G : E [⋀^Fin 2]→L[ℝ] ℝ}
    {u₀ β : positiveHalfSpinors o ρ} {a : ℂ} {η : ⋀[ℝ]^2 E} {r K N s : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (hs : 0 ≤ s) (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    (hu₀1 : ‖u₀‖ = 1) (hβ : cliffordProjection o ρ J.kahlerForm β = 0)
    (hφβ : ‖a‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r) (hη : ‖η‖ ≤ N)
    (hG : (alternatingFormEquiv E 2).symm G + o.hodgeStar hkl ((alternatingFormEquiv E 2).symm G) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (a • u₀ + β)) : ⋀[ℝ]^2 E) - η) :
    r / 4 * |1 - ‖a‖ ^ 2 - ‖β‖ ^ 2| * s ≤
      wedge G (s • alternatingFormEquiv E 2 J.kahlerForm) e.toBasis +
        (K / 2 + √2 * N / 2) * s := by
  have hnorm : ‖a • u₀‖ = ‖a‖ := by rw [norm_smul, hu₀1, mul_one]
  have h := div_mul_abs_one_sub_sub_le_apply_add_apply_add h₀ h₂₃ hQ hkl he hr hK
    (by rw [map_smul, hu₀]) hβ (by rwa [hnorm]) hG
  rw [hnorm] at h
  -- `G ∧ s ω = s ⟪ω, G⟫ vol`, and `⟪ω, G⟫ = G(e₀, e₁) + G(e₂, e₃)`. The index cast along
  -- `2 + 2 = 4` is the identity.
  have hv : (⇑e.toBasis ∘ Fin.cast (Nat.add_comm 2 2)) = ⇑e ∘ finCongr (hkl.trans Fact.out) := rfl
  rw [wedge_smul_right, smul_apply, wedge_comm, hv,
    AlmostComplexStructure.wedge_alternatingFormEquiv_kahlerForm_apply h₀ h₂₃ hkl,
    AlmostComplexStructure.inner_kahlerForm_alternatingFormEquiv_symm h₀ h₂₃,
    show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul, smul_eq_mul]
  have : √2 * ‖η‖ / 2 ≤ √2 * N / 2 := by gcongr
  nlinarith

include h₀ h₂₃ hQ he in
/-- **The defect energy against a test function is bounded by the Kähler component of the
curvature.** Let `ψ ≥ 0` be a continuous, compactly supported function, `u₀` a unit canonical
spinor, and let `G` be a continuous two-form field such that on the support of `ψ` the curvature
equation `G + ⋆G = (r / 4) ω - q(√r (α u₀ + β)) - η` holds, with `β` in the complement of the
canonical line, `|α|² + |β|² ≤ 1 + K / r` and `‖η‖ ≤ N`, where `r > 0` and `K ≥ 0`. Then for every
measure `μ` that is finite on compact sets, the defect measure
`(r / 4) |1 - |α|² - |β|²| μ` satisfies

`∫ ψ d((r / 4) |1 - |α|² - |β|²| μ) ≤ ∫ G ∧ ψ ω dμ + (K / 2 + √2 N / 2) ∫ ψ dμ`,

with the four-form `G ∧ ψ ω` evaluated on the frame `e`. -/
theorem integral_defectMeasure_le_integral_wedge_add {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {ψ : E → ℝ} {G : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    {u₀ : positiveHalfSpinors o ρ} {α : E → ℂ} {β : E → positiveHalfSpinors o ρ}
    {η : E → ⋀[ℝ]^2 E} {r K N : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : 0 ≤ ψ) (hα : Continuous α) (hβc : Continuous β)
    (hGc : Continuous G) (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀1 : ‖u₀‖ = 1)
    (hβ : ∀ x ∈ tsupport ψ, cliffordProjection o ρ J.kahlerForm (β x) = 0)
    (hφβ : ∀ x ∈ tsupport ψ, ‖α x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + K / r)
    (hη : ∀ x ∈ tsupport ψ, ‖η x‖ ≤ N)
    (hG : ∀ x ∈ tsupport ψ, (alternatingFormEquiv E 2).symm (G x) +
      o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (G x)) = (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α x • u₀ + β x)) : ⋀[ℝ]^2 E) - η x) :
    ∫ x, ψ x ∂defectMeasure μ r α β ≤
      ∫ x, wedge (G x) (ψ x • alternatingFormEquiv E 2 J.kahlerForm) e.toBasis ∂μ +
        (K / 2 + √2 * N / 2) * ∫ x, ψ x ∂μ := by
  rw [defectMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hδ (x : E) : (ENNReal.ofReal (r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|)).toReal =
      r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| := ENNReal.toReal_ofReal (by positivity)
  have hδc : Continuous fun x ↦ r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| := by fun_prop
  simp_rw [hδ, smul_eq_mul]
  have hw : Continuous fun x ↦
      wedge (G x) (ψ x • alternatingFormEquiv E 2 J.kahlerForm) e.toBasis := by
    have h : ContDiff ℝ 0 fun x ↦ wedge (G x) (ψ x • alternatingFormEquiv E 2 J.kahlerForm) :=
      (contDiff_zero.2 hGc).wedge (contDiff_zero.2 (hψ.smul continuous_const))
    replace h := h.continuous
    exact (ContinuousAlternatingMap.apply ℝ E ℝ e.toBasis).continuous.comp h
  have hwc : HasCompactSupport fun x ↦
      wedge (G x) (ψ x • alternatingFormEquiv E 2 J.kahlerForm) e.toBasis :=
    hψc.mono fun x hx h ↦ hx (by simp [h])
  have hcψ : Continuous fun x ↦ (K / 2 + √2 * N / 2) * ψ x := continuous_const.mul hψ
  rw [← integral_const_mul, ← integral_add (hw.integrable_of_hasCompactSupport hwc)
    (hcψ.integrable_of_hasCompactSupport hψc.mul_left)]
  refine integral_mono ((hδc.mul hψ).integrable_of_hasCompactSupport hψc.mul_left)
    ((hw.add hcψ).integrable_of_hasCompactSupport (hwc.add hψc.mul_left)) fun x ↦ ?_
  by_cases hx : x ∈ tsupport ψ
  · exact mul_div_mul_abs_le_wedge_add h₀ h₂₃ hQ hkl he hr hK (hψ0 x) hu₀ hu₀1 (hβ x hx)
      (hφβ x hx) (hη x hx) (hG x hx)
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul, wedge_zero_right, zero_apply,
      mul_zero, add_zero, le_refl]

omit [Fact (finrank ℝ E = 4)] in
/-- If the mass of continuous two-form fields `Θ_i` on a compact set `S` tends to `0`, then their
pairings `∫ Θ_i ∧ ζ` with a continuous two-form field `ζ` vanishing off `S` tend to `0`. -/
private theorem tendsto_integral_wedge_apply_toBasis_nhds_zero {ι : Type*} {l : Filter ι}
    {μ : Measure E} {S : Set E} {Θ : ι → E → E [⋀^Fin 2]→L[ℝ] ℝ} {ζ : E → E [⋀^Fin 2]→L[ℝ] ℝ}
    (hS : IsCompact S) (hζ : Continuous ζ) (hζS : ∀ x ∉ S, ζ x = 0)
    (hΘ : ∀ᶠ i in l, Continuous (Θ i)) [IsFiniteMeasureOnCompacts μ]
    (hmass : Tendsto (fun i ↦ ∫ x in S, ‖Θ i x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, wedge (Θ i x) (ζ x) e.toBasis ∂μ) l (𝓝 0) := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn hζ.continuousOn
  refine squeeze_zero_norm' ?_ (by simpa using hmass.const_mul (6 * A))
  filter_upwards [hΘ] with i hΘi
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun x hx ↦ by
    simp [hζS x hx], ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hΘi.norm.const_mul _).continuousOn.integrableOn_compact hS)
    ((ae_restrict_mem hS.measurableSet).mono fun x hx ↦ ?_)
  -- On the orthonormal frame `e`, `|(Θ ∧ ζ)(e)| ≤ ‖Θ ∧ ζ‖ ≤ 6 ‖Θ‖ ‖ζ‖`.
  have he1 : ∏ j, ‖e.toBasis j‖ = 1 := by simp [e.orthonormal.1]
  have h := (le_opNorm (wedge (Θ i x) (ζ x)) e.toBasis).trans_eq (by rw [he1, mul_one])
  have hw := norm_wedge_le (Θ i x) (ζ x)
  norm_num [Nat.choose] at hw
  have := norm_nonneg (Θ i x)
  have := hA x hx
  nlinarith

include h₀ h₂₃ hQ he in
/-- **A limit of defect measures is bounded by Lebesgue measure when the cutoff currents lose their
mass.** Let `(a_i, α_i, β_i)`, `a_i = i b_i`, be fields along a nontrivial filter `l` at parameters
`r_i → ∞` with a fixed unit canonical spinor `u₀`, and let `S` be a compact set on which eventually

* the curvature equation `i F_{a_i} + ⋆ i F_{a_i} = (r_i / 4) ω - q(√r_i (α_i u₀ + β_i)) - η_i`
  holds, with `i F_{a_i} = -d b_i`, `β_i` in the complement of the canonical line and
  `‖η_i‖ ≤ N`;
* `|α_i|² + |β_i|² ≤ 1 + K / r_i`, and the coarse bounds of
  `TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero` hold with
  a constant `C`.

Suppose the mass `∫_S |Θ_i|` of the cutoff currents tends to `0`. If `ψ ≥ 0` is a `C²` function
supported in `S` along which the defect measures `(r_i / 4) |1 - |α_i|² - |β_i|²| μ` converge to
`∫ ψ dν`, then

`∫ ψ dν ≤ (K / 2 + √2 N / 2) ∫ ψ dμ`,

where `μ` is the Lebesgue measure of the frame `e`. -/
theorem integral_le_mul_integral_of_tendsto_setIntegral_norm_cutoffCurrent {ι : Type*}
    {l : Filter ι} [l.NeBot] {χ : ℝ → ℝ} {c C K N : ℝ} {S : Set E} {ψ : E → ℝ}
    {ν : Measure E} {u₀ : positiveHalfSpinors o ρ} {α : ι → E → ℂ}
    {β : ι → E → positiveHalfSpinors o ρ} {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {η : ι → E → ⋀[ℝ]^2 E} {r : ι → ℝ} (hr : Tendsto r l atTop) (hK : 0 ≤ K) (hc : 0 < c)
    (hχc : ∀ t < c, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1) (hχ : ContDiff ℝ 1 χ) (hS : IsCompact S)
    (hψ : ContDiff ℝ 2 ψ) (hψS : tsupport ψ ⊆ S) (hψ0 : 0 ≤ ψ)
    (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀1 : ‖u₀‖ = 1)
    (hα : ∀ᶠ i in l, ContDiff ℝ 2 (α i)) (hb : ∀ᶠ i in l, ContDiff ℝ 1 (b i))
    (hβc : ∀ᶠ i in l, Continuous (β i))
    (hβ : ∀ᶠ i in l, ∀ x ∈ S, cliffordProjection o ρ J.kahlerForm (β i x) = 0)
    (hF : ∀ᶠ i in l, ∀ x ∈ S, (alternatingFormEquiv E 2).symm (-extDeriv (b i) x) +
      o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (-extDeriv (b i) x)) =
        (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r i) : ℝ) : ℂ) • (α i x • u₀ + β i x)) : ⋀[ℝ]^2 E) - η i x)
    (hη : ∀ᶠ i in l, ∀ x ∈ S, ‖η i x‖ ≤ N)
    (hφβ : ∀ᶠ i in l, ∀ x ∈ S, ‖α i x‖ ^ 2 + ‖β i x‖ ^ 2 ≤ 1 + K / r i)
    (hL1 : ∀ᶠ i in l,
      r i * ∫ x in S, |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2| ∂e.toBasis.addHaar ≤ C)
    (hβK : ∀ᶠ i in l, ∀ x ∈ S,
      ‖β i x‖ ^ 2 ≤ C / r i * max (1 - ‖α i x‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ᶠ i in l, ∀ x ∈ S,
      ‖covariantDeriv (b i) (α i) x‖ ^ 2 ≤ C * r i * max (1 - ‖α i x‖ ^ 2) 0 + C)
    (hDbar : ∀ᶠ i in l,
      √(∫ x in S, ‖covariantDBar J (b i) (α i) x‖ ^ 2 ∂e.toBasis.addHaar) ≤
        C / √(r i) * (√(∫ x in S, ‖covariantDeriv (b i) (α i) x‖ ^ 2 ∂e.toBasis.addHaar) + 1))
    (hΘ : Tendsto (fun i ↦ ∫ x in S, ‖cutoffCurrent χ (b i) (α i) x‖ ∂e.toBasis.addHaar) l
      (𝓝 0))
    (hν : Tendsto (fun i ↦ ∫ x, ψ x ∂defectMeasure e.toBasis.addHaar (r i) (α i) (β i)) l
      (𝓝 (∫ x, ψ x ∂ν))) :
    ∫ x, ψ x ∂ν ≤ (K / 2 + √2 * N / 2) * ∫ x, ψ x ∂e.toBasis.addHaar := by
  set μ := e.toBasis.addHaar
  set ζ : E → E [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ ψ x • alternatingFormEquiv E 2 J.kahlerForm
  have hζ : ContDiff ℝ 2 ζ := hψ.smul contDiff_const
  have hζS : tsupport ζ ⊆ S := (tsupport_smul_subset_left _ _).trans hψS
  have hψc : HasCompactSupport ψ := hS.of_isClosed_subset (isClosed_tsupport ψ) hψS
  have hζc : HasCompactSupport ζ := hS.of_isClosed_subset (isClosed_tsupport ζ) hζS
  have hχ₀ : χ =ᶠ[𝓝 0] 0 := eventually_of_mem (Iio_mem_nhds hc) hχc
  have hΘc {i : ι} (hαi : ContDiff ℝ 2 (α i)) (hbi : ContDiff ℝ 1 (b i)) :
      Continuous (cutoffCurrent χ (b i) (α i)) :=
    (contDiff_cutoffCurrent (m := 0) (n := 1) hαi hbi hχ hχ₀ (by norm_num)).continuous
  have hdb {i : ι} (hbi : ContDiff ℝ 1 (b i)) : Continuous (extDeriv (b i)) :=
    (contDiff_extDeriv (r := 0) hbi (by norm_num)).continuous
  have hwc {G : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hG : Continuous G) :
      Integrable (fun x ↦ wedge (G x) (ζ x) e.toBasis) μ := by
    have h : ContDiff ℝ 0 fun x ↦ wedge (G x) (ζ x) := (contDiff_zero.2 hG).wedge
      (hζ.of_le (by norm_num))
    exact ((ContinuousAlternatingMap.apply ℝ E ℝ e.toBasis).continuous.comp
      h.continuous).integrable_of_hasCompactSupport
        (hζc.mono fun x hx h ↦ hx (by simp [h]))
  -- `Θ - i F_a` pairs with `ζ` to `o(1)` by the comparison of the two currents.
  have hcmp := tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero J e.toBasis hc hχc
    hχ₁ hχ hα hb hζ hS hζS hr (by
      filter_upwards [hα, hβc] with i hαi hβi
      exact (by fun_prop : Continuous fun x ↦ 1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2).continuousOn
        |>.integrableOn_compact hS) hL1 hβK hgrad hDbar
  -- `Θ` pairs with `ζ` to `o(1)` since its mass on `S` tends to `0`.
  have hmass := tendsto_integral_wedge_apply_toBasis_nhds_zero (e := e) hS hζ.continuous
    (fun x hx ↦ by simp [ζ, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψS h)])
    (by filter_upwards [hα, hb] with i hαi hbi using hΘc hαi hbi) hΘ
  -- The finite-parameter bound, with `- d b_i = Θ_i - (Θ_i + d b_i)`.
  have hfin : ∀ᶠ i in l, ∫ x, ψ x ∂defectMeasure μ (r i) (α i) (β i) ≤
      (∫ x, wedge (cutoffCurrent χ (b i) (α i) x) (ζ x) e.toBasis ∂μ -
        ∫ x, wedge (cutoffCurrent χ (b i) (α i) x + extDeriv (b i) x) (ζ x) e.toBasis ∂μ) +
          (K / 2 + √2 * N / 2) * ∫ x, ψ x ∂μ := by
    filter_upwards [hα, hb, hβc, hβ, hF, hη, hφβ, hr.eventually_gt_atTop 0]
      with i hαi hbi hβci hβi hFi hηi hφβi hri
    refine (integral_defectMeasure_le_integral_wedge_add (μ := μ)
      (G := fun x ↦ -extDeriv (b i) x) h₀ h₂₃ hQ hkl he hri hK hψ.continuous hψc hψ0
      hαi.continuous hβci (hdb hbi).neg hu₀ hu₀1 (fun x hx ↦ hβi x (hψS hx))
      (fun x hx ↦ hφβi x (hψS hx)) (fun x hx ↦ hηi x (hψS hx))
      (fun x hx ↦ hFi x (hψS hx))).trans_eq ?_
    rw [← integral_sub (hwc (hΘc hαi hbi))
      (hwc (G := fun x ↦ cutoffCurrent χ (b i) (α i) x + extDeriv (b i) x)
        ((hΘc hαi hbi).add (hdb hbi)))]
    congr 2 with x
    rw [wedge_add_left, add_apply, sub_add_cancel_left, ← neg_one_smul ℝ (extDeriv (b i) x),
      wedge_smul_left, smul_apply, neg_one_smul]
  have hlim := (hmass.sub hcmp).add_const ((K / 2 + √2 * N / 2) * ∫ x, ψ x ∂μ)
  rw [sub_zero, zero_add] at hlim
  exact le_of_tendsto_of_tendsto hν hlim hfin

/-- Taubes's coarse bounds `|α|² ≤ 1 + C / r` and `|β|² ≤ (C / r) w₊ + C / r²` give
`|α|² + |β|² ≤ 1 + 3 C' / r` for `r ≥ 1` and `C ≤ C'`, `0 ≤ C'`. -/
private theorem add_le_one_add_three_mul_div {a d r C C' : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r)
    (hCC : C ≤ C') (hC' : 0 ≤ C') (haC : a ≤ 1 + C / r)
    (hdC : d ≤ C / r * max (1 - a) 0 + C / r ^ 2) : a + d ≤ 1 + 3 * C' / r := by
  have hm1 : max (1 - a) 0 ≤ 1 := max_le (by linarith) zero_le_one
  have h1 : C / r ≤ C' / r := by gcongr
  have h2 : C / r * max (1 - a) 0 ≤ C' / r := by
    calc C / r * max (1 - a) 0 ≤ C' / r * max (1 - a) 0 := by gcongr
      _ ≤ C' / r * 1 := by gcongr
      _ = C' / r := mul_one _
  have h3 : C / r ^ 2 ≤ C' / r := by
    calc C / r ^ 2 ≤ C' / r ^ 2 := by gcongr
      _ ≤ C' / r := by
        gcongr
        nlinarith
  have h4 : 3 * C' / r = C' / r + C' / r + C' / r := by ring
  linarith

/-- If `∫ f dν ≤ M₀ ∫ f dμ` for a bump function `f` equal to `1` on `B_s(y)` and supported in
`B_{2s}(y)`, then `ν (B_s(y)) ≤ 16 M₀ μ(B₁) s⁴` in a four-dimensional space. -/
private theorem measure_closedBall_le_of_integral_le {ν μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [μ.IsAddHaarMeasure] {y : E} {M₀ : ℝ} (f : ContDiffBump y)
    (hf : f.rOut = 2 * f.rIn) (hM₀ : 0 ≤ M₀) (hint : ∫ x, f x ∂ν ≤ M₀ * ∫ x, f x ∂μ) :
    ν (closedBall y f.rIn) ≤ ENNReal.ofReal (M₀ * 2 ^ 4 * μ.real (closedBall 0 1) * f.rIn ^ 4) := by
  have h1 : ν.real (closedBall y f.rIn) ≤ ∫ x, f x ∂ν := f.measure_closedBall_le_integral ν
  have h2 : ∫ x, f x ∂μ ≤ μ.real (closedBall y f.rOut) := f.integral_le_measure_closedBall μ
  have h3 : μ.real (closedBall y f.rOut) = (2 * f.rIn) ^ 4 * μ.real (closedBall 0 1) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall' μ y f.rOut_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg f.rOut_pos.le _),
      Fact.out (p := finrank ℝ E = 4),
      hf]
  rw [← ofReal_measureReal (isCompact_closedBall y f.rIn).measure_lt_top.ne]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ν.real (closedBall y f.rIn) ≤ M₀ * ∫ x, f x ∂μ := h1.trans hint
    _ ≤ M₀ * ((2 * f.rIn) ^ 4 * μ.real (closedBall 0 1)) := by rw [← h3]; gcongr
    _ = _ := by ring

include h₀ h₂₃ hQ he in
/-- **Limits of defect measures losing the mass of their cutoff currents have quartic upper
density.** Let `(a_i, α_i, β_i)`, `a_i = i b_i`, be fields along a nontrivial filter `l` at
parameters `r_i → ∞` with a fixed unit canonical spinor `u₀`, satisfying everywhere the curvature
equation `i F_{a_i} + ⋆ i F_{a_i} = (r_i / 4) ω - q(√r_i (α_i u₀ + β_i)) - η_i`,
`i F_{a_i} = -d b_i`, with `β_i` in the complement of the canonical line. Suppose that, locally
uniformly, eventually

* the forcing `η_i` is bounded, the `L¹` defect bound `r_i ∫_K |1 - |α_i|² - |β_i|²| ≤ C` and the
  `L²` bound on `∂bar_{a_i} α_i` of
  `TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_add_extDeriv_wedge_nhds_zero` hold on
  every compact set `K`, and
* near every point Taubes's coarse bounds `|α|² ≤ 1 + C / r`, `|β|² ≤ (C / r) w₊ + C / r²` and
  `|∇_a α|² ≤ C r w₊ + C` hold, with `w₊ = max (1 - |α|²) 0`.

If the mass `∫_K |Θ_i|` of the cutoff currents tends to `0` on every compact set `K`, then every
vague limit `ν` of the defect measures `(r_i / 4) |1 - |α_i|² - |β_i|²| μ` satisfies
`ν (B_s(y)) ≤ M s⁴` for all small radii `s`, with `M` depending on `y`. -/
theorem exists_forall_measure_closedBall_le_ofReal_mul_pow_four {ι : Type*} {l : Filter ι}
    [l.NeBot] {χ : ℝ → ℝ} {c : ℝ} {ν : Measure E} [IsLocallyFiniteMeasure ν]
    {u₀ : positiveHalfSpinors o ρ} {α : ι → E → ℂ} {β : ι → E → positiveHalfSpinors o ρ}
    {b : ι → E → E [⋀^Fin 1]→L[ℝ] ℝ} {η : ι → E → ⋀[ℝ]^2 E} {r : ι → ℝ}
    (hr : Tendsto r l atTop) (hc : 0 < c) (hχc : ∀ t < c, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (hχ : ContDiff ℝ 1 χ) (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀1 : ‖u₀‖ = 1)
    (hα : ∀ i, ContDiff ℝ 2 (α i)) (hb : ∀ i, ContDiff ℝ 1 (b i))
    (hβc : ∀ i, Continuous (β i))
    (hβ : ∀ i x, cliffordProjection o ρ J.kahlerForm (β i x) = 0)
    (hF : ∀ i x, (alternatingFormEquiv E 2).symm (-extDeriv (b i) x) +
      o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (-extDeriv (b i) x)) =
        (r i / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r i) : ℝ) : ℂ) • (α i x • u₀ + β i x)) : ⋀[ℝ]^2 E) - η i x)
    (hη : ∀ K, IsCompact K → ∃ N, ∀ᶠ i in l, ∀ x ∈ K, ‖η i x‖ ≤ N)
    (hL1 : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in l,
      r i * ∫ x in K, |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2| ∂e.toBasis.addHaar ≤ C)
    (hcoarse : ∀ x, ∃ U ∈ 𝓝 x, ∃ C, ∀ᶠ i in l, ∀ y ∈ U, ‖α i y‖ ^ 2 ≤ 1 + C / r i ∧
      ‖β i y‖ ^ 2 ≤ C / r i * max (1 - ‖α i y‖ ^ 2) 0 + C / r i ^ 2 ∧
      ‖covariantDeriv (b i) (α i) y‖ ^ 2 ≤ C * r i * max (1 - ‖α i y‖ ^ 2) 0 + C)
    (hDbar : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in l,
      √(∫ x in K, ‖covariantDBar J (b i) (α i) x‖ ^ 2 ∂e.toBasis.addHaar) ≤
        C / √(r i) * (√(∫ x in K, ‖covariantDeriv (b i) (α i) x‖ ^ 2 ∂e.toBasis.addHaar) + 1))
    (hΘ : ∀ K, IsCompact K →
      Tendsto (fun i ↦ ∫ x in K, ‖cutoffCurrent χ (b i) (α i) x‖ ∂e.toBasis.addHaar) l (𝓝 0))
    (hν : ∀ f : C_c(E, ℝ), Tendsto
      (fun i ↦ ∫ x, f x ∂defectMeasure e.toBasis.addHaar (r i) (α i) (β i)) l
        (𝓝 (∫ x, f x ∂ν))) (y : E) :
    ∃ M, ∃ s₁ > 0, ∀ s, 0 < s → s ≤ s₁ → ν (closedBall y s) ≤ ENNReal.ofReal (M * s ^ 4) := by
  set μ := e.toBasis.addHaar
  obtain ⟨U, hU, C, hev⟩ := hcoarse y
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  set S := closedBall y (ε / 2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSU : S ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  obtain ⟨N, hN⟩ := hη S hS
  obtain ⟨C₁, hC₁⟩ := hL1 S hS
  obtain ⟨C₂, hC₂⟩ := hDbar S hS
  set C' := max (max (max C C₁) C₂) 0
  have hCC : C ≤ C' := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hC₁C : C₁ ≤ C' := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hC₂C : C₂ ≤ C' := le_max_of_le_left (le_max_right _ _)
  have hC' : 0 ≤ C' := le_max_right _ _
  set M₀ := 3 * C' / 2 + √2 * max N 0 / 2
  have hM₀ : 0 ≤ M₀ := by positivity
  refine ⟨M₀ * 2 ^ 4 * μ.real (closedBall 0 1), ε / 4, by positivity, fun s hs hsε ↦ ?_⟩
  let f : ContDiffBump y := ⟨s, 2 * s, hs, by linarith⟩
  have hfS : tsupport f ⊆ S := by
    rw [f.tsupport_eq]
    exact closedBall_subset_closedBall (by simp only [f]; linarith)
  have hf := integral_le_mul_integral_of_tendsto_setIntegral_norm_cutoffCurrent h₀ h₂₃ hQ hkl he
    (ν := ν) (K := 3 * C') (N := max N 0) (C := C') hr (by positivity) hc hχc hχ₁ hχ hS
    f.contDiff hfS (fun x ↦ f.nonneg) hu₀ hu₀1 (.of_forall hα) (.of_forall hb) (.of_forall hβc)
    (.of_forall fun i x _ ↦ hβ i x) (.of_forall fun i x _ ↦ hF i x)
    (hN.mono fun i hi x hx ↦ (hi x hx).trans (le_max_left _ _))
    (by
      filter_upwards [hev, hr.eventually_ge_atTop 1] with i hi hri x hx
      exact add_le_one_add_three_mul_div (sq_nonneg _) hri hCC hC' (hi x (hSU hx)).1
        (hi x (hSU hx)).2.1)
    (hC₁.mono fun i hi ↦ hi.trans hC₁C)
    (by
      filter_upwards [hev, hr.eventually_gt_atTop 0] with i hi hri x hx
      exact (hi x (hSU hx)).2.1.trans (by gcongr))
    (by
      filter_upwards [hev, hr.eventually_gt_atTop 0] with i hi hri x hx
      exact (hi x (hSU hx)).2.2.trans (by gcongr))
    (by
      filter_upwards [hC₂] with i hi
      exact hi.trans (by gcongr))
    (hΘ S hS) (hν ⟨⟨f, f.continuous⟩, f.hasCompactSupport⟩)
  exact measure_closedBall_le_of_integral_le f rfl hM₀ hf

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 4)] [BorelSpace E] in
/-- A bound on the defect measure of `K` gives the `L¹` defect bound
`r ∫_K |1 - |α|² - |β|²| ≤ 4 E_r(K)`. -/
private theorem mul_setIntegral_abs_le_four_mul_toReal {F : Type*} [NormedAddCommGroup F]
    {μ : Measure E} [SFinite μ] {α : E → ℂ} {β : E → F} {r : ℝ} {K : Set E} {A : ℝ≥0∞}
    (hr : 0 ≤ r) (hA : A ≠ ∞) (hle : defectMeasure μ r α β K ≤ A)
    (hm : AEStronglyMeasurable (fun x ↦ r / 4 * |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2|) (μ.restrict K)) :
    r * ∫ x in K, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ ≤ 4 * A.toReal := by
  rw [defectMeasure_apply] at hle
  have h := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ by positivity) hm
  rw [integral_const_mul] at h
  have h4 : r * ∫ x in K, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ =
      4 * (r / 4 * ∫ x in K, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂μ) := by ring
  rw [h4, h]
  gcongr

include h₀ h₂₃ hQ he in
/-- **A limit of large-parameter solutions losing the mass of its cutoff currents has no zeros.**
Let `(a_k, α_k, β_k)`, `a_k = i b_k`, be fields in a flat chart `E` of dimension four at
parameters `r_k → ∞`, with a fixed unit canonical spinor `u₀`, satisfying everywhere the
curvature equation `i F_{a_k} + ⋆ i F_{a_k} = (r_k / 4) ω - q(√r_k (α_k u₀ + β_k)) - η_k`,
`i F_{a_k} = -d b_k`, with `β_k` in the complement of the canonical line, and let the zero sets of
the `α_k` converge to `Z₀` in the sense of Kuratowski. Suppose that

* the hypotheses of
  `TauCeti.SeibergWitten.exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall`
  hold: the defect measures of compact sets are bounded, and near every point Taubes's coarse
  bounds and his monotonicity inequality at the zeros of `α_k` hold eventually;
* on every compact set the forcing `η_k` is eventually bounded and the `L²` bound
  `‖∂bar_{a_k} α_k‖₂ ≤ C r_k^(-1/2) (‖∇_{a_k} α_k‖₂ + 1)` holds eventually.

If the mass `∫_K |Θ_k|` of the cutoff currents tends to `0` on every compact set `K`, then
`Z₀` is empty. Indeed, a vague limit `ν` of a subsequence of the defect measures has quadratic
lower density `ν (B_s(y)) ≥ c s²` at the points `y` of `Z₀` (`TauCeti.SeibergWitten.`
`exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall`),
while the loss of mass gives the quartic upper bound `ν (B_s(y)) ≤ M s⁴`
(`TauCeti.SeibergWitten.exists_forall_measure_closedBall_le_ofReal_mul_pow_four`).
Unlike `TauCeti.SeibergWitten.eq_empty_of_tendsto_setIntegral_norm`, no positivity of the limit
zero charges of pseudoholomorphic discs is assumed. -/
theorem eq_empty_of_isKuratowskiLimit_of_tendsto_setIntegral_norm_cutoffCurrent {χ : ℝ → ℝ}
    {c : ℝ} {u₀ : positiveHalfSpinors o ρ} {α : ℕ → E → ℂ} {β : ℕ → E → positiveHalfSpinors o ρ}
    {b : ℕ → E → E [⋀^Fin 1]→L[ℝ] ℝ} {η : ℕ → E → ⋀[ℝ]^2 E} {r : ℕ → ℝ} {Z₀ : Set E}
    (hr : Tendsto r atTop atTop) (hc : 0 < c) (hχc : ∀ t < c, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1)
    (hχ : ContDiff ℝ 1 χ) (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀1 : ‖u₀‖ = 1)
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k))
    (hβc : ∀ k, Continuous (β k))
    (hβ : ∀ k x, cliffordProjection o ρ J.kahlerForm (β k x) = 0)
    (hF : ∀ k x, (alternatingFormEquiv E 2).symm (-extDeriv (b k) x) +
      o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (-extDeriv (b k) x)) =
        (r k / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√(r k) : ℝ) : ℂ) • (α k x • u₀ + β k x)) : ⋀[ℝ]^2 E) - η k x)
    (hη : ∀ K, IsCompact K → ∃ N, ∀ᶠ k in atTop, ∀ x ∈ K, ‖η k x‖ ≤ N)
    (hZ : IsKuratowskiLimit atTop (fun k ↦ α k ⁻¹' {0}) Z₀)
    (hmass : ∀ K, IsCompact K →
      ⨆ k, defectMeasure e.toBasis.addHaar (r k) (α k) (β k) K ≠ ∞)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, ∃ C C' C₁ K c₀ σ₀ : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ 0 ≤ C₁ ∧ 0 ≤ K ∧
      0 < c₀ ∧ 0 < σ₀ ∧ ∀ᶠ k in atTop,
        (∀ y ∈ U, ‖α k y‖ ^ 2 ≤ 1 + C / r k ∧
          ‖β k y‖ ^ 2 ≤ C / r k * max (1 - ‖α k y‖ ^ 2) 0 + C / r k ^ 2 ∧
          ‖covariantDeriv (b k) (α k) y‖ ^ 2 ≤ C * r k * max (1 - ‖α k y‖ ^ 2) 0 + C) ∧
        ∀ y ∈ α k ⁻¹' {0} ∩ U, ∀ᵐ σ, σ ∈ Ioo (c₀ / √(r k)) σ₀ →
          (defectMeasure e.toBasis.addHaar (r k) (α k) (β k) (closedBall y σ)).toReal ≤
            σ / 2 * (1 + C' * σ) * (1 + C₁ / √(r k)) * deriv (fun σ ↦
              (defectMeasure e.toBasis.addHaar (r k) (α k) (β k) (closedBall y σ)).toReal) σ +
                K * σ ^ 4)
    (hDbar : ∀ K, IsCompact K → ∃ C, ∀ᶠ k in atTop,
      √(∫ x in K, ‖covariantDBar J (b k) (α k) x‖ ^ 2 ∂e.toBasis.addHaar) ≤
        C / √(r k) * (√(∫ x in K, ‖covariantDeriv (b k) (α k) x‖ ^ 2 ∂e.toBasis.addHaar) + 1))
    (hΘ : ∀ K, IsCompact K →
      Tendsto (fun k ↦ ∫ x in K, ‖cutoffCurrent χ (b k) (α k) x‖ ∂e.toBasis.addHaar) atTop
        (𝓝 0)) :
    Z₀ = ∅ := by
  obtain ⟨φ, hφ, ν, hν, hlim, hlow, -⟩ :=
    exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall
      (Fact.out (p := finrank ℝ E = 4)) (b := b) hr hZ hmass fun x ↦ by
        obtain ⟨U, hU, C, C', C₁, K, c₀, σ₀, hC, hC', hC₁, hK, hc₀, hσ₀, hev⟩ := hlocal x
        exact ⟨U, hU, C, C', C₁, K, c₀, σ₀, hC, hC', hC₁, hK, hc₀, hσ₀, hev.mono fun k hk ↦
          ⟨fun y hy ↦ ⟨((hα k).differentiable (by norm_num)).differentiableAt, hk.1 y hy⟩, hk.2⟩⟩
  have hφt := hφ.tendsto_atTop
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  -- The quartic upper bound along the subsequence, from the loss of mass.
  obtain ⟨M, s₁, hs₁, hup⟩ := exists_forall_measure_closedBall_le_ofReal_mul_pow_four h₀ h₂₃ hQ hkl
    he (l := atTop) (ν := ν) (α := fun k ↦ α (φ k)) (β := fun k ↦ β (φ k))
    (b := fun k ↦ b (φ k)) (η := fun k ↦ η (φ k)) (r := fun k ↦ r (φ k)) (hr.comp hφt) hc hχc
    hχ₁ hχ hu₀ hu₀1 (fun _ ↦ hα _) (fun _ ↦ hb _) (fun _ ↦ hβc _) (fun _ ↦ hβ _) (fun _ ↦ hF _)
    (fun K hK ↦ (hη K hK).imp fun _ hN ↦ hφt.eventually hN)
    (fun K hK ↦ ⟨_, hφt.eventually <| (hr.eventually_ge_atTop 0).mono fun k hk ↦
      mul_setIntegral_abs_le_four_mul_toReal hk (hmass K hK) (le_iSup (fun k ↦
        defectMeasure e.toBasis.addHaar (r k) (α k) (β k) K) k)
        (Continuous.aestronglyMeasurable (by
          have := (hα k).continuous
          have := hβc k
          fun_prop))⟩)
    (fun x ↦ by
      obtain ⟨U, hU, C, _, _, _, _, _, _, _, _, _, _, _, hev⟩ := hlocal x
      exact ⟨U, hU, C, hφt.eventually (hev.mono fun _ hk ↦ hk.1)⟩)
    (fun K hK ↦ (hDbar K hK).imp fun _ hC ↦ hφt.eventually hC) (fun K hK ↦ (hΘ K hK).comp hφt)
    hlim y
  -- The quadratic lower bound at `y ∈ Z₀`, from Taubes's monotonicity.
  obtain ⟨V, hV, c₁, hc₁, s₀, hs₀, hlowy⟩ := hlow y
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), M * s ^ 2 < c₁ := by
    have h : Tendsto (fun s : ℝ ↦ M * s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).const_mul M).tendsto 0
    exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hc₁)
  obtain ⟨s, hs, hsI⟩ := (hsmall.and (Ioo_mem_nhdsGT (lt_min hs₀ hs₁))).exists
  have h := (hlowy y ⟨hy, mem_of_mem_nhds hV⟩ s hsI.1 (hsI.2.le.trans (min_le_left _ _))).trans
    (hup s hsI.1 (hsI.2.le.trans (min_le_right _ _)))
  rcases (ENNReal.ofReal_le_ofReal_iff' ).1 h with h | h
  · nlinarith [pow_pos hsI.1 2]
  · nlinarith [pow_pos hsI.1 2]

end TauCeti.SeibergWitten
