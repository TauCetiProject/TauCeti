/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.TemperedDistribution
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Sobolev.Homogeneous.Realized
public import TauCeti.Topology.ContinuousMap.Bounded.UniformContinuous
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.HeatKernel.FrequencyLocalized
import TauCeti.Analysis.PDE.HeatKernel.UniformContinuous.Semigroup
import TauCeti.Analysis.SpecificLimits.DyadicExp
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Data.Int.Interval
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The heat semigroup on the realised homogeneous Sobolev spaces

Let `\dot W^{s,p}` be the realised homogeneous Sobolev space
(`TauCeti.HomogeneousSobolevSpace`), `s ∈ ℝ`, `1 ≤ p ≤ ∞`: the tempered distributions `u`
vanishing at low frequencies with a Riesz derivative `|D|^s u ∈ Lᵖ`, normed by `‖|D|^s u‖_p`. The
heat semigroup `e^{tΔ}` on tempered distributions is a Fourier multiplier, so it commutes with the
blocks and with `|D|^s` and preserves the condition at low frequencies. It therefore acts on
`\dot W^{s,p}`, and `|D|^s` intertwines this action with the heat flow on `Lᵖ`. This file proves:

* `e^{tΔ}` is a contraction of `\dot W^{s,p}` for every `s` and `1 ≤ p ≤ ∞`, and for `p < ∞` it is
  a strongly continuous semigroup (`TauCeti.HomogeneousSobolevSpace.heatContractionSemigroup`);
* the elements `u` with `e^{tΔ} u → u` as `t → 0` form a closed subspace, invariant under the heat
  flow (`TauCeti.HomogeneousSobolevSpace.heatContinuousSubmodule`), which is everything for
  `p < ∞`. At `p = ∞` it consists of the `u` whose Riesz derivative `|D|^s u` has a bounded
  uniformly continuous representative
  (`TauCeti.HomogeneousSobolevSpace.mem_heatContinuousSubmodule_top_iff`). On this subspace the heat
  semigroup is strongly continuous for every `p`
  (`TauCeti.HomogeneousSobolevSpace.heatContinuousContractionSemigroup`);
* for `t > 0` and `r ≥ 0`, `e^{tΔ}` maps `\dot W^{s,p}` into `\dot W^{s+r,p}` with norm at most
  `C t^{-r/2}`, with `C` depending only on `r` and the bump function
  (`TauCeti.HomogeneousSobolevSpace.exists_norm_heatSemigroupOfNeZero_le`). The power of `t` is
  the one dictated by scaling, and no factor `max 1 (·)` is needed, unlike on the inhomogeneous
  scale. The Riesz derivative of order `r` of the heat flow is the sum over all dyadic frequencies
  `2^j` of terms of size `2^{rj} exp (-c 4^j t)`
  (`TemperedDistribution.exists_rieszDerivBlock_heatSemigroup_eq_and_norm_le`).

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapter 2.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Section 3 (the
  spaces `\dot W^{σ,p}` on `ℝ⁴`).
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Real Topology
open scoped BoundedContinuousFunction Convolution ENNReal NNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### The heat flow of Littlewood–Paley blocks and Riesz derivatives -/

namespace TemperedDistribution

variable (φ : ContDiffBump (0 : E))

/-- The Riesz derivatives of the homogeneous blocks commute with the heat semigroup:
`|D|^s Pⱼ e^{tΔ} u = e^{tΔ} |D|^s Pⱼ u`. -/
theorem rieszDerivBlock_heatSemigroup_comm (s : ℝ) (j : ℤ) (t : ℝ≥0) (u : 𝓢'(E, F)) :
    rieszDerivBlock F φ s j (heatSemigroup E F t u) =
      heatSemigroup E F t (rieszDerivBlock F φ s j u) := by
  rw [heatSemigroup_eq_fourierMultiplierCLM]
  exact rieszDerivBlock_fourierMultiplierCLM_comm φ (hasTemperateGrowth_heatSymbol t) s j u

/-- The homogeneous blocks commute with the heat semigroup: `Pⱼ e^{tΔ} u = e^{tΔ} Pⱼ u`. -/
theorem homogeneousLittlewoodPaleyBlock_heatSemigroup_comm (j : ℤ) (t : ℝ≥0) (u : 𝓢'(E, F)) :
    homogeneousLittlewoodPaleyBlock F φ j (heatSemigroup E F t u) =
      heatSemigroup E F t (homogeneousLittlewoodPaleyBlock F φ j u) := by
  simpa only [rieszDerivBlock_zero_left] using rieszDerivBlock_heatSemigroup_comm φ 0 j t u

/-- The heat semigroup preserves the space `𝓢'_h` of distributions vanishing at low frequencies. -/
theorem heatSemigroup_mem_vanishingAtLowFrequencies {u : 𝓢'(E, F)}
    (hu : u ∈ vanishingAtLowFrequencies F φ) (t : ℝ≥0) :
    heatSemigroup E F t u ∈ vanishingAtLowFrequencies F φ := by
  rw [heatSemigroup_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_mem_vanishingAtLowFrequencies φ (hasTemperateGrowth_heatSymbol t) hu

variable [CompleteSpace F]

/-- **Frequency-localised smoothing.** There are `C` and `c > 0`, depending only on `φ` and `r`,
such that for every `1 ≤ p ≤ ∞`, `j ∈ ℤ`, `t ≥ 0` and `f ∈ Lᵖ`, `|D|^r Pⱼ e^{tΔ} f` is an `Lᵖ`
function with norm at most `C 2^{rj} exp (-c 4^j t) ‖f‖_p`. -/
theorem exists_rieszDerivBlock_heatSemigroup_eq_and_norm_le (r : ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℤ) (t : ℝ≥0)
      (f : Lp F p (volume : Measure E)), ∃ g : Lp F p (volume : Measure E),
        rieszDerivBlock F φ r j (heatSemigroup E F t (f : 𝓢'(E, F))) = g ∧
          ‖g‖ ≤ C * 2 ^ (r * j) * exp (-(c * (4 ^ j * t))) * ‖f‖ := by
  obtain ⟨L, hL⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_sum_Ico (F := F) φ φ
  obtain ⟨C₀, h₀⟩ := exists_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C₁, h₁⟩ :=
    TauCeti.exists_heatSemigroup_homogeneousLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C₂, h₂⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ r
  have hrIn := φ.rIn_pos
  set c₁ : ℝ := π ^ 2 * φ.rIn ^ 2 / 16
  refine ⟨2 * L * (max C₂ 0 * (max C₁ 0 * max C₀ 0)), c₁ * 4 ^ (-L : ℤ), by positivity,
    by positivity, fun {p} _ j t f ↦ ?_⟩
  choose f₀ hf₀ hf₀n using fun k : ℤ ↦ h₀ k f
  choose f₁ hf₁ hf₁n using fun k : ℤ ↦ h₁ k t f (f₀ k) (hf₀ k)
  choose f₂ hf₂ hf₂n using fun k : ℤ ↦ h₂ j (f₁ k)
  refine ⟨∑ k ∈ Finset.Ico (j - L) (j + L), f₂ k, ?_, ?_⟩
  · -- `|D|^r Pⱼ w = ∑ₖ |D|^r Pⱼ Pₖ w` over `|k - j| ≤ L`, since the blocks of both sides agree.
    have hsum (w : 𝓢'(E, F)) : rieszDerivBlock F φ r j w = ∑ k ∈ Finset.Ico (j - L) (j + L),
        rieszDerivBlock F φ r j (homogeneousLittlewoodPaleyBlock F φ k w) := by
      refine eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ
        (rieszDerivBlock_mem_vanishingAtLowFrequencies φ r j w)
        (sum_mem fun k _ ↦ rieszDerivBlock_mem_vanishingAtLowFrequencies φ r j _) fun i ↦ ?_
      simp_rw [map_sum, ← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
        rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq φ r j i]
      rw [← map_sum, ← hL]
    rw [hsum, Lp.toTemperedDistribution_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [homogeneousLittlewoodPaleyBlock_heatSemigroup_comm, hf₁, hf₂]
  · calc ‖∑ k ∈ Finset.Ico (j - L) (j + L), f₂ k‖
        ≤ ∑ _k ∈ Finset.Ico (j - L) (j + L), max C₂ 0 * 2 ^ (r * j) *
            (max C₁ 0 * exp (-(c₁ * 4 ^ (-L : ℤ) * (4 ^ j * t))) * (max C₀ 0 * ‖f‖)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          have h4 : (4 : ℝ) ^ (-L : ℤ) * 4 ^ j ≤ 4 ^ k := by
            rw [← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by linarith [(Finset.mem_Ico.1 hk).1])
          have hexp : exp (-(c₁ * (4 ^ k * t))) ≤ exp (-(c₁ * 4 ^ (-L : ℤ) * (4 ^ j * t))) := by
            rw [exp_le_exp, neg_le_neg_iff, mul_assoc, ← mul_assoc _ _ (t : ℝ)]
            gcongr
          calc ‖f₂ k‖ ≤ C₂ * 2 ^ (r * j) * ‖f₁ k‖ := hf₂n k
            _ ≤ max C₂ 0 * 2 ^ (r * j) * ‖f₁ k‖ := by gcongr; exact le_max_left _ _
            _ ≤ _ := by
              gcongr
              refine (hf₁n k).trans ?_
              gcongr
              · exact le_max_left _ _
              · exact (hf₀n k).trans (by gcongr; exact le_max_left _ _)
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Int.card_Ico_sub_add]
          push_cast
          ring

end TemperedDistribution

namespace TauCeti.HomogeneousSobolevSpace

open TemperedDistribution

variable [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The heat semigroup -/

/-- The heat flow of an element of `\dot W^{s,p}` lies in `\dot W^{s,p}`, with norm at most
`‖u‖`. -/
private theorem exists_toDistr_eq_heatSemigroup_and_norm_le (t : ℝ≥0)
    (u : HomogeneousSobolevSpace F φ s p) :
    ∃ v : HomogeneousSobolevSpace F φ s p,
      v.toDistr = TemperedDistribution.heatSemigroup E F t u.toDistr ∧
        (v.rieszDeriv : 𝓢'(E, F)) = TemperedDistribution.heatSemigroup E F t u.rieszDeriv ∧
          ‖v‖ ≤ ‖u‖ := by
  obtain ⟨g, hg, hgn⟩ := exists_heatSemigroup_eq_and_norm_le t u.rieszDeriv
  refine ⟨⟨TemperedDistribution.heatSemigroup E F t u.toDistr,
    heatSemigroup_mem_vanishingAtLowFrequencies φ u.mem_vanishingAtLowFrequencies_toDistr t, g,
    hg ▸ heatSemigroup_mem_vanishingAtLowFrequencies φ
      u.mem_vanishingAtLowFrequencies_rieszDeriv t, fun j ↦ ?_⟩, rfl, hg.symm, ?_⟩
  · rw [← hg, homogeneousLittlewoodPaleyBlock_heatSemigroup_comm,
      u.homogeneousLittlewoodPaleyBlock_rieszDeriv, rieszDerivBlock_heatSemigroup_comm]
  · rwa [← norm_rieszDeriv, ← norm_rieszDeriv]

variable (F φ s p) in
/-- **The heat semigroup on `\dot W^{s,p}`.** For `t ≥ 0`, `e^{tΔ}` maps the realised homogeneous
Sobolev space to itself with norm at most `1`
(`TauCeti.HomogeneousSobolevSpace.norm_heatSemigroup_le`). -/
def heatSemigroup (t : ℝ≥0) :
    HomogeneousSobolevSpace F φ s p →L[ℂ] HomogeneousSobolevSpace F φ s p :=
  LinearMap.mkContinuous
    { toFun u := (exists_toDistr_eq_heatSemigroup_and_norm_le t u).choose
      map_add' u v := ext <| by
        have h (w : HomogeneousSobolevSpace F φ s p) :=
          (exists_toDistr_eq_heatSemigroup_and_norm_le t w).choose_spec.1
        exact (h (u + v)).trans (by simp only [h, toDistr_add, map_add])
      map_smul' c u := ext <| by
        have h (w : HomogeneousSobolevSpace F φ s p) :=
          (exists_toDistr_eq_heatSemigroup_and_norm_le t w).choose_spec.1
        exact (h (c • u)).trans (by simp only [h, toDistr_smul, map_smul, RingHom.id_apply]) }
    1 fun u ↦ ((exists_toDistr_eq_heatSemigroup_and_norm_le t u).choose_spec.2.2).trans_eq
      (one_mul _).symm

/-- The heat semigroup on `\dot W^{s,p}` is that of tempered distributions. -/
@[simp]
theorem toDistr_heatSemigroup (t : ℝ≥0) (u : HomogeneousSobolevSpace F φ s p) :
    (heatSemigroup F φ s p t u).toDistr = TemperedDistribution.heatSemigroup E F t u.toDistr :=
  (exists_toDistr_eq_heatSemigroup_and_norm_le t u).choose_spec.1

/-- **The heat semigroup commutes with the Riesz derivative**: `|D|^s e^{tΔ} u = e^{tΔ} |D|^s u`, as
tempered distributions. -/
@[simp]
theorem toTemperedDistribution_rieszDeriv_heatSemigroup (t : ℝ≥0)
    (u : HomogeneousSobolevSpace F φ s p) :
    ((heatSemigroup F φ s p t u).rieszDeriv : 𝓢'(E, F)) =
      TemperedDistribution.heatSemigroup E F t u.rieszDeriv :=
  (exists_toDistr_eq_heatSemigroup_and_norm_le t u).choose_spec.2.1

/-- For `p < ∞`, the Riesz derivative of the heat flow is the heat flow in `Lᵖ` of the Riesz
derivative. -/
theorem rieszDeriv_heatSemigroup (hp : p ≠ ∞) (t : ℝ≥0) (u : HomogeneousSobolevSpace F φ s p) :
    (heatSemigroup F φ s p t u).rieszDeriv = TauCeti.heatSemigroup hp t u.rieszDeriv :=
  Lp.toTemperedDistribution_injective <| by
    simp only [toTemperedDistribution_rieszDeriv_heatSemigroup,
      heatSemigroup_toTemperedDistribution hp]

/-- For every `1 ≤ p ≤ ∞` and `t > 0`, the Riesz derivative of the heat flow is the convolution of
the Riesz derivative with the heat kernel. -/
theorem rieszDeriv_heatSemigroup_ae_eq_convolution {t : ℝ≥0} (ht : t ≠ 0)
    (u : HomogeneousSobolevSpace F φ s p) :
    (heatSemigroup F φ s p t u).rieszDeriv =ᵐ[volume] heatKernel t ⋆ (u.rieszDeriv : E → F) := by
  obtain ⟨g, hg, hgK, -⟩ := exists_heatSemigroup_eq_and_ae_eq_convolution ht u.rieszDeriv
  rwa [Lp.toTemperedDistribution_injective
    ((toTemperedDistribution_rieszDeriv_heatSemigroup t u).trans hg)]

/-- The heat semigroup is a contraction of `\dot W^{s,p}`. -/
theorem norm_heatSemigroup_le (t : ℝ≥0) (u : HomogeneousSobolevSpace F φ s p) :
    ‖heatSemigroup F φ s p t u‖ ≤ ‖u‖ :=
  (exists_toDistr_eq_heatSemigroup_and_norm_le t u).choose_spec.2.2

variable (F φ s p) in
/-- At time `0` the heat semigroup on `\dot W^{s,p}` is the identity. -/
@[simp]
theorem heatSemigroup_zero : heatSemigroup F φ s p 0 = ContinuousLinearMap.id ℂ _ := by
  ext1 u
  exact ext (by simp)

/-- **The semigroup law** `e^{t₂Δ} e^{t₁Δ} = e^{(t₁+t₂)Δ}` on `\dot W^{s,p}`. -/
@[simp]
theorem heatSemigroup_heatSemigroup_apply (t₁ t₂ : ℝ≥0) (u : HomogeneousSobolevSpace F φ s p) :
    heatSemigroup F φ s p t₂ (heatSemigroup F φ s p t₁ u) = heatSemigroup F φ s p (t₁ + t₂) u :=
  ext (by simp)

/-! ### Strong continuity -/

/-- **Strong continuity for `p < ∞`**: `e^{tΔ} u → u` in `\dot W^{s,p}` as `t → 0`. -/
theorem tendsto_heatSemigroup (hp : p ≠ ∞) (u : HomogeneousSobolevSpace F φ s p) :
    Tendsto (fun t ↦ heatSemigroup F φ s p t u) (𝓝 0) (𝓝 u) := by
  rw [(rieszDerivₗᵢ F φ s p).isometry.isEmbedding.tendsto_nhds_iff]
  have h := (TauCeti.heatSemigroup (E := E) (F := F) hp).continuousAt_zero u.rieszDeriv
  simpa [ContinuousAt, Function.comp_def, rieszDeriv_heatSemigroup hp] using h

variable (F φ s p) in
/-- **The heat semigroup on `\dot W^{s,p}`, `p < ∞`, as a strongly continuous contraction
semigroup.** Its operators are those of `TauCeti.HomogeneousSobolevSpace.heatSemigroup`, viewed as
real-linear maps. -/
def heatContractionSemigroup (hp : p ≠ ∞) :
    Semigroups.ContractionSemigroup (HomogeneousSobolevSpace F φ s p) where
  toFun t := (heatSemigroup F φ s p t).restrictScalars ℝ
  map_zero' := by ext1 u; simp
  map_add' t₁ t₂ := by ext1 u; simp [add_comm t₁ t₂]
  continuousAt_zero' u := by simpa [ContinuousAt] using tendsto_heatSemigroup hp u
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact norm_heatSemigroup_le t u

@[simp]
theorem heatContractionSemigroup_apply (hp : p ≠ ∞) (t : ℝ≥0)
    (u : HomogeneousSobolevSpace F φ s p) :
    heatContractionSemigroup F φ s p hp t u = heatSemigroup F φ s p t u :=
  (rfl)

variable (F φ s p) in
/-- **The heat-continuity subspace** of `\dot W^{s,p}`: the `u` with `e^{tΔ} u → u` in
`\dot W^{s,p}` as `t → 0`. It is closed
(`TauCeti.HomogeneousSobolevSpace.isClosed_heatContinuousSubmodule`). For `p < ∞` it
is all of `\dot W^{s,p}` (`TauCeti.HomogeneousSobolevSpace.heatContinuousSubmodule_eq_top`); at
`p = ∞` it is the space `\dot W^{s,∞}_c` described by
`TauCeti.HomogeneousSobolevSpace.mem_heatContinuousSubmodule_top_iff`. -/
def heatContinuousSubmodule : Submodule ℂ (HomogeneousSobolevSpace F φ s p) where
  carrier := {u | Tendsto (fun t ↦ heatSemigroup F φ s p t u) (𝓝 0) (𝓝 u)}
  zero_mem' := by simp
  add_mem' hu hv := by simpa using hu.add hv
  smul_mem' c u hu := by simpa using hu.const_smul c

/-- Membership in the heat-continuity subspace. -/
theorem mem_heatContinuousSubmodule {u : HomogeneousSobolevSpace F φ s p} :
    u ∈ heatContinuousSubmodule F φ s p ↔
      Tendsto (fun t ↦ heatSemigroup F φ s p t u) (𝓝 0) (𝓝 u) :=
  Iff.rfl

/-- The heat-continuity subspace is closed, since the heat semigroup is a contraction. -/
theorem isClosed_heatContinuousSubmodule :
    IsClosed (heatContinuousSubmodule F φ s p : Set (HomogeneousSobolevSpace F φ s p)) :=
  (LipschitzWith.uniformEquicontinuous _ 1 fun t ↦ LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact norm_heatSemigroup_le t _).equicontinuous.isClosed_setOfPred_tendsto continuous_id

variable (F φ s) in
/-- For `p < ∞` every element of `\dot W^{s,p}` lies in the heat-continuity subspace. -/
theorem heatContinuousSubmodule_eq_top (hp : p ≠ ∞) : heatContinuousSubmodule F φ s p = ⊤ :=
  Submodule.eq_top_iff'.2 (tendsto_heatSemigroup hp)

/-- The heat-continuity subspace is invariant under the heat semigroup. -/
theorem heatSemigroup_mem_heatContinuousSubmodule {u : HomogeneousSobolevSpace F φ s p}
    (hu : u ∈ heatContinuousSubmodule F φ s p) (t : ℝ≥0) :
    heatSemigroup F φ s p t u ∈ heatContinuousSubmodule F φ s p := by
  rw [mem_heatContinuousSubmodule] at hu ⊢
  refine (((heatSemigroup F φ s p t).continuous.tendsto u).comp hu).congr fun r ↦ ?_
  simp [add_comm]

variable (F φ s p) in
/-- **The heat semigroup on the heat-continuity subspace**, for every `1 ≤ p ≤ ∞`, as a strongly
continuous contraction semigroup. -/
def heatContinuousContractionSemigroup :
    Semigroups.ContractionSemigroup (heatContinuousSubmodule F φ s p) where
  toFun t := (((heatSemigroup F φ s p t).comp
    (heatContinuousSubmodule F φ s p).subtypeL).codRestrict _ fun u ↦ by
      simpa using heatSemigroup_mem_heatContinuousSubmodule u.property t).restrictScalars ℝ
  map_zero' := by ext1 u; ext1; simp
  map_add' t₁ t₂ := by ext1 u; ext1; simp [add_comm t₁ t₂]
  continuousAt_zero' u := by
    rw [ContinuousAt, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    simpa [Function.comp_def] using mem_heatContinuousSubmodule.1 u.property
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact norm_heatSemigroup_le t u.val

@[simp]
theorem coe_heatContinuousContractionSemigroup_apply (t : ℝ≥0)
    (u : heatContinuousSubmodule F φ s p) :
    (heatContinuousContractionSemigroup F φ s p t u : HomogeneousSobolevSpace F φ s p) =
      heatSemigroup F φ s p t u :=
  (rfl)

/-- At a positive time, the Riesz derivative of the heat flow of an element of `\dot W^{s,∞}` has a
bounded uniformly continuous representative. -/
theorem exists_uniformContinuous_ae_eq_rieszDeriv_heatSemigroup {t : ℝ≥0} (ht : t ≠ 0)
    (u : HomogeneousSobolevSpace F φ s ∞) :
    ∃ G : E →ᵇ F, UniformContinuous G ∧ (heatSemigroup F φ s ∞ t u).rieszDeriv =ᵐ[volume] G := by
  have ht' : (0 : ℝ) < t := by positivity
  have hM : ∀ᵐ x, ‖u.rieszDeriv x‖ ≤ ‖u.rieszDeriv‖ := Lp.ae_norm_le_norm_top _
  have hlip : LipschitzWith (Real.toNNReal ((∫ z, ‖iteratedFDeriv ℝ 1 (heatKernel t : E → ℝ) z‖) *
      ‖u.rieszDeriv‖)) (heatKernel t ⋆ (u.rieszDeriv : E → F)) := by
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((contDiff_heatKernel_convolution ht' hM).differentiable (by simp)) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one]
    exact (norm_iteratedFDeriv_heatKernel_convolution_le ht' hM 1 x).trans (le_coe_toNNReal _)
  have hb (x : E) : ‖(heatKernel t ⋆ (u.rieszDeriv : E → F)) x‖ ≤
      (∫ z, ‖iteratedFDeriv ℝ 0 (heatKernel t : E → ℝ) z‖) * ‖u.rieszDeriv‖ := by
    simpa only [norm_iteratedFDeriv_zero] using
      norm_iteratedFDeriv_heatKernel_convolution_le ht' hM 0 x
  exact ⟨.ofNormedAddCommGroup _ hlip.continuous _ hb, hlip.uniformContinuous,
    rieszDeriv_heatSemigroup_ae_eq_convolution ht u⟩

/-- **The heat-continuity subspace at `p = ∞`.** For `u ∈ \dot W^{s,∞}`, `e^{tΔ} u → u` in
`\dot W^{s,∞}` as `t → 0` exactly when the Riesz derivative `|D|^s u` has a bounded uniformly
continuous representative. -/
theorem mem_heatContinuousSubmodule_top_iff {u : HomogeneousSobolevSpace F φ s ∞} :
    u ∈ heatContinuousSubmodule F φ s ∞ ↔
      ∃ G : E →ᵇ F, UniformContinuous G ∧ u.rieszDeriv =ᵐ[volume] G := by
  constructor
  · -- `|D|^s u` is the `L^∞` limit of the uniformly continuous `|D|^s e^{tΔ} u`, `t > 0`.
    intro hu
    have hclosed : IsClosed (BoundedContinuousFunction.toLpTop (volume : Measure E) ℂ ''
        {G : E →ᵇ F | UniformContinuous G}) :=
      ((AddMonoidHomClass.isometry_of_norm _
        (BoundedContinuousFunction.norm_toLpTop volume)).isClosedEmbedding.isClosedMap) _
          BoundedContinuousFunction.isClosed_setOf_uniformContinuous
    have hlim : Tendsto (fun t ↦ (heatSemigroup F φ s ∞ t u).rieszDeriv) (𝓝[>] 0)
        (𝓝 u.rieszDeriv) := by
      simpa only [rieszDerivₗᵢ_apply, Function.comp_def] using
        ((rieszDerivₗᵢ F φ s ∞).continuous.tendsto u).comp
          ((mem_heatContinuousSubmodule.1 hu).mono_left nhdsWithin_le_nhds)
    obtain ⟨G, hG, hGu⟩ := hclosed.mem_of_tendsto hlim <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨G, hG, hGt⟩ :=
        exists_uniformContinuous_ae_eq_rieszDeriv_heatSemigroup (ne_of_gt ht) u
      exact ⟨G, hG, Lp.ext ((G.coeFn_toLpTop volume).trans hGt.symm)⟩
    exact ⟨G, hG, hGu ▸ G.coeFn_toLpTop volume⟩
  · -- The heat flow of a bounded uniformly continuous function converges to it uniformly.
    rintro ⟨G, hG, hGu⟩
    set g : BoundedContinuousFunction.uniformContinuousSubmodule ℝ E F :=
      ⟨G, (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).2 hG⟩
    have hflow (t : ℝ≥0) : BoundedContinuousFunction.toLpTop (volume : Measure E) ℂ
        (heatSemigroupBUC t g : E →ᵇ F) = (heatSemigroup F φ s ∞ t u).rieszDeriv := by
      refine Lp.ext ((BoundedContinuousFunction.coeFn_toLpTop volume _).trans ?_)
      rcases eq_or_ne t 0 with rfl | ht
      · simpa [g] using hGu.symm
      · refine .trans (.of_eq ?_) (rieszDeriv_heatSemigroup_ae_eq_convolution ht u).symm
        rw [convolution_congr _ .rfl hGu]
        simp [g, coe_heatCauchyPotentialBCF_of_pos (show (0 : ℝ) < t by positivity)]
    rw [mem_heatContinuousSubmodule,
      (rieszDerivₗᵢ F φ s ∞).isometry.isEmbedding.tendsto_nhds_iff]
    have h := (((BoundedContinuousFunction.toLpTop (volume : Measure E) ℂ).continuous.comp
      continuous_subtypeVal).tendsto (heatSemigroupBUC 0 g)).comp
        (heatSemigroupBUC.continuousAt_zero g)
    have h' : Tendsto (fun t : ℝ≥0 ↦ BoundedContinuousFunction.toLpTop (volume : Measure E) ℂ
        (heatSemigroupBUC t g : E →ᵇ F)) (𝓝 0) (𝓝 _) := h
    simpa only [Function.comp_def, hflow, rieszDerivₗᵢ_apply, heatSemigroup_zero,
      ContinuousLinearMap.id_apply] using h'

/-! ### Smoothing -/

/-- The heat flow at time `t > 0` of an element of `\dot W^{s,p}`, as an element of
`\dot W^{s+r,p}`. -/
private theorem exists_toDistr_eq_heatSemigroup_and_norm_le_of_ne_zero (φ : ContDiffBump (0 : E))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C, 0 ≤ C ∧ ∀ {s s' : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)], s' = s + r → ∀ t : ℝ≥0, t ≠ 0 →
      ∀ u : HomogeneousSobolevSpace F φ s p, ∃ v : HomogeneousSobolevSpace F φ s' p,
        v.toDistr = TemperedDistribution.heatSemigroup E F t u.toDistr ∧
          ‖v‖ ≤ C * (t : ℝ) ^ (-(r / 2)) * ‖u‖ := by
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨1, zero_le_one, fun {s s' p} _ hs t _ u ↦ ?_⟩
    obtain rfl : s' = s := by rw [hs, add_zero]
    exact ⟨heatSemigroup F φ s' p t u, toDistr_heatSemigroup t u, by
      simpa using norm_heatSemigroup_le t u⟩
  obtain ⟨C, c, hC, hc, h⟩ := exists_rieszDerivBlock_heatSemigroup_eq_and_norm_le (F := F) φ r
  obtain ⟨A, hA, hAt⟩ := exists_summable_and_tsum_two_rpow_mul_exp_neg_le hr hc
  refine ⟨C * A, by positivity, fun {s s' p} _ hs t ht u ↦ ?_⟩
  subst hs
  obtain ⟨hsum, htsum⟩ := hAt t (by positivity)
  set w : 𝓢'(E, F) := TemperedDistribution.heatSemigroup E F t u.rieszDeriv
  have hw : w ∈ vanishingAtLowFrequencies F φ :=
    heatSemigroup_mem_vanishingAtLowFrequencies φ u.mem_vanishingAtLowFrequencies_rieszDeriv t
  choose g hg hgn using fun j : ℤ ↦ h j t u.rieszDeriv
  -- The series `∑ⱼ |D|^r Pⱼ e^{tΔ} |D|^s u` converges absolutely in `Lᵖ`.
  have hbound (j : ℤ) : ‖g j‖ ≤ C * ‖u‖ * (2 ^ (r * j) * exp (-(c * (4 ^ j * t)))) :=
    (hgn j).trans_eq (by rw [norm_rieszDeriv]; ring)
  have hgs : Summable g := .of_norm_bounded (hsum.mul_left _) hbound
  have hlim : Tendsto (fun ab : ℤ × ℤ ↦ ∑ j ∈ Finset.Ioc ab.1 ab.2, rieszDerivBlock F φ r j w)
      (atBot ×ˢ atTop) (𝓝 ((∑' j, g j : Lp F p (volume : Measure E)) : 𝓢'(E, F))) := by
    refine (((Lp.toTemperedDistributionCLM F volume p).continuous.tendsto _).comp
      (hgs.hasSum.comp Finset.tendsto_Ioc_atBot_prod_atTop)).congr fun ab ↦ ?_
    simp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (hg j).symm
  -- Its sum has blocks `|D|^r Pᵢ e^{tΔ} |D|^s u`, since `e^{tΔ} |D|^s u` is the sum of its blocks.
  have hblock (i : ℤ) : homogeneousLittlewoodPaleyBlock F φ i
      ((∑' j, g j : Lp F p (volume : Measure E)) : 𝓢'(E, F)) = rieszDerivBlock F φ r i w := by
    refine tendsto_nhds_unique
      (((homogeneousLittlewoodPaleyBlock F φ i).continuous.tendsto _).comp hlim)
      ((((rieszDerivBlock F φ r i).continuous.tendsto w).comp
        ((mem_vanishingAtLowFrequencies_iff_tendsto_sum φ).1 hw)).congr fun ab ↦ ?_)
    simp only [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq,
      rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm]
  -- These are the blocks `|D|^{s+r} Pᵢ e^{tΔ} u`.
  have hriesz (i : ℤ) : rieszDerivBlock F φ r i w =
      rieszDerivBlock F φ (s + r) i (TemperedDistribution.heatSemigroup E F t u.toDistr) := by
    refine eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ
      (rieszDerivBlock_mem_vanishingAtLowFrequencies φ r i _)
      (rieszDerivBlock_mem_vanishingAtLowFrequencies φ (s + r) i _) fun k ↦ ?_
    rw [← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
      ← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
      homogeneousLittlewoodPaleyBlock_heatSemigroup_comm,
      u.homogeneousLittlewoodPaleyBlock_rieszDeriv, ← rieszDerivBlock_heatSemigroup_comm,
      rieszDerivBlock_rieszDerivBlock]
  refine ⟨⟨_, heatSemigroup_mem_vanishingAtLowFrequencies φ
    u.mem_vanishingAtLowFrequencies_toDistr t, ∑' j, g j,
    mem_vanishingAtLowFrequencies_of_tendsto_sum φ (hlim.congr fun ab ↦
      Finset.sum_congr rfl fun j _ ↦ (hblock j).symm), fun i ↦ (hblock i).trans (hriesz i)⟩,
    rfl, ?_⟩
  rw [← norm_rieszDeriv]
  calc ‖∑' j, g j‖ ≤ ∑' j : ℤ, C * ‖u‖ * (2 ^ (r * j) * exp (-(c * (4 ^ j * t)))) :=
        tsum_of_norm_bounded (hsum.mul_left _).hasSum hbound
    _ = C * ‖u‖ * ∑' j : ℤ, 2 ^ (r * j) * exp (-(c * (4 ^ j * t))) := tsum_mul_left
    _ ≤ C * ‖u‖ * (A * (t : ℝ) ^ (-(r / 2))) := by gcongr
    _ = _ := by ring

variable (F φ p) in
/-- **The smoothing heat semigroup on the homogeneous Sobolev scale.** For `t > 0` and `s ≤ s'`,
`e^{tΔ}` maps `\dot W^{s,p}` continuously into `\dot W^{s',p}`. Its norm is `O(t^{-(s'-s)/2})`
(`TauCeti.HomogeneousSobolevSpace.exists_norm_heatSemigroupOfNeZero_le`). -/
def heatSemigroupOfNeZero {s s' : ℝ} (hs : s ≤ s') {t : ℝ≥0} (ht : t ≠ 0) :
    HomogeneousSobolevSpace F φ s p →L[ℂ] HomogeneousSobolevSpace F φ s' p :=
  have h := (exists_toDistr_eq_heatSemigroup_and_norm_le_of_ne_zero (F := F) φ
    (sub_nonneg.2 hs)).choose_spec.2 (p := p) (add_sub_cancel s s').symm t ht
  LinearMap.mkContinuous
    { toFun u := (h u).choose
      map_add' u v := ext <|
        (h (u + v)).choose_spec.1.trans (by
          simp only [toDistr_add, map_add, (h u).choose_spec.1, (h v).choose_spec.1])
      map_smul' c u := ext <|
        (h (c • u)).choose_spec.1.trans (by
          simp only [toDistr_smul, map_smul, (h u).choose_spec.1, RingHom.id_apply]) }
    _ fun u ↦ (h u).choose_spec.2

@[simp]
theorem toDistr_heatSemigroupOfNeZero {s s' : ℝ} (hs : s ≤ s') {t : ℝ≥0} (ht : t ≠ 0)
    (u : HomogeneousSobolevSpace F φ s p) :
    (heatSemigroupOfNeZero F φ p hs ht u).toDistr =
      TemperedDistribution.heatSemigroup E F t u.toDistr :=
  ((exists_toDistr_eq_heatSemigroup_and_norm_le_of_ne_zero (F := F) φ
    (sub_nonneg.2 hs)).choose_spec.2 (p := p) (add_sub_cancel s s').symm t ht u).choose_spec.1

/-- At the order `s' = s` the smoothing heat semigroup is the heat semigroup on `\dot W^{s,p}`. -/
theorem heatSemigroupOfNeZero_self {t : ℝ≥0} (ht : t ≠ 0) :
    heatSemigroupOfNeZero F φ p le_rfl ht = heatSemigroup F φ s p t := by
  ext1 u
  exact ext (by simp)

variable (F φ) in
/-- **The smoothing estimate of the heat semigroup on homogeneous Sobolev spaces.** For `r ≥ 0`
there is a constant `C`, depending only on `φ`, `r`, `E` and `F`, such that for every
`1 ≤ p ≤ ∞`, every `s`, every `t > 0` and every `u ∈ \dot W^{s,p}`,

`‖e^{tΔ} u‖_{\dot W^{s+r,p}} ≤ C t^{-r/2} ‖u‖_{\dot W^{s,p}}`. -/
theorem exists_norm_heatSemigroupOfNeZero_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ C, 0 ≤ C ∧ ∀ {s s' : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : s ≤ s'), s' = s + r →
      ∀ {t : ℝ≥0} (ht : t ≠ 0) (u : HomogeneousSobolevSpace F φ s p),
        ‖heatSemigroupOfNeZero F φ p hs ht u‖ ≤ C * (t : ℝ) ^ (-(r / 2)) * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_toDistr_eq_heatSemigroup_and_norm_le_of_ne_zero (F := F) φ hr
  refine ⟨C, hC, fun {s s' p} _ hs hs' t ht u ↦ ?_⟩
  obtain ⟨v, hv, hvn⟩ := h hs' t ht u
  rwa [show heatSemigroupOfNeZero F φ p hs ht u = v from ext (by simp [hv])]

end TauCeti.HomogeneousSobolevSpace
