/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.DisjointSum

/-!
# Scalar matrices on finite `Lᵖ` spaces of the second mean space

Let `(X₀, X₁)` be a compatible couple, `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, and write `S(X₀, X₁)` for the Lions–Peetre second mean space
`TauCeti.CompatibleCouple.MeanSpace θ p₀ p₁`. Let `ρ` and `σ` be measures on finite discrete
spaces `ι` and `κ`, with `ρ` finite, and let `k : κ → ι → 𝕜` be a scalar matrix, acting on
functions by `x ↦ (∑ i, k j i • x i)ⱼ`. If this matrix is bounded from `L^{p₀}(ρ; X₀)` to
`L^{p₀}(σ; X₀)` with constant `C₀` and from `L^{p₁}(ρ; X₁)` to `L^{p₁}(σ; X₁)` with constant
`C₁`, then it is bounded from `Lᵖ(ρ; S(X₀, X₁))` to `Lᵖ(σ; S(X₀, X₁))` with constant
`C₀ ^ (1 - θ) C₁ ^ θ` (`TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le`).

Since the endpoint exponents differ, the endpoint operators are not the restrictions of one map of
couples, and the statement is not a case of exact interpolation of maps of couples
(`TauCeti.CompatibleCouple.secondMean_sumLift_le`). It is proved, as Lions and Peetre's identity
for Bochner spaces, by working with mean representations directly. Represent each value `y i` by
a mean representation `u i`, dilated so that its weighted norms are balanced against a nearly
optimal bound for `‖y i‖`
(`TauCeti.CompatibleCouple.exists_isMeanRepresentation_meanENorm_le_mul_div_rpow`).
The matrix applied to the `u i` represents the values of the image. Its two weighted norms are
mixed `L^{pⱼ}` norms over `κ` and the variable `t > 0` of the representation, in which the order
of integration can be exchanged (`TauCeti.eLpNorm_eLpNorm_sum_smul_le`), so the endpoint bounds
apply for each `t`. Hölder's inequality over `κ` then bounds the `Lᵖ(σ)` norm of the image by the
geometric mean of the two mixed norms.

The result applies to every operator built from conditional expectations on finite probability
spaces, which act on functions with values in every Banach space by one scalar matrix. This is how
martingale type and cotype pass to the second mean space.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2 and Appendix C.3.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V ι κ : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {ρ : Measure ι} {σ : Measure κ}

omit [Fintype ι] in
/-- **Rescaling by a power on a finite discrete space.** If `c ≥ 0` has `Lᵖ(ρ)` seminorm at most
`N > 0`, then `N (c / N) ^ r` has `L^q(ρ)` seminorm at most `N` whenever `q r = p` (and `q = ∞`
when `r = 0`). -/
private theorem eLpNorm_mul_div_rpow_le [Finite ι] {q : ℝ≥0∞} {r N : ℝ} (hN : 0 < N) (hr : 0 ≤ r)
    (hqr : r ≠ 0 → q * ENNReal.ofReal r = p) (hq : r = 0 → q = ∞) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hcN : eLpNorm (fun i ↦ ENNReal.ofReal (c i)) p ρ ≤ ENNReal.ofReal N) :
    eLpNorm (fun i ↦ ENNReal.ofReal (N * (c i / N) ^ r)) q ρ ≤ ENNReal.ofReal N := by
  classical
  have := Fintype.ofFinite ι
  -- A function on `ι` is the cell function of its values on the singletons.
  have hcell (f : ι → ℝ≥0∞) : (fun a ↦ ∑ i, ({i} : Set ι).indicator (fun _ ↦ f i) a) = f := by
    simp_rw [Set.indicator_singleton, ← Finset.sum_apply, Finset.univ_sum_single]
  have hd : Pairwise (Function.onFun Disjoint fun i : ι ↦ ({i} : Set ι)) :=
    fun i j hij ↦ Set.disjoint_singleton.2 hij
  have h := eLpNorm_sum_indicator_mul_div_rpow_le (μ := ρ) (fun i ↦ measurableSet_singleton i)
    hd hN hr hqr hq hc (by rwa [hcell])
  rwa [hcell] at h

variable [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)] [hθ : Fact (θ ∈ Ioo 0 1)]

/-- Given mean representations `u i` of the values `y i`, the image of `y` under the scalar matrix
has `Lᵖ(σ)` seminorm at most the geometric mean of the endpoint constants times the `L^{p₀}(ρ)` and
`L^{p₁}(ρ)` seminorms of the two weighted norms of the `u i`. -/
private theorem eLpNorm_sum_smul_le_of_isMeanRepresentation [SFinite ρ] [SFinite σ]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (k : κ → ι → 𝕜)
    {C₀ C₁ : ℝ≥0∞}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₀ σ ≤ C₀ * eLpNorm x p₀ ρ)
    (h₁ : ∀ x : ι → X₁, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₁ σ ≤ C₁ * eLpNorm x p₁ ρ)
    (y : ι → C.MeanSpace θ p₀ p₁) {u : ι → ℝ → C.inter}
    (hu : ∀ i, C.IsMeanRepresentation (u i) (MeanSpace.toSumₗ (y i))) :
    eLpNorm (fun j ↦ ∑ i, k j i • y i) p σ ≤
      (C₀ * eLpNorm (fun i ↦ C.meanENormFst θ p₀ (u i)) p₀ ρ) ^ (1 - θ) *
        (C₁ * eLpNorm (fun i ↦ C.meanENormSnd θ p₁ (u i)) p₁ ρ) ^ θ := by
  have hn (r : ℝ≥0∞) [Fact (1 ≤ r)] : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  -- The matrix applied to the representations represents the values of the image.
  have hv (j : κ) : C.IsMeanRepresentation (fun t ↦ ∑ i, k j i • u i t)
      (MeanSpace.toSumₗ (∑ i, k j i • y i)) := by
    have h := IsMeanRepresentation.sum Finset.univ fun i _ ↦ (hu i).smul (k j i)
    rw [map_sum]
    simp only [map_smul]
    convert h using 1
    funext t
    simp [Finset.sum_apply]
  set g₀ : κ → ℝ≥0∞ := fun j ↦ C.meanENormFst θ p₀ fun t ↦ ∑ i, k j i • u i t
  set g₁ : κ → ℝ≥0∞ := fun j ↦ C.meanENormSnd θ p₁ fun t ↦ ∑ i, k j i • u i t
  -- Hölder's inequality over `κ`.
  have hH : eLpNorm (fun j ↦ ∑ i, k j i • y i) p σ ≤
      eLpNorm g₀ p₀ σ ^ (1 - θ) * eLpNorm g₁ p₁ σ ^ θ := by
    refine eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (Ioo_subset_Icc_self hθ.out) hp
      .of_discrete .of_discrete .of_discrete (.of_forall fun j ↦ ?_)
    rw [← _root_.ofReal_norm, MeanSpace.ofReal_norm, eNorm_eq_self, eNorm_eq_self]
    exact secondMean_le_rpow_mul_rpow hθ.out (hn p₀) (hn p₁) (hv j)
  -- The endpoint bounds, applied for each `t`, bound the two mixed norms.
  have hw (r : ℝ) : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ r)) multHaar :=
    (measurable_id.pow_const _).ennreal_ofReal.aemeasurable
  have hg₀ : eLpNorm g₀ p₀ σ ≤ C₀ * eLpNorm (fun i ↦ C.meanENormFst θ p₀ (u i)) p₀ ρ := by
    simp only [g₀, meanENormFst_eq_eLpNorm_eNorm, map_sum, map_smul]
    exact eLpNorm_eLpNorm_sum_smul_le k h₀ (hw _)
      fun i ↦ C.interFst.continuous.comp_aestronglyMeasurable (hu i).aestronglyMeasurable
  have hg₁ : eLpNorm g₁ p₁ σ ≤ C₁ * eLpNorm (fun i ↦ C.meanENormSnd θ p₁ (u i)) p₁ ρ := by
    simp only [g₁, meanENormSnd_eq_eLpNorm_eNorm, map_sum, map_smul]
    exact eLpNorm_eLpNorm_sum_smul_le k h₁ (hw _)
      fun i ↦ C.interSnd.continuous.comp_aestronglyMeasurable (hu i).aestronglyMeasurable
  refine hH.trans ?_
  gcongr
  · linarith [hθ.out.2]
  · exact hθ.out.1.le

/-- The scalar matrix bound with strict bounds `‖y i‖ < c i`, for any `N` dominating the `Lᵖ(ρ)`
seminorm of `c`. -/
private theorem eLpNorm_sum_smul_le_of_lt [SFinite ρ] [SFinite σ]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (k : κ → ι → 𝕜)
    {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₀ σ ≤ C₀ * eLpNorm x p₀ ρ)
    (h₁ : ∀ x : ι → X₁, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₁ σ ≤ C₁ * eLpNorm x p₁ ρ)
    (y : ι → C.MeanSpace θ p₀ p₁) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (hy : ∀ i, ‖y i‖ < c i)
    {N : ℝ} (hN : 0 < N)
    (hcN : eLpNorm (fun i ↦ ENNReal.ofReal (c i)) p ρ ≤ ENNReal.ofReal N) :
    eLpNorm (fun j ↦ ∑ i, k j i • y i) p σ ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * ENNReal.ofReal N := by
  have hn (r : ℝ≥0∞) [Fact (1 ≤ r)] : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨r₀, r₁, hr, hr₀, hr₁, hqr₀, hqr₁, hq₀, hq₁⟩ :=
    exists_nonneg_mul_ofReal_eq_of_inv_eq (hn p₀) (hn p₁) hθ.out hp
  have hlt (i : ι) : C.secondMean θ p₀ p₁ (MeanSpace.toSumₗ (y i)) < ENNReal.ofReal (c i) := by
    rw [← MeanSpace.ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (hc i)).2 (hy i)
  -- Balanced mean representations of the values, whose weighted norms are bounded by `N`.
  choose u hu hu₀ hu₁ using fun i ↦
    exists_isMeanRepresentation_meanENorm_le_mul_div_rpow (hc i) hN hr (hlt i)
  have ha₀ : eLpNorm (fun i ↦ C.meanENormFst θ p₀ (u i)) p₀ ρ ≤ ENNReal.ofReal N :=
    (eLpNorm_mono_eNorm .of_discrete fun i ↦ by simpa only [eNorm_eq_self] using hu₀ i).trans
      (eLpNorm_mul_div_rpow_le hN hr₀ hqr₀ hq₀ (fun i ↦ (hc i).le) hcN)
  have ha₁ : eLpNorm (fun i ↦ C.meanENormSnd θ p₁ (u i)) p₁ ρ ≤ ENNReal.ofReal N :=
    (eLpNorm_mono_eNorm .of_discrete fun i ↦ by simpa only [eNorm_eq_self] using hu₁ i).trans
      (eLpNorm_mul_div_rpow_le hN hr₁ hqr₁ hq₁ (fun i ↦ (hc i).le) hcN)
  have h1θ : 0 ≤ 1 - θ := by linarith [hθ.out.2]
  calc _ ≤ _ := eLpNorm_sum_smul_le_of_isMeanRepresentation hp k h₀ h₁ y hu
    _ ≤ ((C₀ : ℝ≥0∞) * ENNReal.ofReal N) ^ (1 - θ) * ((C₁ : ℝ≥0∞) * ENNReal.ofReal N) ^ θ := by
      gcongr
      exact hθ.out.1.le
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ.out.1.le,
        mul_mul_mul_comm, ← ENNReal.rpow_add _ _ (by simpa using hN) ENNReal.ofReal_ne_top,
        sub_add_cancel, ENNReal.rpow_one]

/-- **Scalar matrices on `Lᵖ` of the second mean space.** Let `0 < θ < 1`, `1 ≤ p₀, p₁ ≤ ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, and let `ρ` and `σ` be measures on finite discrete spaces `ι` and
`κ`, with `ρ` finite. If the scalar matrix `k`, acting by `x ↦ (∑ i, k j i • x i)ⱼ`, maps
`L^{p₀}(ρ; X₀)` to `L^{p₀}(σ; X₀)` with constant `C₀` and `L^{p₁}(ρ; X₁)` to `L^{p₁}(σ; X₁)` with
constant `C₁`, then it maps `Lᵖ(ρ; S(X₀, X₁))` to `Lᵖ(σ; S(X₀, X₁))` with constant
`C₀ ^ (1 - θ) C₁ ^ θ`, where `S(X₀, X₁)` is the second mean space. -/
theorem MeanSpace.eLpNorm_sum_smul_le [IsFiniteMeasure ρ] [SFinite σ]
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (k : κ → ι → 𝕜)
    {C₀ C₁ : ℝ≥0}
    (h₀ : ∀ x : ι → X₀, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₀ σ ≤ C₀ * eLpNorm x p₀ ρ)
    (h₁ : ∀ x : ι → X₁, eLpNorm (fun j ↦ ∑ i, k j i • x i) p₁ σ ≤ C₁ * eLpNorm x p₁ ρ)
    (y : ι → C.MeanSpace θ p₀ p₁) :
    eLpNorm (fun j ↦ ∑ i, k j i • y i) p σ ≤
      (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ * eLpNorm y p ρ := by
  have hp1 : 1 ≤ p := one_le_of_inv_eq hp₀.out hp₁.out (Ioo_subset_Icc_self hθ.out) hp
  set Y := eLpNorm y p ρ
  set K := eLpNorm (fun _ : ι ↦ (1 : ℝ≥0∞)) p ρ
  have hY : Y ≠ ∞ := (MemLp.of_discrete (f := y)).eLpNorm_ne_top
  have hK : K ≠ ∞ := (memLp_const_eNorm (μ := ρ) (p := p) (c := (1 : ℝ≥0∞))
    (by simp)).eLpNorm_ne_top
  set D := (C₀ : ℝ≥0∞) ^ (1 - θ) * (C₁ : ℝ≥0∞) ^ θ
  have hD : D ≠ ∞ := by
    have h1θ : 0 ≤ 1 - θ := by linarith [hθ.out.2]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h1θ ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hθ.out.1.le ENNReal.coe_ne_top)
  -- For every `δ > 0`, the bounds `c i = ‖y i‖ + δ` have `Lᵖ(ρ)` seminorm at most `Y + δ K`.
  have hδ (δ : ℝ) (hδ : 0 < δ) :
      eLpNorm (fun j ↦ ∑ i, k j i • y i) p σ ≤ D * (Y + ENNReal.ofReal δ * (K + 1)) := by
    have hNtop : Y + ENNReal.ofReal δ * (K + 1) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hY, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness)⟩
    have hN : 0 < (Y + ENNReal.ofReal δ * (K + 1)).toReal :=
      ENNReal.toReal_pos ((ENNReal.mul_pos (by simpa using hδ) (by simp)).trans_le
        le_add_self).ne' hNtop
    have hcN : eLpNorm (fun i ↦ ENNReal.ofReal (‖y i‖ + δ)) p ρ ≤
        ENNReal.ofReal (Y + ENNReal.ofReal δ * (K + 1)).toReal := by
      rw [ENNReal.ofReal_toReal hNtop]
      have hsplit : (fun i ↦ ENNReal.ofReal (‖y i‖ + δ)) =
          (fun i ↦ ‖y i‖ₑ) + fun _ ↦ ENNReal.ofReal δ * 1 := by
        funext i
        simp [ENNReal.ofReal_add (norm_nonneg _) hδ.le, _root_.ofReal_norm]
      rw [hsplit]
      refine (eLpNorm_add_le hp1).trans ?_
      rw [eLpNorm_eNorm _ .of_discrete, eLpNorm_const_mul_ennreal .of_discrete]
      gcongr
      exact le_self_add
    simpa only [ENNReal.ofReal_toReal hNtop] using
      eLpNorm_sum_smul_le_of_lt hp k h₀ h₁ y (c := fun i ↦ ‖y i‖ + δ)
        (fun i ↦ by positivity) (fun i ↦ lt_add_of_pos_right _ hδ) hN hcN
  -- Let `δ` tend to zero.
  have ht : Tendsto (fun δ : ℝ ↦ D * (Y + ENNReal.ofReal δ * (K + 1))) (𝓝[>] 0) (𝓝 (D * Y)) := by
    have h0 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left
        nhdsWithin_le_nhds
    have h1 := ENNReal.Tendsto.mul_const h0 (Or.inr (by finiteness : K + 1 ≠ ∞))
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h1) (Or.inr hD)
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ' ↦ hδ δ hδ')

end TauCeti.CompatibleCouple
