/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Boundedness
import TauCeti.Probability.Martingale.Transform.OperatorField.IntervalSum
import TauCeti.Probability.Martingale.Transform.OperatorField.Lp.Extension
import TauCeti.Probability.Martingale.Transform.OperatorField.OrderedLimits

/-!
# Ordered limits of bounded martingale transforms

Fix a predictable operator field `z`, `v` on a filtration `ℱ` indexed by `ℤ` with σ-finite
levels, and suppose that the maximal martingale transforms of finite tests satisfy the weak `L¹`
bound

`‖sup_{j ≤ b} ‖z (f a) + ∑_{a < k ≤ j} v k (f k - f (k - 1))‖‖_{1, ∞} ≤ K ‖f b‖_1`

uniformly over the windows `[a, b]`. Let `1 ≤ p < ∞`, let `u ∈ Lᵖ`, and let `f j` be relative
conditional expectations of `u` with respect to the levels `ℱ j`, with an almost everywhere
backward limit `c`. Then the truncations

`z c + ∑_{a < k ≤ b} v k (f k - f (k - 1))`

converge almost everywhere, as `a → -∞` and `b → +∞` independently, to an almost everywhere
strongly measurable limit. For `1 < p` the limit lies in `Lᵖ` and the truncations converge to it
in `Lᵖ` as well. At `p = 1` only almost everywhere convergence is asserted.

* `TauCeti.ae_exists_tendsto_sum_Ioc_of_eLorentzNorm_iSup_le`: the interval sums alone converge
  almost everywhere.
* `TauCeti.memLp_and_tendsto_eLpNorm_add_sum_Ioc_sub_of_eLpNorm_martingaleTransform_le`: for
  `1 < p`, if the transforms of finite tests are bounded in `Lᵖ` relative to the terminal norm,
  every almost everywhere limit of the truncations lies in `Lᵖ`, and the truncations converge to it
  in `Lᵖ`.
* `TauCeti.exists_tendsto_add_sum_Ioc_of_eLorentzNorm_iSup_le`: the truncations, including the
  transformed backward value, converge almost everywhere to an almost everywhere strongly
  measurable function, and for `1 < p` also in `Lᵖ`.

The interval-sum results of `TauCeti.Probability.Martingale.Transform.OperatorField.IntervalSum`
need weak bounds for the interval sums of finite tests at the exponent `p`, and for `p = 1` also
at some exponent above `1`. On a test vanishing up to time `a` the interval sums are the transform
truncations. At `p = 1` the hypothesis is the required bound; for `p > 1` the equivalence
`TauCeti.transform_boundedness_finite_tests_iff` turns it into a strong, hence weak, maximal bound.

For `1 < p` the strong maximal bound also bounds the transforms of finite tests in `Lᵖ`, so the
transform extends to a bounded operator `T` on `Lᵖ` whose value at `u` is the `Lᵖ` limit of the
truncations (`TauCeti.exists_Lp_extension_martingaleTransform`). A subsequence of the truncations
converges almost everywhere to `T u`, which therefore agrees with the almost everywhere limit.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Theorem 3.5.4 and §3.5.a, pp. 223–226.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {K : ℝ≥0}

/-- A maximal weak `L¹` bound for the transforms of finite tests gives, for every `1 < p < ∞`,
a strong maximal `Lᵖ` bound for them relative to the terminal `Lᵖ` norm. -/
private theorem exists_eLpNorm_iSup_le_of_eLorentzNorm_iSup_le
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) 1 μ →
      eLorentzNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ) 1 ∞ μ ≤
        K * eLpNorm (f b) 1 μ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ L : ℝ≥0, ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) p μ →
      eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a f j ω‖ₑ) p μ ≤
        L * eLpNorm (f b) p μ := by
  have hiff := transform_boundedness_finite_tests_iff (μ := μ) hz hv
  dsimp only at hiff
  obtain ⟨L, hL⟩ := hiff.1.1 (hiff.2.2.2 ⟨K, hK⟩) p.toReal
    (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp)
  rw [ENNReal.ofReal_toReal hp'] at hL
  exact ⟨L, hL⟩

/-- A maximal weak `L¹` bound for the transforms of finite tests gives, for every `1 ≤ p < ∞`,
a weak `Lᵖ` bound for the maximal interval sums of finite tests vanishing up to their starting
time. -/
private theorem exists_eLorentzNorm_iSup_sum_Ioc_le
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) 1 μ →
      eLorentzNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ) 1 ∞ μ ≤
        K * eLpNorm (f b) 1 μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    ∃ L : ℝ≥0, ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ k ≤ a, g k = 0) → (∀ k, b ≤ k → g k = g b) → MemLp (g b) p μ →
      eLorentzNorm (fun ω ↦ ⨆ j ≤ b, ‖∑ k ∈ Ioc a j, v k ω (g k ω - g (k - 1) ω)‖ₑ) p ∞ μ ≤
        L * eLpNorm (g b) p μ := by
  -- On a test vanishing up to time `a` the interval sums are the transform truncations.
  have htrunc {a b : ℤ} {g : ℤ → Ω → E} (hga : ∀ k ≤ a, g k = 0) :
      (fun ω ↦ ⨆ j ≤ b, ‖∑ k ∈ Ioc a j, v k ω (g k ω - g (k - 1) ω)‖ₑ) =
        fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a g j ω‖ₑ := by
    ext ω
    simp [martingaleTransform_apply, hga a le_rfl]
  have hconst {a : ℤ} {g : ℤ → Ω → E} (hga : ∀ k ≤ a, g k = 0) : ∀ k ≤ a, g k = g a :=
    fun k hk ↦ (hga k hk).trans (hga a le_rfl).symm
  rcases hp.eq_or_lt with rfl | hp1
  · refine ⟨K, fun a b hab g hg hga hgb hgp ↦ ?_⟩
    rw [htrunc hga]
    exact hK hab hg (hconst hga) hgb hgp
  -- For `p > 1` the finite-test equivalence gives a strong maximal `Lᵖ` bound.
  obtain ⟨L, hL⟩ := exists_eLpNorm_iSup_le_of_eLorentzNorm_iSup_le hz hv hK hp1 hp'
  refine ⟨L, fun a b hab g hg hga hgb hgp ↦ ?_⟩
  -- Before time `a` the truncations vanish, so the supremum runs over the window `[a, b]`.
  have hwindow : (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a g j ω‖ₑ) =
      fun ω ↦ ⨆ j ∈ Icc a b, ‖martingaleTransform z v a g j ω‖ₑ := by
    ext ω
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
      (iSup₂_mono' fun j hj ↦ ⟨j, (mem_Icc.1 hj).2, le_rfl⟩)
    rcases le_or_gt a j with haj | hja
    · exact le_iSup₂_of_le j (mem_Icc.2 ⟨haj, hj⟩) le_rfl
    · simp [martingaleTransform_of_le z v hja.le, hga a le_rfl]
  rw [htrunc hga, hwindow]
  exact eLorentzNorm_top_le_eLpNorm.trans (hL hab hg (hconst hga) hgb hgp)

/-- **Almost everywhere convergence of the interval sums of a bounded transform.** Suppose the
maximal transforms of finite tests satisfy a weak `L¹` bound relative to the terminal `L¹` norm,
uniformly over the windows, and the coefficients are predictable. Let `1 ≤ p < ∞` and let `f` be a
family of relative conditional expectations of `u ∈ Lᵖ` with respect to the levels `ℱ j`. Then the
interval sums `∑_{a < k ≤ b} v k (f k - f (k - 1))` converge almost everywhere as `a → -∞` and
`b → +∞` independently. No measurability of `f` is assumed. -/
theorem ae_exists_tendsto_sum_Ioc_of_eLorentzNorm_iSup_le [CompleteSpace Y]
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) 1 μ →
      eLorentzNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ) 1 ∞ μ ≤
        K * eLpNorm (f b) 1 μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {u : Ω → E} (hu : MemLp u p μ) {f : ℤ → Ω → E}
    (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) :
    ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun t : ℤ × ℤ ↦ ∑ k ∈ Ioc t.1 t.2, v k ω (f k ω - f (k - 1) ω))
      (atBot ×ˢ atTop) (𝓝 y) := by
  rcases hp.eq_or_lt with rfl | hp1
  · obtain ⟨K₁, hK₁⟩ := exists_eLorentzNorm_iSup_sum_Ioc_le hz hv hK le_rfl ENNReal.one_ne_top
    obtain ⟨L, hL⟩ := exists_eLorentzNorm_iSup_sum_Ioc_le hz hv hK
      (p := 2) (by norm_num) ENNReal.ofNat_ne_top
    exact ae_exists_tendsto_sum_Ioc_of_isRelativeCondExp_of_integrable hK₁
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hL (memLp_one_iff_integrable.1 hu) hfu
  · obtain ⟨L, hL⟩ := exists_eLorentzNorm_iSup_sum_Ioc_le hz hv hK hp hp'
    exact ae_exists_tendsto_sum_Ioc_of_isRelativeCondExp hp1 hp' hL hu hfu

/-- **`Lᵖ` convergence of the ordered limits of a bounded transform.** Let `1 < p < ∞` and
suppose the transforms of finite tests satisfy an `Lᵖ` bound relative to the terminal `Lᵖ` norm,
uniformly over the windows. Let `f` be a family of relative conditional expectations of `u ∈ Lᵖ`
with respect to the levels `ℱ j`, with almost everywhere backward limit `c`. If the truncations
`z c + ∑_{a < k ≤ b} v k (f k - f (k - 1))` converge almost everywhere to `g`, as `a → -∞` and
`b → +∞` independently, then `g ∈ Lᵖ` and the truncations converge to `g` in `Lᵖ`. -/
theorem memLp_and_tendsto_eLpNorm_add_sum_Ioc_sub_of_eLpNorm_martingaleTransform_le
    [CompleteSpace Y] {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) p μ →
      eLpNorm (martingaleTransform z v a f b) p μ ≤ K * eLpNorm (f b) p μ)
    {u : Ω → E} (hu : MemLp u p μ) {f : ℤ → Ω → E}
    (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) {c : Ω → E}
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) {g : Ω → Y}
    (hg : ∀ᵐ ω ∂μ, Tendsto (fun t : ℤ × ℤ ↦
      z ω (c ω) + ∑ k ∈ Ioc t.1 t.2, v k ω (f k ω - f (k - 1) ω)) (atBot ×ˢ atTop) (𝓝 (g ω))) :
    MemLp g p μ ∧ Tendsto (fun t : ℤ × ℤ ↦ eLpNorm (fun ω ↦
      z ω (c ω) + ∑ k ∈ Ioc t.1 t.2, v k ω (f k ω - f (k - 1) ω) - g ω) p μ)
      (atBot ×ˢ atTop) (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨T, -, -, -, -, hT⟩ := exists_Lp_extension_martingaleTransform hp hp' hK
  have hlim := hT (hu.toLp u) f (fun j ↦ (hfu j).congr_left hu.coeFn_toLp.symm) c hc
  -- A subsequence converges almost everywhere to `T u`, so `T u` is the almost everywhere limit.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans hp).ne'
    (f := fun t : ℤ × ℤ ↦ fun ω ↦ z ω (c ω) + ∑ k ∈ Ioc t.1 t.2, v k ω (f k ω - f (k - 1) ω))
    hlim).exists_seq_tendsto_ae'
  have hgT : g =ᵐ[μ] T (hu.toLp u) := by
    filter_upwards [hg, hae] with ω hgω hTω
    exact tendsto_nhds_unique (hgω.comp hns) hTω
  refine ⟨(Lp.memLp _).ae_eq hgT.symm, hlim.congr fun t ↦ eLpNorm_congr_ae ?_⟩
  filter_upwards [hgT] with ω hω
  rw [hω]

/-- **Ordered limits of a bounded transform.** Suppose the maximal transforms of finite tests
satisfy a weak `L¹` bound relative to the terminal `L¹` norm, uniformly over the windows, and the
coefficients are predictable. Let `1 ≤ p < ∞` and let `f` be a family of relative conditional
expectations of `u ∈ Lᵖ` with respect to the levels `ℱ j`, with almost everywhere backward limit
`c`. Then the truncations `z c + ∑_{a < k ≤ b} v k (f k - f (k - 1))` converge almost everywhere,
as `a → -∞` and `b → +∞` independently, to an almost everywhere strongly measurable function `g`.
For `1 < p` the limit `g` lies in `Lᵖ` and the truncations also converge to it in `Lᵖ`. -/
theorem exists_tendsto_add_sum_Ioc_of_eLorentzNorm_iSup_le [CompleteSpace Y]
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) 1 μ →
      eLorentzNorm (fun ω ↦ ⨆ j ≤ b, ‖martingaleTransform z v a f j ω‖ₑ) 1 ∞ μ ≤
        K * eLpNorm (f b) 1 μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {u : Ω → E} (hu : MemLp u p μ) {f : ℤ → Ω → E}
    (hfu : ∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) {c : Ω → E}
    (hc : ∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) :
    ∃ g : Ω → Y, AEStronglyMeasurable g μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun t : ℤ × ℤ ↦
      z ω (c ω) + ∑ k ∈ Ioc t.1 t.2, v k ω (f k ω - f (k - 1) ω)) (atBot ×ˢ atTop) (𝓝 (g ω))) ∧
      (1 < p → MemLp g p μ ∧ Tendsto (fun t : ℤ × ℤ ↦ eLpNorm (fun ω ↦
        z ω (c ω) + ∑ k ∈ Ioc t.1 t.2, v k ω (f k ω - f (k - 1) ω) - g ω) p μ)
        (atBot ×ˢ atTop) (𝓝 0)) := by
  have hf (j : ℤ) : AEStronglyMeasurable (f j) μ := (hfu j).aestronglyMeasurable.mono (ℱ.le j)
  have hzm (x : E) : AEStronglyMeasurable (fun ω ↦ z ω x) μ :=
    ((hz x).mono ((iInf_le _ 0).trans (ℱ.le 0))).aestronglyMeasurable
  have hvm (j : ℤ) (x : E) : AEStronglyMeasurable (fun ω ↦ v j ω x) μ :=
    ((hv j x).mono (ℱ.le (j - 1))).aestronglyMeasurable
  have hconv : ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun t : ℤ × ℤ ↦
      z ω (c ω) + ∑ k ∈ Ioc t.1 t.2, v k ω (f k ω - f (k - 1) ω)) (atBot ×ˢ atTop) (𝓝 y) := by
    filter_upwards [ae_exists_tendsto_sum_Ioc_of_eLorentzNorm_iSup_le hz hv hK hp hp' hu hfu]
      with ω ⟨y, hy⟩
    exact ⟨_, hy.const_add _⟩
  obtain ⟨g, hg⟩ := Filter.skolem.1 hconv
  -- The ordered limit is the terminal value of a transformed path, hence measurable.
  obtain ⟨_, hpath⟩ := (exists_isTransformPath_iff_tendsto_sum_Ioc hf hzm hvm hc).2 hg
  refine ⟨g, hpath.aestronglyMeasurable_terminal, hg, fun hp1 ↦ ?_⟩
  -- For `1 < p` the strong maximal `Lᵖ` bound dominates the terminal value of the transform.
  obtain ⟨L, hL⟩ := exists_eLpNorm_iSup_le_of_eLorentzNorm_iSup_le hz hv hK hp1 hp'
  exact memLp_and_tendsto_eLpNorm_add_sum_Ioc_sub_of_eLpNorm_martingaleTransform_le hp1 hp'
    (fun a b hab w hw hwa hwb hwp ↦
      (hw.eLpNorm_martingaleTransform_le_eLpNorm_iSup hz hv hab p).trans
        (hL hab hw hwa hwb hwp)) hu hfu hc hg

end TauCeti
