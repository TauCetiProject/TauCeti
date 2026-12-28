/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.Analysis.Normed.Interpolation.Lebesgue
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin.Intersection

/-!
# The Riesz–Thorin operator between Bochner spaces

Let `X` and `Y` be complex normed spaces, and let `T₀ : L^{p₀}(μ; X) → L^{q₀}(ν; Y)` and
`T₁ : L^{p₁}(μ; X) → L^{q₁}(ν; Y)` be bounded operators, `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, that agree on
common elements: `T₀ f₀ = T₁ f₁` almost everywhere whenever `f₀ = f₁` almost everywhere. For
`0 < θ < 1` define the intermediate exponents by

`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`.

Then `T (f₀ + f₁) = T₀ f₀ + T₁ f₁` is well defined on the sum `L^{p₀} + L^{p₁}`
(`TauCeti.CompatibleCouple.lebesgue_coeFn_add_ae_eq_of_ae_eq_add`), which contains `Lᵖ`
(`MeasureTheory.Lp.exists_add_ae_eq_of_mem_uIcc`), and

`‖T₀ f₀ + T₁ f₁‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f₀ + f₁‖_p`

(`ContinuousLinearMap.eLpNorm_add_le_rpow_mul_rpow_mul_eLpNorm`), for all exponents and arbitrary
measures `μ` and `ν`. The restriction of `T` to `Lᵖ` is therefore a bounded operator
`ContinuousLinearMap.rieszThorin : Lᵖ(μ; X) → L^q(ν; Y)` of norm at most
`‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` (`ContinuousLinearMap.opNorm_rieszThorin_le`), characterized by
`ContinuousLinearMap.coeFn_rieszThorin_of_ae_eq_add`. The operators at two parameters agree where
both are defined (`ContinuousLinearMap.coeFn_rieszThorin_ae_eq_rieszThorin`), and the operator is
the only bounded one that agrees with `T₀` on `Lᵖ ∩ L^{p₀}`
(`ContinuousLinearMap.eq_rieszThorin_of_fst`), or with `T₁` on `Lᵖ ∩ L^{p₁}`.

## The proof

For `p < ∞`, take simple `gₙ → f` in `Lᵖ` with `‖gₙ‖_p → ‖f‖_p`. Simple functions in `Lᵖ` lie in
`L^{p₀} ∩ L^{p₁}`, where the Riesz–Thorin theorem for operators on this intersection
(`LinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm`) applies to `T₀`. Splitting each error
`gₙ - f` at its `Lᵖ` norm into parts in `L^{p₀}` and `L^{p₁}` of norms at most `‖gₙ - f‖_p`
(`MeasureTheory.Lp.exists_add_ae_eq_of_mem_uIcc`) shows that `T₀ gₙ → T₀ f₀ + T₁ f₁` in measure, and
bounds on `L^q` norms pass to limits in measure (`MeasureTheory.TendstoInMeasure.eLpNorm_le`). For
`p = ∞`, where `p₀ = p₁ = ∞`, the function `f₀ + f₁` itself lies in the intersection.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  §2.2.a, 2.2.1–2.2.2.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ContinuousLinearMap

open TauCeti Filter
open scoped Topology

variable {α β X Y : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
  (T₀ : Lp X p₀ μ →L[ℂ] Lp Y q₀ ν) (T₁ : Lp X p₁ μ →L[ℂ] Lp Y q₁ ν)
  (h : ∀ (f₀ : Lp X p₀ μ) (f₁ : Lp X p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
  {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)

omit [NormedSpace ℂ X] [Fact (1 ≤ p)] in
include hθ hp in
/-- Every `f ∈ Lᵖ` is almost everywhere a sum `f₀ + f₁` with `fⱼ ∈ L^{pⱼ}`. -/
private theorem exists_ae_eq_add (f : Lp X p μ) :
    ∃ (f₀ : Lp X p₀ μ) (f₁ : Lp X p₁ μ), ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁ :=
  let ⟨f₀, f₁, hf, _⟩ :=
    Lp.exists_add_ae_eq_of_mem_uIcc f (zero_lt_one.trans_le Fact.out).ne'
      (zero_lt_one.trans_le Fact.out).ne' (mem_uIcc_of_inv_eq (Set.Ioo_subset_Icc_self hθ) hp)
  ⟨f₀, f₁, hf.symm⟩

omit [Fact (1 ≤ p)] in
include h hθ hp hq in
/-- The Riesz–Thorin bound for `T₀` on `L^{p₀} ∩ L^{p₁}`, where it agrees with `T₁`. -/
private theorem eLpNorm_apply_le_of_memLp {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T₀ f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T₁ f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) (f : Lp X p₀ μ) (hf : MemLp f p₁ μ) :
    eLpNorm (T₀ f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have key := ((T₀ : Lp X p₀ μ →ₗ[ℂ] Lp Y q₀ ν).domRestrictMemLp
    p₁).eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm (M₀ := M₀) (M₁ := M₁) Fact.out Fact.out hθ hp hq
  simp only [LinearMap.domRestrictMemLp_apply, coe_coe] at key
  refine key (fun f ↦ h₀ f.val) (fun f ↦ ?_) ⟨f, mem_memLpSubmodule.2 hf⟩
  have hf' := (memLpSubmodule.memLp f).coeFn_toLp
  exact (eLpNorm_congr_ae (h _ _ hf'.symm)).trans_le
    ((h₁ _).trans_eq (by rw [eLpNorm_congr_ae hf']))

include h hθ hp hq in
/-- The Riesz–Thorin bound on the sum space for `p = ∞`, where `p₀ = p₁ = ∞`: both operators act
on `L^∞ = L^{p₀} ∩ L^{p₁}`. -/
private theorem eLpNorm_add_le_of_eq_top (hp_top : p = ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T₀ f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T₁ f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : Lp X p μ} {f₀ : Lp X p₀ μ}
    {f₁ : Lp X p₁ μ} (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    eLpNorm (⇑(T₀ f₀) + ⇑(T₁ f₁)) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hp).1 hp_top
  subst hp_top
  -- Both operators send `F = f₀ + f₁` to `T₀ f₀ + T₁ f₁`.
  have hT : ⇑(T₀ f₀) + ⇑(T₁ f₁) =ᵐ[ν] ⇑(T₀ (f₀ + f₁)) := by
    refine (CompatibleCouple.lebesgue_coeFn_add_ae_eq_of_ae_eq_add T₀ T₁ h (g₀ := f₀ + f₁)
      (g₁ := 0) ?_).trans ?_
    · filter_upwards [Lp.coeFn_add f₀ f₁, Lp.coeFn_zero X ∞ μ] with x h₀ h₁
      rw [Pi.add_apply, Pi.add_apply, h₀, h₁, Pi.add_apply, Pi.zero_apply, add_zero]
    · filter_upwards [Lp.coeFn_zero Y q₁ ν] with x hx
      rw [Pi.add_apply, map_zero, hx, Pi.zero_apply, add_zero]
  have hF : eLpNorm (f₀ + f₁ : Lp X ∞ μ) ∞ μ = eLpNorm f ∞ μ :=
    eLpNorm_congr_ae ((Lp.coeFn_add f₀ f₁).trans hf.symm)
  rw [eLpNorm_congr_ae hT, ← hF]
  exact eLpNorm_apply_le_of_memLp T₀ T₁ h hθ hp hq h₀ h₁ _ (Lp.memLp _)

include h in
/-- If `g = (f₀ + f₁) + (a + b)`, then `T₀ g = (T₀ f₀ + T₁ f₁) + (T₀ a + T₁ b)`. -/
private theorem coeFn_apply_ae_eq_add_add {g f₀ a : Lp X p₀ μ} {f₁ b : Lp X p₁ μ}
    (hg : ⇑g =ᵐ[μ] (⇑f₀ + ⇑f₁) + (⇑a + ⇑b)) :
    ⇑(T₀ g) =ᵐ[ν] (⇑(T₀ f₀) + ⇑(T₁ f₁)) + (⇑(T₀ a) + ⇑(T₁ b)) := by
  have key := CompatibleCouple.lebesgue_coeFn_add_ae_eq_of_ae_eq_add T₀ T₁ h (f₀ := g) (f₁ := 0)
    (g₀ := f₀ + a) (g₁ := f₁ + b) (by
      filter_upwards [hg, Lp.coeFn_zero X p₁ μ, Lp.coeFn_add f₀ a, Lp.coeFn_add f₁ b] with
        x hx h₀ h₁ h₂
      rw [Pi.add_apply, Pi.add_apply, hx, h₀, h₁, h₂]
      simp only [Pi.add_apply, Pi.zero_apply]
      abel)
  filter_upwards [key, Lp.coeFn_zero Y q₁ ν, Lp.coeFn_add (T₀ f₀) (T₀ a),
    Lp.coeFn_add (T₁ f₁) (T₁ b)] with x hx h₀ h₁ h₂
  rw [map_zero, map_add, map_add] at hx
  rw [Pi.add_apply, h₀, Pi.zero_apply, add_zero, Pi.add_apply, h₁, h₂] at hx
  simp only [Pi.add_apply] at hx ⊢
  rw [hx]
  abel

omit [Fact (1 ≤ p)] in
include h hθ hp hq in
/-- The Riesz–Thorin bound on the sum space for `p < ∞`. Simple `gₙ → f` in `Lᵖ` satisfy the bound
for `T₀`. Splitting `gₙ - f` between `L^{p₀}` and `L^{p₁}` shows that `T₀ gₙ → T₀ f₀ + T₁ f₁` in
measure, and bounds on `L^q` norms pass to limits in measure. -/
private theorem eLpNorm_add_le_of_ne_top (hp_top : p ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T₀ f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T₁ f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : Lp X p μ} {f₀ : Lp X p₀ μ}
    {f₁ : Lp X p₁ μ} (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    eLpNorm (⇑(T₀ f₀) + ⇑(T₁ f₁)) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  obtain ⟨g, hgp, hgf, hgn⟩ := (Lp.memLp f).exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm hp_top
  have hgr (n : ℕ) (r : ℝ≥0∞) : MemLp (g n) r μ := SimpleFunc.memLp_of_finite_measure_preimage r
    (SimpleFunc.measure_preimage_lt_top_of_memLp hp_top _ (hgp n))
  have hg₀ (n : ℕ) : MemLp (g n) p₀ μ := hgr n p₀
  -- Split the errors `gₙ - f = aₙ + bₙ` with `‖aₙ‖_{p₀}, ‖bₙ‖_{p₁} ≤ ‖gₙ - f‖_p`.
  choose a b hab ha hb using fun n ↦
    Lp.exists_add_ae_eq_of_mem_uIcc ((hgp n).toLp (g n) - f) (zero_lt_one.trans_le Fact.out).ne'
      (zero_lt_one.trans_le Fact.out).ne' (mem_uIcc_of_inv_eq (Set.Ioo_subset_Icc_self hθ) hp)
  have he (n : ℕ) : eLpNorm ((hgp n).toLp (g n) - f) p μ = eLpNorm (⇑(g n) - ⇑f) p μ :=
    eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hgp n).coeFn_toLp.sub .rfl))
  have hT (n : ℕ) : ⇑(T₀ ((hg₀ n).toLp (g n))) =ᵐ[ν]
      (⇑(T₀ f₀) + ⇑(T₁ f₁)) + (⇑(T₀ (a n)) + ⇑(T₁ (b n))) := by
    refine coeFn_apply_ae_eq_add_add T₀ T₁ h ?_
    filter_upwards [(hg₀ n).coeFn_toLp, (hgp n).coeFn_toLp, (hab n).symm,
      Lp.coeFn_sub ((hgp n).toLp (g n)) f, hf] with x h₁ h₂ h₃ h₄ h₅
    rw [h₄, Pi.sub_apply, h₂, h₅] at h₃
    simp only [Pi.add_apply] at h₃ ⊢
    rw [h₁, ← h₃]
    abel
  -- The corrections `T₀ aₙ + T₁ bₙ` tend to zero in measure.
  have hlim (M : ℝ≥0) {r s : ℝ≥0∞} {u : ℕ → Lp X r μ} {v : ℕ → β → Y}
      (huv : ∀ n, eLpNorm (v n) s ν ≤ M * eLpNorm (u n) r μ)
      (hu : ∀ n, ‖u n‖ ≤ ‖(hgp n).toLp (g n) - f‖) :
      Tendsto (fun n ↦ eLpNorm (v n - 0) s ν) atTop (𝓝 0) := by
    simp_rw [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) hgf (Or.inr ENNReal.coe_ne_top))
      (fun _ ↦ zero_le) fun n ↦ (huv n).trans <| mul_le_mul_right (((ENNReal.toReal_le_toReal
        (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).1 (hu n)).trans_eq (he n)) _
  have hmeas := (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le Fact.out).ne'
    (hlim M₀ (fun n ↦ h₀ (a n)) ha)).add
    (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le Fact.out).ne'
    (hlim M₁ (fun n ↦ h₁ (b n)) hb))
  -- So `T₀ gₙ → T₀ f₀ + T₁ f₁` in measure, and bounds on `L^q` norms pass to the limit.
  have hmeas' : TendstoInMeasure ν (fun n ↦ ⇑(T₀ ((hg₀ n).toLp (g n)))) atTop
      (⇑(T₀ f₀) + ⇑(T₁ f₁)) :=
    (((tendstoInMeasure_const _).add hmeas).congr_left fun n ↦ (hT n).symm).congr_right
      (.of_forall fun x ↦ by simp)
  have hb := ENNReal.Tendsto.const_mul (a := (↑(M₀ ^ (1 - θ) * M₁ ^ θ) : ℝ≥0∞)) (hgn p)
    (.inr ENNReal.coe_ne_top)
  refine le_of_forall_gt_imp_ge_of_dense fun _ hc ↦
    hmeas'.eLpNorm_le (.of_forall fun _ ↦ Lp.aestronglyMeasurable _)
      ((hb.eventually_le_const hc).mono fun n ↦ le_trans ?_)
  rw [← eLpNorm_congr_ae (hg₀ n).coeFn_toLp]
  exact eLpNorm_apply_le_of_memLp T₀ T₁ h hθ hp hq h₀ h₁ _
    ((hgr n p₁).ae_eq (hg₀ n).coeFn_toLp.symm)

include h hθ hp hq in
/-- **The Riesz–Thorin theorem for Bochner spaces**, on the sum `L^{p₀} + L^{p₁}`. Let
`T₀ : L^{p₀}(μ; X) → L^{q₀}(ν; Y)` and `T₁ : L^{p₁}(μ; X) → L^{q₁}(ν; Y)` agree on functions that
agree almost everywhere, with `‖T₀ f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T₁ f‖_{q₁} ≤ M₁ ‖f‖_{p₁}`. If
`f ∈ Lᵖ` is almost everywhere `f₀ + f₁` with `fⱼ ∈ L^{pⱼ}`, then

`‖T₀ f₀ + T₁ f₁‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`.

The measures `μ` and `ν` are arbitrary. -/
theorem eLpNorm_add_le_rpow_mul_rpow_mul_eLpNorm {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T₀ f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T₁ f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) {f : Lp X p μ} {f₀ : Lp X p₀ μ}
    {f₁ : Lp X p₁ μ} (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    eLpNorm (⇑(T₀ f₀) + ⇑(T₁ f₁)) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  rcases eq_or_ne p ∞ with hp_top | hp_top
  · exact eLpNorm_add_le_of_eq_top T₀ T₁ h hθ hp hq hp_top h₀ h₁ hf
  · exact eLpNorm_add_le_of_ne_top T₀ T₁ h hθ hp hq hp_top h₀ h₁ hf

include h hθ hp hq in
private theorem memLp_add {f : Lp X p μ} {f₀ : Lp X p₀ μ} {f₁ : Lp X p₁ μ}
    (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) : MemLp (⇑(T₀ f₀) + ⇑(T₁ f₁)) q ν :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le
    (one_le_of_inv_eq Fact.out Fact.out (Set.Ioo_subset_Icc_self hθ) hq)).ne').2
  ((eLpNorm_add_le_rpow_mul_rpow_mul_eLpNorm T₀ T₁ h hθ hp hq
    (eLpNorm_apply_le_of_norm_le T₀ (coe_nnNorm T₀).ge)
    (eLpNorm_apply_le_of_norm_le T₁ (coe_nnNorm T₁).ge) hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f)))

/-- `T₀ f₀ + T₁ f₁` in `L^q` for the decomposition `f = f₀ + f₁` chosen by
`MeasureTheory.Lp.exists_add_ae_eq_of_mem_uIcc`. -/
private noncomputable def rieszThorinFun (f : Lp X p μ) : Lp Y q ν :=
  (memLp_add T₀ T₁ h hθ hp hq (exists_ae_eq_add hθ hp f).choose_spec.choose_spec).toLp _

private theorem coeFn_rieszThorinFun {f : Lp X p μ} {f₀ : Lp X p₀ μ} {f₁ : Lp X p₁ μ}
    (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    ⇑(rieszThorinFun T₀ T₁ h hθ hp hq f) =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) :=
  (MemLp.coeFn_toLp _).trans (CompatibleCouple.lebesgue_coeFn_add_ae_eq_of_ae_eq_add T₀ T₁ h
    ((exists_ae_eq_add hθ hp f).choose_spec.choose_spec.symm.trans hf))

private theorem rieszThorinFun_add (f g : Lp X p μ) :
    rieszThorinFun T₀ T₁ h hθ hp hq (f + g) =
      rieszThorinFun T₀ T₁ h hθ hp hq f + rieszThorinFun T₀ T₁ h hθ hp hq g := by
  obtain ⟨f₀, f₁, hf⟩ := exists_ae_eq_add hθ hp f
  obtain ⟨g₀, g₁, hg⟩ := exists_ae_eq_add hθ hp g
  have hfg : ⇑(f + g) =ᵐ[μ] ⇑(f₀ + g₀) + ⇑(f₁ + g₁) := by
    filter_upwards [Lp.coeFn_add f g, Lp.coeFn_add f₀ g₀, Lp.coeFn_add f₁ g₁, hf, hg] with
      x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₂, h₃, Pi.add_apply] at h₄ h₅ ⊢
    rw [h₄, h₅]
    abel
  refine Lp.ext ?_
  filter_upwards [coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hfg,
    Lp.coeFn_add (rieszThorinFun T₀ T₁ h hθ hp hq f) (rieszThorinFun T₀ T₁ h hθ hp hq g),
    coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hf, coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hg,
    Lp.coeFn_add (T₀ f₀) (T₀ g₀), Lp.coeFn_add (T₁ f₁) (T₁ g₁)] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [map_add, map_add] at h₁
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, Pi.add_apply]
  abel

private theorem rieszThorinFun_smul (a : ℂ) (f : Lp X p μ) :
    rieszThorinFun T₀ T₁ h hθ hp hq (a • f) = a • rieszThorinFun T₀ T₁ h hθ hp hq f := by
  obtain ⟨f₀, f₁, hf⟩ := exists_ae_eq_add hθ hp f
  have haf : ⇑(a • f) =ᵐ[μ] ⇑(a • f₀) + ⇑(a • f₁) := by
    filter_upwards [Lp.coeFn_smul a f, Lp.coeFn_smul a f₀, Lp.coeFn_smul a f₁, hf] with
      x h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, Pi.smul_apply, Pi.add_apply] at h₄ ⊢
    rw [h₄, smul_add]
  refine Lp.ext ?_
  filter_upwards [coeFn_rieszThorinFun T₀ T₁ h hθ hp hq haf,
    Lp.coeFn_smul a (rieszThorinFun T₀ T₁ h hθ hp hq f),
    coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hf, Lp.coeFn_smul a (T₀ f₀),
    Lp.coeFn_smul a (T₁ f₁)] with x h₁ h₂ h₃ h₄ h₅
  rw [map_smul, map_smul] at h₁
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, Pi.smul_apply, smul_add]

private theorem norm_rieszThorinFun_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖) (f : Lp X p μ) :
    ‖rieszThorinFun T₀ T₁ h hθ hp hq f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  obtain ⟨f₀, f₁, hf⟩ := exists_ae_eq_add hθ hp f
  lift M₀ to ℝ≥0 using hM₀
  lift M₁ to ℝ≥0 using hM₁
  have key := eLpNorm_add_le_rpow_mul_rpow_mul_eLpNorm T₀ T₁ h hθ hp hq
    (eLpNorm_apply_le_of_norm_le T₀ (T₀.opNorm_le_bound M₀.val_nonneg h₀))
    (eLpNorm_apply_le_of_norm_le T₁ (T₁.opNorm_le_bound M₁.val_nonneg h₁)) hf
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hf)]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))
    key).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]

variable [Fact (1 ≤ q)]

/-- **The Riesz–Thorin operator.** Let `T₀ : L^{p₀}(μ; X) → L^{q₀}(ν; Y)` and
`T₁ : L^{p₁}(μ; X) → L^{q₁}(ν; Y)` be bounded operators between Bochner spaces with complex normed
fibres that agree almost everywhere on functions agreeing almost everywhere, and let `0 < θ < 1`,
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`. The measures are arbitrary.
This is the bounded operator `Lᵖ → L^q` that sends `f = f₀ + f₁`, `fⱼ ∈ L^{pⱼ}`, to
`T₀ f₀ + T₁ f₁` (`ContinuousLinearMap.coeFn_rieszThorin_of_ae_eq_add`). Its norm is at most
`‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` (`ContinuousLinearMap.opNorm_rieszThorin_le`). -/
noncomputable def rieszThorin : Lp X p μ →L[ℂ] Lp Y q ν :=
  LinearMap.mkContinuous
    { toFun := rieszThorinFun T₀ T₁ h hθ hp hq
      map_add' := rieszThorinFun_add T₀ T₁ h hθ hp hq
      map_smul' := rieszThorinFun_smul T₀ T₁ h hθ hp hq }
    (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ)
    (norm_rieszThorinFun_le T₀ T₁ h hθ hp hq (norm_nonneg _) (norm_nonneg _) T₀.le_opNorm
      T₁.le_opNorm)

private theorem rieszThorin_apply (f : Lp X p μ) :
    rieszThorin T₀ T₁ h hθ hp hq f = rieszThorinFun T₀ T₁ h hθ hp hq f :=
  (rfl)

/-- **The Riesz–Thorin operator is the restriction of `T₀ + T₁`.** If `f ∈ Lᵖ` agrees almost
everywhere with `f₀ + f₁` for `f₀ ∈ L^{p₀}` and `f₁ ∈ L^{p₁}`, then `T f = T₀ f₀ + T₁ f₁` almost
everywhere. -/
theorem coeFn_rieszThorin_of_ae_eq_add {f : Lp X p μ} {f₀ : Lp X p₀ μ} {f₁ : Lp X p₁ μ}
    (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    ⇑(rieszThorin T₀ T₁ h hθ hp hq f) =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) := by
  rw [rieszThorin_apply]
  exact coeFn_rieszThorinFun T₀ T₁ h hθ hp hq hf

/-- The Riesz–Thorin operator agrees with `T₀` on `Lᵖ ∩ L^{p₀}`. -/
theorem coeFn_rieszThorin_of_ae_eq_fst {f : Lp X p μ} {f₀ : Lp X p₀ μ} (hf : ⇑f =ᵐ[μ] ⇑f₀) :
    ⇑(rieszThorin T₀ T₁ h hθ hp hq f) =ᵐ[ν] ⇑(T₀ f₀) := by
  have hf' : ⇑f =ᵐ[μ] ⇑f₀ + ⇑(0 : Lp X p₁ μ) := by
    filter_upwards [hf, Lp.coeFn_zero X p₁ μ] with x hx h0
    rw [Pi.add_apply, hx, h0, Pi.zero_apply, add_zero]
  filter_upwards [coeFn_rieszThorin_of_ae_eq_add T₀ T₁ h hθ hp hq hf',
    Lp.coeFn_zero Y q₁ ν] with x hx h0
  rw [hx, Pi.add_apply, map_zero, h0, Pi.zero_apply, add_zero]

/-- The Riesz–Thorin operator agrees with `T₁` on `Lᵖ ∩ L^{p₁}`. -/
theorem coeFn_rieszThorin_of_ae_eq_snd {f : Lp X p μ} {f₁ : Lp X p₁ μ} (hf : ⇑f =ᵐ[μ] ⇑f₁) :
    ⇑(rieszThorin T₀ T₁ h hθ hp hq f) =ᵐ[ν] ⇑(T₁ f₁) := by
  have hf' : ⇑f =ᵐ[μ] ⇑(0 : Lp X p₀ μ) + ⇑f₁ := by
    filter_upwards [hf, Lp.coeFn_zero X p₀ μ] with x hx h0
    rw [Pi.add_apply, hx, h0, Pi.zero_apply, zero_add]
  filter_upwards [coeFn_rieszThorin_of_ae_eq_add T₀ T₁ h hθ hp hq hf',
    Lp.coeFn_zero Y q₀ ν] with x hx h0
  rw [hx, Pi.add_apply, map_zero, h0, Pi.zero_apply, zero_add]

/-- **The Riesz–Thorin theorem.** If `‖T₀ f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T₁ f‖_{q₁} ≤ M₁ ‖f‖_{p₁}`,
then `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` on `Lᵖ`. -/
theorem norm_rieszThorin_apply_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖) (f : Lp X p μ) :
    ‖rieszThorin T₀ T₁ h hθ hp hq f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  rw [rieszThorin_apply]
  exact norm_rieszThorinFun_le T₀ T₁ h hθ hp hq hM₀ hM₁ h₀ h₁ f

/-- **The Riesz–Thorin theorem**, in terms of operator norms:
`‖T‖_{Lᵖ → L^q} ≤ ‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ`. -/
theorem opNorm_rieszThorin_le :
    ‖rieszThorin T₀ T₁ h hθ hp hq‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  opNorm_le_bound _ (by positivity)
    (norm_rieszThorin_apply_le T₀ T₁ h hθ hp hq (norm_nonneg T₀) (norm_nonneg T₁)
      T₀.le_opNorm T₁.le_opNorm)

/-- **Consistency of the Riesz–Thorin operators.** The operators obtained at two parameters `θ`
and `θ'` agree on `L^{p_θ} ∩ L^{p_θ'}`: both send a function to `T₀ f₀ + T₁ f₁` for any
decomposition `f₀ + f₁` of it. -/
theorem coeFn_rieszThorin_ae_eq_rieszThorin {p' q' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    {θ' : ℝ} (hθ' : θ' ∈ Set.Ioo (0 : ℝ) 1)
    (hp' : p'⁻¹ = ENNReal.ofReal (1 - θ') * p₀⁻¹ + ENNReal.ofReal θ' * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ') * q₀⁻¹ + ENNReal.ofReal θ' * q₁⁻¹)
    {f : Lp X p μ} {g : Lp X p' μ} (hfg : ⇑f =ᵐ[μ] ⇑g) :
    ⇑(rieszThorin T₀ T₁ h hθ hp hq f) =ᵐ[ν] ⇑(rieszThorin T₀ T₁ h hθ' hp' hq' g) := by
  obtain ⟨f₀, f₁, hf⟩ := exists_ae_eq_add hθ hp f
  exact (coeFn_rieszThorin_of_ae_eq_add T₀ T₁ h hθ hp hq hf).trans
    (coeFn_rieszThorin_of_ae_eq_add T₀ T₁ h hθ' hp' hq' (hfg.symm.trans hf)).symm

/-- **Uniqueness of the Riesz–Thorin operator.** A bounded operator `S : Lᵖ → L^q` that agrees with
`T₀` on `Lᵖ ∩ L^{p₀}` is the Riesz–Thorin operator. -/
theorem eq_rieszThorin_of_fst {S : Lp X p μ →L[ℂ] Lp Y q ν}
    (hS : ∀ (f : Lp X p μ) (f₀ : Lp X p₀ μ), ⇑f =ᵐ[μ] ⇑f₀ → ⇑(S f) =ᵐ[ν] ⇑(T₀ f₀)) :
    S = rieszThorin T₀ T₁ h hθ hp hq :=
  Lp.continuousLinearMap_ext_of_memLp (fun h ↦ ((eq_top_iff_of_inv_eq hθ hp).1 h).1) fun _ hf =>
    Lp.ext ((hS _ _ hf.coeFn_toLp.symm).trans
      (coeFn_rieszThorin_of_ae_eq_fst T₀ T₁ h hθ hp hq hf.coeFn_toLp.symm).symm)

/-- **Uniqueness of the Riesz–Thorin operator.** A bounded operator `S : Lᵖ → L^q` that agrees with
`T₁` on `Lᵖ ∩ L^{p₁}` is the Riesz–Thorin operator. -/
theorem eq_rieszThorin_of_snd {S : Lp X p μ →L[ℂ] Lp Y q ν}
    (hS : ∀ (f : Lp X p μ) (f₁ : Lp X p₁ μ), ⇑f =ᵐ[μ] ⇑f₁ → ⇑(S f) =ᵐ[ν] ⇑(T₁ f₁)) :
    S = rieszThorin T₀ T₁ h hθ hp hq :=
  Lp.continuousLinearMap_ext_of_memLp (fun h ↦ ((eq_top_iff_of_inv_eq hθ hp).1 h).2) fun _ hf =>
    Lp.ext ((hS _ _ hf.coeFn_toLp.symm).trans
      (coeFn_rieszThorin_of_ae_eq_snd T₀ T₁ h hθ hp hq hf.coeFn_toLp.symm).symm)

end ContinuousLinearMap
