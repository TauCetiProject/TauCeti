/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Unfolding discrete orbit sums

For a countable measure-preserving action, the action map sends the product of the measure on a
fundamental domain and counting measure to the original measure. This gives Weil's integration
formula on the measured orbit quotient, with the quotient measure induced by the fundamental
domain. In particular, one can unfold a theta sum on the idele class group as in Tate's thesis,
*Fourier analysis in number fields and Hecke's zeta-functions*, §4.

Let a countable group `G` act measurably on `α`, preserving a measure `μ`, and let `s` be a
fundamental domain for this action. For an integrable function `f` on `α`, the integral of `f` is
the integral over `s` of its orbit sum:

`∫ x, f x ∂μ = ∫ x in s, ∑' g, f (g • x) ∂μ`.

Read from right to left, this is the *unfolding trick*: the integral over the quotient `G \ α`,
computed on the fundamental domain `s`, of a periodized function `∑' g, f (g • x)` is the integral
of `f` over the whole space. Mathlib's `MeasureTheory.IsFundamentalDomain.integral_eq_tsum''`
writes the left side as the sum of the integrals of the translates over `s`; the orbit sum is
moved inside the integral using absolute summability, which is the integrability of `f`.

## Main results

* `MeasureTheory.IsFundamentalDomain.measurePreserving_smul_prod_count`: the action map sends the
  restricted measure times counting measure to the original measure.
* `MeasureTheory.IsFundamentalDomain.integrable_iff_integrable_tsum_norm`: a function is integrable
  exactly when the orbit sums of its norm are finite and integrable on a fundamental domain.
* `MeasureTheory.IsFundamentalDomain.integral_quotient_eq_of_ae_eq_tsum`: Weil's integration
  formula on the measured orbit quotient.
* `MeasureTheory.IsFundamentalDomain.summable_setIntegral_norm_smul`: the integrals over a
  fundamental domain of the translates of an integrable function are absolutely summable.
* `MeasureTheory.IsFundamentalDomain.integral_eq_setIntegral_tsum`: the integral of an integrable
  function is the integral over a fundamental domain of its orbit sum.
* `MeasureTheory.IsFundamentalDomain.setLIntegral_eNorm_sq_le_of_hasSum_smul`: the `L²` bound of the
  orbit sum of a function supported in a set `K`, when at most `N` group elements move any given
  point of the space into `K`.
* `MeasureTheory.IsFundamentalDomain.integrable_and_integral_eq_tsum_apply_setIntegral`: unfolding
  a function whose translates are linear images `T g (F x)` with summable operator norms.

## References

* The argument for `integral_eq_setIntegral_tsum` is that of Mathlib's
  `QuotientGroup.integral_eq_integral_automorphize`, for the quotient of a group by a subgroup,
  stated here for a fundamental domain of any measurable action.
* `integrable_and_integral_eq_tsum_apply_setIntegral` is adapted from
  `New.integrable_and_integral_eq_tsum_of_fundamentalDomain` in
  `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean). There the group is a countable additive
  subgroup acting by translation, enumerated by an equivalence; here it is any countable group
  acting measurably, with an additive version.
-/

public section

open MeasureTheory Measure
open scoped ENNReal Pointwise

namespace MeasureTheory.IsFundamentalDomain

section Prod

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace Γ] [MeasurableSpace X]
  [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableConstSMul Γ X]
  {μ : Measure X} [SMulInvariantMeasure Γ X μ] {D : Set X}

/-- The translates of a fundamental domain integrate with counting measure in the translating
variable and the restricted measure in the other variable. -/
@[to_additive measurePreserving_vadd_prod_count
  /-- The translates of an additive fundamental domain integrate with counting measure
  in the translating variable and the restricted measure in the other variable. -/]
theorem measurePreserving_smul_prod_count (hD : IsFundamentalDomain Γ D μ) :
    MeasurePreserving (fun p : X × Γ ↦ p.2 • p.1) ((μ.restrict D).prod count) μ := by
  have hm : Measurable (fun p : X × Γ ↦ p.2 • p.1) :=
    measurable_from_prod_countable_left measurable_const_smul
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  calc
    _ = ∫⁻ x in D, ∑' g : Γ, s.indicator (1 : X → ℝ≥0∞) (g • x) ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [← lintegral_count]
      have hx := measurable_prodMk_left (x := x) (hm hs)
      rw [← lintegral_indicator_one hx]
      exact lintegral_congr fun g ↦
        Set.indicator_comp_right (fun g : Γ ↦ g • x) (g := (1 : X → ℝ≥0∞)) (x := g)
    _ = μ s := by
      have hsm (g : Γ) : Measurable (fun x ↦ s.indicator (1 : X → ℝ≥0∞) (g • x)) :=
        (measurable_const.indicator hs).comp (measurable_const_smul g)
      rw [lintegral_tsum (fun g ↦ (hsm g).aemeasurable), ← hD.lintegral_eq_tsum'',
        lintegral_indicator_one hs]

/-- An orbit sum descended to a quotient with the fundamental-domain normalization is integrable
there and integrates to the integral of the original function. The descended function is only
required to agree with the orbit sum almost everywhere on the fundamental domain. -/
@[to_additive /-- An additive orbit sum descended to a quotient with the fundamental-domain
normalization is integrable there and integrates to the integral of the original function. -/]
theorem integral_quotient_eq_of_ae_eq_tsum [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Q : Type*} [MeasurableSpace Q] {ν : Measure Q} {π : X → Q}
    (hD : IsFundamentalDomain Γ D μ) (hπ : MeasurePreserving π (μ.restrict D) ν)
    {f : X → E} (hf : Integrable f μ) {F : Q → E} (hF : AEStronglyMeasurable F ν)
    (heq : F ∘ π =ᵐ[μ.restrict D] fun x ↦ ∑' g : Γ, f (g • x)) :
    Integrable F ν ∧ ∫ c, F c ∂ν = ∫ x, f x ∂μ := by
  obtain ⟨hi, hI⟩ := hD.measurePreserving_smul_prod_count.integral_tsum hf
  refine ⟨(hπ.integrable_comp hF).1 (hi.congr heq.symm), ?_⟩
  rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable (hπ.map_eq ▸ hF)]
  exact (integral_congr_ae heq).trans hI

end Prod

section SquareIntegrable

variable {G α E : Type*} [Group G] [MulAction G α] [MeasurableSpace α] [Countable G]
  [MeasurableConstSMul G α] [NormedAddCommGroup E] {s : Set α} {μ : Measure α}
  [SMulInvariantMeasure G α μ]

/-- **Orbit sums in `L²`.** Let at most `N` elements of the group move any given point into `K`, let
`p` vanish almost everywhere outside `K`, and let `q` be almost everywhere the orbit sum of `p`.
Then the squared `L²` norm of `q` over a fundamental domain is at most `N` times that of `p` over
the whole space. -/
@[to_additive /-- **Orbit sums in `L²`.** Let at most `N` elements of the group move any given point
into `K`, let `p` vanish almost everywhere outside `K`, and let `q` be almost everywhere the orbit
sum of `p`. Then the squared `L²` norm of `q` over a fundamental domain is at most `N` times that of
`p` over the whole space. -/]
theorem setLIntegral_eNorm_sq_le_of_hasSum_smul (hs : IsFundamentalDomain G s μ) {K : Set α} {N : ℕ}
    (hN : ∀ x : α, {g : G | g • x ∈ K}.encard ≤ N) {p q : α → E} (hpm : AEStronglyMeasurable p μ)
    (hpK : ∀ᵐ x ∂μ, x ∉ K → p x = 0) (hq : ∀ᵐ x ∂μ, HasSum (fun g : G ↦ p (g • x)) (q x)) :
    ∫⁻ x in s, ‖q x‖ₑ ^ 2 ∂μ ≤ N * ∫⁻ x, ‖p x‖ₑ ^ 2 ∂μ := by
  have hsmul (g : G) := (measurePreserving_smul g μ).quasiMeasurePreserving
  have hpt : ∀ᵐ x ∂μ, ‖q x‖ₑ ^ 2 ≤ N * ∑' g : G, ‖p (g • x)‖ₑ ^ 2 := by
    filter_upwards [ae_all_iff.2 fun g ↦ (hsmul g).ae hpK, hq] with x hx hqx
    exact hqx.eNorm_sq_le_of_encard_le hx (hN x)
  have hm (g : G) : AEMeasurable (fun x ↦ ‖p (g • x)‖ₑ ^ 2) (μ.restrict s) :=
    ((hpm.comp_quasiMeasurePreserving (hsmul g)).eNorm.pow_const 2).restrict
  calc ∫⁻ x in s, ‖q x‖ₑ ^ 2 ∂μ ≤ ∫⁻ x in s, N * ∑' g : G, ‖p (g • x)‖ₑ ^ 2 ∂μ :=
        lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = N * ∑' g : G, ∫⁻ x in s, ‖p (g • x)‖ₑ ^ 2 ∂μ := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N), lintegral_tsum hm]
    _ = N * ∫⁻ x, ‖p x‖ₑ ^ 2 ∂μ := by rw [hs.lintegral_eq_tsum'' fun x ↦ ‖p x‖ₑ ^ 2]

end SquareIntegrable

section Unfolding

variable {G α E : Type*} [Group G] [MulAction G α] [MeasurableSpace α] [Countable G]
  [MeasurableConstSMul G α] [NormedAddCommGroup E] {s : Set α} {μ : Measure α}
  [SMulInvariantMeasure G α μ]

/-- **Integrability read on a fundamental domain.** A strongly measurable function `f` is integrable
exactly when its orbit sums `∑' g, ‖f (g • x)‖` converge for almost every `x` in a fundamental
domain and are integrable there. -/
@[to_additive /-- **Integrability read on an additive fundamental domain.** A strongly measurable
function `f` is integrable exactly when its orbit sums `∑' g, ‖f (g +ᵥ x)‖` converge for almost
every `x` in a fundamental domain and are integrable there. -/]
theorem integrable_iff_integrable_tsum_norm (hs : IsFundamentalDomain G s μ) {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    Integrable f μ ↔ (∀ᵐ x ∂μ.restrict s, Summable fun g : G ↦ ‖f (g • x)‖) ∧
      Integrable (fun x ↦ ∑' g : G, ‖f (g • x)‖) (μ.restrict s) := by
  -- the statement does not depend on the discrete `σ`-algebra put on `G`
  let : MeasurableSpace G := ⊤
  have : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  have hπ := hs.measurePreserving_smul_prod_count
  rw [← hπ.integrable_comp hf, integrable_prod_iff (hf.comp_measurePreserving hπ)]
  simp only [Function.comp_apply, integrable_count_iff]
  refine and_congr_right fun h ↦ integrable_congr ?_
  filter_upwards [h] with x hx
  exact integral_count_eq_tsum (integrable_count_iff.2 hx.norm)

/-- For a fundamental domain `s` of a countable group `G`, the integrals over `s` of the
translates of an integrable function are absolutely summable. -/
@[to_additive /-- For a fundamental domain `s` of a countable additive group `G`, the integrals
over `s` of the translates of an integrable function are absolutely summable. -/]
theorem summable_setIntegral_norm_smul (hs : IsFundamentalDomain G s μ) {f : α → E}
    (hf : Integrable f μ) : Summable fun g : G ↦ ∫ x in s, ‖f (g • x)‖ ∂μ := by
  have hm (g : G) : AEStronglyMeasurable (fun x ↦ f (g • x)) (μ.restrict s) :=
    (hf.1.comp_quasiMeasurePreserving (measurePreserving_smul g μ).quasiMeasurePreserving).restrict
  simp_rw [fun g ↦ integral_norm_eq_lintegral_eNorm (hm g)]
  refine ENNReal.summable_toReal ?_
  rw [← hs.lintegral_eq_tsum'' fun x ↦ ‖f x‖ₑ]
  exact hf.2.ne

variable [NormedSpace ℝ E]

/-- **Unfolding.** For a fundamental domain `s` of a countable group `G` and an integrable
function `f`, the integral of `f` is the integral over `s` of the orbit sum
`x ↦ ∑' g, f (g • x)`. -/
@[to_additive /-- **Unfolding.** For a fundamental domain `s` of a countable additive group `G`
and an integrable function `f`, the integral of `f` is the integral over `s` of the orbit sum
`x ↦ ∑' g, f (g +ᵥ x)`. -/]
theorem integral_eq_setIntegral_tsum (hs : IsFundamentalDomain G s μ) {f : α → E}
    (hf : Integrable f μ) : ∫ x, f x ∂μ = ∫ x in s, ∑' g : G, f (g • x) ∂μ := by
  rw [hs.integral_eq_tsum'' f hf, integral_tsum (f := fun g x ↦ f (g • x)) fun g ↦
    (hf.1.comp_quasiMeasurePreserving (measurePreserving_smul g μ).quasiMeasurePreserving).restrict]
  rw [← hs.lintegral_eq_tsum'' fun x ↦ ‖f x‖ₑ]
  exact hf.2.ne

variable [CompleteSpace E] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Unfolding through linear maps.** Let `s` be a fundamental domain of a countable group `G`,
and let `T g : E →L[ℝ] Y` be continuous linear maps with summable norms. If
`P (g • x) = T g (F x)` for all `g` and almost every `x ∈ s`, where `F` is integrable on `s`, then
`P` is integrable and `∫ P = ∑' g, T g (∫_s F)`. -/
@[to_additive /-- **Unfolding through linear maps.** Let `s` be a fundamental domain of a
countable additive group `G`, and let `T g : E →L[ℝ] Y` be continuous linear maps with summable
norms. If `P (g +ᵥ x) = T g (F x)` for all `g` and almost every `x ∈ s`, where `F` is integrable
on `s`, then `P` is integrable and `∫ P = ∑' g, T g (∫_s F)`. -/]
theorem integrable_and_integral_eq_tsum_apply_setIntegral (hs : IsFundamentalDomain G s μ)
    {T : G → E →L[ℝ] Y} (hT : Summable fun g ↦ ‖T g‖) {F : α → E} (hF : IntegrableOn F s μ)
    {P : α → Y} (hPF : ∀ g, ∀ᵐ x ∂μ.restrict s, P (g • x) = T g (F x)) :
    Integrable P μ ∧ ∫ x, P x ∂μ = ∑' g, T g (∫ x in s, F x ∂μ) := by
  -- `g⁻¹ • ·` carries `μ` on `g • s` to `μ` on `s`
  have hmp (g : G) : MeasurePreserving (g⁻¹ • · : α → α) (μ.restrict ((g⁻¹ • ·) ⁻¹' s))
      (μ.restrict s) :=
    (measurePreserving_smul g⁻¹ μ).restrict_preimage_emb (measurableEmbedding_const_smul _) s
  -- On each translate `g • s`, `P` is a.e. `T g ∘ F` moved back by `g⁻¹`.
  have hP : AEStronglyMeasurable P μ := by
    rw [← hs.sum_restrict_of_ac (Measure.AbsolutelyContinuous.refl μ)]
    refine aestronglyMeasurable_sum_measure_iff.2 fun g ↦ ?_
    rw [← Set.preimage_smul_inv]
    refine (((T g).continuous.comp_aestronglyMeasurable hF.1).comp_measurePreserving
      (hmp g)).congr ?_
    filter_upwards [(hmp g).quasiMeasurePreserving.ae (hPF g)] with y hy
    rw [smul_inv_smul] at hy
    exact hy.symm
  have h_int : Integrable P μ := by
    refine ⟨hP, ?_⟩
    calc ∫⁻ x, ‖P x‖ₑ ∂μ = ∑' g, ∫⁻ x in s, ‖T g (F x)‖ₑ ∂μ := by
          rw [hs.lintegral_eq_tsum'']
          exact tsum_congr fun g ↦ lintegral_congr_ae ((hPF g).mono fun x hx ↦ by simp only [hx])
      _ ≤ ∑' g, ∫⁻ x in s, ‖T g‖ₑ * ‖F x‖ₑ ∂μ := by
          gcongr with g x
          exact (T g).le_opENorm _
      _ < ⊤ := by
          simpa [lintegral_const_mul', ENNReal.tsum_mul_right] using
            ENNReal.mul_lt_top hT.tsum_ofReal_lt_top hF.2
  refine ⟨h_int, ?_⟩
  rw [hs.integral_eq_tsum'' P h_int]
  exact tsum_congr fun g ↦ (integral_congr_ae (hPF g)).trans ((T g).integral_comp_comm hF)

end Unfolding

end MeasureTheory.IsFundamentalDomain
