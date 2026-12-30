/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Integral
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Projection
public import TauCeti.Probability.RandomSums.FirstChaos.Couple
import Mathlib.Order.Filter.AtTopBot.Finset
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Dual

/-!
# Truncations of coefficient sums

Let `a` be a family of scalar coordinates in `Lᵖ(μ)` with biorthogonal tests `b`. For a finite set
`t` of indices, the truncation `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (b i) f` is a continuous linear map from
`Lᵖ(μ; E)` into the closed span `firstChaos a E` of the coefficient sums,
`TauCeti.BiorthogonalAt.truncation`. As an operator on `Lᵖ(μ; E)` it is the finite biorthogonal
projection of the coordinates in `t` (`TauCeti.BiorthogonalAt.subtypeL_comp_truncation`), and it has
the same norm (`TauCeti.BiorthogonalAt.norm_truncation`). It keeps the terms `a i ⊗ x` with `i ∈ t`
and deletes the others.

If arbitrarily large truncations are bounded by one constant on the closed span, then they
approximate each of its elements (`TauCeti.BiorthogonalAt.eventually_dist_truncation_lt`). The
truncations of two functions that agree almost everywhere in the ambient space of a compatible
couple `(X₀, X₁)` have coefficients in `X₀ ∩ X₁`. Hence, if arbitrarily large truncations are
uniformly bounded on both spans, the finite sums `∑ i, a i ⊗ w i` with `w i ∈ X₀ ∩ X₁` are dense
in the intersection of the two spans (`TauCeti.CompatibleCouple.dense_iSup_range_chaosTermInter`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and 7.4.15–7.4.17, pp. 29–33 and 118–121.
-/

public section

noncomputable section

open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal ComplexConjugate

namespace TauCeti

section Truncation

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜}

namespace BiorthogonalAt

variable (h : BiorthogonalAt a b p μ) (t : Finset ι)

variable (E) in
/-- The truncation `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (b i) f` of `Lᵖ(μ; E)` to a finite set `t` of
coordinates, with values in the closed span of the coefficient sums. It is the finite biorthogonal
projection of the coordinates in `t`. -/
def truncation : Lp E p μ →L[𝕜] firstChaos h.coord E :=
  (finiteCoordinateOperator (fun i : t ↦ h.coord i)
    (fun i : t ↦ (h.memLp_right i).toLp (b i))).codRestrict _ fun f ↦ by
      rw [finiteCoordinateOperator_apply]
      exact Submodule.sum_mem _ fun i _ ↦ compLp_toSpanSingleton_mem_firstChaos h.coord i _

/-- As an operator on `Lᵖ(μ; E)`, the truncation to `t` is the finite biorthogonal projection of the
coordinates in `t`. Hence bounds for such projections, as
`TauCeti.norm_finiteCoordinateOperator_le`, apply to truncations. -/
@[simp]
theorem subtypeL_comp_truncation :
    (firstChaos h.coord E).subtypeL.comp (h.truncation E t) =
      finiteCoordinateOperator (fun i : t ↦ h.coord i)
        (fun i : t ↦ (h.memLp_right i).toLp (b i)) := by
  ext1 f
  rw [comp_apply, Submodule.subtypeL_apply, truncation, coe_codRestrict_apply]

/-- The truncation to `t` has the norm of the finite biorthogonal projection of the coordinates in
`t`. -/
theorem norm_truncation :
    ‖h.truncation E t‖ = ‖(finiteCoordinateOperator (fun i : t ↦ h.coord i)
      (fun i : t ↦ (h.memLp_right i).toLp (b i)) : Lp E p μ →L[𝕜] Lp E p μ)‖ := by
  rw [← h.subtypeL_comp_truncation t]
  exact ((firstChaos h.coord E).subtypeₗᵢ.norm_toContinuousLinearMap_comp).symm

/-- An estimate between coefficient sums extends to the whole Bochner space through the projection
onto the coordinates. -/
theorem enorm_finiteCoordinateOperator_le_enorm_truncation_mul {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {γ : ι → Ω' → 𝕜} {t : Finset ι} (hγ : ∀ i : t, MemLp (γ i) r ν) {M : ℝ≥0∞}
    (hM : ∀ x : ι → E, eLpNorm (fun ω ↦ ∑ i ∈ t, γ i ω • x i) r ν ≤
      M * eLpNorm (fun ω ↦ ∑ i ∈ t, a i ω • x i) p μ) :
    ‖(finiteCoordinateOperator (fun i : t ↦ (hγ i).toLp (γ i))
        (fun i : t ↦ (h.memLp_right i).toLp (b i)) : Lp E p μ →L[𝕜] Lp E r ν)‖ₑ ≤
      ‖h.truncation E t‖ₑ * M := by
  rw [mul_comm, ← ofReal_norm (h.truncation E t), h.norm_truncation, ofReal_norm]
  refine enorm_finiteCoordinateOperator_le_mul_of_forall_sum_le fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Subtype.val_injective.surjective_comp_right x
  simp only [BiorthogonalAt.coord_def, Function.comp_apply]
  rw [enorm_sum_toSpanSingleton_compLp_toLp hγ x,
    enorm_sum_toSpanSingleton_compLp_toLp (fun i : t ↦ h.memLp_left i) x]
  exact hM x

/-- The truncation is the sum of the terms `a i ⊗ ∫ conj (b i) f` for `i ∈ t`. -/
theorem truncation_apply (f : Lp E p μ) :
    h.truncation E t f = ∑ i ∈ t, chaosTerm h.coord i (∫ ω, conj (b i ω) • f ω ∂μ) := by
  ext1
  rw [truncation, coe_codRestrict_apply, finiteCoordinateOperator_apply,
    ← Finset.sum_coe_sort t, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_chaosTerm]
  congr 2
  exact integral_congr_ae ((h.memLp_right i).coeFn_toLp.mono fun ω hω ↦ by simp only [hω])

/-- The truncation as an element of `Lᵖ(μ; E)`. -/
theorem coe_truncation_apply (f : Lp E p μ) :
    (h.truncation E t f : Lp E p μ) =
      ∑ i ∈ t, (toSpanSingleton 𝕜 (∫ ω, conj (b i ω) • f ω ∂μ)).compLp (h.coord i) := by
  rw [truncation_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ coe_chaosTerm h.coord i _

/-- A truncation keeps the terms with index in `t` and deletes the others. -/
@[simp]
theorem truncation_toSpanSingleton_compLp [DecidableEq ι] (j : ι) (x : E) :
    h.truncation E t ((toSpanSingleton 𝕜 x).compLp (h.coord j)) =
      if j ∈ t then chaosTerm h.coord j x else 0 := by
  rw [truncation_apply]
  simp only [h.integral_conj_smul_toSpanSingleton_compLp]
  rw [← Finset.sum_ite_eq t j fun i ↦ chaosTerm h.coord i x]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Sufficiently large truncations fix a given finite coefficient sum. -/
theorem eventually_truncation_synthesis_eq (c : ι →₀ E) :
    ∀ᶠ t in atTop, h.truncation E t (firstChaos.synthesis h.coord c : Lp E p μ) =
      firstChaos.synthesis h.coord c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    filter_upwards [hc, hd] with t h₁ h₂
    rw [map_add, Submodule.coe_add, map_add, h₁, h₂]
  | single i x =>
    filter_upwards [eventually_finset_mem_atTop i] with t hi
    rw [firstChaos.synthesis_single, coe_chaosTerm, h.truncation_toSpanSingleton_compLp,
      ite_eq_left hi]

/-- **Approximation by truncations.** For an element `f` of the closed span and `ε > 0`, every
sufficiently large truncation that is bounded by `M` on the closed span moves `f` by less than
`ε`. -/
theorem eventually_dist_truncation_lt (f : firstChaos h.coord E) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, (∀ g : firstChaos h.coord E, ‖h.truncation E t (g : Lp E p μ)‖ ≤ M * ‖g‖) →
      dist (h.truncation E t (f : Lp E p μ)) f < ε := by
  have hlim := tendsto_apply_of_dense (firstChaos.denseRange_synthesis h.coord)
    (l := atTop ⊓ 𝓟 {t | ∀ g : firstChaos h.coord E, ‖h.truncation E t (g : Lp E p μ)‖ ≤ M * ‖g‖})
    (f := fun t ↦ (h.truncation E t).comp (firstChaos h.coord E).subtypeL)
    (g := .id 𝕜 (firstChaos h.coord E)) (C := |M|) ?_ ?_ f
  · exact eventually_inf_principal.1 (Metric.tendsto_nhds.1 hlim ε hε)
  · exact eventually_inf_principal.2 (.of_forall fun t ht ↦ opNorm_le_bound _ (abs_nonneg M)
      fun g ↦ (ht g).trans (by gcongr; exact le_abs_self M))
  · rintro _ ⟨c, rfl⟩
    exact tendsto_nhds_of_eventually_eq
      ((h.eventually_truncation_synthesis_eq c).filter_mono inf_le_left)

end BiorthogonalAt

end Truncation

namespace CompatibleCouple

variable {Ω ι 𝕜 X₀ X₁ V : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {μ : Measure Ω} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)]
  [Fact (1 ≤ p₁)] {a b : ι → Ω → 𝕜}
  (h₀ : BiorthogonalAt a b p₀ μ) (h₁ : BiorthogonalAt a b p₁ μ)

/-- If `f` and `g` agree almost everywhere in the ambient space of `(X₀, X₁)`, then their
coefficients lie in `X₀ ∩ X₁`, and their truncations are the two components of one finite sum of
elementary tensors in the intersection of the two spans. -/
theorem exists_truncation_eq_sum_chaosTermInter {f : Lp X₀ p₀ μ} {g : Lp X₁ p₁ μ}
    (hfg : ∀ᵐ ω ∂μ, C.embed₀ (f ω) = C.embed₁ (g ω)) :
    ∃ w : ι → C.inter, ∀ t : Finset ι,
      h₀.truncation X₀ t f =
        (∑ i ∈ t, C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i) (w i)).val.1 ∧
      h₁.truncation X₁ t g =
        (∑ i ∈ t, C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i) (w i)).val.2 := by
  refine ⟨fun i ↦ ⟨(∫ ω, conj (b i ω) • f ω ∂μ, ∫ ω, conj (b i ω) • g ω ∂μ),
    C.mem_inter_iff.2 (C.embed₀_integral_eq_embed₁_integral
      (h₀.integrable_conj_smul i (Lp.memLp f)) (h₁.integrable_conj_smul i (Lp.memLp g)) ?_)⟩,
    fun t ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [hfg] with ω hω
    rw [map_smul, map_smul, hω]
  · simp [h₀.truncation_apply, Prod.fst_sum]
  · simp [h₁.truncation_apply, Prod.snd_sum]

/-- The truncations of two functions that agree almost everywhere in the ambient space of
`(X₀, X₁)` represent the same element of the sum of the two spans. -/
theorem fstToSum_truncation_eq_sndToSum_truncation (t : Finset ι) {f : Lp X₀ p₀ μ}
    {g : Lp X₁ p₁ μ} (hfg : ∀ᵐ ω ∂μ, C.embed₀ (f ω) = C.embed₁ (g ω)) :
    (C.firstChaosCouple h₀.coord h₁.coord).fstToSum (h₀.truncation X₀ t f) =
      (C.firstChaosCouple h₀.coord h₁.coord).sndToSum (h₁.truncation X₁ t g) := by
  obtain ⟨w, hw⟩ := C.exists_truncation_eq_sum_chaosTermInter h₀ h₁ hfg
  rw [(hw t).1, (hw t).2, ← interFst_apply, ← interSnd_apply, fstToSum_interFst]

/-- **Density of finite sums in the intersection.** Suppose that arbitrarily large truncations are
bounded by `M₀` on the closed span in `L^{p₀}(μ; X₀)` and by `M₁` on the closed span in
`L^{p₁}(μ; X₁)`. Then the finite sums `∑ i, a i ⊗ w i` with `w i ∈ X₀ ∩ X₁` are dense in the
intersection of the two spans. -/
theorem dense_iSup_range_chaosTermInter {M₀ M₁ : ℝ}
    (hM : ∃ᶠ t in atTop,
      (∀ f : firstChaos h₀.coord X₀, ‖h₀.truncation X₀ t (f : Lp X₀ p₀ μ)‖ ≤ M₀ * ‖f‖) ∧
      ∀ g : firstChaos h₁.coord X₁, ‖h₁.truncation X₁ t (g : Lp X₁ p₁ μ)‖ ≤ M₁ * ‖g‖) :
    Dense ((⨆ i, (C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i)).range :
      Submodule 𝕜 (C.firstChaosCouple h₀.coord h₁.coord).inter) :
        Set (C.firstChaosCouple h₀.coord h₁.coord).inter) := by
  refine fun x ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨w, hw⟩ := C.exists_truncation_eq_sum_chaosTermInter h₀ h₁
    (C.mem_firstChaosCouple_inter_iff.1 x.property)
  obtain ⟨t, ⟨ht₀, ht₁⟩, hf, hg⟩ := (hM.and_eventually
    ((h₀.eventually_dist_truncation_lt x.val.1 M₀ hε).and
      (h₁.eventually_dist_truncation_lt x.val.2 M₁ hε))).exists
  refine ⟨∑ i ∈ t, C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i) (w i),
    Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨w i, rfl⟩, ?_⟩
  rw [dist_comm, Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
  constructor
  · simpa only [(hw t).1] using hf ht₀
  · simpa only [(hw t).2] using hg ht₁

/-- Sufficiently large truncations fix both components of a given finite sum of elementary tensors
in the intersection of the two spans. The two endpoints may use different tests. -/
theorem eventually_truncation_eq_of_mem_iSup_range {b₀ b₁ : ι → Ω → 𝕜}
    (h₀ : BiorthogonalAt a b₀ p₀ μ) (h₁ : BiorthogonalAt a b₁ p₁ μ)
    {x : (C.firstChaosCouple h₀.coord h₁.coord).inter}
    (hx : x ∈ ⨆ i, (C.chaosTermInter i (h₀.coord_ae_eq_coord h₁ i)).range) :
    ∀ᶠ t in atTop, h₀.truncation X₀ t (x.val.1 : Lp X₀ p₀ μ) = x.val.1 ∧
      h₁.truncation X₁ t (x.val.2 : Lp X₁ p₁ μ) = x.val.2 := by
  classical
  induction hx using Submodule.iSup_induction' with
  | mem i x hx =>
    obtain ⟨w, rfl⟩ := hx
    filter_upwards [eventually_finset_mem_atTop i] with t hi
    simp [hi]
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with t hx hy
    simp [hx, hy]

end CompatibleCouple

end TauCeti
