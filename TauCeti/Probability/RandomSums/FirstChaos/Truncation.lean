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

/-!
# Truncations of coefficient sums

Let `a` be a family of scalar coordinates in `Lᵖ(μ)` with biorthogonal tests `b`. For a finite set
`t` of indices, the truncation `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (b i) f` is a continuous linear map from
`Lᵖ(μ; E)` into the closed span `firstChaos a E` of the coefficient sums,
`TauCeti.BiorthogonalAt.truncation`. It keeps the terms `a i ⊗ x` with `i ∈ t` and deletes the
others.

If arbitrarily large truncations are bounded by one constant on the closed span, then they
approximate each of its elements (`TauCeti.BiorthogonalAt.eventually_dist_truncation_lt`). The
truncations of two functions that agree almost everywhere in the ambient space of a compatible
couple `(X₀, X₁)` have coefficients in `X₀ ∩ X₁`. Hence, if arbitrarily large truncations are
bounded on both spans, the finite sums `∑ i, a i ⊗ w i` with `w i ∈ X₀ ∩ X₁` are dense in the
intersection of the two spans (`TauCeti.CompatibleCouple.dense_iSup_range_chaosTermInter`).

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

/-- The `Lᵖ` classes of a family of coordinates with biorthogonal tests. -/
abbrev coord (h : BiorthogonalAt a b p μ) (i : ι) : Lp 𝕜 p μ :=
  (h.memLp_left i).toLp (a i)

private theorem holderConjugate_conjExponent : p.conjExponent.HolderConjugate p :=
  (inferInstance : p.HolderConjugate p.conjExponent).symm

omit [Fact (1 ≤ p)] in
/-- The classes of one family of coordinates at two exponents agree almost everywhere. -/
theorem coord_ae_eq_coord {b' : ι → Ω → 𝕜} {q : ℝ≥0∞} (h : BiorthogonalAt a b p μ)
    (h' : BiorthogonalAt a b' q μ) (i : ι) : h.coord i =ᵐ[μ] h'.coord i :=
  (h.memLp_left i).coeFn_toLp.trans (h'.memLp_left i).coeFn_toLp.symm

variable (h : BiorthogonalAt a b p μ) (t : Finset ι)

omit [NormedSpace ℝ E] [CompleteSpace E] in
include h in
/-- The product of a function in `Lᵖ` with a conjugated test is integrable. -/
theorem integrable_conj_smul (i : ι) {f : Ω → E} (hf : MemLp f p μ) :
    Integrable (fun ω ↦ conj (b i ω) • f ω) μ :=
  have := holderConjugate_conjExponent (p := p)
  memLp_one_iff_integrable.1 ((h.memLp_right i).star.smul hf)

variable (E) in
/-- The truncation `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (b i) f` of `Lᵖ(μ; E)` to a finite set `t` of
coordinates, with values in the closed span of the coefficient sums. It is the finite biorthogonal
projection of the coordinates in `t`. -/
def truncation : Lp E p μ →L[𝕜] firstChaos h.coord E :=
  haveI := holderConjugate_conjExponent (p := p)
  (finiteBiorthogonalProjection (fun i : t ↦ h.coord i)
    (fun i : t ↦ (h.memLp_right i).toLp (b i))).codRestrict _ fun f ↦ by
      rw [finiteBiorthogonalProjection_apply]
      exact Submodule.sum_mem _ fun i _ ↦ compLp_toSpanSingleton_mem_firstChaos h.coord i _

/-- The truncation is the sum of the terms `a i ⊗ ∫ conj (b i) f` for `i ∈ t`. -/
theorem truncation_apply (f : Lp E p μ) :
    h.truncation E t f = ∑ i ∈ t, chaosTerm h.coord i (∫ ω, conj (b i ω) • f ω ∂μ) := by
  have := holderConjugate_conjExponent (p := p)
  ext1
  rw [truncation, coe_codRestrict_apply, finiteBiorthogonalProjection_apply,
    ← Finset.sum_coe_sort t, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_chaosTerm]
  congr 2
  exact integral_congr_ae ((h.memLp_right i).coeFn_toLp.mono fun ω hω ↦ by simp only [hω])

omit [Fact (1 ≤ p)] in
/-- The coefficient of `a j ⊗ x` at `i` is `x` for `i = j` and zero otherwise. -/
theorem integral_conj_smul_toSpanSingleton_compLp [DecidableEq ι] (i j : ι) (x : E) :
    ∫ ω, conj (b i ω) • ((toSpanSingleton 𝕜 x).compLp (h.coord j)) ω ∂μ =
      if j = i then x else 0 := by
  calc
    _ = (∫ ω, a j ω * conj (b i ω) ∂μ) • x := by
      rw [← integral_smul_const]
      refine integral_congr_ae ?_
      filter_upwards [(toSpanSingleton 𝕜 x).coeFn_compLp (h.coord j),
        (h.memLp_left j).coeFn_toLp] with ω h₁ h₂
      rw [h₁, h₂, toSpanSingleton_apply, smul_smul, mul_comm]
    _ = _ := by rw [h.integral_mul_conj]; split_ifs <;> simp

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
    filter_upwards [eventually_ge_atTop {i}] with t ht
    rw [firstChaos.synthesis_single, coe_chaosTerm, h.truncation_toSpanSingleton_compLp,
      ite_eq_left (Finset.singleton_subset_iff.1 ht)]

/-- **Approximation by truncations.** For an element `f` of the closed span and `ε > 0`, every
sufficiently large truncation that is bounded by `M` on the closed span moves `f` by less than
`ε`. -/
theorem eventually_dist_truncation_lt (f : firstChaos h.coord E) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, (∀ g : firstChaos h.coord E, ‖h.truncation E t (g : Lp E p μ)‖ ≤ M * ‖g‖) →
      dist (h.truncation E t (f : Lp E p μ)) f < ε := by
  have hδ : 0 < ε / (|M| + 1) := by positivity
  obtain ⟨c, hc⟩ := (firstChaos.denseRange_synthesis h.coord).exists_dist_lt f hδ
  filter_upwards [h.eventually_truncation_synthesis_eq c] with t ht hM
  set g := firstChaos.synthesis h.coord c
  have hsub : h.truncation E t (f : Lp E p μ) - f =
      h.truncation E t ((f - g : firstChaos h.coord E) : Lp E p μ) - (f - g) := by
    rw [Submodule.coe_sub, map_sub, ht]
    abel
  rw [dist_eq_norm, hsub]
  calc
    _ ≤ M * ‖f - g‖ + ‖f - g‖ := (norm_sub_le _ _).trans (by gcongr; exact hM _)
    _ ≤ (|M| + 1) * ‖f - g‖ := by rw [add_one_mul]; gcongr; exact le_abs_self M
    _ < (|M| + 1) * (ε / (|M| + 1)) := by rw [← dist_eq_norm]; gcongr
    _ = ε := by field_simp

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
        (∑ i ∈ t, C.chaosTermInter (h₀.coord_ae_eq_coord h₁) i (w i)).val.1 ∧
      h₁.truncation X₁ t g =
        (∑ i ∈ t, C.chaosTermInter (h₀.coord_ae_eq_coord h₁) i (w i)).val.2 := by
  refine ⟨fun i ↦ ⟨(∫ ω, conj (b i ω) • f ω ∂μ, ∫ ω, conj (b i ω) • g ω ∂μ),
    C.mem_inter_iff.2 (embed₀_integral_eq_embed₁_integral (𝕜 := 𝕜)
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
    Dense ((⨆ i, (C.chaosTermInter (h₀.coord_ae_eq_coord h₁) i).range :
      Submodule 𝕜 (C.firstChaosCouple h₀.coord h₁.coord).inter) :
        Set (C.firstChaosCouple h₀.coord h₁.coord).inter) := by
  refine fun x ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨w, hw⟩ := C.exists_truncation_eq_sum_chaosTermInter h₀ h₁
    (C.mem_firstChaosCouple_inter_iff.1 x.property)
  obtain ⟨t, ⟨ht₀, ht₁⟩, hf, hg⟩ := (hM.and_eventually
    ((h₀.eventually_dist_truncation_lt x.val.1 M₀ hε).and
      (h₁.eventually_dist_truncation_lt x.val.2 M₁ hε))).exists
  refine ⟨∑ i ∈ t, C.chaosTermInter (h₀.coord_ae_eq_coord h₁) i (w i),
    Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨w i, rfl⟩, ?_⟩
  rw [dist_comm, Subtype.dist_eq, Prod.dist_eq, max_lt_iff]
  constructor
  · simpa only [(hw t).1] using hf ht₀
  · simpa only [(hw t).2] using hg ht₁

/-- Sufficiently large truncations fix both components of a given finite sum of elementary tensors
in the intersection of the two spans. -/
theorem eventually_truncation_eq_of_mem_iSup_range
    {x : (C.firstChaosCouple h₀.coord h₁.coord).inter}
    (hx : x ∈ ⨆ i, (C.chaosTermInter (h₀.coord_ae_eq_coord h₁) i).range) :
    ∀ᶠ t in atTop, h₀.truncation X₀ t (x.val.1 : Lp X₀ p₀ μ) = x.val.1 ∧
      h₁.truncation X₁ t (x.val.2 : Lp X₁ p₁ μ) = x.val.2 := by
  classical
  induction hx using Submodule.iSup_induction' with
  | mem i x hx =>
    obtain ⟨w, rfl⟩ := hx
    filter_upwards [eventually_ge_atTop {i}] with t ht
    have hi := Finset.singleton_subset_iff.1 ht
    simp [hi]
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with t hx hy
    simp [hx, hy]

end CompatibleCouple

end TauCeti
