/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.DiscreteDecomposition
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.MeasureTheory.Integral.Bochner.Orbit
import TauCeti.MeasureTheory.Integral.PeakFunction
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Discreteness of the cuspidal spectrum

Let `𝒢` be a second countable locally compact Hausdorff group, `Γ` a closed subgroup, and `ν` a
nonzero finite right invariant measure on `Γ \ 𝒢`. The theorem of Gelfand and Piatetski-Shapiro
says that the cuspidal subspace of `L²(Γ \ 𝒢, ν)` is a Hilbert direct sum of closed irreducible
subrepresentations, each isomorphism class occurring with finite multiplicity, as soon as the right
convolution operators `R(f) u = ∫ g, f g • R(g) u ∂μ` take cuspidal classes to bounded functions,
with `|R(f) u| ≤ C ‖u‖₂`. This file proves the deduction of the decomposition from such bounds, and
that they hold unconditionally when `Γ \ 𝒢` is compact.

The argument has three steps.

* For every compact `Ω ⊆ Γ \ 𝒢` and *every* `u ∈ L²(Γ \ 𝒢)` the values of `R(f) u` on `Ω` are at
  most `C ‖u‖₂`: they are integrals of `f` against `u` over compact subsets of `𝒢`. So the bound for
  cuspidal classes is only at issue outside a compact set, which may depend on `f`. It is there
  that cuspidality enters, through the geometry of `Γ \ 𝒢` near infinity.
* If `ν` is finite, an operator from an inner product space to `L²(ν)` whose values are bounded
  functions, with `|T u| ≤ C ‖u‖`, is Hilbert–Schmidt, and so compact.
* A unitary representation with enough compact operators `R(f)` decomposes discretely with finite
  multiplicities (`ContRepresentation.IsUnitary.isDiscretelyDecomposable`).

The first two steps do not refer to cuspidality, and are stated for `L²(Γ \ 𝒢)` and
its subspaces.

## Main results

* `Subgroup.exists_ae_norm_integral_smul_lpRightTranslation_le`: `R(f) u` is bounded by a multiple
  of `‖u‖₂` on compact subsets of `Γ \ 𝒢`.
* `Subgroup.isCompactOperator_integral_smul_lpRightTranslation_of_ae_norm_le`: `R(f)` is compact on
  a subspace of `L²(Γ \ 𝒢)` on which such a bound holds outside a compact set.
* `Subgroup.isDiscretelyDecomposable_cuspidalLpRightTranslation_of_ae_norm_le`,
  `Subgroup.finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation_of_ae_norm_le`: the
  cuspidal subspace decomposes discretely, with finite multiplicities, if such bounds hold on it for
  functions `f` of arbitrarily small support.
* `Subgroup.isDiscretelyDecomposable_cuspidalLpRightTranslation`,
  `Subgroup.finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation`: this is so if
  `Γ \ 𝒢` is compact.

## References

* I. M. Gelfand, M. I. Graev and I. I. Piatetski-Shapiro, *Representation Theory and Automorphic
  Functions*, Chapters 1 and 3.
* R. Godement, *The spectral decomposition of cusp-forms*, Proc. Sympos. Pure Math. 9 (1966),
  225–234.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.6.
-/

public section

open MeasureTheory Measure MulAction MulOpposite Set TauCeti
open scoped ENNReal NNReal Pointwise Topology ContRepresentation

namespace Subgroup

variable {𝒢 : Type*} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [LocallyCompactSpace 𝒢]
  [SecondCountableTopology 𝒢] [T2Space 𝒢] [MeasurableSpace 𝒢] [BorelSpace 𝒢]
  {Γ : Subgroup 𝒢} [IsClosed (Γ : Set 𝒢)]
  {ν : Measure (orbitRel.Quotient Γ 𝒢)} [IsFiniteMeasureOnCompacts ν]
  [SMulInvariantMeasure 𝒢ᵐᵒᵖ (orbitRel.Quotient Γ 𝒢) ν]
  (μ : Measure 𝒢) [μ.IsHaarMeasure] {f : 𝒢 → ℂ}

variable (ν) in
/-- The `L²` norm over a compact subset `S` of `𝒢` of the orbit function `g ↦ u (x g)` is bounded by
a multiple of the norm of `u`, uniformly for `x` in the image of a compact subset `L` of `𝒢`. -/
private theorem exists_eLpNorm_smul_mk_le [NeZero ν] {L S : Set 𝒢} (hL : IsCompact L)
    (hS : IsCompact S) :
    ∃ c : ℝ≥0, ∀ u : Lp ℂ 2 ν, ∀ y ∈ L,
      eLpNorm (fun g ↦ u (op g • Quotient.mk (orbitRel Γ 𝒢) y)) 2 (μ.restrict S) ≤ c * ‖u‖ₑ := by
  have : SecondCountableTopology (orbitRel.Quotient Γ 𝒢) :=
    ContinuousConstSMul.secondCountableTopology
  obtain ⟨c, hc⟩ := Γ.exists_setLIntegral_comp_mk_le μ ν (hL.mul hS)
  refine ⟨NNReal.sqrt c, fun u y hy ↦ (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_⟩
  have hu := (Lp.stronglyMeasurable u).eNorm.pow_const 2
  have hum : Measurable fun g : 𝒢 ↦ op g • Quotient.mk (orbitRel Γ 𝒢) y :=
    Continuous.measurable (by fun_prop)
  rw [eLpNorm_two_sq_eq_lintegral (f := fun g ↦ u (op g • Quotient.mk (orbitRel Γ 𝒢) y))
    ((Lp.stronglyMeasurable u).comp_measurable hum).aestronglyMeasurable, mul_pow,
    ← ENNReal.coe_pow, NNReal.sq_sqrt, Lp.eNorm_def,
    eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable u)]
  calc ∫⁻ g in S, ‖u (op g • Quotient.mk (orbitRel Γ 𝒢) y)‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ g in (y * ·) ⁻¹' (L * S), ‖u (Quotient.mk (orbitRel Γ 𝒢) (y * g))‖ₑ ^ 2 ∂μ :=
        lintegral_mono_set fun g hg ↦ mul_mem_mul hy hg
    _ = ∫⁻ g in L * S, ‖u (Quotient.mk (orbitRel Γ 𝒢) g)‖ₑ ^ 2 ∂μ :=
        (measurePreserving_mul_left μ y).setLIntegral_comp_preimage
          (hL.mul hS).measurableSet (hu.comp measurable_quotient_mk'')
    _ ≤ _ := (hc hu).trans (by gcongr; exact Measure.restrict_le_self)

variable (ν) in
/-- **Right convolution operators are locally bounded.** Let `f` be continuous of compact support on
`𝒢`, and `Ω` a compact subset of `Γ \ 𝒢`. The values on `Ω` of
`R(f) u = ∫ g, f g • R(g) u ∂μ` are bounded by a multiple of the `L²` norm of `u`. -/
theorem exists_ae_norm_integral_smul_lpRightTranslation_le (hf : Continuous f)
    (hc : HasCompactSupport f) {Ω : Set (orbitRel.Quotient Γ 𝒢)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ≥0, ∀ u : Lp ℂ 2 ν, ∀ᵐ x ∂ν, x ∈ Ω →
      ‖(∫ g, f g • lpRightTranslation 𝒢 ℂ ℂ 2 ν g u ∂μ : Lp ℂ 2 ν) x‖ ≤ C * ‖u‖ := by
  obtain rfl | _ := eq_zero_or_neZero ν
  · exact ⟨0, fun _ ↦ by simp⟩
  have : SecondCountableTopology (orbitRel.Quotient Γ 𝒢) :=
    ContinuousConstSMul.secondCountableTopology
  have : LocallyCompactSpace (orbitRel.Quotient Γ 𝒢) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  have hq := isOpenQuotientMap_quotientMk (Γ := Γ) (T := 𝒢)
  obtain ⟨L, hL, hΩL⟩ := hq.isOpenMap.exists_isCompact_subset_image hΩ
    (hq.surjective.range_eq ▸ subset_univ Ω)
  obtain ⟨c, hc'⟩ := exists_eLpNorm_smul_mk_le ν μ hL hc
  have hf2 : eLpNorm f 2 (μ.restrict (tsupport f)) ≠ ∞ :=
    ((hf.memLp_of_hasCompactSupport hc).restrict _).eLpNorm_ne_top
  refine ⟨(eLpNorm f 2 (μ.restrict (tsupport f))).toNNReal * c, fun u ↦ ?_⟩
  filter_upwards [coeFn_integral_smul_lpRightTranslation (μ := μ) ENNReal.ofNat_ne_top hf hc u]
    with x hx hxΩ
  obtain ⟨y, hy, rfl⟩ := hΩL hxΩ
  rw [hx, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f) fun g hg ↦ by
    rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]]
  have h := (enorm_integral_smul_le (μ := μ.restrict (tsupport f)) (p := 2) (q := 2) (a := f)
    (f := fun g ↦ u (op g • Quotient.mk (orbitRel Γ 𝒢) y))).trans (mul_le_mul_right (hc' u y hy) _)
  rw [← ENNReal.coe_toNNReal hf2, ← mul_assoc, ← ENNReal.coe_mul] at h
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))] at h
  exact h

/-- Let `W` be a subspace of `L²(Γ \ 𝒢)`, for `ν` finite, and let `f` be continuous of
compact support on `𝒢`. If the values of `R(f) u`, for `u ∈ W`, are bounded by a multiple of the
`L²` norm of `u` outside some compact subset of `Γ \ 𝒢`, then `R(f)` is compact on `W`. -/
theorem isCompactOperator_integral_smul_lpRightTranslation_of_ae_norm_le [IsFiniteMeasure ν]
    {W : Submodule ℂ (Lp ℂ 2 ν)} (hf : Continuous f) (hc : HasCompactSupport f)
    {Ω : Set (orbitRel.Quotient Γ 𝒢)} (hΩ : IsCompact Ω) {C : ℝ≥0}
    (h : ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω →
      ‖(∫ g, f g • lpRightTranslation 𝒢 ℂ ℂ 2 ν g u ∂μ : Lp ℂ 2 ν) x‖ ≤ C * ‖u‖) :
    IsCompactOperator fun u : W ↦ ∫ g, f g • lpRightTranslation 𝒢 ℂ ℂ 2 ν g (u : Lp ℂ 2 ν) ∂μ := by
  have : SecondCountableTopology (orbitRel.Quotient Γ 𝒢) :=
    ContinuousConstSMul.secondCountableTopology
  have : LocallyCompactSpace (orbitRel.Quotient Γ 𝒢) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  have hint (u : Lp ℂ 2 ν) :
      Integrable (fun g ↦ (f g • lpRightTranslation 𝒢 ℂ ℂ 2 ν g) u) μ :=
    (hf.smul (continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top u))
      |>.integrable_of_hasCompactSupport hc.smul_right
  obtain ⟨C', hC'⟩ := exists_ae_norm_integral_smul_lpRightTranslation_le ν μ hf hc hΩ
  have hT := ContinuousLinearMap.isCompactOperator_of_ae_norm_le (C := max C C')
    (T := (orbitIntegralCLM _ hint).comp W.subtypeL) fun u ↦ by
      rw [ContinuousLinearMap.comp_apply, orbitIntegralCLM_apply]
      filter_upwards [h u u.property, hC' u] with x h1 h2
      simp only [smul_apply, Submodule.subtypeL_apply]
      by_cases hx : x ∈ Ω
      · exact (h2 hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      · exact (h1 hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_def, orbitIntegralCLM_apply, smul_apply,
    Submodule.subtypeL_apply] using hT

/-- Let `W` be a closed invariant subspace of `L²(Γ \ 𝒢)`, for `ν` finite. Suppose that there are
nonzero functions `f ≥ 0` of arbitrarily small support, continuous of compact support, for which the
values of `R(f) u`, for `u ∈ W`, are bounded by a multiple of the `L²` norm of `u` outside some
compact subset of `Γ \ 𝒢`. Then the von Neumann algebra generated by right translation on `W` has
enough compact operators: none of the nonzero vectors is killed by all of them. -/
theorem exists_isCompactOperator_apply_ne_zero_subrepresentation_lpRightTranslation
    [IsFiniteMeasure ν] {W : Submodule ℂ (Lp ℂ 2 ν)} (hW : IsClosed (W : Set (Lp ℂ 2 ν)))
    (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation 𝒢 ℂ ℂ 2 ν g u ∈ W)
    (h : ∀ U ∈ 𝓝 (1 : 𝒢), ∃ f : 𝒢 → ℝ, Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧
      Function.support f ⊆ U ∧ ∃ Ω : Set (orbitRel.Quotient Γ 𝒢), IsCompact Ω ∧ ∃ C : ℝ≥0,
        ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω →
          ‖(∫ g, (f g : ℂ) • lpRightTranslation 𝒢 ℂ ℂ 2 ν g u ∂μ : Lp ℂ 2 ν) x‖ ≤ C * ‖u‖)
    {u : W} (hu : u ≠ 0) :
    ∃ T ∈ VonNeumannAlgebra.adjoin
        (Set.range ((lpRightTranslation 𝒢 ℂ ℂ 2 ν).subrepresentation W hinv)),
      IsCompactOperator T ∧ T u ≠ 0 := by
  have : LocallyCompactSpace (orbitRel.Quotient Γ 𝒢) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  have : SecondCountableTopology (orbitRel.Quotient Γ 𝒢) :=
    ContinuousConstSMul.secondCountableTopology
  have : CompleteSpace W := hW.completeSpace_coe
  have hcont := ContRepresentation.continuous_subrepresentation_apply (W := W) (hW := hinv)
    (continuous_lpRightTranslation_apply (G := 𝒢) (𝕜 := ℂ) (E := ℂ) (ν := ν) (p := 2)
      ENNReal.ofNat_ne_top)
  refine ContRepresentation.exists_isCompactOperator_apply_ne_zero_of_integral hcont μ
    (fun U hU ↦ ?_) hu
  obtain ⟨f, hf, hfc, hf0, hfne, hfU, Ω, hΩ, C, hC⟩ := h U hU
  have hf' : Continuous fun g ↦ (f g : ℂ) := Complex.continuous_ofReal.comp hf
  have hfc' : HasCompactSupport fun g ↦ (f g : ℂ) := hfc.comp_left Complex.ofReal_zero
  have hT := isCompactOperator_integral_smul_lpRightTranslation_of_ae_norm_le μ hf' hfc' hΩ hC
  refine ⟨f, hf, hfc, hf0, hfne, hfU, ?_⟩
  have hco (u : W) : ((∫ g, (f g : ℂ) • (lpRightTranslation 𝒢 ℂ ℂ 2 ν).subrepresentation W hinv g u
      ∂μ : W) : Lp ℂ 2 ν) = ∫ g, (f g : ℂ) • lpRightTranslation 𝒢 ℂ ℂ 2 ν g u ∂μ := by
    have hint : Integrable (fun g ↦
        (f g : ℂ) • (lpRightTranslation 𝒢 ℂ ℂ 2 ν).subrepresentation W hinv g u) μ :=
      (hf'.smul (hcont u)).integrable_of_hasCompactSupport hfc'.smul_right
    simpa using (W.subtypeL.integral_comp_comm hint).symm
  simp_rw [← hco] at hT
  exact hT.codRestrict (V := W) (fun _ ↦ Subtype.property _) hW

section Cuspidal

variable [NeZero ν] {ι : Type*} {N : ι → Subgroup 𝒢} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]

section Criterion

variable [IsFiniteMeasure ν]
  (h : ∀ U ∈ 𝓝 (1 : 𝒢), ∃ f : 𝒢 → ℝ, Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧
    Function.support f ⊆ U ∧ ∃ Ω : Set (orbitRel.Quotient Γ 𝒢), IsCompact Ω ∧ ∃ C : ℝ≥0,
      ∀ u ∈ cuspidalLp ℂ 2 ν N ℂ, ∀ᵐ x ∂ν, x ∉ Ω →
        ‖(∫ g, (f g : ℂ) • lpRightTranslation 𝒢 ℂ ℂ 2 ν g u ∂μ : Lp ℂ 2 ν) x‖ ≤ C * ‖u‖)

include h

/-- **Discreteness of the cuspidal spectrum** (Gelfand and Piatetski-Shapiro). Let `ν` be finite.
Suppose that there are nonzero functions `f ≥ 0` of arbitrarily small support, continuous of compact
support, for which the values of `R(f) u`, for `u` cuspidal, are bounded by a multiple of the `L²`
norm of `u` outside some compact subset of `Γ \ 𝒢`. Then the cuspidal subspace of `L²(Γ \ 𝒢)` is a
Hilbert direct sum of closed irreducible subrepresentations. -/
theorem isDiscretelyDecomposable_cuspidalLpRightTranslation_of_ae_norm_le :
    have : CompleteSpace (cuspidalLp ℂ 2 ν N ℂ) := (isClosed_cuspidalLp N).completeSpace_coe
    (cuspidalLpRightTranslation ℂ 2 ν N ℂ).IsDiscretelyDecomposable := by
  have : CompleteSpace (cuspidalLp ℂ 2 ν N ℂ) := (isClosed_cuspidalLp N).completeSpace_coe
  refine isUnitary_cuspidalLpRightTranslation.isDiscretelyDecomposable fun u hu ↦ ?_
  rw [cuspidalLpRightTranslation_eq_subrepresentation]
  exact exists_isCompactOperator_apply_ne_zero_subrepresentation_lpRightTranslation μ
    (isClosed_cuspidalLp N) _ h hu

/-- **Finite multiplicities in the cuspidal spectrum** (Gelfand and Piatetski-Shapiro). Under the
hypotheses of `Subgroup.isDiscretelyDecomposable_cuspidalLpRightTranslation_of_ae_norm_le`, every
irreducible unitary representation of `𝒢` has finite multiplicity in the cuspidal subspace of
`L²(Γ \ 𝒢)`: the space of continuous intertwining maps is finite dimensional. -/
theorem finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation_of_ae_norm_le
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ 𝒢 W} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL cuspidalLpRightTranslation ℂ 2 ν N ℂ) := by
  have : CompleteSpace (cuspidalLp ℂ 2 ν N ℂ) := (isClosed_cuspidalLp N).completeSpace_coe
  refine isUnitary_cuspidalLpRightTranslation.finiteDimensional_contIntertwiningMap
    (fun u hu ↦ ?_) hσ hirr
  rw [cuspidalLpRightTranslation_eq_subrepresentation]
  exact exists_isCompactOperator_apply_ne_zero_subrepresentation_lpRightTranslation μ
    (isClosed_cuspidalLp N) _ h hu

end Criterion

section Compact

variable [CompactSpace (orbitRel.Quotient Γ 𝒢)]

omit [SecondCountableTopology 𝒢] [T2Space 𝒢] [IsClosed (Γ : Set 𝒢)] [IsFiniteMeasureOnCompacts ν]
  [NeZero ν] in
/-- If `Γ \ 𝒢` is compact, the bounds of the criterion hold, with nothing to check outside the
compact set `Γ \ 𝒢`. -/
private theorem exists_ae_norm_le_of_compactSpace (W : Submodule ℂ (Lp ℂ 2 ν)) {U : Set 𝒢}
    (hU : U ∈ 𝓝 1) :
    ∃ f : 𝒢 → ℝ, Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧ Function.support f ⊆ U ∧
      ∃ Ω : Set (orbitRel.Quotient Γ 𝒢), IsCompact Ω ∧ ∃ C : ℝ≥0, ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω →
        ‖(∫ g, (f g : ℂ) • lpRightTranslation 𝒢 ℂ ℂ 2 ν g u ∂μ : Lp ℂ 2 ν) x‖ ≤ C * ‖u‖ := by
  obtain ⟨f, hf0, hfU, hf1⟩ := exists_nonneg_tsupport_subset_integral_eq_one μ hU
  exact ⟨f, f.continuous, f.hasCompactSupport, hf0, fun h0 ↦ by simp [h0] at hf1,
    (subset_tsupport _).trans hfU, univ, isCompact_univ, 0, fun _ _ ↦
      ae_of_all _ fun x hx ↦ absurd (mem_univ x) hx⟩

/-- If `Γ \ 𝒢` is compact, the cuspidal subspace of `L²(Γ \ 𝒢)` is a Hilbert direct sum of closed
irreducible subrepresentations. -/
theorem isDiscretelyDecomposable_cuspidalLpRightTranslation :
    have : CompleteSpace (cuspidalLp ℂ 2 ν N ℂ) := (isClosed_cuspidalLp N).completeSpace_coe
    (cuspidalLpRightTranslation ℂ 2 ν N ℂ).IsDiscretelyDecomposable :=
  isDiscretelyDecomposable_cuspidalLpRightTranslation_of_ae_norm_le haar fun _ hU ↦
    exists_ae_norm_le_of_compactSpace haar _ hU

/-- If `Γ \ 𝒢` is compact, every irreducible unitary representation of `𝒢` has finite multiplicity
in the cuspidal subspace of `L²(Γ \ 𝒢)`. -/
theorem finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ 𝒢 W} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL cuspidalLpRightTranslation ℂ 2 ν N ℂ) :=
  finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation_of_ae_norm_le haar (fun _ hU ↦
    exists_ae_norm_le_of_compactSpace haar _ hU) hσ hirr

end Compact

end Cuspidal

end Subgroup
