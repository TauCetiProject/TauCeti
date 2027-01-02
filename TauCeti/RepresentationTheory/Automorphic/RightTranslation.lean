/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt
public import TauCeti.MeasureTheory.Constructions.BorelSpace.OrbitQuotient
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Feature
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.RepresentationTheory.Automorphic.Kernel
public import TauCeti.RepresentationTheory.Continuous.Integrated.CompactSupport
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.RightTranslation
public import TauCeti.RepresentationTheory.Continuous.Unitary.DiscreteDecomposition
public import TauCeti.Topology.Algebra.GroupAction.Quotient
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
import TauCeti.MeasureTheory.Integral.Bochner.Orbit
import TauCeti.MeasureTheory.Integral.PeakFunction
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.DiscreteDecomposition

/-!
# `L²(Γ \ G)` and its closed invariant subspaces

Let `Γ` be a closed subgroup of a second countable locally compact Hausdorff group `G`, and let `ν`
be a right invariant measure on `Γ \ G`, finite on compact sets. For `f` continuous of compact
support on `G`, let `R(f) u = ∫ g, f g • R(g) u ∂μ` be the right convolution operator on
`L²(Γ \ G, ν)`. This file studies the compactness of the operators `R(f)`, and its consequence for
the action of `G` by right translation: the Gelfand–Piatetski-Shapiro criterion
(`ContRepresentation.IsUnitary.isDiscretelyDecomposable`).

* For every compact `Ω ⊆ Γ \ G` the values of `R(f) u` on `Ω` are at most `C ‖u‖₂`: they are
  integrals of `f` against `u` over compact subsets of `G`.
* If `ν` is finite, an operator from an inner product space to `L²(ν)` whose values are bounded
  functions, with `|T u| ≤ C ‖u‖`, is compact, since its extension to the completion is
  Hilbert–Schmidt. Hence `R(f)` is compact on a subspace `W` of `L²(Γ \ G)` as soon as such a bound
  holds for `u ∈ W` outside a compact set. If `W` is closed and invariant, `R(f)` is then
  Hilbert–Schmidt on `W`, so `R(f₁ ⋆ f₂)` is trace class on `W` if `f₁` and `f₂` have such bounds.
* If `ν` is finite, a closed invariant subspace `W` on which this is so for functions `f` of
  arbitrarily small support is a Hilbert direct sum of closed irreducible subrepresentations, each
  isomorphism class occurring with finite multiplicity.

If `Γ \ G` is compact, there is nothing to check outside a compact set, and `L²(Γ \ G)` and all of
its closed invariant subspaces decompose in this way. For `L²(Γ \ G)` itself this is the case of the
trivial character of the decomposition of `L²(Γ \ G, ω)`, in
`TauCeti/RepresentationTheory/Continuous/Unitary/EquivariantL2/DiscreteDecomposition.lean`. When
`Γ \ G` is not compact, `L²(Γ \ G)` has in general a continuous part as well, and the criterion
applies to the subspace of cusp forms instead.

For `Γ` discrete and cocompact, `R(f)` is moreover the integral operator whose kernel is the
automorphic kernel `K_f(x, y) = ∑ γ : Γ, f (x⁻¹ γ y)`.

## Main definitions

* `Subgroup.HasConvolutionBounds`: the hypothesis of the criterion, that the values of `R(f) u`,
  for `u` in a subspace, are bounded by a multiple of `‖u‖₂` outside a compact set, for functions
  `f` of arbitrarily small support.

## Main results

* `Subgroup.coeFn_integral_smul_lpRightTranslation`: for `Γ` discrete and cocompact, `R(f)` is the
  integral operator of the automorphic kernel of `f`.
* `Subgroup.exists_ae_norm_integral_smul_lpRightTranslation_le`: `R(f) u` is bounded by a multiple
  of `‖u‖ₚ` on compact subsets of `Γ \ G`, for `u` in `Lᵖ(Γ \ G)`.
* `Subgroup.exists_ae_norm_integral_smul_lpRightTranslation_le_of_forall_notMem`: if such a bound
  holds outside a compact set, then it holds almost everywhere.
* `Subgroup.isCompactOperator_integral_smul_lpRightTranslation_of_ae_norm_le`: `R(f)` is compact on
  a subspace of `L²(Γ \ G)` on which such a bound holds outside a compact set, if `ν` is finite.
* `Subgroup.integratedOperatorCc_subrepresentation_mem_hilbertSchmidt_of_ae_norm_le`,
  `Subgroup.integratedOperatorCc_subrepresentation_mem_traceClass_of_ae_norm_le`: on a closed
  invariant subspace on which such bounds hold outside a compact set, `R(f)` is Hilbert–Schmidt, and
  `R(f₁ ⋆ f₂)` is trace class, if `ν` is finite.
* `Subgroup.isCompactOperator_integral_smul_lpRightTranslation`: the operators `R(f)` are compact on
  `L²(Γ \ G)` if `Γ \ G` is compact.
* `Subgroup.HasConvolutionBounds.isCompactOperator_integratedOperatorCc`: on a closed invariant
  subspace with convolution bounds for a Haar measure, `R(φ)`, formed with any left-invariant
  measure on `G`, is compact for every continuous `φ` of compact support, if `ν` is finite.
* `Subgroup.HasConvolutionBounds.isDiscretelyDecomposable`,
  `Subgroup.HasConvolutionBounds.finiteDimensional_contIntertwiningMap`: a closed invariant subspace
  with convolution bounds decomposes discretely, with finite multiplicities, if `ν` is finite.
* `Subgroup.isDiscretelyDecomposable_lpRightTranslation`,
  `Subgroup.finiteDimensional_contIntertwiningMap_lpRightTranslation`: this is so for `L²(Γ \ G)` if
  `Γ \ G` is compact.
* `Subgroup.isDiscretelyDecomposable_subrepresentation_lpRightTranslation`,
  `Subgroup.finiteDimensional_contIntertwiningMap_subrepresentation_lpRightTranslation`: the same
  for the closed invariant subspaces of `L²(Γ \ G)`.

## References

* I. M. Gelfand, M. I. Graev and I. I. Piatetski-Shapiro, *Representation Theory and Automorphic
  Functions*, Chapters 1 and 3.
* R. Godement, *The spectral decomposition of cusp-forms*, Proc. Sympos. Pure Math. 9 (1966),
  225–234.
* A. Deitmar and S. Echterhoff, *Principles of Harmonic Analysis*, 2nd ed., Springer (2014),
  Theorem 9.2.2.
-/

public section

open ComplexConjugate MeasureTheory Measure MulAction MulOpposite Set TauCeti
open scoped CompactlySupported ContRepresentation ENNReal InnerProductSpace NNReal Topology

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G)

section Kernel

variable [DiscreteTopology Γ] [CompactSpace (orbitRel.Quotient Γ G)]
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  {ν : Measure (orbitRel.Quotient Γ G)} [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
  [IsFiniteMeasure ν] [QuotientMeasureEqMeasurePreimage μ ν]

/-- The operator `R(f) u = ∫ g, f g • R(g) u ∂μ` sends `u` to `x ↦ ⟪Φ x, u⟫`, where
`Φ x = conj (K_f(x, ·)) ∈ L²(Γ \ G)` depends continuously on `x`. -/
private theorem exists_integral_smul_lpRightTranslation_eq_featureToLp {f : G → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ Φ : C(orbitRel.Quotient Γ G, Lp ℂ 2 ν),
      (∀ x, Φ x =ᵐ[ν] fun y ↦ conj (Γ.automorphicKernel f x y)) ∧
      ∀ u : Lp ℂ 2 ν, ∫ g, f g • lpRightTranslation G ℂ ℂ 2 ν g u ∂μ = Φ.featureToLp ℂ ν u := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have := Γ.hasFundamentalDomain_mul_left μ
  let K : C(orbitRel.Quotient Γ G × orbitRel.Quotient Γ G, ℂ) :=
    ⟨fun p ↦ conj (Γ.automorphicKernel f p.1 p.2),
      Complex.continuous_conj.comp (Γ.continuous_automorphicKernel hf hc)⟩
  let Φ : C(orbitRel.Quotient Γ G, Lp ℂ 2 ν) :=
    ⟨fun x ↦ ContinuousMap.toLp 2 ν ℂ (K.curry x), by fun_prop⟩
  have hΦ (x) : Φ x =ᵐ[ν] fun y ↦ conj (Γ.automorphicKernel f x y) :=
    ContinuousMap.coeFn_toLp ν (K.curry x)
  have hint (u : Lp ℂ 2 ν) :
      Integrable (fun g ↦ (f g • lpRightTranslation G ℂ ℂ 2 ν g) u) μ :=
    (hf.smul (continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top u))
      |>.integrable_of_hasCompactSupport hc.smul_right
  refine ⟨Φ, hΦ, fun u ↦ ?_⟩
  suffices h : orbitIntegralCLM _ hint = Φ.featureToLp ℂ ν by
    simpa only [orbitIntegralCLM_apply, smul_apply] using congr($h u)
  -- Both sides are continuous in `u`, so it suffices to compare them on continuous functions.
  refine ContinuousLinearMap.coeFn_injective ((ContinuousMap.toLp_denseRange (p := 2) ℂ ν ℂ
    ENNReal.ofNat_ne_top).equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun u ↦ ?_))
  let φ : C(G × orbitRel.Quotient Γ G, orbitRel.Quotient Γ G) :=
    ⟨fun q ↦ MulOpposite.op q.1 • q.2, by fun_prop⟩
  let F (g : G) : C(orbitRel.Quotient Γ G, ℂ) := f g • u.comp (φ.curry g)
  have hF : Integrable F μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.smul_right
    exact hf.smul (u.continuous_postcomp.comp φ.curry.continuous)
  have h1 (g : G) : (f g • lpRightTranslation G ℂ ℂ 2 ν g) (ContinuousMap.toLp 2 ν ℂ u) =
      ContinuousMap.toLp 2 ν ℂ (F g) := by
    have hcomp : u.comp ⟨(MulOpposite.op g • ·), continuous_const_smul _⟩ = u.comp (φ.curry g) := by
      ext x
      simp [φ]
    simp only [F, smul_apply, lpRightTranslation_toLp, map_smul, hcomp]
  -- On `Γ \ G` the action of `op g` is right multiplication by `g`.
  have hFx (x g : G) : F g ⟦x⟧ = f g * u ⟦x * g⟧ := by
    simp [F, φ, orbitRel.Quotient.smul_mk]
  simp only [Function.comp_apply, orbitIntegralCLM_apply, h1, ContinuousMap.featureToLp_apply]
  rw [ContinuousLinearMap.integral_comp_comm _ hF]
  congr 1
  ext x
  rw [ContinuousMap.integral_apply hF, ContinuousMap.featureToContinuousMap_apply, L2.inner_def]
  induction x using Quotient.inductionOn with | _ x
  simp only [hFx]
  rw [Γ.integral_mul_eq_integral_automorphicKernel ν hf hc u.continuous x]
  refine integral_congr_ae ?_
  filter_upwards [hΦ ⟦x⟧, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν u] with y h2 h3
  rw [h2, h3]
  simp [mul_comm]

/-- **Right convolution is an integral operator.** On `L²(Γ \ G)`, for `Γ` discrete with `Γ \ G`
compact and `f` continuous of compact support, the operator `R(f) u = ∫ g, f g • R(g) u ∂μ` is the
integral operator of the automorphic kernel of `f`, for the quotient `ν` of the measure `μ`. -/
theorem coeFn_integral_smul_lpRightTranslation {f : G → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (u : Lp ℂ 2 ν) :
    ∫ g, f g • lpRightTranslation G ℂ ℂ 2 ν g u ∂μ =ᵐ[ν]
      fun x ↦ ∫ y, Γ.automorphicKernel f x y * u y ∂ν := by
  obtain ⟨Φ, hΦ, h⟩ :=
    Γ.exists_integral_smul_lpRightTranslation_eq_featureToLp (μ := μ) (ν := ν) hf hc
  rw [h]
  filter_upwards [Φ.coeFn_featureToLp ℂ ν u] with x hx
  rw [hx, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hΦ x] with y hy
  rw [hy]
  simp [mul_comm]

end Kernel

section Compactness

variable [IsClosed (Γ : Set G)] {ν : Measure (orbitRel.Quotient Γ G)} [IsFiniteMeasureOnCompacts ν]
  [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
  (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {f : G → ℂ}

variable (ν) in
/-- **Right convolution operators are locally bounded.** Let `μ` be a left invariant measure on `G`,
finite on compact sets, let `f` be continuous of compact support on `G`, and `Ω` a compact subset of
`Γ \ G`. The values on `Ω` of `R(f) u = ∫ g, f g • R(g) u ∂μ`, for `u ∈ Lᵖ(Γ \ G)`, are bounded by a
multiple of the `Lᵖ` norm of `u`. -/
theorem exists_ae_norm_integral_smul_lpRightTranslation_le {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : G → 𝕜} (hf : Continuous f) (hc : HasCompactSupport f)
    {Ω : Set (orbitRel.Quotient Γ G)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ≥0, ∀ u : Lp E p ν, ∀ᵐ x ∂ν, x ∈ Ω →
      ‖(∫ g, f g • lpRightTranslation G 𝕜 E p ν g u ∂μ : Lp E p ν) x‖ ≤ C * ‖u‖ := by
  obtain rfl | _ := eq_zero_or_neZero ν
  · exact ⟨0, fun _ ↦ by simp⟩
  have : SecondCountableTopology (orbitRel.Quotient Γ G) :=
    ContinuousConstSMul.secondCountableTopology
  have : LocallyCompactSpace (orbitRel.Quotient Γ G) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  obtain ⟨C, hC⟩ :=
    Γ.exists_enorm_integral_smul_apply_mul_le (E := E) μ ν (p := p) Fact.out hf hc hΩ
  refine ⟨C, fun u ↦ ?_⟩
  by_cases hint : Integrable (fun g ↦ f g • lpRightTranslation G 𝕜 E p ν g u) μ
  swap
  · filter_upwards [Lp.coeFn_zero E p ν] with x hx _
    rw [integral_undef hint, hx, Pi.zero_apply, norm_zero]
    positivity
  filter_upwards [coeFn_integral_smul_lpRightTranslation_ae_eq_integral_smul
    hf.aestronglyMeasurable hint] with x hx hxΩ
  induction x using Quotient.inductionOn with | _ x
  -- The bound applies to the pullback of `u` to `G`, which is left `Γ`-invariant.
  have h := hC (Γ.stronglyMeasurable_coeFn_Lp_comp_mk u)
    (fun γ y ↦ congrArg (‖u ·‖) (Quotient.sound ⟨γ, rfl⟩)) x hxΩ
  simp only [Quotient.out_eq, eLpNorm_norm _ (Lp.aestronglyMeasurable u), ← Lp.eNorm_def] at h
  simp only [orbitRel.Quotient.smul_mk, op_smul_eq_mul] at hx
  simpa [hx] using ENNReal.toReal_mono (by finiteness) h

/-- **Right convolution operators with a bound near infinity are bounded pointwise.** Let `f` be
continuous of compact support on `G`, and `W` a set of classes in `Lᵖ(Γ \ G)`. If the values of
`R(f) u = ∫ g, f g • R(g) u ∂μ`, for `u ∈ W`, are bounded by a multiple of the `Lᵖ` norm of `u`
outside some compact subset of `Γ \ G`, then they are so bounded almost everywhere. -/
theorem exists_ae_norm_integral_smul_lpRightTranslation_le_of_forall_notMem {𝕜 E : Type*}
    [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : G → 𝕜} (hf : Continuous f)
    (hc : HasCompactSupport f) {W : Set (Lp E p ν)} {Ω : Set (orbitRel.Quotient Γ G)}
    (hΩ : IsCompact Ω) {C : ℝ≥0}
    (h : ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω →
      ‖(∫ g, f g • lpRightTranslation G 𝕜 E p ν g u ∂μ : Lp E p ν) x‖ ≤ C * ‖u‖) :
    ∃ C' : ℝ≥0, ∀ u ∈ W, ∀ᵐ x ∂ν,
      ‖(∫ g, f g • lpRightTranslation G 𝕜 E p ν g u ∂μ : Lp E p ν) x‖ ≤ C' * ‖u‖ := by
  obtain ⟨C', hC'⟩ :=
    Γ.exists_ae_norm_integral_smul_lpRightTranslation_le (E := E) (p := p) ν μ hf hc hΩ
  refine ⟨max C C', fun u hu ↦ ?_⟩
  filter_upwards [h u hu, hC' u] with x h1 h2
  by_cases hx : x ∈ Ω
  · exact (h2 hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact (h1 hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- Let `W` be a subspace of `L²(Γ \ G)`, for `ν` finite, and let `f` be continuous of
compact support on `G`. If the values of `R(f) u`, for `u ∈ W`, are bounded by a multiple of the
`L²` norm of `u` outside some compact subset of `Γ \ G`, then `R(f)` is compact on `W`. -/
theorem isCompactOperator_integral_smul_lpRightTranslation_of_ae_norm_le [IsFiniteMeasure ν]
    {W : Submodule ℂ (Lp ℂ 2 ν)} (hf : Continuous f) (hc : HasCompactSupport f)
    {Ω : Set (orbitRel.Quotient Γ G)} (hΩ : IsCompact Ω) {C : ℝ≥0}
    (h : ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω →
      ‖(∫ g, f g • lpRightTranslation G ℂ ℂ 2 ν g u ∂μ : Lp ℂ 2 ν) x‖ ≤ C * ‖u‖) :
    IsCompactOperator fun u : W ↦ ∫ g, f g • lpRightTranslation G ℂ ℂ 2 ν g (u : Lp ℂ 2 ν) ∂μ := by
  have hint (u : Lp ℂ 2 ν) :
      Integrable (fun g ↦ (f g • lpRightTranslation G ℂ ℂ 2 ν g) u) μ :=
    (hf.smul (Γ.continuous_lpRightTranslation_apply ENNReal.ofNat_ne_top u))
      |>.integrable_of_hasCompactSupport hc.smul_right
  obtain ⟨C', hC'⟩ := Γ.exists_ae_norm_integral_smul_lpRightTranslation_le_of_forall_notMem
    (W := (W : Set (Lp ℂ 2 ν))) μ hf hc hΩ h
  have hT := ContinuousLinearMap.isCompactOperator_of_ae_norm_le (C := C')
    (T := (orbitIntegralCLM _ hint).comp W.subtypeL) fun u ↦ by
      simpa only [ContinuousLinearMap.comp_apply, orbitIntegralCLM_apply, smul_apply,
        Submodule.subtypeL_apply, Submodule.norm_coe] using hC' u u.property
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_def, orbitIntegralCLM_apply, smul_apply,
    Submodule.subtypeL_apply] using hT

variable {μ} in
/-- For `Γ \ G` compact and `μ` a left invariant measure on `G`, finite on compact sets, the
operators `R(f) = ∫ g, f g • R(g) ∂μ` on `L²(Γ \ G)` attached to continuous functions `f` of compact
support are compact. -/
theorem isCompactOperator_integral_smul_lpRightTranslation [CompactSpace (orbitRel.Quotient Γ G)]
    (hf : Continuous f) (hc : HasCompactSupport f) :
    IsCompactOperator fun u : Lp ℂ 2 ν ↦ ∫ g, f g • lpRightTranslation G ℂ ℂ 2 ν g u ∂μ := by
  let e := EquivariantL2.equivLp (𝕜 := ℂ) (E := ℂ) ν
  have h := (EquivariantL2.isCompactOperator_integral_smul_rightTranslation (H := Γ) (ω := 1)
    (ρ := ν) (μ := μ) hf hc).comp_clm e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  convert h.clm_comp e.toContinuousLinearEquiv.toContinuousLinearMap using 2 with u
  have he (F : G → EquivariantL2 (1 : Γ →* unitary ℂ) ν ℂ) : e (∫ g, F g ∂μ) = ∫ g, e (F g) ∂μ :=
    (e.toLinearIsometry.integral_comp_comm F).symm
  simp [he, e, EquivariantL2.equivLp_rightTranslation]

end Compactness

section TraceClass

open ContRepresentation

variable {𝕜 : Type*} [RCLike 𝕜] [IsClosed (Γ : Set G)] {ν : Measure (orbitRel.Quotient Γ G)}
  [IsFiniteMeasure ν] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
  (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  {W : Submodule 𝕜 (Lp 𝕜 2 ν)} [CompleteSpace W]
  (hW : ∀ g, ∀ u ∈ W, lpRightTranslation G 𝕜 𝕜 2 ν g u ∈ W)

/-- **Convolution bounds give Hilbert–Schmidt operators.** Let `W` be a closed invariant subspace of
`L²(Γ \ G)`, for `ν` finite, and `f` continuous of compact support on `G`. If the values of
`R(f) u`, for `u ∈ W`, are bounded by a multiple of the `L²` norm of `u` outside some compact subset
of `Γ \ G`, then `f` acts on `W` by a Hilbert–Schmidt operator. -/
theorem integratedOperatorCc_subrepresentation_mem_hilbertSchmidt_of_ae_norm_le {f : C_c(G, 𝕜)}
    {Ω : Set (orbitRel.Quotient Γ G)} (hΩ : IsCompact Ω) {C : ℝ≥0}
    (h : ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω →
      ‖(∫ g, f g • lpRightTranslation G 𝕜 𝕜 2 ν g u ∂μ : Lp 𝕜 2 ν) x‖ ≤ C * ‖u‖) :
    integratedOperatorCc ((lpRightTranslation G 𝕜 𝕜 2 ν).subrepresentation W hW)
      (continuous_subrepresentation_lpRightTranslation_apply ENNReal.ofNat_ne_top hW) μ f ∈
      ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge W W).finiteSubmodule := by
  obtain ⟨C', hC'⟩ := Γ.exists_ae_norm_integral_smul_lpRightTranslation_le_of_forall_notMem
    (W := (W : Set (Lp 𝕜 2 ν))) μ (map_continuous f) f.hasCompactSupport hΩ h
  set T := integratedOperatorCc ((lpRightTranslation G 𝕜 𝕜 2 ν).subrepresentation W hW)
      (continuous_subrepresentation_lpRightTranslation_apply ENNReal.ofNat_ne_top hW) μ f
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 W
  have hT := ContinuousLinearMap.hilbertSchmidtEnergy_le_of_ae_norm_le (T := W.subtypeL ∘L T)
    (C := C') b fun u ↦ by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        coe_integratedOperatorCc_subrepresentation _
          (Γ.continuous_lpRightTranslation_apply (p := 2) ENNReal.ofNat_ne_top),
        integratedOperatorCc_apply]
      exact hC' u u.property
  rw [OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T b,
    ← ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp W.subtypeL (by simp) T b]
  exact (hT.trans_lt (ENNReal.mul_lt_top (by simp) (measure_lt_top ν _))).ne

/-- Let `W` be a closed invariant subspace of `L²(Γ \ G)`, for `ν` finite, and `f = f₁ ⋆ f₂` with
`f₁`, `f₂` continuous of compact support. If the values of `R(f₁) u` and of `R(f₂) u`, for `u ∈ W`,
are bounded by a multiple of the `L²` norm of `u` outside some compact subset of `Γ \ G`, then `f`
acts on `W` by a trace-class operator. -/
theorem integratedOperatorCc_subrepresentation_mem_traceClass_of_ae_norm_le {f f₁ f₂ : C_c(G, 𝕜)}
    (hf : ∀ g, f g = (f₁ ⋆ₘ[μ] f₂) g)
    {Ω₁ Ω₂ : Set (orbitRel.Quotient Γ G)} (hΩ₁ : IsCompact Ω₁) (hΩ₂ : IsCompact Ω₂) {C₁ C₂ : ℝ≥0}
    (h₁ : ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω₁ →
      ‖(∫ g, f₁ g • lpRightTranslation G 𝕜 𝕜 2 ν g u ∂μ : Lp 𝕜 2 ν) x‖ ≤ C₁ * ‖u‖)
    (h₂ : ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω₂ →
      ‖(∫ g, f₂ g • lpRightTranslation G 𝕜 𝕜 2 ν g u ∂μ : Lp 𝕜 2 ν) x‖ ≤ C₂ * ‖u‖) :
    integratedOperatorCc ((lpRightTranslation G 𝕜 𝕜 2 ν).subrepresentation W hW)
      (continuous_subrepresentation_lpRightTranslation_apply ENNReal.ofNat_ne_top hW) μ f ∈
      ((OperatorIdealFamily.traceClass 𝕜).operatorGauge W W).finiteSubmodule := by
  rw [integratedOperatorCc_eq_comp_of_mconvolution _ _ μ hf]
  exact OperatorIdealFamily.comp_mem_traceClass
    (Γ.integratedOperatorCc_subrepresentation_mem_hilbertSchmidt_of_ae_norm_le μ hW hΩ₁ h₁)
    (Γ.integratedOperatorCc_subrepresentation_mem_hilbertSchmidt_of_ae_norm_le μ hW hΩ₂ h₂)

end TraceClass

section Bounds

variable {ν : Measure (orbitRel.Quotient Γ G)} [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
  (μ : Measure G) (W : Submodule ℂ (Lp ℂ 2 ν))

/-- A subspace `W` of `L²(Γ \ G)` **has convolution bounds** if there are nonzero functions
`f ≥ 0` of arbitrarily small support, continuous of compact support, for which the values of
`R(f) u = ∫ g, f g • R(g) u ∂μ`, for `u ∈ W`, are bounded by a multiple of the `L²` norm of `u`
outside some compact subset of `Γ \ G`, which may depend on `f`. -/
def HasConvolutionBounds : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧
    Function.support f ⊆ U ∧ ∃ Ω : Set (orbitRel.Quotient Γ G), IsCompact Ω ∧ ∃ C : ℝ≥0,
      ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω →
        ‖(∫ g, (f g : ℂ) • lpRightTranslation G ℂ ℂ 2 ν g u ∂μ : Lp ℂ 2 ν) x‖ ≤ C * ‖u‖

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] in
/-- Unfolding of `Subgroup.HasConvolutionBounds`. -/
theorem hasConvolutionBounds_iff :
    Γ.HasConvolutionBounds μ W ↔
      ∀ U ∈ 𝓝 (1 : G), ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧
        Function.support f ⊆ U ∧ ∃ Ω : Set (orbitRel.Quotient Γ G), IsCompact Ω ∧ ∃ C : ℝ≥0,
          ∀ u ∈ W, ∀ᵐ x ∂ν, x ∉ Ω →
            ‖(∫ g, (f g : ℂ) • lpRightTranslation G ℂ ℂ 2 ν g u ∂μ : Lp ℂ 2 ν) x‖ ≤ C * ‖u‖ :=
  Iff.rfl

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] in
variable {Γ μ W} in
/-- Convolution bounds are inherited by smaller subspaces. -/
theorem HasConvolutionBounds.mono {W' : Submodule ℂ (Lp ℂ 2 ν)}
    (h : Γ.HasConvolutionBounds μ W) (hW : W' ≤ W) :
    Γ.HasConvolutionBounds μ W' := fun U hU ↦
  let ⟨f, hf, hfc, hf0, hfne, hfU, Ω, hΩ, C, hC⟩ := h U hU
  ⟨f, hf, hfc, hf0, hfne, hfU, Ω, hΩ, C, fun u hu ↦ hC u (hW hu)⟩

omit [SecondCountableTopology G] [T2Space G] in
/-- If `Γ \ G` is compact, every subspace of `L²(Γ \ G)` has convolution bounds: there is
nothing to check outside the compact set `Γ \ G`. -/
theorem hasConvolutionBounds_of_compactSpace [CompactSpace (orbitRel.Quotient Γ G)] :
    Γ.HasConvolutionBounds μ W := fun U hU ↦ by
  obtain ⟨f, hf0, hfU, hf1⟩ := exists_nonneg_tsupport_subset_integral_eq_one haar hU
  exact ⟨f, f.continuous, f.hasCompactSupport, hf0, fun h0 ↦ by simp [h0] at hf1,
    (subset_tsupport _).trans hfU, univ, isCompact_univ, 0, fun _ _ ↦
      ae_of_all _ fun x hx ↦ absurd (mem_univ x) hx⟩

end Bounds

section Criterion

variable {Γ} [IsClosed (Γ : Set G)] {ν : Measure (orbitRel.Quotient Γ G)} [IsFiniteMeasure ν]
  [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν] {μ : Measure G} [μ.IsHaarMeasure]
  {W : Submodule ℂ (Lp ℂ 2 ν)} [CompleteSpace W]
  (h : Γ.HasConvolutionBounds μ W)
  (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation G ℂ ℂ 2 ν g u ∈ W)

include h

/-- On a closed invariant subspace `W` with convolution bounds for a Haar measure `μ`, there are
nonzero functions `f ≥ 0` of arbitrarily small support for which `R(f)` is a compact operator on
`W`. -/
private theorem HasConvolutionBounds.exists_isCompactOperator_integral {U : Set G}
    (hU : U ∈ 𝓝 1) :
    ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧ Function.support f ⊆ U ∧
      IsCompactOperator fun u ↦
        ∫ g, (f g : ℂ) • (lpRightTranslation G ℂ ℂ 2 ν).subrepresentation W hinv g u ∂μ := by
  obtain ⟨f, hf, hfc, hf0, hfne, hfU, Ω, hΩ, C, hC⟩ := (Γ.hasConvolutionBounds_iff μ W).1 h U hU
  have hf' : Continuous fun g ↦ (f g : ℂ) := Complex.continuous_ofReal.comp hf
  have hfc' : HasCompactSupport fun g ↦ (f g : ℂ) := hfc.comp_left Complex.ofReal_zero
  have hT := Γ.isCompactOperator_integral_smul_lpRightTranslation_of_ae_norm_le μ hf' hfc' hΩ hC
  refine ⟨f, hf, hfc, hf0, hfne, hfU, ?_⟩
  have hco (u : W) : ((∫ g, (f g : ℂ) • (lpRightTranslation G ℂ ℂ 2 ν).subrepresentation W hinv g u
      ∂μ : W) : Lp ℂ 2 ν) = ∫ g, (f g : ℂ) • lpRightTranslation G ℂ ℂ 2 ν g u ∂μ := by
    have hint : Integrable (fun g ↦
        (f g : ℂ) • (lpRightTranslation G ℂ ℂ 2 ν).subrepresentation W hinv g u) μ :=
      (hf'.smul
        (continuous_subrepresentation_lpRightTranslation_apply ENNReal.ofNat_ne_top hinv u))
        |>.integrable_of_hasCompactSupport hfc'.smul_right
    simpa using (W.subtypeL.integral_comp_comm hint).symm
  simp_rw [← hco] at hT
  -- The codomain restriction to `W` of the coercion of a `W`-valued function is that function, by
  -- definition of `Set.codRestrict` and eta for subtypes.
  exact hT.codRestrict (V := W) (fun _ ↦ Subtype.property _)
    (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed

/-- **All convolution operators are compact.** Let `W` be a closed invariant subspace of
`L²(Γ \ G)`, for `ν` finite, that has convolution bounds for a Haar measure `μ`. The bounds concern
some functions of arbitrarily small support, but `R(φ)` is a compact operator on `W` for every
continuous `φ` of compact support. Here `R(φ)` is formed with any left-invariant measure `m` finite
on compact sets, which need not be `μ`. -/
theorem HasConvolutionBounds.isCompactOperator_integratedOperatorCc (m : Measure G)
    [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant] (φ : C_c(G, ℂ)) :
    IsCompactOperator (ContRepresentation.integratedOperatorCc _
      (continuous_subrepresentation_lpRightTranslation_apply ENNReal.ofNat_ne_top hinv) m φ) :=
  ContRepresentation.isCompactOperator_integratedOperatorCc_of_forall_nhds _ _ μ
    (fun _ ↦ h.exists_isCompactOperator_integral hinv) m φ

/-- On a closed invariant subspace `W` with convolution bounds for a Haar measure `μ`, for `ν`
finite, `R(φ)` is given by a compact operator in the von Neumann algebra generated by right
translation on `W`, for every continuous `φ` of compact support. Here `R(φ)` is formed with any
left-invariant measure `m` finite on compact sets, which need not be `μ`. -/
theorem HasConvolutionBounds.exists_isCompactOperator_coe_apply_eq (m : Measure G)
    [IsFiniteMeasureOnCompacts m] [m.IsMulLeftInvariant] (φ : C_c(G, ℂ)) :
    ∃ T ∈ VonNeumannAlgebra.adjoin
        (Set.range ((lpRightTranslation G ℂ ℂ 2 ν).subrepresentation W hinv)),
      IsCompactOperator T ∧ ∀ u : W,
        (T u : Lp ℂ 2 ν) = ∫ g, φ g • lpRightTranslation G ℂ ℂ 2 ν g u ∂m := by
  have hcont := continuous_subrepresentation_lpRightTranslation_apply ENNReal.ofNat_ne_top hinv
  refine ⟨ContRepresentation.integratedOperatorCc _ hcont m φ,
    ContRepresentation.integratedOperatorCc_mem m hcont φ fun g ↦
      VonNeumannAlgebra.subset_adjoin _ ⟨g, rfl⟩,
    h.isCompactOperator_integratedOperatorCc hinv m φ, fun u ↦ ?_⟩
  have hint := ContRepresentation.integrable_compactlySupported_smul _ hcont m φ u
  rw [ContRepresentation.integratedOperatorCc_apply]
  simpa using (W.subtypeL.integral_comp_comm hint).symm

/-- Let `W` be a closed invariant subspace of `L²(Γ \ G)`, for `ν` finite, that has convolution
bounds. Then the von Neumann algebra generated by right translation on `W` has enough compact
operators: none of the nonzero vectors is killed by all of them. -/
theorem HasConvolutionBounds.exists_isCompactOperator_apply_ne_zero {u : W} (hu : u ≠ 0) :
    ∃ T ∈ VonNeumannAlgebra.adjoin
        (Set.range ((lpRightTranslation G ℂ ℂ 2 ν).subrepresentation W hinv)),
      IsCompactOperator T ∧ T u ≠ 0 :=
  ContRepresentation.exists_isCompactOperator_apply_ne_zero_of_integral
    (continuous_subrepresentation_lpRightTranslation_apply ENNReal.ofNat_ne_top hinv) μ
    (fun _ ↦ h.exists_isCompactOperator_integral hinv) hu

/-- **The Gelfand–Piatetski-Shapiro criterion for subspaces of `L²(Γ \ G)`.** Let `ν` be finite, and
let `W` be a closed invariant subspace of `L²(Γ \ G)` that has convolution bounds. Then `W` is a
Hilbert direct sum of closed irreducible subrepresentations. -/
theorem HasConvolutionBounds.isDiscretelyDecomposable :
    ((lpRightTranslation G ℂ ℂ 2 ν).subrepresentation W hinv).IsDiscretelyDecomposable :=
  (isUnitary_lpRightTranslation.subrepresentation hinv).isDiscretelyDecomposable fun _ ↦
    h.exists_isCompactOperator_apply_ne_zero hinv

/-- Under the hypotheses of `Subgroup.HasConvolutionBounds.isDiscretelyDecomposable`, every
irreducible unitary representation `σ` of `G` has finite multiplicity in `W`: the space of
continuous intertwining maps is finite dimensional. -/
theorem HasConvolutionBounds.finiteDimensional_contIntertwiningMap {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {σ : ContRepresentation ℂ G V} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL (lpRightTranslation G ℂ ℂ 2 ν).subrepresentation W hinv) :=
  (isUnitary_lpRightTranslation.subrepresentation hinv).finiteDimensional_contIntertwiningMap
    (fun _ ↦ h.exists_isCompactOperator_apply_ne_zero hinv) hσ hirr

end Criterion

section Main

variable [IsClosed (Γ : Set G)] [CompactSpace (orbitRel.Quotient Γ G)]
  {ν : Measure (orbitRel.Quotient Γ G)} [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient Γ G) ν]
  [IsFiniteMeasure ν]

/-- **Discrete decomposition of `L²(Γ \ G)`** (Gelfand, Graev and Piatetski-Shapiro). Let `Γ` be a
closed subgroup of a second countable locally compact Hausdorff group `G` with `Γ \ G` compact,
and let `ν` be a finite right invariant measure on `Γ \ G`. Then `L²(Γ \ G, ν)` is a Hilbert direct
sum of closed irreducible subrepresentations for right translation. -/
theorem isDiscretelyDecomposable_lpRightTranslation :
    (lpRightTranslation G ℂ ℂ 2 ν).IsDiscretelyDecomposable :=
  (ContRepresentation.unitarilyEquivalent_iff.2 ⟨EquivariantL2.equivLp ν,
    EquivariantL2.equivLp_rightTranslation (G := G)⟩).isDiscretelyDecomposable
      (EquivariantL2.isDiscretelyDecomposable_rightTranslation (H := Γ) 1 ν)

/-- **Finite multiplicities in `L²(Γ \ G)`** (Gelfand, Graev and Piatetski-Shapiro). For `Γ`
closed with `Γ \ G` compact, every irreducible unitary representation `σ` of `G` has finite
multiplicity in `L²(Γ \ G, ν)`: the space of continuous intertwining maps is finite dimensional. -/
theorem finiteDimensional_contIntertwiningMap_lpRightTranslation {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ G W} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL lpRightTranslation G ℂ ℂ 2 ν) := by
  have := EquivariantL2.finiteDimensional_contIntertwiningMap_rightTranslation (H := Γ) 1 ν hσ hirr
  obtain ⟨e⟩ := (ContRepresentation.unitarilyEquivalent_iff.2 ⟨EquivariantL2.equivLp (𝕜 := ℂ)
    (E := ℂ) ν, EquivariantL2.equivLp_rightTranslation (G := G)⟩).symm.nonempty_equiv
  exact ContIntertwiningMap.moduleFinite_of_injective e.toContIntertwiningMap e.injective

/-- For `Γ` closed with `Γ \ G` compact, every closed invariant subspace of `L²(Γ \ G)` is a Hilbert
direct sum of closed irreducible subrepresentations. -/
theorem isDiscretelyDecomposable_subrepresentation_lpRightTranslation {W : Submodule ℂ (Lp ℂ 2 ν)}
    [CompleteSpace W] (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation G ℂ ℂ 2 ν g u ∈ W) :
    ((lpRightTranslation G ℂ ℂ 2 ν).subrepresentation W hinv).IsDiscretelyDecomposable :=
  (Γ.hasConvolutionBounds_of_compactSpace haar W).isDiscretelyDecomposable hinv

/-- For `Γ` closed with `Γ \ G` compact, every irreducible unitary representation `σ` of `G` has
finite multiplicity in each closed invariant subspace of `L²(Γ \ G)`. -/
theorem finiteDimensional_contIntertwiningMap_subrepresentation_lpRightTranslation
    {W : Submodule ℂ (Lp ℂ 2 ν)} [CompleteSpace W]
    (hinv : ∀ g, ∀ u ∈ W, lpRightTranslation G ℂ ℂ 2 ν g u ∈ W) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {σ : ContRepresentation ℂ G V} (hσ : σ.IsUnitary) (hirr : σ.IsTopologicallyIrreducible) :
    FiniteDimensional ℂ (σ →ⁱL (lpRightTranslation G ℂ ℂ 2 ν).subrepresentation W hinv) :=
  (Γ.hasConvolutionBounds_of_compactSpace haar W).finiteDimensional_contIntertwiningMap
    hinv hσ hirr

end Main

end Subgroup
