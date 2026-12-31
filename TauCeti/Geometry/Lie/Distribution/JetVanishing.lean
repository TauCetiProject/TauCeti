/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basic
public import TauCeti.Geometry.Lie.Distribution.EnvelopingAlgebra
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Analysis.Distribution.ComplexPairing
import TauCeti.Analysis.Distribution.JetVanishing
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Lie.TestFunction.Chart
import TauCeti.Geometry.Lie.TestFunction.Partition
import TauCeti.Geometry.Manifold.VectorField.Frame.Bound

/-!
# Distributions on a Lie group vanish on functions flat along their support

Let `T` be a compactly supported distribution on a manifold which is supported on `K`. If enough
derivatives of a smooth function `f` vanish on `K`, then `T f = 0`. This is the theorem for open
subsets of a vector space (`Distribution.exists_apply_eq_zero_of_iteratedFDeriv_eq_zero`), applied
in finitely many charts through a partition of unity.

On a Lie group `G` the derivatives of `f` in a chart are controlled by the derivatives along the
left-invariant vector fields. These are the values `(δ_x * u) f` for `u` in the image of the
enveloping algebra. So the condition on `f` becomes `(δ_x * u) f = 0` for `x ∈ K` and for `u` in the
finite-dimensional space of elements of degree at most some `N`. For `K = {1}` the condition says
that finitely many distributions kill `f`, so `T` is a combination of them: the distributions
supported at the identity are exactly the image of the enveloping algebra.

## Main results

* `TauCeti.CompactlySupportedDistribution.exists_apply_eq_zero_of_iteratedFDerivWithin_eq_zero`:
  a compactly supported distribution on a manifold vanishes on the functions flat along its support.
* `TauCeti.CompactlySupportedDistribution.exists_apply_eq_zero_of_convolutionOperator_eq_zero`:
  the same on a Lie group, with invariant derivatives.
* `TauCeti.CompactlySupportedDistribution.supportedOn_singleton_one`: the distributions supported at
  the identity are the image of the enveloping algebra.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Section 2.3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Appendix B.
-/

public section

noncomputable section

open Distribution Filter Function Set TopologicalSpace
open scoped ContDiff Distributions LieGroup Manifold TensorProduct Topology
  TauCeti.ManifoldWeakWhitney

namespace TauCeti.CompactlySupportedDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-! ### Manifolds -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
open LieTestFunction

/-- A distribution on `M` in the chart at `x`, as a distribution on an open subset of `E`. -/
private def inChart (T : CompactlySupportedDistribution I M) (x : M) :
    𝓓'(extChartTargetOpens I x, ℂ) :=
  ((T.ofConv ∘L extendChartCLM I x).restrictScalars ℝ) ∘L
    TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM

private theorem inChart_apply (T : CompactlySupportedDistribution I M) (x : M)
    (θ : 𝓓(extChartTargetOpens I x, ℝ)) : inChart T x θ =
      T (extendChartCLM I x (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM θ)) :=
  rfl

private theorem complexPairing_inChart (T : CompactlySupportedDistribution I M) (x : M)
    (φ : 𝓓(extChartTargetOpens I x, ℂ)) :
    (inChart T x).complexPairing φ = T (extendChartCLM I x φ) := by
  rw [complexPairing_apply, inChart_apply, inChart_apply]
  conv_rhs =>
    rw [← TestFunction.postcompCLM_re_add_I_smul_im φ, map_add, map_smul, map_add, map_smul,
      smul_eq_mul]

/-- If `T` is supported on `K`, then its support in a chart consists of points of `K`. -/
private theorem symm_mem_of_mem_dsupport_inChart {K : Set M} (hK : IsClosed K)
    {T : CompactlySupportedDistribution I M} (hT : T ∈ supportedOn K) {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) (hzT : z ∈ dsupport (inChart T x)) :
    (extChartAt I x).symm z ∈ K := by
  by_contra hzK
  refine (mem_dsupport_iff_not_isVanishingOn _).1 hzT
    ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Kᶜ) ⟨hz, hzK⟩
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      hK.isOpen_compl) fun θ hθ ↦ ?_
  -- A test function supported in the chart image of `Kᶜ` extends to one supported in `Kᶜ`.
  let φ : 𝓓(extChartTargetOpens I x, ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM θ
  rw [inChart_apply]
  refine mem_supportedOn_iff.1 hT _ fun p hp ↦ ?_
  rw [coe_extendChartCLM, tsupport_extendByZero] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hqφ : extChartAt I x q ∈ tsupport φ := by
    rw [← (chartEquiv I x).apply_symm_apply φ, tsupport_chartEquiv]
    exact mem_image_of_mem _ (mem_image_of_mem _ hq)
  have := (hθ (tsupport_comp_subset Complex.ofReal_zero θ hqφ)).2
  rwa [mem_preimage, (extChartAt I x).left_inv
    (by simpa using mem_chartSourceOpens.1 q.property)] at this

omit [T2Space M] [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
/-- By the Leibniz rule, multiplying by a smooth function preserves the vanishing of the derivatives
of order at most `N` at a point, in a chart. -/
private theorem iteratedFDerivWithin_mul_eq_zero {χ f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) {i : ℕ} (hf : ∀ j ≤ i, iteratedFDerivWithin ℝ j
      (f ∘ (extChartAt I x).symm) (extChartAt I x).target z = 0) :
    iteratedFDerivWithin ℝ i ((χ * f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) ∘ (extChartAt I x).symm)
      (extChartAt I x).target z = 0 := by
  have hsymm (g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ContDiffOn ℝ i (g ∘ (extChartAt I x).symm) (extChartAt I x).target :=
    (contMDiffOn_iff_contDiffOn.1 (g.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x))).of_le (by exact_mod_cast le_top)
  rw [ContMDiffMap.coe_mul]
  refine norm_le_zero_iff.1 <| (norm_iteratedFDerivWithin_mul_le (hsymm χ) (hsymm f)
    (isOpen_extChartAt_target x).uniqueDiffOn hz le_rfl).trans_eq ?_
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hf _ (Nat.sub_le i j), norm_zero, mul_zero]

/-- The part of a distribution in one chart, cut out by a test function `χ`, kills the functions
flat along the support. -/
private theorem exists_apply_mul_eq_zero_of_chart {K : Set M} (hK : IsClosed K)
    {T : CompactlySupportedDistribution I M} (hT : T ∈ supportedOn K) (x : M)
    (χ : LieTestFunction I M) (hχ : tsupport χ ⊆ (chartAt H x).source) :
    ∃ N : ℕ, ∀ f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯,
      (∀ z ∈ (extChartAt I x).target, (extChartAt I x).symm z ∈ K → ∀ i ≤ N,
        iteratedFDerivWithin ℝ i (f ∘ (extChartAt I x).symm) (extChartAt I x).target z = 0) →
      T (χ.toContMDiffMap * f) = 0 := by
  let ψ := extChartAt I x
  have hsrc : tsupport χ ⊆ ψ.source := by simpa [ψ] using hχ
  -- The part of `K` that is relevant for `χ`, in the chart.
  have hKψ : IsCompact (ψ '' (K ∩ tsupport χ)) :=
    (χ.hasCompactSupport.isCompact.inter_left hK).image_of_continuousOn
      ((continuousOn_extChartAt x).mono (inter_subset_right.trans hsrc))
  obtain ⟨N, hN⟩ := (inChart T x).exists_apply_eq_zero_of_iteratedFDeriv_eq_zero hKψ (by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_extChartTargetOpens.2 (ψ.map_source (hsrc hy.2)))
  refine ⟨N, fun f hf ↦ ?_⟩
  -- The product `χ f` is the extension by zero of a complex test function `φ` in the chart.
  let a : LieTestFunction I M := .ofContMDiffMap (χ.toContMDiffMap * f) <| by
    simpa using χ.hasCompactSupport.mul_right
  have haχ : tsupport a ⊆ tsupport χ := closure_mono fun y hy h ↦ hy (by simp [a, h])
  have ha : tsupport a ⊆ chartSourceOpens H x := haχ.trans (by simpa using hχ)
  let φ := chartEquiv I x (restrict a ha)
  have hφ : extendChartCLM I x φ = χ.toContMDiffMap * f := by
    ext y
    simp [φ, a]
  have hflat (ℓ : ℂ →L[ℝ] ℝ) : inChart T x (TestFunction.postcompCLM (𝕜 := ℝ) ℓ φ) = 0 := by
    have hmem : ∀ z ∈ tsupport (TestFunction.postcompCLM (𝕜 := ℝ) ℓ φ) ∩ dsupport (inChart T x),
        ∃ y ∈ K ∩ tsupport χ, ψ y = z := by
      rintro z ⟨hz, hzS⟩
      have hz' := tsupport_comp_subset (map_zero ℓ) φ hz
      rw [tsupport_chartEquiv, tsupport_restrict] at hz'
      obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hz'
      have hpψ := hsrc (haχ hp)
      have := symm_mem_of_mem_dsupport_inChart hK hT (ψ.map_source hpψ) hzS
      exact ⟨p, ⟨by rwa [ψ.left_inv hpψ] at this, haχ hp⟩, rfl⟩
    refine hN _ hmem fun z hz i hi ↦ ?_
    obtain ⟨y, hy, rfl⟩ := hmem z hz
    have hzt : ψ y ∈ ψ.target := ψ.map_source (hsrc hy.2)
    have h : φ =ᶠ[𝓝 (ψ y)] a ∘ ψ.symm := by
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds hzt] with w hw
      exact chartEquiv_restrict_apply_of_mem I x a ha hw
    rw [TestFunction.postcompCLM_apply, ℓ.iteratedFDeriv_comp_left φ.contDiff.contDiffAt
        (by exact_mod_cast le_top), (h.iteratedFDeriv ℝ i).eq_of_nhds,
      ← iteratedFDerivWithin_of_isOpen i (isOpen_extChartAt_target x) hzt,
      show ⇑a = ⇑(χ.toContMDiffMap * f) from coe_ofContMDiffMap _ _,
      iteratedFDerivWithin_mul_eq_zero hzt fun j hj ↦
        hf _ hzt (by rw [ψ.left_inv (hsrc hy.2)]; exact hy.1) j (hj.trans hi)]
    ext
    simp
  rw [← hφ, ← complexPairing_inChart, complexPairing_apply, hflat, hflat, mul_zero, add_zero]

omit [T2Space M] [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
/-- If a derivative of `f` in a chart vanishes on `K`, then it vanishes on the closure of `K`. -/
private theorem iteratedFDerivWithin_eq_zero_of_mem_closure {K : Set M}
    {f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} {x : M} {i : ℕ}
    (hf : ∀ z ∈ (extChartAt I x).target, (extChartAt I x).symm z ∈ K → iteratedFDerivWithin ℝ i
      (f ∘ (extChartAt I x).symm) (extChartAt I x).target z = 0)
    {z : E} (hz : z ∈ (extChartAt I x).target) (hzK : (extChartAt I x).symm z ∈ closure K) :
    iteratedFDerivWithin ℝ i (f ∘ (extChartAt I x).symm) (extChartAt I x).target z = 0 := by
  have hc : ContinuousOn (iteratedFDerivWithin ℝ i (f ∘ (extChartAt I x).symm)
      (extChartAt I x).target) (extChartAt I x).target :=
    (contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)))
      |>.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        (isOpen_extChartAt_target x).uniqueDiffOn
  by_contra h
  -- Otherwise the derivative is nonzero near `z`, and so at a point of `K`.
  have hnhds : ∀ᶠ w in 𝓝 z, w ∈ (extChartAt I x).target ∧ iteratedFDerivWithin ℝ i
      (f ∘ (extChartAt I x).symm) (extChartAt I x).target w ≠ 0 :=
    Filter.Eventually.and (extChartAt_target_mem_nhds' hz) <|
      (hc.continuousAt (extChartAt_target_mem_nhds' hz)).eventually_ne h
  have hzs := (extChartAt I x).map_target hz
  have hψ := (continuousAt_extChartAt' (I := I) hzs).tendsto
  rw [(extChartAt I x).right_inv hz] at hψ
  obtain ⟨q, ⟨⟨hqt, hq⟩, hqs⟩, hqK⟩ := mem_closure_iff_nhds.1 hzK _
    ((hψ.eventually hnhds).and (extChartAt_source_mem_nhds' hzs))
  exact hq (hf _ hqt (by rwa [(extChartAt I x).left_inv hqs]))

/-- **A compactly supported distribution kills the functions flat along its support.** Let `T` be
supported on a set `K`. There is an `N` such that `T f = 0` for every smooth function `f` whose
derivatives of order at most `N` vanish at the points of `K` in every chart `extChartAt I x`. The
set `K` need not be closed or compact. -/
theorem exists_apply_eq_zero_of_iteratedFDerivWithin_eq_zero {K : Set M}
    {T : CompactlySupportedDistribution I M} (hT : T ∈ supportedOn K) :
    ∃ N : ℕ, ∀ f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯,
      (∀ x, ∀ z ∈ (extChartAt I x).target, (extChartAt I x).symm z ∈ K → ∀ i ≤ N,
        iteratedFDerivWithin ℝ i (f ∘ (extChartAt I x).symm) (extChartAt I x).target z = 0) →
      T f = 0 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨C, hC, hTC⟩ := T.exists_isCompact_mem_supportedOn
  obtain ⟨K', hK', hCK'⟩ := exists_compact_superset hC
  obtain ⟨t, ht⟩ := hK'.elim_finite_subcover (fun x : M ↦ (chartAt H x).source)
    (fun x ↦ (chartAt H x).open_source) fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  obtain ⟨χ, -, hχ, hχ1⟩ := exists_sum_eq_one_of_isCompact (I := I) hK'
    (fun x : t ↦ (chartAt H (x : M)).source) (fun x ↦ (chartAt H (x : M)).open_source)
    (by simpa [iUnion_subtype] using ht)
  choose N hN using fun x : t ↦ exists_apply_mul_eq_zero_of_chart isClosed_closure
    (supportedOn_mono subset_closure hT) x (χ x) (hχ x)
  refine ⟨Finset.univ.sup N, fun f hf ↦ ?_⟩
  -- Near the support of `T` the function `f` is the sum of its pieces `χ x * f`.
  have h0 : T (f - ∑ x, (χ x).toContMDiffMap * f) = 0 := by
    refine mem_supportedOn_iff.1 hTC _ fun y hy hyC ↦ ?_
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
    filter_upwards [mem_interior_iff_mem_nhds.1 (hCK' hyC)] with z hz
    have h : ∑ x, χ x z * f z = f z := by rw [← Finset.sum_mul, hχ1 z hz, one_mul]
    simpa [sub_eq_zero] using h.symm
  rw [map_sub, map_sum, sub_eq_zero] at h0
  rw [h0]
  exact Finset.sum_eq_zero fun x _ ↦ hN x f fun z hz hzK i hi ↦
    iteratedFDerivWithin_eq_zero_of_mem_closure
      (fun w hw hwK ↦ hf x w hw hwK i (hi.trans (Finset.le_sup (Finset.mem_univ x)))) hz hzK

end Manifold

/-! ### Lie groups -/

section LieGroup

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable [I.Boundaryless]

/-- **A distribution kills the functions whose invariant derivatives vanish along its support.** Let
`T` be supported on `K`. There is an `N` such that `T f = 0` whenever
`(δ_x * u) f = 0` for all `x ∈ K` and all elements `u` of the enveloping algebra of degree at most
`N` in the PBW filtration. -/
theorem exists_apply_eq_zero_of_convolutionOperator_eq_zero {K : Set G}
    {T : CompactlySupportedDistribution I G} (hT : T ∈ supportedOn K) :
    ∃ N : ℕ, ∀ f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
      (∀ u ∈ UniversalEnvelopingAlgebra.pbwFiltration ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) N, ∀ x ∈ K,
        convolutionOperator (ofEnvelopingAlgebra u) f x = 0) → T f = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_iteratedFDerivWithin_eq_zero hT
  refine ⟨N, fun f hf ↦ hN f fun x z hz hzK i hi ↦ ?_⟩
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  -- The invariant derivatives of `f` along words of length at most `N` vanish on `K`.
  have hw (w : List (Fin (Module.finrank ℝ (GroupLieAlgebra I G)))) :
      ∃ u ∈ UniversalEnvelopingAlgebra.pbwFiltration ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) w.length,
        ⇑(convolutionOperator (ofEnvelopingAlgebra u) f) = frameDerivWord I
          (fun j ↦ mulInvariantVectorField (b j)) w f := by
    induction w with
    | nil => exact ⟨1, UniversalEnvelopingAlgebra.one_mem_pbwFiltration _ _ _, by simp⟩
    | cons j w ih =>
      obtain ⟨u, hu, huf⟩ := ih
      refine ⟨_root_.UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ b j) * u, ?_, ?_⟩
      · rw [List.length_cons, add_comm]
        exact UniversalEnvelopingAlgebra.mul_mem_pbwFiltration _ _
          (UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one _ _ _) hu
      · rw [map_mul, ofEnvelopingAlgebra_ι_tmul, one_smul, map_mul, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, convolutionOperator_ofLieAlgebra, coe_smoothRightDeriv,
          huf, frameDerivWord_cons]
        ext g
        rw [frameDeriv_apply, frameDeriv_apply]
  obtain ⟨C, hC⟩ := (isLocalFrameOn_mulInvariantVectorField b)
    |>.exists_norm_iteratedFDerivWithin_extChartAt_symm_le (F := ℂ) isOpen_univ x i
      (isCompact_singleton (x := z)) (by simpa using hz)
  have := hC f f.contMDiff.contMDiffOn 0 (fun w hwi y hy ↦ ?_) z rfl
  · simpa using this
  · obtain ⟨u, hu, huf⟩ := hw w
    rw [mem_singleton_iff.1 hy, ← huf,
      hf u (UniversalEnvelopingAlgebra.pbwFiltration_mono _ _ (hwi.trans hi) hu) _ hzK, norm_zero]

/-- **The distributions supported at the identity are the image of the enveloping algebra.** -/
theorem supportedOn_singleton_one :
    supportedOn {1} = Subalgebra.toSubmodule (ofEnvelopingAlgebra (I := I) (G := G)).range := by
  refine le_antisymm (fun T hT ↦ ?_) ?_
  · obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_convolutionOperator_eq_zero hT
    have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
    obtain ⟨u, -, rfl⟩ := mem_of_forall_apply_eq_zero
      ((UniversalEnvelopingAlgebra.fg_pbwFiltration ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) N).map
        ofEnvelopingAlgebra.toLinearMap) fun f hf ↦ hN f fun u hu x hx ↦ by
          rw [mem_singleton_iff.1 hx, convolutionOperator_apply_one]
          exact hf _ (Submodule.mem_map_of_mem hu)
    exact ⟨u, rfl⟩
  · rintro _ ⟨u, rfl⟩
    exact ofEnvelopingAlgebra_mem_supportedOn u

end LieGroup

end TauCeti.CompactlySupportedDistribution
