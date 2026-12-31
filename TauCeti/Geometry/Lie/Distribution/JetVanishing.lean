/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Distribution.EnvelopingAlgebra
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.RingTheory.Finiteness.Subalgebra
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

## Main definitions

* `TauCeti.CompactlySupportedDistribution.orderLEOne`: the span of `δ_1` and of the derivatives at
  the identity. Its powers describe the filtration of the enveloping algebra by degree.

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

private theorem complexPairing_inChart (T : CompactlySupportedDistribution I M) (x : M)
    (φ : 𝓓(extChartTargetOpens I x, ℂ)) :
    (inChart T x).complexPairing φ = T (extendChartCLM I x φ) := by
  rw [complexPairing_apply]
  conv_rhs =>
    rw [← TestFunction.postcompCLM_re_add_I_smul_im φ, map_add, map_smul, map_add, map_smul]
  rfl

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
  change T (extendChartCLM I x φ) = 0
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

/-- **A compactly supported distribution kills the functions flat along its support.** -/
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

variable (I G) in
/-- The span of the point mass at the identity and of the derivatives at the identity: the
distributions supported at `1` of order at most one. Its powers are the image of the filtration of
the enveloping algebra by degree. -/
def orderLEOne : Submodule ℂ (CompactlySupportedDistribution I G) :=
  Submodule.span ℂ (insert 1 (range (ofLieAlgebra (I := I) (G := G))))

variable (I G) in
theorem orderLEOne_def :
    orderLEOne I G = Submodule.span ℂ (insert 1 (range (ofLieAlgebra (I := I) (G := G)))) :=
  (rfl)

theorem one_mem_orderLEOne : 1 ∈ orderLEOne I G :=
  Submodule.subset_span (mem_insert _ _)

theorem ofLieAlgebra_mem_orderLEOne (X : GroupLieAlgebra I G) : ofLieAlgebra X ∈ orderLEOne I G :=
  Submodule.subset_span (.inr ⟨X, rfl⟩)

/-- The space `orderLEOne I G` is finite-dimensional, since the Lie algebra is. -/
theorem fg_orderLEOne : (orderLEOne I G).FG := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  refine Submodule.fg_def.2 ⟨insert 1 (range (ofLieAlgebra (I := I) (G := G) ∘ b)),
    (finite_range _).insert 1, le_antisymm (Submodule.span_mono
      (insert_subset_insert (range_comp_subset_range _ _))) (Submodule.span_le.2 ?_)⟩
  rintro _ (rfl | ⟨X, rfl⟩)
  · exact Submodule.subset_span (mem_insert _ _)
  · rw [← b.sum_repr X, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_smul, ← Complex.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, rfl⟩))

/-- The powers of `orderLEOne I G` lie in the image of the enveloping algebra. -/
theorem orderLEOne_pow_le_range (n : ℕ) :
    orderLEOne I G ^ n ≤ Subalgebra.toSubmodule (ofEnvelopingAlgebra (I := I) (G := G)).range := by
  let S := (ofEnvelopingAlgebra (I := I) (G := G)).range
  have h : orderLEOne I G ≤ Subalgebra.toSubmodule S := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨X, rfl⟩)
    · exact one_mem S
    · exact ⟨UniversalEnvelopingAlgebra.ι ℂ (1 ⊗ₜ X), by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ofEnvelopingAlgebra_ι_tmul, one_smul]⟩
  induction n with
  | zero => rw [pow_zero, Submodule.one_le]; exact one_mem S
  | succ n ih =>
    rw [pow_succ]
    exact Submodule.mul_le.2 fun u hu v hv ↦ mul_mem (S := Subalgebra _ _) (ih hu) (h hv)

/-- A point mass moves past the powers of `orderLEOne I G`, by the adjoint covariance of the
derivatives at the identity. -/
theorem span_delta_mul_orderLEOne_pow_le (g : G) (n : ℕ) :
    Submodule.span ℂ {delta g} * orderLEOne I G ^ n ≤
      orderLEOne I G ^ n * Submodule.span ℂ {delta g} := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Submodule.span ℂ {delta g} * orderLEOne I G ≤
        orderLEOne I G * Submodule.span ℂ {delta g} := by
      rw [orderLEOne, Submodule.span_mul_span, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, rfl, _, rfl | ⟨X, rfl⟩, rfl⟩
      · exact Submodule.subset_span ⟨1, mem_insert _ _, _, rfl, by simp⟩
      · exact Submodule.subset_span ⟨_, .inr ⟨_, rfl⟩, _, rfl, (delta_mul_ofLieAlgebra g X).symm⟩
    calc _ = (Submodule.span ℂ {delta g} * orderLEOne I G ^ n) * orderLEOne I G := by
          rw [pow_succ, mul_assoc]
      _ ≤ orderLEOne I G ^ n * (Submodule.span ℂ {delta g} * orderLEOne I G) := by
          rw [← mul_assoc]; exact mul_le_mul_left ih _
      _ ≤ _ := by rw [pow_succ, mul_assoc]; exact mul_le_mul_right h _

variable [I.Boundaryless]

/-- **A distribution kills the functions whose invariant derivatives vanish along its support.** Let
`T` be supported on `K`. There is an `N` such that `T f = 0` whenever
`(δ_x * u) f = 0` for all `x ∈ K` and all `u` in the image of the elements of degree at most `N` of
the enveloping algebra. -/
theorem exists_apply_eq_zero_of_convolutionOperator_eq_zero {K : Set G}
    {T : CompactlySupportedDistribution I G} (hT : T ∈ supportedOn K) :
    ∃ N : ℕ, ∀ f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
      (∀ u ∈ orderLEOne I G ^ N, ∀ x ∈ K, convolutionOperator u f x = 0) → T f = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_iteratedFDerivWithin_eq_zero hT
  refine ⟨N, fun f hf ↦ hN f fun x z hz hzK i hi ↦ ?_⟩
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  -- The invariant derivatives of `f` along words of length at most `N` vanish on `K`.
  have hw (w : List (Fin (Module.finrank ℝ (GroupLieAlgebra I G)))) :
      ∃ u ∈ orderLEOne I G ^ w.length, ⇑(convolutionOperator u f) =
        frameDerivWord I (fun j ↦ mulInvariantVectorField (b j)) w f := by
    induction w with
    | nil =>
      refine ⟨1, ?_, by simp⟩
      rw [List.length_nil, pow_zero]
      exact Submodule.one_le.1 le_rfl
    | cons j w ih =>
      obtain ⟨u, hu, huf⟩ := ih
      refine ⟨ofLieAlgebra (b j) * u, ?_, ?_⟩
      · rw [List.length_cons, pow_succ']
        exact Submodule.mul_mem_mul (ofLieAlgebra_mem_orderLEOne _) hu
      · rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          convolutionOperator_ofLieAlgebra, coe_smoothRightDeriv, huf, frameDerivWord_cons]
        ext g
        rw [frameDeriv_apply, frameDeriv_apply]
  obtain ⟨C, hC⟩ := (isLocalFrameOn_mulInvariantVectorField b)
    |>.exists_norm_iteratedFDerivWithin_extChartAt_symm_le (F := ℂ) isOpen_univ x i
      (isCompact_singleton (x := z)) (by simpa using hz)
  have := hC f f.contMDiff.contMDiffOn 0 (fun w hwi y hy ↦ ?_) z rfl
  · simpa using this
  · obtain ⟨u, hu, huf⟩ := hw w
    have h1 : 1 ≤ orderLEOne I G := Submodule.one_le.2 one_mem_orderLEOne
    rw [mem_singleton_iff.1 hy, ← huf, hf u (pow_le_pow_right₀ h1 (hwi.trans hi) hu) _ hzK,
      norm_zero]

/-- **The distributions supported at the identity are the image of the enveloping algebra.** -/
theorem supportedOn_singleton_one :
    supportedOn {1} = Subalgebra.toSubmodule (ofEnvelopingAlgebra (I := I) (G := G)).range := by
  refine le_antisymm (fun T hT ↦ ?_) ?_
  · obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_convolutionOperator_eq_zero hT
    have hfg : (orderLEOne I G ^ N).FG := Submodule.FG.pow fg_orderLEOne N
    refine orderLEOne_pow_le_range N (mem_of_forall_apply_eq_zero hfg fun f hf ↦
      hN f fun u hu x hx ↦ ?_)
    rw [mem_singleton_iff.1 hx, convolutionOperator_apply_one]
    exact hf u hu
  · rintro _ ⟨u, rfl⟩
    exact ofEnvelopingAlgebra_mem_supportedOn u

end LieGroup

end TauCeti.CompactlySupportedDistribution
