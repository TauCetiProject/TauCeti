/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Topology
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.Analysis.LocallyConvex.Polynormable
import TauCeti.Analysis.Pseudodifferential.Manifold.Adjoint
import TauCeti.Analysis.Pseudodifferential.Quantization.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Analysis.Pseudodifferential.Symbol.Topology.ClosedGraph
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Splitting
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# The topology of pseudodifferential operators on a manifold, and continuous quantization

Let `M` be a manifold modelled on `ℝⁿ`, not necessarily compact. A classical pseudodifferential
operator `P` of order `m` on `M` is properly supported, and its compression
`u ↦ φ · (P ((ψ u) ∘ e)) ∘ e⁻¹` to a chart `e` of the maximal atlas, by cutoffs `φ` and `ψ` with
compact supports in the chart target, is the quantization of a classical symbol of order `m`. This
symbol is unique; it is the **chart compression symbol**
`OpenPartialHomeomorph.chartCompressionSymbol`, a linear function of `P`.

The classical pseudodifferential operators of order `m` carry the coarsest topology for which all
chart compression symbols are continuous, in the topology of the classical symbols given by the
seminorms of the homogeneous terms and of the remainders
(`TauCeti.classicalPseudodifferentialOperators.instTopologicalSpace`). It is the topology of the
localized coefficient and remainder seminorms, and makes the operators of order `m` a locally convex
topological vector space. If `f` and `g` have disjoint supports, then `P ↦ f P g` is continuous
into the classical pseudodifferential operators of every order `m'`
(`TauCeti.classicalPseudodifferentialOperators.continuous_mulLeft_comp_comp_mulLeft_of_disjoint`).
Being defined by compressions with compactly supported cutoffs, the topology does not control the
supports of the kernels of a family of operators. If `n ≠ 0`, the chart compression symbols
determine the operator, and the topology is Hausdorff
(`TauCeti.classicalPseudodifferentialOperators.instT2Space`): two points of `M` lie in the source of
one chart of the maximal atlas, so the compressions also see the off-diagonal parts of an operator.
Moreover, `P ↦ (P u)(x)` is then continuous for every compactly supported `u` and every point `x`:
`(P u)(x)` is a finite sum of values of chart quantizations of chart compression symbols of `P`.

## Continuity of the formal adjoint

Let `μ` be a measure on `M` with a smooth positive density. If `Q y` is a formal adjoint of `P y`
for `μ` and `y ↦ P y` is a continuous family of operators of order `m`, then so is `y ↦ Q y`
(`TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_integral_inner_eq`). In a chart,
the symbol of a compression of `Q y` is the weighted adjoint of the symbol of a compression of
`P y`, with cutoffs and a weight that do not depend on `y`, and the weighted adjoint of classical
symbols is continuous with its homogeneous terms and remainders. The manifold need not be compact,
and no completeness of the space of operators is used.

## Automatic continuity

The classical symbols form a Fréchet space, and a symbol is determined by its quantization. By the
closed graph theorem, a linear map from a Fréchet space `A` to the classical pseudodifferential
operators of order `m` is continuous as soon as `a ↦ (L a) f (x)` is continuous for every smooth
function `f` and every point `x`
(`TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_continuous_apply`). For
instance, the chart quantization `Op_e(a)` depends continuously on the classical symbol `a`
(`OpenPartialHomeomorph.chartQuantizationCLM`): the symbol of `Op_e(a)` in any other chart depends
continuously on `a` in every coefficient and remainder seminorm. No estimate of the change of
coordinates enters beyond the invariance of the class.

## A continuous quantization of principal symbols

On a σ-compact manifold there is a linear map `Q` from the smooth positively homogeneous functions
of degree `m` on the cotangent bundle to the classical pseudodifferential operators of order `m`
with `σ_m(Q(s)) = s`: the patched quantization `TauCeti.patchedPrincipalSymbolQuantization` over
chart cutoffs whose squares sum to `1`. A family `y ↦ Q(s y)` is continuous exactly when the
readings of the symbols `s y` in all charts, localized by cutoffs, are continuous in the `C^∞`
seminorms on compact sets of positions times the unit sphere of frequencies. So every such
continuous family of principal symbols, for instance a homotopy of elliptic symbols, lifts to a
continuous family of operators `P y = Q(s y) + P₀ - Q(s y₀)` starting at any prescribed operator
`P₀` with principal symbol `s y₀`.

## Main results

* `TauCeti.classicalPseudodifferentialOperators.continuous_iff`: a family of operators is continuous
  exactly when all its chart compression symbols are. The version for convergence along a filter is
  `TauCeti.classicalPseudodifferentialOperators.tendsto_nhds_iff`.
* `TauCeti.classicalPseudodifferentialOperators.eq_zero_of_forall_chartCompressionSymbol_eq_zero`
  and `TauCeti.classicalPseudodifferentialOperators.instT2Space`: if `n ≠ 0`, an operator is
  determined by its chart compression symbols, and the topology is Hausdorff.
* `TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_continuous_apply`: the
  automatic continuity of linear maps from Fréchet spaces.
* `OpenPartialHomeomorph.chartQuantizationCLM`: the chart quantization as a continuous linear map.
* `continuous_mulLeft_comp_comp_mulLeft_complexCutoffPullback` (in the namespace
  `TauCeti.classicalPseudodifferentialOperators`): `φ P(y) ψ` is a continuous family when the
  chart compression symbols of `P(y)` by `φ` and `ψ` are.
* `TauCeti.classicalPseudodifferentialOperators.continuous_apply_of_hasCompactSupport`: the values
  `(P u)(x)` on compactly supported functions `u` depend continuously on the operator `P`.
* `TauCeti.classicalPseudodifferentialOperators.continuous_mulLeft_comp`,
  `TauCeti.classicalPseudodifferentialOperators.continuous_comp_mulLeft`: multiplication by a smooth
  function on either side is continuous.
* `TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_apply_eq_finsum`: a locally
  finite sum of continuous families is continuous; for patched quantizations this is
  `TauCeti.continuous_patchedQuantization`.
* `TauCeti.classicalPseudodifferentialOperators.continuous_mulLeft_comp_comp_mulLeft_of_disjoint`:
  for `f` and `g` with disjoint supports, `P ↦ f P g` is continuous into the classical
  pseudodifferential operators of every order.
* `TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_isCompact`: continuity of a
  family of operators is local in the inputs and the outputs, and so is convergence along a filter
  (`TauCeti.classicalPseudodifferentialOperators.tendsto_of_forall_isCompact`).
* `TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_integral_inner_eq`: formal
  adjoints depend continuously on the operator.
* `continuous_chartHomogeneousSymbol_classicalPrincipalSymbol` (in the namespace
  `TauCeti.classicalPseudodifferentialOperators`): the principal symbol depends continuously on the
  operator.
* `TauCeti.continuous_patchedPrincipalSymbolQuantization`: the patched quantization `Q(s y)` of a
  family of principal symbols is continuous when the chart readings of `s y` are.
* `TauCeti.exists_linearMap_classicalPrincipalSymbolLinearMap_eq_and_continuous_iff`: a linear
  quantization `Q` with `σ_m(Q(s)) = s` on a σ-compact manifold, for which `y ↦ Q(s y)` is
  continuous exactly when the chart readings of `s y` are.
* `TauCeti.exists_continuous_classicalPrincipalSymbolLinearMap_eq`: continuous families of
  principal symbols lift to continuous families of operators with a prescribed initial value.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.7,
  Definition 18.1.20 and Theorem 18.1.17.
* R. B. Melrose, *Introduction to Microlocal Analysis*, §5.3.
* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 2.15 (the closed graph theorem).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap Topology

variable {n : ℕ} {m : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

namespace TauCeti

namespace classicalPseudodifferentialOperators

open OpenPartialHomeomorph

/-! ### The topology -/

section Topology

/-- The topology of the classical pseudodifferential operators of order `m`: the coarsest one for
which the symbols of all compressions to charts of the maximal atlas are continuous, in the topology
of the coefficient and remainder seminorms of the classical symbols of order `m`. -/
instance instTopologicalSpace :
    TopologicalSpace (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  ⨅ (e : OpenPartialHomeomorph M (CoordinateSpace n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
    .induced (e.chartCompressionSymbol he φ ψ) inferInstance

instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  isTopologicalAddGroup_iInf fun e ↦ isTopologicalAddGroup_iInf fun he ↦
    isTopologicalAddGroup_iInf fun φ ↦ isTopologicalAddGroup_iInf fun ψ ↦
      isTopologicalAddGroup_induced (e.chartCompressionSymbol he φ ψ)

/-- Addition is continuous. This is stated separately from `instIsTopologicalAddGroup`, whose
addition comes from the additive group structure of the linear maps: instance search does not
identify it with the addition of a submodule. -/
instance instContinuousAdd :
    ContinuousAdd (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  continuousAdd_iInf fun e ↦ continuousAdd_iInf fun he ↦ continuousAdd_iInf fun φ ↦
    continuousAdd_iInf fun ψ ↦ continuousAdd_induced (e.chartCompressionSymbol he φ ψ)

instance instContinuousSMul :
    ContinuousSMul ℂ (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  continuousSMul_iInf fun e ↦ continuousSMul_iInf fun he ↦ continuousSMul_iInf fun φ ↦
    continuousSMul_iInf fun ψ ↦ continuousSMul_induced (e.chartCompressionSymbol he φ ψ)

instance instLocallyConvexSpace :
    LocallyConvexSpace ℝ (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  .iInf fun e ↦ .iInf fun he ↦ .iInf fun φ ↦ .iInf fun ψ ↦
    .induced ((e.chartCompressionSymbol he φ ψ).restrictScalars ℝ)

/-- The uniform structure of the additive group of the classical pseudodifferential operators of
order `m`. -/
instance instUniformSpace :
    UniformSpace (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance instIsUniformAddGroup :
    IsUniformAddGroup (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  isUniformAddGroup_of_addCommGroup

instance instPolynormableSpace :
    PolynormableSpace ℂ (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  (polynormableSpace_iff_locallyConvexSpace ℂ _).2 (locallyConvexSpace_RCLike_iff.2 inferInstance)

variable {X : Type*} [TopologicalSpace X]

/-- **Continuous families of pseudodifferential operators.** A family of classical
pseudodifferential operators of order `m` is continuous exactly when the symbols of all its chart
compressions are continuous families of classical symbols. -/
theorem continuous_iff {P : X → classicalPseudodifferentialOperators (n := n) (M := M) m} :
    Continuous P ↔ ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
      Continuous fun y ↦ e.chartCompressionSymbol he φ ψ (P y) := by
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- **Convergence of pseudodifferential operators.** A family of classical pseudodifferential
operators of order `m` converges to `P₀` along a filter exactly when the symbols of all its chart
compressions converge to those of `P₀`. -/
theorem tendsto_nhds_iff {Y : Type*} {l : Filter Y}
    {P : Y → classicalPseudodifferentialOperators (n := n) (M := M) m}
    {P₀ : classicalPseudodifferentialOperators (n := n) (M := M) m} :
    Tendsto P l (𝓝 P₀) ↔ ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
      Tendsto (fun y ↦ e.chartCompressionSymbol he φ ψ (P y)) l
        (𝓝 (e.chartCompressionSymbol he φ ψ P₀)) := by
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

/-- The symbol of a chart compression depends continuously on the operator. -/
theorem continuous_chartCompressionSymbol {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    Continuous (e.chartCompressionSymbol (m := m) he φ ψ) :=
  continuous_iff.1 continuous_id e he φ ψ

end Topology

/-! ### The Hausdorff property -/

section Separation

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NeZero n]

/-- **The chart compression symbols determine the operator.** On a manifold modelled on `ℝⁿ`,
`n ≠ 0`, a classical pseudodifferential operator all of whose chart compression symbols vanish is
zero. Each piece `ρ P τ` between cutoffs in two charts splits into pieces `φᵢ P ψᵢ` in single
charts, and these are chart quantizations of compression symbols. Since `P` is properly supported,
`P u` at a point only depends on `u` on a compact set, where finitely many chart cutoffs add up
to `1`. -/
theorem eq_zero_of_forall_chartCompressionSymbol_eq_zero
    {P : classicalPseudodifferentialOperators (n := n) (M := M) m}
    (hP : ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), e.chartCompressionSymbol he φ ψ P = 0) :
    P = 0 := by
  -- Every piece `ρ P τ` between cutoffs in charts vanishes.
  have hloc {e : OpenPartialHomeomorph M (CoordinateSpace n)}
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (ρ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
      (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
      LinearMap.mulLeft ℂ (e.complexCutoffPullback he ρ 1) ∘ₗ P.val ∘ₗ
        LinearMap.mulLeft ℂ (e'.complexCutoffPullback he' τ 1) = 0 := by
    obtain ⟨ι, _, e'', he'', φ, ψ, h⟩ :=
      exists_forall_mulLeft_comp_comp_mulLeft_eq_sum_mulLeft_comp_comp_mulLeft he ρ he' τ
    obtain ⟨φ', hφ'⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) φ
    obtain ⟨ψ', hψ'⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ
    rw [h P.val]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← (e'' i).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he'' i)
      (quantizeSchwartzValue_chartCompressionSymbol (he'' i) (φ i) (ψ i) P) (hφ' i) (hψ' i),
      hP, chartQuantization_zero]
  refine Subtype.ext (LinearMap.ext fun u ↦ ContMDiffMap.ext fun x ↦ ?_)
  -- `P u` at `x` only depends on `u` on a compact set `K`; chart cutoffs `ρₖ` add up to `1` at `x`
  -- and chart cutoffs `τₗ` add up to `1` on `K`.
  obtain ⟨K, hK, hPK⟩ := (mem_classicalPseudodifferentialOperators_iff.1 P.property).1
    |>.exists_isCompact_forall_eqOn (isCompact_singleton (x := x))
  obtain ⟨N, c, ρ, hρ⟩ := (isCompact_singleton (x := x)).exists_sum_cutoffPullback_eq_one
    (E := CoordinateSpace n)
  obtain ⟨N', c', τ, hτ⟩ := hK.exists_sum_cutoffPullback_eq_one (E := CoordinateSpace n)
  have hu : EqOn ((∑ l, (chartAt (CoordinateSpace n) (c' l)).complexCutoffPullback
      (IsManifold.chart_mem_maximalAtlas (c' l)) (τ l) 1 * u :
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)) u K := fun y hy ↦ by
    simp [complexCutoffPullback_one_apply, ← Finset.sum_mul, ← Complex.ofReal_sum, hτ y hy]
  have hx : ∑ k, (chartAt (CoordinateSpace n) (c k)).complexCutoffPullback
      (IsManifold.chart_mem_maximalAtlas (c k)) (ρ k) 1 x = 1 := by
    simp [complexCutoffPullback_one_apply, ← Complex.ofReal_sum, hρ x rfl]
  rw [← hPK _ _ hu rfl, ← one_mul (P.val _ x), ← hx, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  simpa using congr($(hloc (IsManifold.chart_mem_maximalAtlas (c k)) (ρ k)
    (IsManifold.chart_mem_maximalAtlas (c' l)) (τ l)) u x)

/-- On a manifold modelled on `ℝⁿ`, `n ≠ 0`, the topology of the classical pseudodifferential
operators of order `m` is Hausdorff: distinct operators differ in some chart compression symbol. -/
instance instT2Space : T2Space (classicalPseudodifferentialOperators (n := n) (M := M) m) where
  t2 P Q hPQ := by
    obtain ⟨e, he, φ, ψ, h⟩ : ∃ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
        e.chartCompressionSymbol he φ ψ P ≠ e.chartCompressionSymbol he φ ψ Q := by
      by_contra! h
      exact hPQ (sub_eq_zero.1 (eq_zero_of_forall_chartCompressionSymbol_eq_zero
        fun e he φ ψ ↦ by rw [map_sub, h, sub_self]))
    exact separated_by_continuous (continuous_chartCompressionSymbol he φ ψ) h

end Separation

/-! ### Automatic continuity of linear maps from Fréchet spaces -/

/-- **Automatic continuity.** Let `L` be a linear map from a Fréchet space `A`, or more generally a
complete metrizable topological vector space, to the classical pseudodifferential operators of order
`m`. If `a ↦ (L a) f (x)` is continuous for every smooth function `f` and every point `x`, then `L`
is continuous: the symbol of `L a` in every chart depends continuously on `a` in every coefficient
and remainder seminorm. This is the closed graph theorem, since the classical symbols form a Fréchet
space and a symbol is determined by the values of its quantization. -/
theorem continuous_of_forall_continuous_apply {A : Type*} [AddCommGroup A] [Module ℂ A]
    [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated]
    [T0Space A] [ContinuousSMul ℂ A]
    (L : A →ₗ[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m)
    (hL : ∀ f x, Continuous fun a ↦ (L a).val f x) : Continuous L := by
  refine continuous_iff.2 fun e he φ ψ ↦
    ClassicalSymbol.continuous_of_forall_continuous_quantizeSchwartzValue
      ((e.chartCompressionSymbol he φ ψ).comp L) fun u _ x ↦ ?_
  -- The quantization of the symbol of the compression of `L a` is that compression.
  simp only [LinearMap.comp_apply, quantizeSchwartzValue_chartCompressionSymbol,
    complexChartCompression_apply]
  exact (hL _ _).const_smul (φ x)

/-! ### Continuity is local -/

section Local

/-- **Convergence is local.** Classical pseudodifferential operators `Q y` of order `m` converge to
`Q₀` if, for all compact sets `K` and `K'`, there are convergent operators `R y → R₀` such that `R₀`
and eventually `R y` have the same outputs over `K'` as `Q₀` and `Q y` on all inputs supported in
`K`. -/
theorem tendsto_of_forall_isCompact {Y : Type*} {l : Filter Y}
    {Q : Y → classicalPseudodifferentialOperators (n := n) (M := M) m}
    {Q₀ : classicalPseudodifferentialOperators (n := n) (M := M) m}
    (h : ∀ K K' : Set M, IsCompact K → IsCompact K' →
      ∃ (R : Y → classicalPseudodifferentialOperators (n := n) (M := M) m)
        (R₀ : classicalPseudodifferentialOperators (n := n) (M := M) m), Tendsto R l (𝓝 R₀) ∧
        (∀ᶠ y in l, ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, tsupport f ⊆ K →
          EqOn ((Q y).val f) ((R y).val f) K') ∧
        ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, tsupport f ⊆ K →
          EqOn (Q₀.val f) (R₀.val f) K') : Tendsto Q l (𝓝 Q₀) := by
  refine tendsto_nhds_iff.2 fun e he φ ψ ↦ ?_
  -- The compression by `φ` and `ψ` only sees outputs over `K'` of inputs supported in `K`.
  have key {A B : classicalPseudodifferentialOperators (n := n) (M := M) m}
      (hAB : ∀ f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, tsupport f ⊆ e.symm '' tsupport ψ →
        EqOn (A.val f) (B.val f) (e.symm '' tsupport φ)) :
      e.chartCompressionSymbol he φ ψ A = e.chartCompressionSymbol he φ ψ B := by
    refine (chartCompressionSymbol_eq_iff he φ ψ).2 fun u x ↦ ?_
    rw [quantizeSchwartzValue_chartCompressionSymbol, complexChartCompression_apply,
      complexChartCompression_apply]
    by_cases hx : φ x = 0
    · simp [hx]
    · rw [hAB _ (tsupport_complexCutoffPullback_subset he ψ _) ⟨x, subset_tsupport _ hx, rfl⟩]
  obtain ⟨R, R₀, hR, hQR, hQR₀⟩ :=
    h _ _ (e.isCompact_symm_image_tsupport ψ) (e.isCompact_symm_image_tsupport φ)
  rw [key hQR₀]
  exact (tendsto_nhds_iff.1 hR e he φ ψ).congr' (hQR.mono fun y hy ↦ (key hy).symm)

/-- **Continuity is local.** A family `Q` of classical pseudodifferential operators of order `m` is
continuous if, for all compact sets `K` and `K'`, some continuous family `R` has the same outputs
over `K'` as `Q` on all inputs supported in `K`. -/
theorem continuous_of_forall_isCompact {X : Type*} [TopologicalSpace X]
    {Q : X → classicalPseudodifferentialOperators (n := n) (M := M) m}
    (h : ∀ K K' : Set M, IsCompact K → IsCompact K' →
      ∃ R : X → classicalPseudodifferentialOperators (n := n) (M := M) m, Continuous R ∧
        ∀ y (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯), tsupport f ⊆ K → ∀ x ∈ K',
          (Q y).val f x = (R y).val f x) : Continuous Q :=
  continuous_iff_continuousAt.2 fun y₀ ↦ tendsto_of_forall_isCompact fun K K' hK hK' ↦
    let ⟨R, hR, hQR⟩ := h K K' hK hK'
    ⟨R, R y₀, hR.tendsto y₀, .of_forall hQR, hQR y₀⟩

end Local

/-! ### Continuity of the operations -/

section Operations

variable {X : Type*} [TopologicalSpace X]

/-- Multiplication on the left by a smooth function, `P ↦ g P`, is continuous. -/
theorem continuous_mulLeft_comp (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    Continuous fun P : classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      (⟨_, mulLeft_comp_mem_classicalPseudodifferentialOperators P.property g⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  continuous_iff.2 fun e he φ ψ ↦ by
    simp only [chartCompressionSymbol_mulLeft_comp]
    have h₁ := continuous_chartCompressionSymbol (m := m) he
      (chartPartCutoff he g Complex.reCLM φ) ψ
    have h₂ := continuous_chartCompressionSymbol (m := m) he
      (chartPartCutoff he g Complex.imCLM φ) ψ
    fun_prop

/-- Multiplication on the right by a smooth function, `P ↦ P g`, is continuous. -/
theorem continuous_comp_mulLeft (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    Continuous fun P : classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      (⟨_, comp_mulLeft_mem_classicalPseudodifferentialOperators P.property g⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  continuous_iff.2 fun e he φ ψ ↦ by
    simp only [chartCompressionSymbol_comp_mulLeft]
    have h₁ := continuous_chartCompressionSymbol (m := m) he
      φ (chartPartCutoff he g Complex.reCLM ψ)
    have h₂ := continuous_chartCompressionSymbol (m := m) he
      φ (chartPartCutoff he g Complex.imCLM ψ)
    fun_prop

/-- **Locally finite sums of continuous families.** Let `Pᵢ(y)` be classical pseudodifferential
operators of order `m` with outputs supported in the sets `Sᵢ` of a locally finite family, depending
continuously on `y`. If `Q(y)` is a classical pseudodifferential operator of order `m` with
`Q(y) = ∑ᵢ Pᵢ(y)`, then `Q(y)` depends continuously on `y`: a chart compression only sees finitely
many terms. -/
theorem continuous_of_forall_apply_eq_finsum {ι : Type*} {S : ι → Set M} (hS : LocallyFinite S)
    {P : X → ι → classicalPseudodifferentialOperators (n := n) (M := M) m}
    (hsupp : ∀ y i f, tsupport ((P y i).val f) ⊆ S i) (hP : ∀ i, Continuous fun y ↦ P y i)
    {Q : X → classicalPseudodifferentialOperators (n := n) (M := M) m}
    (hQ : ∀ y f x, (Q y).val f x = ∑ᶠ i, (P y i).val f x) : Continuous Q := by
  refine continuous_iff.2 fun e he φ ψ ↦ ?_
  have hK := e.isCompact_symm_image_tsupport φ
  have h (y : X) : e.chartCompressionSymbol he φ ψ (Q y) =
      ∑ i ∈ (hS.finite_nonempty_inter_compact hK).toFinset,
        e.chartCompressionSymbol he φ ψ (P y i) := by
    rw [← map_sum]
    refine chartCompressionSymbol_congr he φ ψ fun f x hx ↦ ?_
    rw [hQ, finsum_eq_sum_of_support_subset _ fun i hi ↦
      (hS.finite_nonempty_inter_compact hK).mem_toFinset.2
        ⟨x, hsupp y i f (subset_tsupport _ hi), hx⟩]
    simp
  simp only [h]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_chartCompressionSymbol he φ ψ).comp (hP i)

/-- **Off-diagonal pieces are continuous in every order.** If the smooth functions `f` and `g` have
disjoint supports, then `P ↦ f P g` is continuous from the classical pseudodifferential operators of
order `m` to those of any order `m'`. -/
theorem continuous_mulLeft_comp_comp_mulLeft_of_disjoint
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hfg : Disjoint (tsupport f) (tsupport g))
    (m' : ℝ) :
    Continuous fun P : classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      (⟨_, smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m'
        (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators P.property hfg)⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m') := by
  refine continuous_iff.2 fun e he φ ψ ↦ ?_
  have hsm (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :=
    mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators P.property hfg
  -- The chart symbols of `f P g` in the operators of order `m` are continuous and smoothing.
  refine ClassicalSymbol.continuous_of_isSmoothing_of_coefficient_eq
    ((continuous_chartCompressionSymbol he φ ψ).comp
      ((continuous_mulLeft_comp f).comp (continuous_comp_mulLeft g)))
    (fun P ↦ isSmoothing_of_eq_complexChartCompression (hsm P) he
      (quantizeSchwartzValue_chartCompressionSymbol he φ ψ _)) fun P ↦ ?_
  refine Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦ funext fun x ↦ ?_
  simp only [Function.comp_apply, quantizeSchwartzValue_chartCompressionSymbol]

/-- **The principal symbol depends continuously on the operator**: every chart reading of
`σ_m(P)`, localized by a cutoff `θ`, is a continuous function of `P` with values in the homogeneous
symbols of degree `m`. -/
theorem continuous_chartHomogeneousSymbol_classicalPrincipalSymbol
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    Continuous fun P : classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      e.chartHomogeneousSymbol he θ (classicalPrincipalSymbolLinearMap n M m P).property := by
  -- The reading is the principal symbol of the compression by `θ` and a cutoff equal to `1` on the
  -- support of `θ`.
  obtain ⟨θ', hθ', -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) θ.hasCompactSupport.isCompact θ.tsupport_subset
  refine (ClassicalSymbol.continuous_principal.comp
    (continuous_chartCompressionSymbol he θ θ')).congr fun P ↦
      HomogeneousSymbol.ext <| funext fun ⟨y, η⟩ ↦ ?_
  rw [chartHomogeneousSymbol_coefficient, chartCotangentSymbol_apply, Function.comp_apply,
    coe_classicalPrincipalSymbolLinearMap_apply]
  by_cases hy : θ y = 0
  · -- The compression vanishes at `y`, and with it its symbol and principal symbol.
    rw [ClassicalSymbol.coefficient_principal_eq_zero_of_forall _
      (coefficient_chartCompressionSymbol_eq_zero he θ θ' P hy), hy, Complex.ofReal_zero, zero_mul]
    exact (zero_smul ℂ _).symm
  · have hyt : y ∈ tsupport θ := subset_tsupport _ hy
    have h := coefficient_principal_eq_classicalPrincipalSymbol P.property he θ θ'
      (quantizeSchwartzValue_chartCompressionSymbol he θ θ' P)
      (e.map_target (θ.tsupport_subset hyt)) η
    rwa [e.right_inv (θ.tsupport_subset hyt), hθ'.self_of_nhdsSet y hyt, mul_one] at h

/-- **Formal adjoints depend continuously on the operator.** Let `μ` be a measure on `M` with a
smooth positive density, and let `Q y` be a formal adjoint of `P y` for `μ`, for two families of
classical pseudodifferential operators of order `m`. If `y ↦ P y` is continuous, then so is
`y ↦ Q y`. The manifold need not be compact. -/
theorem continuous_of_forall_integral_inner_eq [MeasurableSpace M] {μ : Measure M}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    {P Q : X → classicalPseudodifferentialOperators (n := n) (M := M) m} (hP : Continuous P)
    (hPQ : ∀ y, ∀ u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, inner ℂ ((P y).val u x) (v x) ∂μ = ∫ x, inner ℂ (u x) ((Q y).val v x) ∂μ) :
    Continuous Q := by
  refine continuous_iff.2 fun e he φ ψ ↦ ?_
  obtain ⟨χ, φ', ψ', -, hψ', hadj⟩ :=
    exists_forall_quantizeSchwartzValue_weightedAdjoint_eq_complexChartCompression he hμ φ ψ
  -- The symbols of the compressions of `P y` by `χ` and `φ'` vanish outside the support of `χ`.
  have hχ (y : X) (x : CoordinateSpace n) (hx : x ∉ tsupport χ) :
      ∀ ξ, (e.chartCompressionSymbol he χ φ' (P y)).toSymbol.coefficient (x, ξ) = 0 :=
    coefficient_chartCompressionSymbol_eq_zero he χ φ' (P y) (image_eq_zero_of_notMem_tsupport hx)
  exact (((continuous_chartCompressionSymbol he χ φ').comp hP).classicalSymbol_weightedAdjoint
    χ.hasCompactSupport.isCompact hχ contDiff_const
      (fun _ ↦ ContinuousLinearMap.isInvertible_id) hψ').congr fun y ↦
    ((chartCompressionSymbol_eq_iff he φ ψ).2 (hadj (hPQ y) _
      (quantizeSchwartzValue_chartCompressionSymbol he χ φ' (P y)))).symm

end Operations

end classicalPseudodifferentialOperators

end TauCeti

/-! ### Chart quantizations and patched quantizations -/

open TauCeti

/-- The values of the chart quantization `Op_e(a)`, localized by cutoffs `φ` and `ψ`, depend
continuously on the symbol `a`. -/
theorem OpenPartialHomeomorph.continuous_chartQuantization_apply
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (p : M) :
    Continuous fun a : ClassicalSymbol n ℂ ℂ m ↦ e.chartQuantization he φ ψ a f p := by
  by_cases hp : p ∈ e.source
  · simp only [e.chartQuantization_apply_of_mem he φ ψ _ f
      (cutoffPushforwardSchwartz_apply he ψ f) hp]
    exact ((Symbol.continuous_quantizeSchwartzValue_apply _ _).comp
      ClassicalSymbol.continuous_toSymbol).const_smul (φ (e p))
  · simpa only [e.chartQuantization_apply_of_notMem he φ ψ _ f hp] using continuous_const

/-- The chart quantization `a ↦ Op_e(a)`, localized by cutoffs `φ` and `ψ`, as a continuous linear
map from the classical symbols of order `m` to the classical pseudodifferential operators of order
`m`. In every other chart, the symbol of `Op_e(a)` depends continuously on `a` in all coefficient
and remainder seminorms. -/
def OpenPartialHomeomorph.chartQuantizationCLM {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ClassicalSymbol n ℂ ℂ m →L[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m :=
  let L : ClassicalSymbol n ℂ ℂ m →ₗ[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m :=
    { toFun a := ⟨e.chartQuantization he φ ψ a,
        e.chartQuantization_mem_classicalPseudodifferentialOperators he φ ψ a⟩
      map_add' a b := Subtype.ext (e.chartQuantization_add he φ ψ a b)
      map_smul' c a := Subtype.ext (e.chartQuantization_smul he φ ψ c a) }
  { L with
    cont := classicalPseudodifferentialOperators.continuous_of_forall_continuous_apply L fun f p ↦
      e.continuous_chartQuantization_apply he φ ψ f p }

@[simp]
theorem OpenPartialHomeomorph.coe_chartQuantizationCLM_apply
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n ℂ ℂ m) :
    (e.chartQuantizationCLM he φ ψ a : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) = e.chartQuantization he φ ψ a :=
  (rfl)

namespace TauCeti.classicalPseudodifferentialOperators

/-- **Localized pieces depend continuously on their symbols.** If the chart compression symbols of
the operators `P(y)` by cutoffs `φ` and `ψ` in a chart are a continuous family, then so are the
operators `φ P(y) ψ`. -/
theorem continuous_mulLeft_comp_comp_mulLeft_complexCutoffPullback
    {X : Type*} [TopologicalSpace X] {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {P : X → classicalPseudodifferentialOperators (n := n) (M := M) m}
    (hP : Continuous fun y ↦ e.chartCompressionSymbol he φ ψ (P y)) :
    Continuous fun y ↦ (⟨_, mulLeft_comp_mem_classicalPseudodifferentialOperators
      (comp_mulLeft_mem_classicalPseudodifferentialOperators (P y).property
        (e.complexCutoffPullback he ψ 1)) (e.complexCutoffPullback he φ 1)⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m) := by
  obtain ⟨φ₁, ψ₁, h⟩ :=
    e.exists_forall_chartQuantization_chartCompressionSymbol_eq (m := m) he φ ψ
  exact ((e.chartQuantizationCLM he φ₁ ψ₁).continuous.comp hP).congr fun y ↦ Subtype.ext <|
    (e.coe_chartQuantizationCLM_apply he φ₁ ψ₁ _).trans (h (P y))

end TauCeti.classicalPseudodifferentialOperators

/-- **Patched quantizations depend continuously on the symbols.** If the classical symbols `aᵢ(y)`
of order `m` depend continuously on `y`, for every `i`, then so does their patched quantization
`∑ᵢ (φᵢ · Op(aᵢ(y)) (ψᵢ · (· ∘ eᵢ⁻¹))) ∘ eᵢ`, a properly supported operator on a manifold which need
not be compact. -/
theorem TauCeti.continuous_patchedQuantization {ι X : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : (i : ι) → 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hS : LocallyFinite fun i ↦ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)))
    {a : X → ι → ClassicalSymbol n ℂ ℂ m} (ha : ∀ i, Continuous fun y ↦ a y i) :
    Continuous fun y ↦ (⟨patchedQuantization he φ ψ (a y) hS,
      patchedQuantization_mem_classicalPseudodifferentialOperators he φ ψ (a y) hS⟩ :
        classicalPseudodifferentialOperators (n := n) (M := M) m) := by
  have hsupp (y : X) (i : ι) (f) : tsupport (((e i).chartQuantizationCLM (he i) (φ i) (ψ i)
      (a y i)).val f) ⊆ (e i).symm '' (tsupport (φ i) ∪ tsupport (ψ i)) :=
    ((e i).tsupport_chartQuantization_subset (he i) _ _ _ f).trans (image_mono subset_union_left)
  exact classicalPseudodifferentialOperators.continuous_of_forall_apply_eq_finsum hS hsupp
    (fun i ↦ ((e i).chartQuantizationCLM (he i) (φ i) (ψ i)).continuous.comp (ha i))
    fun y f x ↦ patchedQuantization_apply he φ ψ (a y) hS f x

namespace TauCeti

/-! ### Values of operators -/

namespace classicalPseudodifferentialOperators

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NeZero n]

/-- **The values of an operator depend continuously on it.** For a compactly supported smooth
function `u` and a point `x`, the value `(P u)(x)` is a continuous function of the classical
pseudodifferential operator `P` of order `m`. -/
theorem continuous_apply_of_hasCompactSupport
    {u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hu : HasCompactSupport u) (x : M) :
    Continuous fun P : classicalPseudodifferentialOperators (n := n) (M := M) m ↦ P.val u x := by
  -- For cutoffs `f = 1` at `x` and `g = 1` on the support of `u`, split `f P g` into chart
  -- quantizations of chart compression symbols `aᵢ` of `P`: `P u (x) = ∑ᵢ Op_{eᵢ}(aᵢ) u (x)`.
  obtain ⟨f, hfc, hf⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiffMap_one_nhds_hasCompactSupport
      𝓘(ℝ, CoordinateSpace n)
  obtain ⟨g, hgc, hg⟩ :=
    hu.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨ι, _, e, he, φ, ψ, φ₁, ψ₁, hsplit⟩ :=
    exists_forall_mulLeft_comp_comp_mulLeft_eq_sum_chartQuantization (m := m)
      (ContMDiffMap.hasCompactSupport_ofReal.2 hfc) (ContMDiffMap.hasCompactSupport_ofReal.2 hgc)
  have hgu : ContMDiffMap.ofReal g * u = u := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun y hy ↦ hg.self_of_nhdsSet y (subset_tsupport _ hy)
  have hfx : f x = 1 := hf.self_of_nhdsSet x rfl
  have h (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
      P.val u x = ∑ i, (e i).chartQuantization (he i) (φ₁ i) (ψ₁ i)
        ((e i).chartCompressionSymbol (he i) (φ i) (ψ i) P) u x := by
    have hP := congrArg (fun T ↦ T u x) (hsplit P)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.ofReal_apply, hfx, Complex.ofReal_one, one_mul, hgu] at hP
    rw [hP, LinearMap.sum_apply, ContMDiffMap.coe_sum, Finset.sum_apply]
  simp only [h]
  exact continuous_finsetSum _ fun i _ ↦
    ((e i).continuous_chartQuantization_apply (he i) (φ₁ i) (ψ₁ i) u x).comp
      (continuous_chartCompressionSymbol (he i) (φ i) (ψ i))

end classicalPseudodifferentialOperators

/-! ### Continuity of the quantization of principal symbols -/

section Quantization

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {X : Type*} [TopologicalSpace X]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The patched quantization of principal symbols is continuous.** If the readings of the
principal symbols `s y` in the charts `eᵢ`, cut off by `θᵢ`, depend continuously on `y` as
homogeneous symbols, that is, in the `C^∞` seminorms on compact sets of positions times the unit
sphere of frequencies, then the operators `Q(s y) = ∑ᵢ χᵢ Op(aᵢ(y)) χᵢ` depend continuously on
`y`. -/
theorem continuous_patchedPrincipalSymbolQuantization {ι : Type*}
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (χ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (hS : LocallyFinite fun i ↦ (e i).symm '' tsupport (χ i))
    (χ₀ : FrequencyCutoff (CoordinateSpace n)) {s : X → homogeneousCotangentSymbols n M m}
    (hs : ∀ i, Continuous fun y ↦ (e i).chartHomogeneousSymbol (he i) (θ i) (s y).property) :
    Continuous fun y ↦ patchedPrincipalSymbolQuantization m he χ θ hS χ₀ (s y) :=
  (continuous_patchedQuantization he χ χ (by simpa only [union_self] using hS)
    fun i ↦ (ClassicalSymbol.continuous_ofHomogeneous χ₀).comp (hs i)).congr fun y ↦
      Subtype.ext (coe_patchedPrincipalSymbolQuantization_apply he χ θ hS χ₀ (s y)).symm

variable (n M m) in
/-- **A continuous linear quantization of principal symbols by properly supported operators.** On a
σ-compact manifold, which need not be compact, there is a linear map `Q` from the smooth positively
homogeneous functions of degree `m` on the cotangent bundle to the classical pseudodifferential
operators of order `m` that inverts the principal symbol map, `σ_m(Q(s)) = s`, and is continuous
with continuous inverse: a family `y ↦ Q(s y)` is continuous, in all localized coefficient and
remainder seminorms, exactly when the readings of `s y` in all charts, localized by cutoffs, are
continuous families of homogeneous symbols, in the `C^∞` seminorms on compact sets of positions
times the unit sphere of frequencies. -/
theorem exists_linearMap_classicalPrincipalSymbolLinearMap_eq_and_continuous_iff
    [SigmaCompactSpace M] :
    ∃ Q : homogeneousCotangentSymbols n M m →ₗ[ℂ]
        classicalPseudodifferentialOperators (n := n) (M := M) m,
      (∀ s, classicalPrincipalSymbolLinearMap n M m (Q s) = s) ∧
      ∀ {X : Type*} [TopologicalSpace X] {s : X → homogeneousCotangentSymbols n M m},
        Continuous (fun y ↦ Q (s y)) ↔
          ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
            (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
            (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
            Continuous fun y ↦ e.chartHomogeneousSymbol he θ (s y).property := by
  obtain ⟨ι, e, he, χ, θ, hS, hθ, hsq⟩ :=
    exists_locallyFinite_finsum_sq_cutoffPullback_eq_one_and_eq_one_on_tsupport
      (CoordinateSpace n) M
  have hQ := classicalPrincipalSymbolLinearMap_patchedPrincipalSymbolQuantization (m := m) he χ θ
    hS default hθ hsq
  refine ⟨patchedPrincipalSymbolQuantization m he χ θ hS default, hQ, fun {X _ s} ↦
    ⟨fun h e he θ ↦ ?_, fun h ↦ continuous_patchedPrincipalSymbolQuantization he χ θ hS default
      fun i ↦ h _ (he i) (θ i)⟩⟩
  -- Conversely, the principal symbol depends continuously on the operator.
  refine ((open classicalPseudodifferentialOperators in
    continuous_chartHomogeneousSymbol_classicalPrincipalSymbol he θ).comp h).congr fun y ↦ ?_
  simp only [Function.comp_apply, hQ]

/-- **Continuous lifts of families of principal symbols, with a prescribed initial value.** On a
σ-compact manifold, let `y ↦ s y` be a family of smooth positively homogeneous functions of degree
`m` on the cotangent bundle whose readings in all charts, localized by cutoffs, depend continuously
on `y`, for instance a homotopy of principal symbols. Every classical pseudodifferential operator
`P₀` of order `m` with principal symbol `s y₀` extends to a continuous family of classical
pseudodifferential operators `P y` of order `m` with principal symbols `s y` and `P y₀ = P₀`. It is
`P y = Q(s y) + P₀ - Q(s y₀)` for the continuous linear quantization `Q` of
`TauCeti.exists_linearMap_classicalPrincipalSymbolLinearMap_eq_and_continuous_iff`. -/
theorem exists_continuous_classicalPrincipalSymbolLinearMap_eq [SigmaCompactSpace M]
    {s : X → homogeneousCotangentSymbols n M m}
    (hs : ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
      (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)),
      Continuous fun y ↦ e.chartHomogeneousSymbol he θ (s y).property)
    {y₀ : X} {P₀ : classicalPseudodifferentialOperators (n := n) (M := M) m}
    (hP₀ : classicalPrincipalSymbolLinearMap n M m P₀ = s y₀) :
    ∃ P : X → classicalPseudodifferentialOperators (n := n) (M := M) m, Continuous P ∧
      (∀ y, classicalPrincipalSymbolLinearMap n M m (P y) = s y) ∧ P y₀ = P₀ := by
  obtain ⟨Q, hQ, hQc⟩ :=
    exists_linearMap_classicalPrincipalSymbolLinearMap_eq_and_continuous_iff n m M
  have hQs : Continuous fun y ↦ Q (s y) := hQc.2 hs
  refine ⟨fun y ↦ Q (s y) + (P₀ + (-1 : ℂ) • Q (s y₀)), hQs.add continuous_const, fun y ↦ ?_, ?_⟩
  · simp only [map_add, map_smul, hQ, hP₀]
    module
  · module

end Quantization

end TauCeti
