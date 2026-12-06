/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.BoundedContinuous
import TauCeti.Analysis.Sobolev.W1p.Infinity
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The trace of `W^{1,∞}` on a bounded Lipschitz domain

Let `Ω` be a bounded Lipschitz domain and let `σ` be normalized Euclidean Hausdorff measure of the
boundary dimension, restricted to `frontier Ω`. For `1 ≤ p < ∞` the trace operator
`W^{1,p}(Ω) → Lᵖ(frontier Ω, σ)` is determined by its values on functions smooth up to the
boundary, which are dense in `W^{1,p}(Ω)`. At `p = ∞` they are not dense, and this file
constructs the trace from the Lipschitz representative instead.

## Open sets with an extension operator

The construction only needs a bounded linear extension operator
`X : W^{1,∞}(Ω) → W^{1,∞}(F)`, a right inverse of restriction, on an open subset `Ω` of a
finite-dimensional real inner product space `F` with an additive Haar measure. On the whole space
the bounded continuous representative of a `W^{1,∞}` function has Lipschitz constant at most the
essential supremum of its gradient (`TauCeti.W1p.lipschitzWith_boundedContinuousRepresentativeL`),
so every `u ∈ W^{1,∞}(Ω)` agrees almost everywhere on `Ω` with a function on `F` which is
Lipschitz with constant `‖X‖ ‖u‖` and bounded by `‖X‖ ‖u‖`
(`TauCeti.W1p.exists_lipschitzWith_ae_eq_of_restrictL_comp_eq_id`). For every measure `σ` carried
by `closure Ω`, taking the class of this representative gives a bounded linear operator
`W^{1,∞}(Ω) → L^∞(σ)` sending each `u` with a representative `f` continuous on `closure Ω` to `f`
(`TauCeti.W1p.exists_traceTop_of_restrictL_comp_eq_id`). Any operator with this property

* is the only one (`TauCeti.W1p.eq_of_restrictL_comp_eq_id`);
* does not increase the essential supremum of the value
  (`TauCeti.W1p.norm_apply_le_of_restrictL_comp_eq_id`);
* commutes with multiplication by a smooth function bounded together with its gradient
  (`TauCeti.W1p.apply_contDiffSMul_ae_of_restrictL_comp_eq_id`);
* when `σ` is carried by `frontier Ω`, vanishes on the closure `W^{1,p}_0(Ω)` of the test functions
  (`TauCeti.W1p.w1p0Submodule_le_ker_of_ae_mem_frontier`, at every exponent `p`), and at
  `p = ∞` on a strictly larger subspace when `Ω` is bounded and nonempty
  (`TauCeti.W1p.w1p0Submodule_lt_ker_of_ae_mem_frontier`): the distance to the complement of `Ω`
  has zero trace but stays at distance at least `1` from `W^{1,∞}_0(Ω)`
  (`TauCeti.W1p.one_le_dist_of_value_ae_eq_infDist_compl`).

## Bounded Lipschitz domains

Bounded Lipschitz domains carry extension operators at every exponent, so they have a **trace
operator at the infinite exponent** with all of the above properties, in two settings.

* In the model space `ℝ × E`, for the global predicate `Set.IsLipschitzDomainWith`, Lebesgue
  measure and normalized `dim E`-dimensional Hausdorff measure on the frontier,
  `TauCeti.W1p.frontierTraceTop : W^{1,∞}(Ω) →L[ℝ] L^∞(frontier Ω)`, from the extension operator
  `TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith`. It agrees with the traces
  `TauCeti.W1p.frontierTrace` at the finite exponents: on the bounded set `Ω`,
  `W^{1,∞}(Ω) ⊆ W^{1,p}(Ω)`, and the `W^{1,p}` trace of `u` is its `W^{1,∞}` trace
  (`TauCeti.W1p.frontierTrace_ae_eq_frontierTraceTop`).
* In a finite-dimensional real inner product space `F`, for the intrinsic predicate
  `Set.IsLipschitzDomain`, an arbitrary additive Haar measure and normalized
  `(dim F - 1)`-dimensional Hausdorff measure on the frontier,
  `TauCeti.W1p.frontierTraceTopOfIsLipschitzDomain : W^{1,∞}(Ω) →L[ℝ] L^∞(frontier Ω)`, from the
  extension operator `TauCeti.W1p.exists_extensionL_of_isLipschitzDomain`. It agrees with the
  traces `TauCeti.W1p.frontierTraceOfIsLipschitzDomain` at the finite exponents
  (`TauCeti.W1p.frontierTraceOfIsLipschitzDomain_ae_eq_frontierTraceTopOfIsLipschitzDomain`).
  This is the setting of boundary-value problems on Euclidean domains such as
  `EuclideanSpace ℝ (Fin (n + 1))`.

Unlike for `p < ∞`, where the kernel of the trace is exactly `W^{1,p}_0(Ω)`
(`TauCeti.W1p.ker_frontierTrace`, `TauCeti.W1p.ker_frontierTraceOfIsLipschitzDomain`), at `p = ∞`
it is strictly larger than `W^{1,∞}_0(Ω)` for every nonempty `Ω`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.5 (traces) and §5.8.2, Theorems 4
  and 5 (`W^{1,∞}` functions are Lipschitz).
* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., §3, for the distinction between
  zero trace and approximation by test functions at the infinite exponent.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

/-! ### Open sets with an extension operator -/

section Extension

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}
  {σ : Measure F} {X : W1p mu Ω ∞ →L[ℝ] W1p mu (⊤ : Opens F) ∞}

/-- Every `u ∈ W^{1,∞}(Ω)` has a representative continuous on `closure Ω`, when `Ω` carries an
extension operator. -/
private theorem exists_continuousOn_ae_eq_of_restrictL_comp_eq_id
    (hX : (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω ∞))
    (u : W1p mu Ω ∞) :
    ∃ f : F → ℝ, ContinuousOn f (closure (Ω : Set F)) ∧
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f := by
  obtain ⟨f, hf, -, hu⟩ := W1p.exists_lipschitzWith_ae_eq_of_restrictL_comp_eq_id hX u
  exact ⟨f, hf.continuous.continuousOn, hu⟩

/-- **Existence of the trace at the infinite exponent.** On an open set `Ω` with a bounded linear
extension operator from `W^{1,∞}(Ω)` to `W^{1,∞}` of the whole space, and for every measure `σ`
carried by `closure Ω`, there is a bounded linear operator `W^{1,∞}(Ω) → L^∞(σ)` sending every
function continuous up to the boundary to its restriction. -/
theorem W1p.exists_traceTop_of_restrictL_comp_eq_id
    (hX : (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω ∞))
    (hσ : ∀ᵐ x ∂σ, x ∈ closure (Ω : Set F)) :
    ∃ T : W1p mu Ω ∞ →L[ℝ] Lp ℝ ∞ σ,
      ∀ (u : W1p mu Ω ∞) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
        W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f := by
  choose g hglip hgbd hgae using W1p.exists_lipschitzWith_ae_eq_of_restrictL_comp_eq_id hX
  have hmem (u : W1p mu Ω ∞) : MemLp (g u) ∞ σ :=
    memLp_top_of_bound (hglip u).continuous.aestronglyMeasurable _ (ae_of_all _ (hgbd u))
  -- Two functions continuous on `closure Ω` and almost everywhere equal on `Ω` agree on the
  -- closure, which carries `σ`.
  have hg (u : W1p mu Ω ∞) (f : F → ℝ) (hf : ContinuousOn f (closure (Ω : Set F)))
      (hu : W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f) : (hmem u).toLp (g u) =ᵐ[σ] f := by
    have heq : EqOn (g u) f (closure (Ω : Set F)) :=
      (Measure.eqOn_open_of_ae_eq ((hgae u).symm.trans hu) Ω.isOpen
        (hglip u).continuous.continuousOn (hf.mono subset_closure)).of_subset_closure
          (hglip u).continuous.continuousOn hf subset_closure subset_rfl
    filter_upwards [(hmem u).coeFn_toLp, hσ] with x hx hxc
    rw [hx]
    exact heq hxc
  let T : W1p mu Ω ∞ →ₗ[ℝ] Lp ℝ ∞ σ :=
    { toFun := fun u ↦ (hmem u).toLp (g u)
      map_add' := fun u v ↦ by
        refine Lp.ext ((hg _ _ ((hglip u).continuous.add (hglip v).continuous).continuousOn
          ((W1p.value_add_ae u v).trans ((hgae u).add (hgae v)))).trans ?_)
        filter_upwards [Lp.coeFn_add ((hmem u).toLp (g u)) ((hmem v).toLp (g v)),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp] with x hx hu hv
        simp only [hx, Pi.add_apply, hu, hv]
      map_smul' := fun c u ↦ by
        refine Lp.ext ((hg _ _ ((hglip u).continuous.const_smul c).continuousOn
          ((W1p.value_smul_ae c u).trans ((hgae u).const_smul c))).trans ?_)
        filter_upwards [Lp.coeFn_smul c ((hmem u).toLp (g u)), (hmem u).coeFn_toLp]
          with x hx hu
        simp only [RingHom.id_apply, hx, Pi.smul_apply, hu] }
  refine ⟨T.mkContinuous ‖X‖ fun u ↦ Lp.norm_le_of_ae_bound_top (by positivity) ?_, hg⟩
  filter_upwards [(hmem u).coeFn_toLp] with x hx
  simpa [T, hx] using hgbd u x

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Uniqueness of the trace at the infinite exponent.** On an open set `Ω` with a bounded linear
extension operator from `W^{1,∞}(Ω)` to `W^{1,∞}` of the whole space, two bounded linear operators
`W^{1,∞}(Ω) → L^q(σ)` that send every function continuous up to the boundary to its restriction
are equal. -/
theorem W1p.eq_of_restrictL_comp_eq_id
    (hX : (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω ∞))
    {T T' : W1p mu Ω ∞ →L[ℝ] Lp ℝ q σ}
    (hT : ∀ (u : W1p mu Ω ∞) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f)
    (hT' : ∀ (u : W1p mu Ω ∞) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T' u =ᵐ[σ] f) :
    T = T' := by
  ext1 u
  obtain ⟨f, hf, hu⟩ := exists_continuousOn_ae_eq_of_restrictL_comp_eq_id hX u
  exact Lp.ext ((hT u f hf hu).trans (hT' u f hf hu).symm)

open scoped ContDiff Gradient in
/-- **The trace at the infinite exponent commutes with smooth bounded multiplication.** On an open
set `Ω` with a bounded linear extension operator from `W^{1,∞}(Ω)` to `W^{1,∞}` of the whole
space, let `T : W^{1,∞}(Ω) → L^q(σ)` send every function continuous up to the boundary to its
restriction. Then `T (ψ u) = ψ T u` almost everywhere for `σ`, for every smooth `ψ` bounded
together with its gradient on `Ω`. -/
theorem W1p.apply_contDiffSMul_ae_of_restrictL_comp_eq_id
    (hX : (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω ∞))
    {T : W1p mu Ω ∞ →L[ℝ] Lp ℝ q σ}
    (hT : ∀ (u : W1p mu Ω ∞) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f)
    {ψ : F → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω ∞) :
    T (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[σ] fun x ↦ ψ x * T u x := by
  obtain ⟨f, hf, hu⟩ := exists_continuousOn_ae_eq_of_restrictL_comp_eq_id hX u
  have hprod := Filter.EventuallyEq.trans (W1p.value_contDiffSMul_ae hψ hM hψM hgM u)
    (Filter.EventuallyEq.rfl.smul hu)
  exact (hT _ _ (hψ.continuous.continuousOn.mul hf) hprod).trans
    (Filter.EventuallyEq.rfl.mul (hT u f hf hu).symm)

/-- **The trace at the infinite exponent does not increase the essential supremum.** On an open
set `Ω` with a bounded linear extension operator from `W^{1,∞}(Ω)` to `W^{1,∞}` of the whole
space, let `T : W^{1,∞}(Ω) → L^∞(σ)`, for a measure `σ` carried by `closure Ω`, send every
function continuous up to the boundary to its restriction. Then `‖T u‖ ≤ ‖u‖_{L^∞(Ω)}`. -/
theorem W1p.norm_apply_le_of_restrictL_comp_eq_id
    (hX : (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω ∞))
    (hσ : ∀ᵐ x ∂σ, x ∈ closure (Ω : Set F)) {T : W1p mu Ω ∞ →L[ℝ] Lp ℝ ∞ σ}
    (hT : ∀ (u : W1p mu Ω ∞) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f)
    (u : W1p mu Ω ∞) :
    ‖T u‖ ≤ ‖W1p.value u‖ := by
  obtain ⟨f, hf, -, hu⟩ := W1p.exists_lipschitzWith_ae_eq_of_restrictL_comp_eq_id hX u
  have hc : IsClosed {x | ‖f x‖ ≤ ‖W1p.value u‖} :=
    isClosed_le hf.continuous.norm continuous_const
  -- The bound holds almost everywhere on `Ω`, hence on `closure Ω` by continuity.
  have hbound : ∀ᵐ x ∂mu, x ∈ Ω → ‖f x‖ ≤ ‖W1p.value u‖ := by
    apply (ae_restrict_iff' Ω.isOpen.measurableSet).1
    filter_upwards [hu, Lp.ae_norm_le_norm_top (W1p.value u)] with x hx hnorm
    exact hx ▸ hnorm
  have hclosure : closure (Ω : Set F) ⊆ {x | ‖f x‖ ≤ ‖W1p.value u‖} :=
    closure_minimal ((Ω.isOpen.subset_closure_of_ae_le
      (t := {x | ‖f x‖ ≤ ‖W1p.value u‖}) hbound).trans hc.closure_subset) hc
  apply Lp.norm_le_of_ae_bound_top (norm_nonneg _)
  filter_upwards [hT u f hf.continuous.continuousOn hu, hσ] with x hx hxc
  rw [hx]
  exact hclosure hxc

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ F] in
/-- **A function continuous up to the boundary and vanishing on it has zero trace.** Let
`T : W^{1,p}(Ω) → L^q(σ)`, for a measure `σ` carried by `frontier Ω`, send every function
continuous up to the boundary to its restriction. If `u ∈ W^{1,p}(Ω)` agrees almost everywhere on
`Ω` with a function `f` continuous on `closure Ω` that vanishes on `frontier Ω`, then `T u = 0`. -/
theorem W1p.apply_eq_zero_of_ae_mem_frontier (hσ : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set F))
    {T : W1p mu Ω p →L[ℝ] Lp ℝ q σ}
    (hT : ∀ (u : W1p mu Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f)
    {u : W1p mu Ω p} {f : F → ℝ} (hf : ContinuousOn f (closure (Ω : Set F)))
    (hu : W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f)
    (hf0 : ∀ x ∈ frontier (Ω : Set F), f x = 0) :
    T u = 0 := by
  refine Lp.ext ((hT u f hf hu).trans ?_)
  filter_upwards [hσ, (Lp.coeFn_zero ℝ q σ).symm] with x hxF hx0
  rw [← hx0]
  exact hf0 x hxF

/-- **Functions in `W^{1,p}_0(Ω)` have zero trace.** A bounded linear operator
`T : W^{1,p}(Ω) → L^q(σ)`, for a measure `σ` carried by `frontier Ω`, that sends every function
continuous up to the boundary to its restriction vanishes on the closure `W^{1,p}_0(Ω)` of the
test functions. -/
theorem W1p.w1p0Submodule_le_ker_of_ae_mem_frontier (hσ : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set F))
    {T : W1p mu Ω p →L[ℝ] Lp ℝ q σ}
    (hT : ∀ (u : W1p mu Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f) :
    (w1p0Submodule mu Ω p : Submodule ℝ (W1p mu Ω p)) ≤ LinearMap.ker T.toLinearMap := by
  -- The kernel is closed, so it suffices to treat test functions supported in `Ω`.
  intro u hu
  refine w1p0Submodule_subset_of_isClosed T.isClosed_ker (fun φ ↦ ?_) hu
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  -- A test function supported in the open set `Ω` vanishes on its frontier.
  exact W1p.apply_eq_zero_of_ae_mem_frontier hσ hT φ.continuous.continuousOn
    (W1p.value_ofTestFunctionₗ_ae φ) fun x hxF ↦ image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hxF).2 (φ.tsupport_subset hxs)

/-- **The kernel of the trace at the infinite exponent is larger than `W^{1,∞}_0(Ω)`.** Let `Ω` be
a nonempty bounded open subset of a nontrivial space, and let `T : W^{1,∞}(Ω) → L^q(σ)`, for a
measure `σ` carried by `frontier Ω`, send every function continuous up to the boundary to its
restriction. Then the closure `W^{1,∞}_0(Ω)` of the test functions is a proper subspace of the
kernel of `T`: the distance to the complement of `Ω` has zero trace but does not lie in
`W^{1,∞}_0(Ω)`. -/
theorem W1p.w1p0Submodule_lt_ker_of_ae_mem_frontier [Nontrivial F]
    (hσ : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set F)) {T : W1p mu Ω ∞ →L[ℝ] Lp ℝ q σ}
    (hT : ∀ (u : W1p mu Ω ∞) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f)
    (hb : IsBounded (Ω : Set F)) (hne : (Ω : Set F).Nonempty) :
    (w1p0Submodule mu Ω ∞ : Submodule ℝ (W1p mu Ω ∞)) < LinearMap.ker T.toLinearMap := by
  refine lt_of_le_of_ne (W1p.w1p0Submodule_le_ker_of_ae_mem_frontier hσ hT) fun heq ↦ ?_
  obtain ⟨u, hu⟩ := W1p.exists_value_ae_eq_infDist_compl (mu := mu) hb
  have hker : u ∈ LinearMap.ker T.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    -- The distance to the complement vanishes on the frontier, which lies outside `Ω`.
    exact W1p.apply_eq_zero_of_ae_mem_frontier hσ hT
      (lipschitz_infDist_pt _).continuous.continuousOn hu fun x hxF ↦
        infDist_zero_of_mem (Ω.isOpen.frontier_eq ▸ hxF).2
  refine W1p.notMem_w1p0Submodule_of_value_ae_eq_infDist_compl hne
    (fun h ↦ NormedSpace.unbounded_univ ℝ F (h ▸ hb)) hu ?_
  rw [← heq] at hker
  exact hker

end Extension

/-! ### Bounded Lipschitz domains of the model space -/

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- A bounded Lipschitz domain of the model space carries an extension operator on `W^{1,∞}`. -/
private theorem exists_restrictL_comp_eq_id_of_isLipschitzDomainWith
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ X : W1p volume Ω ∞ →L[ℝ] W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) ∞,
      (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p volume Ω ∞) := by
  obtain ⟨X, hX, _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := ∞) hΩ hb
  exact ⟨X, hX⟩

/-- **Lipschitz representatives on a bounded Lipschitz domain.** There is a constant `C` such that
every `u ∈ W^{1,∞}(Ω)` agrees almost everywhere on `Ω` with a function on `ℝ × E` which is
Lipschitz with constant `C ‖u‖` and bounded by `C ‖u‖`. -/
theorem W1p.exists_lipschitzWith_ae_eq_of_isLipschitzDomainWith
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C : ℝ≥0, ∀ u : W1p volume Ω ∞, ∃ f : WithLp 2 (ℝ × E) → ℝ,
      LipschitzWith (C * ‖u‖₊) f ∧ (∀ x, ‖f x‖ ≤ C * ‖u‖) ∧
        W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f := by
  obtain ⟨X, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomainWith hΩ hb
  exact ⟨‖X‖₊, W1p.exists_lipschitzWith_ae_eq_of_restrictL_comp_eq_id hX⟩

/-- **Existence of the trace at the infinite exponent.** On a bounded Lipschitz domain there is a
bounded linear operator `W^{1,∞}(Ω) → L^∞(frontier Ω)`, for normalized Euclidean Hausdorff measure
on the frontier, sending every function continuous up to the boundary to its restriction to the
frontier. -/
theorem W1p.exists_frontierTraceTop
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ T : W1p volume Ω ∞ →L[ℝ] Lp ℝ ∞ ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))),
      ∀ (u : W1p volume Ω ∞) (f : WithLp 2 (ℝ × E) → ℝ),
        ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))) →
        W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f →
        T u =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f := by
  obtain ⟨_, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomainWith hΩ hb
  exact W1p.exists_traceTop_of_restrictL_comp_eq_id hX
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hx ↦ frontier_subset_closure hx)

/-- **The trace operator at the infinite exponent** of a bounded Lipschitz domain,
`W^{1,∞}(Ω) → L^∞(frontier Ω)` for normalized `dim E`-dimensional Euclidean Hausdorff measure on
the frontier. It is characterized by `TauCeti.W1p.frontierTraceTop_ae_eq_of_continuousOn` and
`TauCeti.W1p.eq_frontierTraceTop`: it sends every `u` with a representative continuous on
`closure Ω` to the restriction of that representative to the frontier. -/
def W1p.frontierTraceTop (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    W1p volume Ω ∞ →L[ℝ] Lp ℝ ∞ ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))) :=
  (W1p.exists_frontierTraceTop hΩ hb).choose

/-- **The trace of a function continuous up to the boundary is its boundary restriction.** If
`u ∈ W^{1,∞}(Ω)` agrees almost everywhere on `Ω` with a function `f` continuous on `closure Ω`,
then the trace of `u` is `f` almost everywhere on the frontier for surface measure. -/
theorem W1p.frontierTraceTop_ae_eq_of_continuousOn
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω ∞}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) :
    W1p.frontierTraceTop hΩ hb u =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f :=
  (W1p.exists_frontierTraceTop hΩ hb).choose_spec u f hf hu

/-- Every `W^{1,∞}` class has a globally Lipschitz, bounded continuous representative whose
boundary values give its `L∞` trace. -/
theorem W1p.exists_lipschitzWith_ae_eq_frontierTraceTop
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω ∞) :
    ∃ (f : WithLp 2 (ℝ × E) →ᵇ ℝ) (K : ℝ≥0), LipschitzWith K f ∧
      (W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f) ∧
      (W1p.frontierTraceTop hΩ hb u =ᵐ[
        (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f) := by
  obtain ⟨C, hC⟩ := W1p.exists_lipschitzWith_ae_eq_of_isLipschitzDomainWith hΩ hb
  obtain ⟨f, hf, hbound, hu⟩ := hC u
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous _ hbound,
    C * ‖u‖₊, ?_⟩
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  exact ⟨hf, hu, W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf.continuous.continuousOn hu⟩

open scoped ContDiff Gradient in
/-- The `L∞` trace commutes with multiplication by a smooth function bounded together
with its gradient on the domain. -/
theorem W1p.frontierTraceTop_contDiffSMul_ae
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (u : W1p volume Ω ∞) :
    W1p.frontierTraceTop hΩ hb (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ ψ x * W1p.frontierTraceTop hΩ hb u x := by
  obtain ⟨_, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomainWith hΩ hb
  exact W1p.apply_contDiffSMul_ae_of_restrictL_comp_eq_id hX
    (fun _ _ hf hu ↦ W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf hu) hψ hM hψM hgM u

/-- Taking the boundary trace does not increase the essential supremum of the value. -/
theorem W1p.norm_frontierTraceTop_le
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω ∞) :
    ‖W1p.frontierTraceTop hΩ hb u‖ ≤ ‖W1p.value u‖ := by
  obtain ⟨_, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomainWith hΩ hb
  exact W1p.norm_apply_le_of_restrictL_comp_eq_id hX
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hx ↦ frontier_subset_closure hx)
    (fun _ _ hf hu ↦ W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf hu) u

/-- The `L∞` trace has operator norm at most one in the Sobolev norm. -/
theorem W1p.opNorm_frontierTraceTop_le
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ‖W1p.frontierTraceTop hΩ hb‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using (W1p.norm_frontierTraceTop_le hΩ hb u).trans (W1p.norm_value_le u)

/-- **Uniqueness of the trace at the infinite exponent.** A bounded linear operator
`W^{1,∞}(Ω) → L^∞(frontier Ω)` sending every function continuous up to the boundary to its
restriction to the frontier is the trace operator. -/
theorem W1p.eq_frontierTraceTop (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (T : W1p volume Ω ∞ →L[ℝ] Lp ℝ ∞ ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))))
    (hT : ∀ (u : W1p volume Ω ∞) (f : WithLp 2 (ℝ × E) → ℝ),
      ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))) →
      W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f →
      T u =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] f) :
    T = W1p.frontierTraceTop hΩ hb := by
  obtain ⟨_, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomainWith hΩ hb
  exact W1p.eq_of_restrictL_comp_eq_id hX hT
    fun _ _ hf hu ↦ W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf hu

/-- **The trace does not depend on the Lipschitz constant** used to construct it: the trace
operators at the infinite exponent built from two Lipschitz bounds of the same bounded domain
agree. -/
theorem W1p.frontierTraceTop_eq_of_isLipschitzDomainWith {L' : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hΩ' : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L')
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    W1p.frontierTraceTop hΩ hb = W1p.frontierTraceTop hΩ' hb :=
  W1p.eq_frontierTraceTop hΩ' hb _ fun _ _ hf hu ↦
    W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf hu

/-- **Agreement with the traces at finite exponents.** If `v ∈ W^{1,p}(Ω)`, `p < ∞`, and
`u ∈ W^{1,∞}(Ω)` have the same value almost everywhere on `Ω`, then the `W^{1,p}` trace of `v` is
the `W^{1,∞}` trace of `u`. -/
theorem W1p.frontierTrace_ae_eq_frontierTraceTop {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω ∞} {v : W1p volume Ω p}
    (huv : W1p.value v =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] W1p.value u) :
    W1p.frontierTrace hp hΩ hb v =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))] W1p.frontierTraceTop hΩ hb u := by
  obtain ⟨C, hC⟩ := W1p.exists_lipschitzWith_ae_eq_of_isLipschitzDomainWith hΩ hb
  obtain ⟨f, hf, -, hu⟩ := hC u
  exact (W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb hf.continuous.continuousOn
    (huv.trans hu)).trans
      (W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf.continuous.continuousOn hu).symm

/-- The `W^{1,p}` trace of `u ∈ W^{1,∞}(Ω)`, viewed in `W^{1,p}(Ω)` for `p < ∞` through the
inclusion `TauCeti.W1p.ofExponentLE`, is its `W^{1,∞}` trace. -/
theorem W1p.frontierTrace_ofExponentLE_ae_eq_frontierTraceTop {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))] (hp : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω ∞) :
    W1p.frontierTrace hp hΩ hb (W1p.ofExponentLE le_top u) =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] W1p.frontierTraceTop hΩ hb u :=
  W1p.frontierTrace_ae_eq_frontierTraceTop hp hΩ hb
    (W1p.coeFn_value_ofExponentLE le_top u).eventuallyEq

/-- **A function continuous up to the boundary and vanishing on it has zero trace.** If
`u ∈ W^{1,∞}(Ω)` agrees almost everywhere on `Ω` with a function `f` continuous on `closure Ω`
that vanishes on `frontier Ω`, then the trace of `u` is zero. -/
theorem W1p.frontierTraceTop_eq_zero_of_continuousOn
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u : W1p volume Ω ∞}
    {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContinuousOn f (closure (Ω : Set (WithLp 2 (ℝ × E)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] f)
    (hf0 : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), f x = 0) :
    W1p.frontierTraceTop hΩ hb u = 0 :=
  W1p.apply_eq_zero_of_ae_mem_frontier (ae_restrict_mem isClosed_frontier.measurableSet)
    (fun _ _ hf hu ↦ W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf hu) hf hu hf0

/-- **Functions in `W^{1,∞}_0(Ω)` have zero trace.** -/
theorem W1p.w1p0Submodule_le_ker_frontierTraceTop
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    (w1p0Submodule volume Ω ∞ : Submodule ℝ (W1p volume Ω ∞)) ≤
      LinearMap.ker (W1p.frontierTraceTop hΩ hb).toLinearMap :=
  W1p.w1p0Submodule_le_ker_of_ae_mem_frontier (ae_restrict_mem isClosed_frontier.measurableSet)
    fun _ _ hf hu ↦ W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf hu

/-- **The kernel of the trace is larger than `W^{1,∞}_0(Ω)`.** On a nonempty bounded Lipschitz
domain, the closure `W^{1,∞}_0(Ω)` of the test functions is a proper subspace of the kernel of the
trace at the infinite exponent: the distance to the complement of `Ω` has zero trace but does not
lie in `W^{1,∞}_0(Ω)`. -/
theorem W1p.w1p0Submodule_lt_ker_frontierTraceTop
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) :
    (w1p0Submodule volume Ω ∞ : Submodule ℝ (W1p volume Ω ∞)) <
      LinearMap.ker (W1p.frontierTraceTop hΩ hb).toLinearMap :=
  W1p.w1p0Submodule_lt_ker_of_ae_mem_frontier (ae_restrict_mem isClosed_frontier.measurableSet)
    (fun _ _ hf hu ↦ W1p.frontierTraceTop_ae_eq_of_continuousOn hΩ hb hf hu) hb hne

end ModelSpace

/-! ### Bounded Lipschitz domains of a Euclidean space -/

section Intrinsic

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded Lipschitz domain of a Euclidean space carries an extension operator on `W^{1,∞}`,
for every additive Haar measure. -/
private theorem exists_restrictL_comp_eq_id_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ X : W1p mu Ω ∞ →L[ℝ] W1p mu (⊤ : Opens F) ∞,
      (W1p.restrictL le_top).comp X = ContinuousLinearMap.id ℝ (W1p mu Ω ∞) := by
  obtain ⟨X, hX, _⟩ := W1p.exists_extensionL_of_isLipschitzDomain (mu := mu) (p := ∞) hΩ hb
  exact ⟨X, hX⟩

/-- **Lipschitz representatives on a bounded Lipschitz domain of a Euclidean space.** For every
additive Haar measure `μ` there is a constant `C` such that every `u ∈ W^{1,∞}_μ(Ω)` agrees almost
everywhere on `Ω` with a function on `F` which is Lipschitz with constant `C ‖u‖` and bounded by
`C ‖u‖`. -/
theorem W1p.exists_lipschitzWith_ae_eq_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Ω ∞, ∃ f : F → ℝ,
      LipschitzWith (C * ‖u‖₊) f ∧ (∀ x, ‖f x‖ ≤ C * ‖u‖) ∧
        W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f := by
  obtain ⟨X, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomain (mu := mu) hΩ hb
  exact ⟨‖X‖₊, W1p.exists_lipschitzWith_ae_eq_of_restrictL_comp_eq_id hX⟩

/-- **Existence of the trace at the infinite exponent on a Euclidean domain.** Let `Ω` be a
bounded Lipschitz domain of a finite-dimensional real inner product space `F` and `μ` an additive
Haar measure on `F`. There is a bounded linear operator from `W^{1,∞}_μ(Ω)` to `L^∞` of the
frontier, for normalized `(dim F - 1)`-dimensional Euclidean Hausdorff measure, sending every
function continuous up to the boundary to its restriction to the frontier. -/
theorem W1p.exists_frontierTraceTop_of_isLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ T : W1p mu Ω ∞ →L[ℝ]
        Lp ℝ ∞ ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))),
      ∀ (u : W1p mu Ω ∞) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
        W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f →
        T u =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))] f := by
  obtain ⟨_, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomain (mu := mu) hΩ hb
  exact W1p.exists_traceTop_of_restrictL_comp_eq_id hX
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hx ↦ frontier_subset_closure hx)

/-- **The trace operator at the infinite exponent of a bounded Lipschitz domain** `Ω` of a
finite-dimensional real inner product space `F`, from `W^{1,∞}_μ(Ω)` for an additive Haar measure
`μ` to `L^∞` of the frontier for normalized `(dim F - 1)`-dimensional Euclidean Hausdorff measure.
It is the unique bounded operator sending every `u` with a representative continuous on
`closure Ω` to the restriction of that representative to the frontier
(`TauCeti.W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn`,
`TauCeti.W1p.eq_frontierTraceTopOfIsLipschitzDomain`). -/
def W1p.frontierTraceTopOfIsLipschitzDomain (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    W1p mu Ω ∞ →L[ℝ] Lp ℝ ∞ ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))) :=
  (W1p.exists_frontierTraceTop_of_isLipschitzDomain hΩ hb).choose

/-- **The trace of a function continuous up to the boundary is its boundary restriction.** If
`u ∈ W^{1,∞}_μ(Ω)` agrees almost everywhere on `Ω` with a function `f` continuous on `closure Ω`,
then the trace of `u` is `f` almost everywhere on the frontier for surface measure. -/
theorem W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {u : W1p mu Ω ∞}
    {f : F → ℝ} (hf : ContinuousOn f (closure (Ω : Set F)))
    (hu : W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f) :
    W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb u =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict
      (frontier (Ω : Set F))] f :=
  (W1p.exists_frontierTraceTop_of_isLipschitzDomain hΩ hb).choose_spec u f hf hu

/-- **Uniqueness of the trace at the infinite exponent.** A bounded linear operator from
`W^{1,∞}_μ(Ω)` to `L^∞` of the frontier sending every function continuous up to the boundary to
its restriction to the frontier is the trace operator. -/
theorem W1p.eq_frontierTraceTopOfIsLipschitzDomain (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F))
    (T : W1p mu Ω ∞ →L[ℝ]
      Lp ℝ ∞ ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))))
    (hT : ∀ (u : W1p mu Ω ∞) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f →
      T u =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))] f) :
    T = W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb := by
  obtain ⟨_, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomain (mu := mu) hΩ hb
  exact W1p.eq_of_restrictL_comp_eq_id hX hT
    fun _ _ hf hu ↦ W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn hΩ hb hf hu

open scoped ContDiff Gradient in
/-- **The trace commutes with smooth bounded multiplication.** The trace of `ψ u` is `ψ` times the
trace of `u`, for every smooth `ψ` bounded together with its gradient on `Ω`. -/
theorem W1p.frontierTraceTopOfIsLipschitzDomain_contDiffSMul_ae
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {ψ : F → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M) (hψM : ∀ x ∈ Ω, |ψ x| ≤ M)
    (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω ∞) :
    W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[
      (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (Ω : Set F))]
      fun x ↦ ψ x * W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb u x := by
  obtain ⟨_, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomain (mu := mu) hΩ hb
  exact W1p.apply_contDiffSMul_ae_of_restrictL_comp_eq_id hX
    (fun _ _ hf hu ↦ W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn hΩ hb hf hu)
    hψ hM hψM hgM u

/-- Taking the boundary trace does not increase the essential supremum of the value. -/
theorem W1p.norm_frontierTraceTopOfIsLipschitzDomain_le (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (u : W1p mu Ω ∞) :
    ‖W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb u‖ ≤ ‖W1p.value u‖ := by
  obtain ⟨_, hX⟩ := exists_restrictL_comp_eq_id_of_isLipschitzDomain (mu := mu) hΩ hb
  exact W1p.norm_apply_le_of_restrictL_comp_eq_id hX
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hx ↦ frontier_subset_closure hx)
    (fun _ _ hf hu ↦ W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn hΩ hb hf hu) u

/-- The `L∞` trace has operator norm at most one in the Sobolev norm. -/
theorem W1p.opNorm_frontierTraceTopOfIsLipschitzDomain_le (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    ‖(W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb : W1p mu Ω ∞ →L[ℝ] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using
      (W1p.norm_frontierTraceTopOfIsLipschitzDomain_le hΩ hb u).trans (W1p.norm_value_le u)

/-- **Agreement with the traces at finite exponents.** On a bounded Lipschitz domain of a
nontrivial finite-dimensional real inner product space, if `v ∈ W^{1,p}_μ(Ω)`, `p < ∞`, and
`u ∈ W^{1,∞}_μ(Ω)` have the same value almost everywhere on `Ω`, then the `W^{1,p}` trace of `v`
is the `W^{1,∞}` trace of `u`. -/
theorem W1p.frontierTraceOfIsLipschitzDomain_ae_eq_frontierTraceTopOfIsLipschitzDomain
    [Nontrivial F] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {u : W1p mu Ω ∞} {v : W1p mu Ω p}
    (huv : W1p.value v =ᵐ[mu.restrict (Ω : Set F)] W1p.value u) :
    W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb v =ᵐ[(μHE[finrank ℝ F - 1] : Measure F).restrict
      (frontier (Ω : Set F))] W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb u := by
  obtain ⟨C, hC⟩ := W1p.exists_lipschitzWith_ae_eq_of_isLipschitzDomain (mu := mu) hΩ hb
  obtain ⟨f, hf, -, hu⟩ := hC u
  exact (W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hΩ hb
    hf.continuous.continuousOn (huv.trans hu)).trans
      (W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn hΩ hb
        hf.continuous.continuousOn hu).symm

/-- **A function continuous up to the boundary and vanishing on it has zero trace.** If
`u ∈ W^{1,∞}_μ(Ω)` agrees almost everywhere on `Ω` with a function `f` continuous on `closure Ω`
that vanishes on `frontier Ω`, then the trace of `u` is zero. -/
theorem W1p.frontierTraceTopOfIsLipschitzDomain_eq_zero_of_continuousOn
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {u : W1p mu Ω ∞}
    {f : F → ℝ} (hf : ContinuousOn f (closure (Ω : Set F)))
    (hu : W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f)
    (hf0 : ∀ x ∈ frontier (Ω : Set F), f x = 0) :
    W1p.frontierTraceTopOfIsLipschitzDomain hΩ hb u = 0 :=
  W1p.apply_eq_zero_of_ae_mem_frontier (ae_restrict_mem isClosed_frontier.measurableSet)
    (fun _ _ hf hu ↦ W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn hΩ hb hf hu)
    hf hu hf0

/-- **Functions in `W^{1,∞}_0(Ω)` have zero trace.** -/
theorem W1p.w1p0Submodule_le_ker_frontierTraceTopOfIsLipschitzDomain
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    (w1p0Submodule mu Ω ∞ : Submodule ℝ (W1p mu Ω ∞)) ≤
      LinearMap.ker (W1p.frontierTraceTopOfIsLipschitzDomain (mu := mu) hΩ hb).toLinearMap :=
  W1p.w1p0Submodule_le_ker_of_ae_mem_frontier (ae_restrict_mem isClosed_frontier.measurableSet)
    fun _ _ hf hu ↦ W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn hΩ hb hf hu

/-- **The kernel of the trace is larger than `W^{1,∞}_0(Ω)`.** On a nonempty bounded Lipschitz
domain of a nontrivial finite-dimensional real inner product space, the closure `W^{1,∞}_0(Ω)` of
the test functions is a proper subspace of the kernel of the trace at the infinite exponent: the
distance to the complement of `Ω` has zero trace but does not lie in `W^{1,∞}_0(Ω)`. -/
theorem W1p.w1p0Submodule_lt_ker_frontierTraceTopOfIsLipschitzDomain [Nontrivial F]
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F))
    (hne : (Ω : Set F).Nonempty) :
    (w1p0Submodule mu Ω ∞ : Submodule ℝ (W1p mu Ω ∞)) <
      LinearMap.ker (W1p.frontierTraceTopOfIsLipschitzDomain (mu := mu) hΩ hb).toLinearMap :=
  W1p.w1p0Submodule_lt_ker_of_ae_mem_frontier (ae_restrict_mem isClosed_frontier.measurableSet)
    (fun _ _ hf hu ↦ W1p.frontierTraceTopOfIsLipschitzDomain_ae_eq_of_continuousOn hΩ hb hf hu)
    hb hne

end Intrinsic

end TauCeti
