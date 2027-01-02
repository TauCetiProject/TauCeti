/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Algebra.Support

/-!
# Local integrability

Local integrability on an open set is equivalent to local integrability on every open subdomain
whose closure is compact and contained in the original set. This form is useful when a proof can be
localized to relatively compact subdomains.

For a right-translation-invariant measure on an additive group with continuous addition, local
integrability is preserved by translating a function onto any set whose translate stays inside the
original domain, and for a measure invariant under left translations and negation it is preserved by
the reflection `y ↦ x - y`. Likewise, for an additive Haar measure on a finite-dimensional real
vector space, it is preserved by a nonzero dilation, and more generally by a linear change of
variables, onto any set whose image stays inside the original domain. So the average
`z ↦ ρ z * g (x + ε • z)` of a function `g` locally integrable near `closedBall x (ε * R)` against
a continuous kernel `ρ` supported in `ball 0 R` is integrable. For such a measure local
integrability does not depend on the choice of the Haar measure, since any two differ by a finite
positive factor. More generally, precomposition with any continuous map `Φ` with `Φ_* μ ≤ K ν`,
`K ≠ ∞`, carries functions locally integrable for `ν` to functions locally integrable for `μ`.

Local integrability on an open set `V` pulls back along the first projection to `V × Y`, for a
product with a measure finite on compact sets (`MeasureTheory.LocallyIntegrableOn.comp_fst`).

In an order with compact closed intervals, a function locally integrable on `[a, ∞)` is
integrable on every interval `(a, b]`.

On a space with continuous addition and zero, a locally integrable function on an open set agrees
with a globally integrable one on any compact subset and on all sufficiently small translates of it.

Pointwise suprema and infima of locally integrable functions are locally integrable in a
normed lattice with solid norm, and finite sums of functions locally integrable on a set are
locally integrable on it.

Local integrability is a local property: it holds on a set once it holds on an open neighbourhood
of each point of the set.

A function whose norm is almost everywhere on a set at most that of a function locally integrable
on the set is locally integrable there (`MeasureTheory.LocallyIntegrableOn.mono_ae_restrict`).

The indicator of a superlevel set `{u > t}` of a function continuous on an open set is locally
integrable there (`ContinuousOn.locallyIntegrableOn_indicator_setOf_lt`).

Local integrability on the trace `U ∩ s` of a closed set on an open set is local integrability on
`U` for the measure restricted to `s`.

A function locally integrable on `s` up to the closure of a null-measurable set `t`, cut off to
`t`, is locally integrable on `s` (`MeasureTheory.LocallyIntegrableOn.indicator_of_closure`).

A function locally integrable on `s` stays so after multiplication by a measurable factor that is
bounded where the function does not vanish
(`MeasureTheory.LocallyIntegrableOn.bdd_mul_of_ne_zero`), and an integer-valued function locally
integrable on `s` has support of finite measure in the compact subsets of `s`
(`MeasureTheory.LocallyIntegrableOn.measure_setOf_intCast_ne_zero_inter_ne_top`). For `f` locally
integrable on a measurable set `s`, the measure `‖f‖ μ` pulled back to the subtype `s` is locally
finite (`MeasureTheory.LocallyIntegrableOn.isLocallyFiniteMeasure_comap_withDensity`).

Pairing a locally integrable function with a fixed vector in an inner product space gives a
locally integrable scalar function, as Mathlib records for `Integrable` and `MemLp`.

For a locally finite measure, Lipschitz postcomposition preserves local integrability on any
set, without a condition on the value of the outer map at zero.

An `Lᵖ` function for a locally finite restriction of a measure to a set, with `1 ≤ p`, is locally
integrable on that set.

Likewise, a function locally integrable on `s` times a continuous function whose compact support
lies in `s`, on either side, is integrable on the whole space, and applying a field of continuous
linear maps that is continuous on a locally closed set `s` to a function locally integrable on `s`
keeps it locally integrable on `s`, as does applying a locally integrable field of operators to a
continuous function. On the whole space, applying a continuous field of operators to a locally
integrable function keeps it locally integrable. Applying a field of operators integrable on a
set `s` to a function continuous on a compact set of full measure for `μ.restrict s` keeps it
integrable on `s`, as does applying a field of operators continuous on such a compact set to a
function integrable on `s`; in a Hausdorff space this applies to `s` compact itself.

A function continuous on a compact set is bounded there, so for a measure finite on compact sets
it lies in every `Lᵖ` on each measurable subset of that compact set. On a compact space, an
integrable function therefore stays integrable after multiplication by a continuous function.
In particular, the squared norm of a continuous compactly supported function is integrable, and so
is the product of a continuous function whose compact support lies in a set `U` with a
function continuous on `U`, as are the coordinatewise pairing `∑ₖ gₖ fₖ` and the weighted squared
length `h ∑ₖ fₖ²` of a continuous family of coordinate vectors `f` compactly supported in `U`, for
`g` and `h` continuous on `U`. For continuous `K` on `Y × X` and `u` on `X`, one of them compactly
supported, the pairing integrand `x ↦ K(y, x) u(x)` is integrable
(`Continuous.integrable_kernel_mul`).

For a locally finite measure, the indicator of a constant on a set that is null-measurable for
the restriction of the measure to `s` is locally integrable on `s`.

A real function with values in `[0, 1]` almost everywhere on a set `s`, and almost everywhere
strongly measurable for the restriction of the measure to `s`, agrees almost everywhere there with a
function that is locally integrable on the whole space and everywhere `[0, 1]`-valued: clamp a
globally strongly measurable representative to `[0, 1]`. The set `s` needs no measurability.

## Main declarations

* `MeasureTheory.LocallyIntegrableOn.comp_add_right_of_mapsTo`: translation onto a smaller set
  preserves local integrability.
* `MeasureTheory.LocallyIntegrable.comp_sub_left`: so does the reflection `y ↦ x - y`.
* `MeasureTheory.LocallyIntegrableOn.comp_continuousLinearEquiv_of_mapsTo`: a linear change of
  variables onto a smaller set preserves local integrability for an additive Haar measure.
* `MeasureTheory.LocallyIntegrableOn.comp_smul_of_mapsTo`: in particular, so does a nonzero
  dilation.
* `MeasureTheory.LocallyIntegrableOn.integrable_smul_comp_add_smul`: averages
  `z ↦ ρ z • g (x + ε • z)` of a function locally integrable near `closedBall x (ε * R)` against
  a continuous real kernel supported in `closedBall 0 R` are integrable.
* `MeasureTheory.LocallyIntegrableOn.smul_measure`: multiplying the measure by a finite constant
  preserves local integrability.
* `MeasureTheory.LocallyIntegrableOn.of_isAddHaarMeasure`: on a locally compact second-countable
  group, local integrability for one additive Haar measure gives it for every other.
* `MeasureTheory.LocallyIntegrable.comp_of_map_le`: precomposition with a continuous map whose
  push-forward of `μ` is at most a finite multiple of `ν` preserves local integrability.
* `MeasureTheory.LocallyIntegrable.apply_inv_norm_smul`: the values `G x (‖x‖⁻¹ • x)` of a
  locally integrable operator-valued map on the normalized vectors are locally integrable.
* `MeasureTheory.LocallyIntegrableOn.exists_integrable_eqOn_add_of_isCompact`: localization to
  a compact set and its small translates by a globally integrable function.
* `MeasureTheory.locallyIntegrableOn_Ici_of_integrableOn_Icc` gives local integrability on
  `[a, ∞)` from integrability on every `[a, b]` with `a ≤ b` when each point of the ray has
  a relative neighbourhood bounded above.
* `MeasureTheory.LocallyIntegrableOn.integrableOn_Icc_of_Ici`: local integrability on `[a, ∞)`
  gives integrability on every `[a, b]`, hence
  `MeasureTheory.LocallyIntegrableOn.integrableOn_Ioc_of_Ici` on every `(a, b]`, and
  `MeasureTheory.LocallyIntegrableOn.integrableOn_uIcc_of_Ici` on every `uIcc a b` with `a ≤ b`.
* `MeasureTheory.locallyIntegrableOn_iff_forall_isCompact_closure`: characterization by
  relatively compact open subdomains.
* `MeasureTheory.locallyIntegrableOn_of_forall_exists_mem_nhdsWithin`: local integrability on a
  set follows from local integrability on a neighbourhood within it of each of its points.
* `MeasureTheory.LocallyIntegrableOn.of_sdiff_singleton_of_ae_norm_le`: local integrability extends
  across a null point when the function is bounded almost everywhere near that point.
* `MeasureTheory.locallyIntegrableOn_indicator_const`: the indicator of a constant on a
  null-measurable set is locally integrable.
* `MeasureTheory.LocallyIntegrableOn.indicator_of_isClosed`: local integrability of relative
  zero extension when the support avoids the added boundary.
* `MeasureTheory.LocallyIntegrableOn.integrable_smul_right_of_hasCompactSupport`: a function
  locally integrable on `s`, scaling a function with compact support in `s` that is continuous on
  its support, is integrable.
* `MeasureTheory.LocallyIntegrableOn.integrable_inner_left_of_hasCompactSupport`: a function
  locally integrable on `s`, paired with a vector field with compact support in `s` that is
  continuous on its support, is integrable.
* `MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport`: a locally
  integrable function paired with a continuous compactly supported field is integrable.
* `MeasureTheory.LocallyIntegrableOn.integrable_clm_apply_of_hasCompactSupport` and
  `MeasureTheory.LocallyIntegrableOn.integrable_smul_clm_apply_of_hasCompactSupport`: operator-field
  counterparts for `x ↦ A x (f x)` and `x ↦ φ x • A x (f x)`.
* `MeasureTheory.LocallyIntegrableOn.continuousOn_smul_of_isOpen`: a function locally integrable
  on an open set, times a function continuous on it, is locally integrable on it.
* `MeasureTheory.LocallyIntegrableOn.of_continuousOn_smul`: if `g f` is locally integrable on `s`,
  then `f` is locally integrable on every locally closed subset of `s` on which the weight `g` is
  continuous and does not vanish.
* `MeasureTheory.IntegrableOn.clm_apply_continuousOn_of_ae_mem`: a field of operators integrable
  on a set `s`, applied to a function continuous on a compact set of full measure for
  `μ.restrict s`, is integrable on `s`.
* `MeasureTheory.IntegrableOn.continuousOn_clm_apply_of_ae_mem`: a field of operators continuous
  on a compact set of full measure for `μ.restrict s`, applied to a function integrable on `s`, is
  integrable on `s`.
* `MeasureTheory.locallyIntegrableOn_finsetSum`: finite sums preserve local integrability on a
  set.
* `MeasureTheory.LocallyIntegrable.inner_const`: pairing with a fixed vector preserves local
  integrability.
* `MeasureTheory.LocallyIntegrable.indicator₀`: restriction to a null-measurable set preserves
  local integrability.
* `MeasureTheory.LocallyIntegrableOn.bdd_mul_of_ne_zero`: a factor bounded on the support
  preserves local integrability.
* `MeasureTheory.LocallyIntegrableOn.norm_mul_norm_smul_of_locally_ae_bounded` gives local
  integrability of `‖Q‖ * ‖ψ • F‖` for a locally essentially bounded factor `F`.
* `MeasureTheory.LocallyIntegrableOn.measure_setOf_intCast_ne_zero_inter_ne_top`: an integer-valued
  locally integrable function has support of finite measure in compact subsets.
* `MeasureTheory.LocallyIntegrableOn.isLocallyFiniteMeasure_comap_withDensity`: the measure
  `‖f‖ μ` on the subtype `s` is locally finite.
* `MeasureTheory.Lp.locallyIntegrableOn`: an `Lᵖ` function on a set, with `1 ≤ p`, is locally
  integrable on it.
* `ContinuousOn.memLp_restrict_of_subset_isCompact`: a function continuous on a compact set is in
  every `Lᵖ` on its measurable subsets.
* `ContinuousOn.memLp_restrict_Icc`: a function continuous on `[a, b]` is in every `Lᵖ` there.
* `Continuous.memLp_restrict_Ioc`: a continuous function is in every `Lᵖ` on a bounded interval
  `(a, b]`.
* `Continuous.memLp_restrict_of_isBounded_of_measure_ne_top`: in a proper metric space, a
  continuous function is in every `Lᵖ` of any measure restricted to a bounded set of finite
  measure, without requiring the set to be measurable.
* `Continuous.memLp_restrict_of_isBounded`: in a proper metric space, a continuous function is in
  every `Lᵖ` on any bounded set, for a measure finite on compact sets.
* `Continuous.integrable_of_support_subset_isCompact`: a continuous function supported in a
  compact set is integrable, without a separation assumption on the domain.
* `Continuous.integrable_norm_pow_of_hasCompactSupport` and
  `Continuous.integrable_norm_sq_of_hasCompactSupport`: a positive power, in particular the
  square, of the norm of a continuous compactly supported function is integrable.
* `Continuous.integrable_sq_of_hasCompactSupport` and
  `ContDiff.integrable_deriv_sq_of_hasCompactSupport`: the square of a continuous compactly
  supported real function, and of the derivative of a `C¹` compactly supported function on `ℝ`,
  is integrable.
* `Continuous.integrable_sq_mul_norm_sq_of_hasCompactSupport`: the same after multiplying by
  the square of a continuous real weight.
* `Continuous.integrable_inner_of_hasCompactSupport_left` and
  `Continuous.integrable_inner_of_hasCompactSupport_right`: the pairing of two continuous
  functions, one of them compactly supported, is integrable.
* `MeasureTheory.LocallyIntegrableOn.integrable_inner_left_of_memLp_top`: the pairing of a locally
  integrable field on `s` with an essentially bounded one compactly supported in `s` is integrable.
* `Continuous.integrable_mul_of_continuousOn`: a continuous function compactly supported in
  a set `U`, times a function continuous on `U`, is integrable.
* `Continuous.integrable_smul_of_continuousOn`: the same for a scalar multiple of a continuous
  compactly supported function by a function continuous on `U`, with `U` not required to be open.
* `Continuous.integrable_clm_apply_of_continuousOn`: the same for a continuous compactly
  supported function to which an operator family continuous on `U` is applied.
* `Continuous.integrable_sum_mul_of_continuousOn` and
  `Continuous.integrable_mul_sum_sq_of_continuousOn`: the same for the coordinatewise pairing of a
  family of coordinate vectors continuous on `U` with a continuous one compactly supported in `U`,
  and for the squared length of the latter weighted by a function continuous on `U`.

A function locally integrable for a measure `ν` becomes locally integrable for any measure `ρ`
dominating `ν`, when `ν` has a Lebesgue decomposition with respect to `ρ`, after multiplication
by the Radon–Nikodym derivative `dν/dρ` (`locallyIntegrable_toReal_rnDeriv_smul`).

On a finite-dimensional real normed space, a smooth bump detects the failure of local
integrability: an almost everywhere strongly measurable function `g` that is not locally
integrable has an infinite weighted integral `∫⁻ ψ ‖g‖ₑ = ∞` against some nonnegative smooth
compactly supported weight `ψ`
(`exists_lintegral_ofReal_mul_enorm_eq_top_of_not_locallyIntegrable`).

## Attribution

The half-line equivalences `locallyIntegrableOn_Ici_comp_smul_iff` and
`locallyIntegrableOn_Ici_comp_add_right_iff` adapt B. Braams’s local integrability lemmas
in `lean-SFIT`, `SFIT/Laplace/Substitution.lean`.

The characterization uses Mathlib's `exists_open_between_and_isCompact_closure`
to find relatively compact open neighborhoods of individual points.
Compact localization adapts Mathlib's `LocallyIntegrable.integrableOn_nhds_isCompact` to
an open domain and uses `compact_open_separated_add_right` for the translation neighborhood.
Dilation rests on Mathlib's `map_addHaar_smul`, which computes the image of a Haar measure.
A factor continuous on a compact set keeps an integrable function integrable when the function
vanishes off that set (`MeasureTheory.integrable_continuousOn_smul_of_forall_notMem_eq_zero`).
-/

public section

open MeasureTheory Set TopologicalSpace

namespace MeasureTheory.LocallyIntegrableOn

variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] [IsOrderedAddMonoid F]
  {μ : Measure X} {s : Set X} {f g : X → F}

/-- The pointwise supremum of two locally integrable functions is locally integrable. -/
theorem sup (hf : LocallyIntegrableOn f s μ) (hg : LocallyIntegrableOn g s μ) :
    LocallyIntegrableOn (f ⊔ g) s μ := by
  intro x hx
  obtain ⟨U, hU, hfU⟩ := hf x hx
  obtain ⟨V, hV, hgV⟩ := hg x hx
  exact ⟨U ∩ V, Filter.inter_mem hU hV,
    (hfU.mono_set inter_subset_left).sup (hgV.mono_set inter_subset_right)⟩

/-- The pointwise infimum of two locally integrable functions is locally integrable. -/
theorem inf (hf : LocallyIntegrableOn f s μ) (hg : LocallyIntegrableOn g s μ) :
    LocallyIntegrableOn (f ⊓ g) s μ := by
  intro x hx
  obtain ⟨U, hU, hfU⟩ := hf x hx
  obtain ⟨V, hV, hgV⟩ := hg x hx
  exact ⟨U ∩ V, Filter.inter_mem hU hV,
    (hfU.mono_set inter_subset_left).inf (hgV.mono_set inter_subset_right)⟩

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

/-- A finite sum of functions locally integrable on a set is locally integrable on it. This is the
local form of `MeasureTheory.locallyIntegrable_finsetSum`. -/
theorem locallyIntegrableOn_finsetSum {X F ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {s : Set X} (t : Finset ι) {f : ι → X → F}
    (hf : ∀ i ∈ t, LocallyIntegrableOn (f i) s μ) :
    LocallyIntegrableOn (fun x => ∑ i ∈ t, f i x) s μ := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction f
    (fun g => LocallyIntegrableOn g s μ) (fun _ _ => LocallyIntegrableOn.add)
    (fun _ _ => ⟨univ, Filter.univ_mem, integrableOn_zero⟩) hf

end MeasureTheory

namespace MeasureTheory

variable {E F : Type*} [MeasurableSpace E] [AddGroup E] [TopologicalSpace E]
  [ContinuousAdd E] [BorelSpace E]
  [TopologicalSpace F] [ContinuousENorm F] {mu : Measure E} [mu.IsAddRightInvariant]
  {Omega V : Set E} {u : E → F} {h : E}

/-- Local integrability is preserved by a translation whose image stays in the original
domain. -/
theorem LocallyIntegrableOn.comp_add_right_of_mapsTo
    (hu : LocallyIntegrableOn u Omega mu) (hVO : MapsTo (· + h) V Omega) :
    LocallyIntegrableOn (fun x => u (x + h)) V mu := by
  intro x hx
  obtain ⟨s, hs, hus⟩ := hu (x + h) (hVO hx)
  refine ⟨(· + h) ⁻¹' s, ?_, ?_⟩
  · exact ((continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin hVO) hs
  · simpa only [Function.comp_def] using
      ((measurePreserving_add_right mu h).integrableOn_comp_preimage
        (Homeomorph.addRight h).measurableEmbedding).2 hus

end MeasureTheory

namespace MeasureTheory

variable {E F : Type*} [MeasurableSpace E] [AddGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [BorelSpace E] [TopologicalSpace F] [ESeminormedAddMonoid F]
  {μ : Measure E} [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {u : E → F}

/-- For a measure invariant under left translations and negation, local integrability is preserved
by the reflection `y ↦ x - y`. -/
theorem LocallyIntegrable.comp_sub_left (hu : LocallyIntegrable u μ) (x : E) :
    LocallyIntegrable (fun y ↦ u (x - y)) μ := by
  have hmap : μ.map (Homeomorph.subLeft x) = μ := (μ.measurePreserving_sub_left x).map_eq
  exact (locallyIntegrable_map_homeomorph (Homeomorph.subLeft x)).1 (hmap.symm ▸ hu)

end MeasureTheory

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ESeminormedAddMonoid F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Set E} {u : E → F} {R : ℝ}

/-- Local integrability for an additive Haar measure is preserved by a linear change of variables
whose image stays in the original domain. -/
theorem LocallyIntegrableOn.comp_continuousLinearEquiv_of_mapsTo
    (hu : LocallyIntegrableOn u Ω μ) (e : E ≃L[ℝ] E) (hVΩ : MapsTo e V Ω) :
    LocallyIntegrableOn (fun x => u (e x)) V μ := by
  intro x hx
  obtain ⟨s, hs, hus⟩ := hu (e x) (hVΩ hx)
  refine ⟨e ⁻¹' s, e.continuous.continuousWithinAt.tendsto_nhdsWithin hVΩ hs, ?_⟩
  have he : μ.map e = ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ (LinearEquiv.isUnit_det' _).ne_zero
  have hmap : IntegrableOn u s (μ.map e) := by
    rw [he, IntegrableOn, Measure.restrict_smul]
    exact hus.integrable.smul_measure ENNReal.ofReal_ne_top
  exact e.toHomeomorph.measurableEmbedding.integrableOn_map_iff.1 hmap

/-- Local integrability for an additive Haar measure is preserved by a nonzero dilation whose
image stays in the original domain. -/
theorem LocallyIntegrableOn.comp_smul_of_mapsTo (hu : LocallyIntegrableOn u Ω μ) (hR : R ≠ 0)
    (hVΩ : MapsTo (R • ·) V Ω) :
    LocallyIntegrableOn (fun x => u (R • x)) V μ :=
  hu.comp_continuousLinearEquiv_of_mapsTo
    (LinearEquiv.smulOfNeZero ℝ E R hR).toContinuousLinearEquiv hVΩ

/-- Local integrability for an additive Haar measure is preserved by a nonzero dilation. -/
theorem LocallyIntegrable.comp_smul (hu : LocallyIntegrable u μ) (hR : R ≠ 0) :
    LocallyIntegrable (fun x => u (R • x)) μ :=
  locallyIntegrableOn_univ.1 <|
    (hu.locallyIntegrableOn univ).comp_smul_of_mapsTo hR (mapsTo_univ _ univ)

/-- **Averages of locally integrable functions against continuous kernels.** Let `ρ` be continuous
and supported in `closedBall 0 R`, and let `g` be locally integrable on `Ω`. For `ε ≥ 0` with
`closedBall x (ε * R) ⊆ Ω`, the function `z ↦ ρ z • g (x + ε • z)` is integrable. -/
theorem LocallyIntegrableOn.integrable_smul_comp_add_smul {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {ρ : E → ℝ} {g : E → G} {x : E} {ε : ℝ}
    (hg : LocallyIntegrableOn g Ω μ) (hρc : Continuous ρ)
    (hρs : Function.support ρ ⊆ Metric.closedBall 0 R) (hε : 0 ≤ ε)
    (hxΩ : Metric.closedBall x (ε * R) ⊆ Ω) :
    Integrable (fun z ↦ ρ z • g (x + ε • z)) μ := by
  have hρK : HasCompactSupport ρ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun y hy ↦
      Function.notMem_support.1 fun h ↦ hy (hρs h)
  rcases hε.eq_or_lt with rfl | hε
  · simpa using (hρc.integrable_of_hasCompactSupport hρK).smul_const (g x)
  -- Only the values of `g` on the compact set `closedBall x (ε * R) ⊆ Ω` enter, and `ρ` is
  -- continuous with compact support.
  have hK : Integrable ((Metric.closedBall x (ε * R)).indicator g) μ :=
    (hg.integrableOn_compact_subset hxΩ (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  refine (((hK.comp_add_left x).locallyIntegrable.comp_smul
    hε.ne').integrable_smul_left_of_hasCompactSupport hρc hρK).congr (ae_of_all _ fun z ↦ ?_)
  by_cases hz : ρ z = 0
  · simp [hz]
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hρs hz)
  dsimp only
  rw [indicator_of_mem (by simpa [norm_smul, abs_of_pos hε] using
    mul_le_mul_of_nonneg_left hzR hε.le)]

end MeasureTheory

/-- For an additive Haar measure and `c > 0`, the dilated function `x ↦ f (c • x)` is locally
integrable on `[a, ∞)` if and only if `f` is locally integrable on `[c • a, ∞)`. -/
theorem MeasureTheory.locallyIntegrableOn_Ici_comp_smul_iff {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [Preorder X] [PosSMulMono ℝ X]
    [TopologicalSpace E] [ESeminormedAddMonoid E] {μ : Measure X} [μ.IsAddHaarMeasure]
    {f : X → E} {a : X} {c : ℝ} (hc : 0 < c) :
    LocallyIntegrableOn (fun x ↦ f (c • x)) (Ici a) μ ↔
      LocallyIntegrableOn f (Ici (c • a)) μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_smul_of_mapsTo hc.ne' fun x hx ↦
    smul_le_smul_of_nonneg_left (mem_Ici.1 hx) hc.le⟩
  have := h.comp_smul_of_mapsTo (inv_ne_zero hc.ne') (V := Ici (c • a)) fun x hx ↦
    mem_Ici.2 (by simpa only [inv_smul_smul₀ hc.ne'] using
      smul_le_smul_of_nonneg_left (mem_Ici.1 hx) (inv_nonneg.2 hc.le))
  simpa only [smul_inv_smul₀ hc.ne'] using this

/-- For a right-translation-invariant measure, the translated
function `x ↦ f (x + c)` is locally integrable on `[a, ∞)` if and only if `f`
is locally integrable on `[a + c, ∞)`. -/
theorem MeasureTheory.locallyIntegrableOn_Ici_comp_add_right_iff {X E : Type*}
    [MeasurableSpace X] [AddGroup X] [TopologicalSpace X] [ContinuousAdd X] [BorelSpace X]
    [Preorder X] [AddRightMono X] [TopologicalSpace E] [ContinuousENorm E]
    {μ : Measure X} [μ.IsAddRightInvariant] {f : X → E} {a c : X} :
    LocallyIntegrableOn (fun x ↦ f (x + c)) (Ici a) μ ↔
      LocallyIntegrableOn f (Ici (a + c)) μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_right_of_mapsTo fun x hx ↦
    add_le_add_left (mem_Ici.1 hx) c⟩
  have := h.comp_add_right_of_mapsTo (h := -c) (V := Ici (a + c)) fun x hx ↦
    le_add_neg_iff_add_le.2 hx
  simpa only [neg_add_cancel_right] using this

namespace MeasureTheory

/-- Local integrability on `s` passes to a function of smaller norm almost everywhere on `s`. Unlike
in Mathlib's `LocallyIntegrableOn.mono`, nothing is assumed off `s`. -/
theorem LocallyIntegrableOn.mono_ae_restrict {X E F : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure X} {s : Set X}
    {f : X → E} {g : X → F} (hf : LocallyIntegrableOn f s μ)
    (hg : AEStronglyMeasurable g (μ.restrict s)) (h : ∀ᵐ x ∂μ.restrict s, ‖g x‖ ≤ ‖f x‖) :
    LocallyIntegrableOn g s μ := by
  intro x hx
  obtain ⟨t, ht, hft⟩ := hf x hx
  exact ⟨s ∩ t, Filter.inter_mem self_mem_nhdsWithin ht,
    Integrable.mono (hft.mono_set inter_subset_right) (hg.mono_set inter_subset_left)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left h)⟩

/-- Local integrability is preserved by multiplying the measure by a finite constant. -/
theorem LocallyIntegrableOn.smul_measure {X F : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [TopologicalSpace F] [ESeminormedAddMonoid F] {μ : Measure X} {s : Set X} {u : X → F}
    (hu : LocallyIntegrableOn u s μ) {c : ENNReal} (hc : c ≠ ⊤) :
    LocallyIntegrableOn u s (c • μ) := by
  intro x hx
  obtain ⟨t, ht, hut⟩ := hu x hx
  refine ⟨t, ht, ?_⟩
  rw [IntegrableOn, Measure.restrict_smul]
  exact hut.integrable.smul_measure hc

/-- Local integrability does not depend on the choice of additive Haar measure. -/
theorem LocallyIntegrableOn.of_isAddHaarMeasure {G F : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace F] [ESeminormedAddMonoid F]
    {μ : Measure G} [μ.IsAddHaarMeasure] {Ω : Set G} {u : G → F} (ν : Measure G)
    [ν.IsAddHaarMeasure] (hu : LocallyIntegrableOn u Ω μ) : LocallyIntegrableOn u Ω ν := by
  rw [Measure.isAddLeftInvariant_eq_smul ν μ]
  exact hu.smul_measure ENNReal.coe_ne_top

/-- If `Φ` is continuous with `Φ_* μ ≤ K ν`, `K ≠ ∞`, then `f ∘ Φ` is locally integrable for `μ`
whenever `f` is for `ν`. -/
theorem LocallyIntegrable.comp_of_map_le {X Y F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup F] {μ : Measure X} {ν : Measure Y} {f : Y → F} {Φ : X → Y} {K : ENNReal}
    (hf : LocallyIntegrable f ν) (hΦ : Continuous Φ) (hmap : μ.map Φ ≤ K • ν) (hK : K ≠ ⊤) :
    LocallyIntegrable (f ∘ Φ) μ := by
  intro x
  obtain ⟨s, hs, hfs⟩ := hf (Φ x)
  obtain ⟨t, hts, ht, hxt⟩ := _root_.mem_nhds_iff.1 hs
  refine ⟨Φ ⁻¹' t, hΦ.continuousAt.preimage_mem_nhds (ht.mem_nhds hxt), ?_⟩
  have hΦm := hΦ.measurable
  have hft : Integrable f ((μ.map Φ).restrict t) :=
    ((hfs.mono_set hts).smul_measure hK).mono_measure
      (by rw [← Measure.restrict_smul]; exact Measure.restrict_mono subset_rfl hmap)
  rw [Measure.restrict_map hΦm ht.measurableSet] at hft
  exact (integrable_map_measure hft.aestronglyMeasurable hΦm.aemeasurable).1 hft

/-- The values `x ↦ G x (‖x‖⁻¹ • x)` of a locally integrable operator-valued map `G` on the
normalized vectors are locally integrable. -/
theorem LocallyIntegrable.apply_inv_norm_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {G : E → E →L[ℝ] F}
    (hG : LocallyIntegrable G μ) : LocallyIntegrable (fun x ↦ G x (‖x‖⁻¹ • x)) μ :=
  hG.mono ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂
    hG.aestronglyMeasurable (measurable_id.norm.inv.smul measurable_id).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ (G x).norm_apply_inv_norm_smul_le x)

end MeasureTheory

namespace MeasureTheory.LocallyIntegrableOn

variable {X Y G : Type*} [MeasurableSpace X] [TopologicalSpace X] [LocallyCompactSpace X]
  [MeasurableSpace Y] [TopologicalSpace Y] [NormedAddCommGroup G]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [IsFiniteMeasureOnCompacts ν]

/-- Local integrability on an open set `V` pulls back along the first projection to `V × Y`. -/
theorem comp_fst [LocallyCompactSpace Y] {f : X → G} {V : Set X}
    (hV : IsOpen V) (hf : LocallyIntegrableOn f V μ) :
    LocallyIntegrableOn (fun x : X × Y => f x.1) (Prod.fst ⁻¹' V) (μ.prod ν) := by
  rw [locallyIntegrableOn_iff (hV.preimage continuous_fst).isLocallyClosed]
  intro k hkV hk
  -- `k` lies in the product of its two projections, which are compact.
  have hk₁ : IsCompact (Prod.fst '' k) := hk.image continuous_fst
  have hk₂ : IsCompact (Prod.snd '' k) := hk.image continuous_snd
  have : IsFiniteMeasure (ν.restrict (Prod.snd '' k)) :=
    isFiniteMeasure_restrict.2 hk₂.measure_lt_top.ne
  have hint : IntegrableOn (fun x : X × Y => f x.1) ((Prod.fst '' k) ×ˢ (Prod.snd '' k))
      (μ.prod ν) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (hf.integrableOn_compact_subset (by rintro _ ⟨x, hx, rfl⟩; exact hkV hx) hk₁).comp_fst _
  exact hint.mono_set fun x hx => ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

open Topology in
/-- **Local integrability is local.** A function is locally integrable on a set `s` as soon as
every point of `s` has a neighbourhood within `s` on which it is locally integrable. -/
theorem locallyIntegrableOn_of_forall_exists_mem_nhdsWithin {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {f : X → ε} {s : Set X}
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, LocallyIntegrableOn f t μ) :
    LocallyIntegrableOn f s μ := by
  intro x hx
  obtain ⟨t, ht, hf⟩ := h x hx
  exact (hf x (mem_of_mem_nhdsWithin hx ht)).filter_mono (nhdsWithin_le_of_mem ht)

open Topology in
/-- Local integrability on `s \ {p}` extends to `s` if `μ {p} = 0` and the function is
bounded almost everywhere on the intersection of `s` with a finite-measure neighbourhood of
`p`. -/
theorem LocallyIntegrableOn.of_sdiff_singleton_of_ae_norm_le {F : Type*} [NormedAddCommGroup F]
    [T1Space X] [SecondCountableTopology X]
    {f : X → F} {s t : Set X} {p : X} {C : ℝ}
    (hf : LocallyIntegrableOn f (s \ {p}) μ) (hp : μ {p} = 0) (ht : t ∈ 𝓝 p) (hμt : μ t < ⊤)
    (hC : ∀ᵐ x ∂μ.restrict (s ∩ t), ‖f x‖ ≤ C) : LocallyIntegrableOn f s μ := by
  intro x hx
  by_cases hxp : x = p
  · subst x
    have hμ : μ.restrict (s \ {p}) = μ.restrict s :=
      Measure.restrict_congr_set (sdiff_null_ae_eq_self hp)
    have hm : AEStronglyMeasurable f (μ.restrict s) := hμ ▸ hf.aestronglyMeasurable
    have hi : IntegrableOn f (s ∩ t) μ :=
      IntegrableOn.of_bound ((measure_mono inter_subset_right).trans_lt hμt)
        (hm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) C hC
    exact ⟨_, Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ht), hi⟩
  · rw [← Ne.nhdsWithin_sdiff_singleton hxp s]
    exact hf x ⟨hx, fun h ↦ hxp (mem_singleton_iff.mp h)⟩

section RelativelyCompactSubdomains

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
  [LocallyCompactSpace X] [RegularSpace X] {f : X → ε} {Ω : Opens X}

/-- A function is locally integrable on an open set exactly when it is locally integrable on every
open subdomain with compact closure contained in that set. -/
theorem locallyIntegrableOn_iff_forall_isCompact_closure :
    LocallyIntegrableOn f Ω μ ↔
      ∀ V : Opens X, IsCompact (closure (V : Set X)) → closure (V : Set X) ⊆ Ω →
        LocallyIntegrableOn f V μ := by
  constructor
  · intro hf V _ hV
    exact hf.mono_set (subset_closure.trans hV)
  · intro h
    refine locallyIntegrableOn_of_forall_exists_mem_nhdsWithin fun x hx => ?_
    obtain ⟨V, hVo, hxV, hVΩ, hVc⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton Ω.isOpen
        (singleton_subset_iff.mpr hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds (hxV (mem_singleton x))),
      h ⟨V, hVo⟩ hVc hVΩ⟩

end RelativelyCompactSubdomains

/-- Local integrability on the trace `U ∩ s` of a closed set `s` on an open set `U` is local
integrability on `U` for the restriction of the measure to `s`: near points of `U` off `s` the
restricted measure vanishes. -/
theorem LocallyIntegrableOn.restrict_of_inter [OpensMeasurableSpace X] {F : Type*}
    [NormedAddCommGroup F] {f : X → F} {U s : Set X} (hU : IsOpen U) (hs : IsClosed s)
    (hf : LocallyIntegrableOn f (U ∩ s) μ) : LocallyIntegrableOn f U (μ.restrict s) := by
  intro x hx
  by_cases hxs : x ∈ s
  · obtain ⟨t, ht, hint⟩ := hf x ⟨hx, hxs⟩
    obtain ⟨u, hu, hxu, hut⟩ := mem_nhdsWithin.1 ht
    refine ⟨U ∩ u, inter_mem_nhdsWithin _ (hu.mem_nhds hxu), ?_⟩
    rw [IntegrableOn, Measure.restrict_restrict (hU.inter hu).measurableSet]
    exact hint.mono_set fun z hz ↦ hut ⟨hz.1.2, hz.1.1, hz.2⟩
  · refine ⟨sᶜ, mem_nhdsWithin_of_mem_nhds (hs.isOpen_compl.mem_nhds hxs), ?_⟩
    rw [IntegrableOn, Measure.restrict_restrict hs.isOpen_compl.measurableSet,
      compl_inter_self, Measure.restrict_empty]
    exact integrable_zero_measure

/-- An integrable function on a null-measurable set has locally integrable zero extension
on any set. -/
theorem IntegrableOn.locallyIntegrableOn_indicator {F : Type*} [TopologicalSpace F]
    [ESeminormedAddMonoid F] {f : X → F} {s t : Set X} (hf : IntegrableOn f s μ)
    (hs : NullMeasurableSet s μ) : LocallyIntegrableOn (s.indicator f) t μ :=
  (hf.integrable_indicator₀ hs).locallyIntegrable.locallyIntegrableOn t

/-- For a locally finite measure, the indicator of a constant on a set `t` that is null-measurable
for the restriction of the measure to `s` is locally integrable on `s`. -/
theorem locallyIntegrableOn_indicator_const {F : Type*} [NormedAddCommGroup F]
    [IsLocallyFiniteMeasure μ] {s t : Set X} (ht : NullMeasurableSet t (μ.restrict s)) (c : F) :
    LocallyIntegrableOn (t.indicator fun _ => c) s μ :=
  (((locallyIntegrable_const c).indicator (measurableSet_toMeasurable _ t)).locallyIntegrableOn
    s).congr (indicator_ae_eq_of_ae_eq_set ht.toMeasurable_ae_eq)

/-- A real function with values in `[0, 1]` almost everywhere on a set `s` agrees almost
everywhere on `s` with a function that is locally integrable on the whole space and everywhere
`[0, 1]`-valued. -/
theorem exists_locallyIntegrable_mem_Icc_ae_eq [IsLocallyFiniteMeasure μ] {u : X → ℝ}
    {s : Set X} (hu : AEStronglyMeasurable u (μ.restrict s))
    (hu01 : ∀ᵐ x ∂μ.restrict s, u x ∈ Icc (0 : ℝ) 1) :
    ∃ w : X → ℝ, LocallyIntegrable w μ ∧ (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧ w =ᵐ[μ.restrict s] u := by
  -- Clamp a strongly measurable representative of `u` to `[0, 1]`.
  let g : X → ℝ := fun x => max 0 (min (hu.mk u x) 1)
  have hmem (x : X) : g x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hgm : Measurable g := by
    have := hu.stronglyMeasurable_mk.measurable
    fun_prop
  refine ⟨g, (locallyIntegrable_const (1 : ℝ)).mono hgm.aestronglyMeasurable
    (ae_of_all _ fun x => ?_), hmem, ?_⟩
  · rw [Real.norm_eq_abs, norm_one, abs_le]
    exact ⟨by linarith [(hmem x).1], (hmem x).2⟩
  · filter_upwards [hu01, hu.ae_eq_mk] with x hx hxe
    simp [g, ← hxe, hx.1, hx.2]

end MeasureTheory

namespace ContinuousOn

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {u : X → ℝ} {U : Set X}

/-- The indicator of a superlevel set `{u > t}` of a function continuous on an open set `U` is
locally integrable on `U`. -/
theorem locallyIntegrableOn_indicator_setOf_lt (hu : ContinuousOn u U) (hU : IsOpen U) (t : ℝ) :
    LocallyIntegrableOn ({x | t < u x}.indicator (1 : X → ℝ)) U μ := by
  refine locallyIntegrableOn_indicator_const
    ((nullMeasurableSet_restrict hU.measurableSet.nullMeasurableSet).2 ?_) 1
  rw [show {x | t < u x} ∩ U = U ∩ u ⁻¹' Ioi t by ext; simp [and_comm]]
  exact (hu.isOpen_inter_preimage hU isOpen_Ioi).nullMeasurableSet

end ContinuousOn

namespace MeasureTheory.LocallyIntegrableOn

section CompactLocalization

open Filter Topology

variable {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [AddZeroClass E]
  [ContinuousAdd E] [OpensMeasurableSpace E] [TopologicalSpace F]
  [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {μ : Measure E} {u : E → F} {s K : Set E}

/-- A function locally integrable on an open set agrees with a globally integrable function
on all sufficiently small translates of each compact subset; taking the translation `0` shows that
they agree on the subset itself. -/
theorem exists_integrable_eqOn_add_of_isCompact (hu : LocallyIntegrableOn u s μ)
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ w : E → F, Integrable w μ ∧ ∀ᶠ y in 𝓝 (0 : E), ∀ x ∈ K, w (x + y) = u (x + y) := by
  obtain ⟨U, hU, hKU, huU⟩ : ∃ U, IsOpen U ∧ K ⊆ U ∧ IntegrableOn u U μ := by
    refine hK.induction_on ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, Subset.rfl, integrableOn_empty⟩
    · rintro A B hAB ⟨U, hU, hBU, huU⟩
      exact ⟨U, hU, hAB.trans hBU, huU⟩
    · rintro A B ⟨U, hU, hAU, huU⟩ ⟨V, hV, hBV, huV⟩
      exact ⟨U ∪ V, hU.union hV, union_subset_union hAU hBV, huU.union huV⟩
    · intro x hx
      obtain ⟨V, hV, huV⟩ := hu x (hKs hx)
      rw [hs.nhdsWithin_eq (hKs hx)] at hV
      obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 hV
      exact ⟨U, nhdsWithin_le_nhds (hU.mem_nhds hxU),
        U, hU, Subset.rfl, huV.mono_set hUV⟩
  refine ⟨U.indicator u, (integrable_indicator_iff hU.measurableSet).2 huU, ?_⟩
  obtain ⟨V, hV, hKV⟩ := compact_open_separated_add_right hK hU hKU
  filter_upwards [hV] with y hy x hx
  exact indicator_of_mem (hKV ⟨x, hx, y, hy, rfl⟩) u

end CompactLocalization

section OrderIntervals

open Topology in
/-- If each point of `[a, ∞)` has a neighborhood within the ray bounded above, a function
integrable on every `[a, b]` with `a ≤ b` is locally integrable on the ray. -/
theorem _root_.MeasureTheory.locallyIntegrableOn_Ici_of_integrableOn_Icc {X E : Type*} [Preorder X]
    [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace E] [ContinuousENorm E] {f : X → E} {μ : Measure X} {a : X}
    (hf : ∀ b, a ≤ b → IntegrableOn f (Icc a b) μ)
    (h : ∀ x ∈ Ici a, (𝓝[Ici a] x).IsBounded (· ≤ ·) := by
      exact fun x _ ↦ (isBounded_le_nhds x).mono nhdsWithin_le_nhds) :
    LocallyIntegrableOn f (Ici a) μ := by
  intro x hx
  obtain ⟨b, hb⟩ := h x hx
  refine ⟨Icc a b, ?_, hf b ((mem_Ici.mp hx).trans (hb.self_of_nhdsWithin hx))⟩
  rw [← Ici_inter_Iic]
  exact Filter.inter_mem self_mem_nhdsWithin hb

variable {X ε : Type*} [MeasurableSpace X] [TopologicalSpace X] [Preorder X] [CompactIccSpace X]
  [TopologicalSpace ε] [ContinuousENorm ε] [PseudoMetrizableSpace ε] {μ : Measure X} {f : X → ε}
  {a : X}

/-- A function locally integrable on `[a, ∞)` is integrable on every interval `[a, b]`. -/
theorem integrableOn_Icc_of_Ici (hf : LocallyIntegrableOn f (Ici a) μ) (b : X) :
    IntegrableOn f (Icc a b) μ :=
  hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc

/-- A function locally integrable on `[a, ∞)` is integrable on every interval `(a, b]`. -/
theorem integrableOn_Ioc_of_Ici (hf : LocallyIntegrableOn f (Ici a) μ) (b : X) :
    IntegrableOn f (Ioc a b) μ :=
  (hf.integrableOn_Icc_of_Ici b).mono_set Ioc_subset_Icc_self

/-- A function cut off to `[a, b]` vanishes almost everywhere on `(b, ∞)`. -/
theorem _root_.MeasureTheory.ae_indicator_Icc_eq_zero_of_mem_Ioi {X F : Type*} [MeasurableSpace X]
    [Preorder X] [Zero F] {μ : Measure X} (f : X → F) (a b : X) :
    ∀ᵐ x ∂μ, x ∈ Ioi b → (Icc a b).indicator f x = 0 :=
  .of_forall fun _ hx ↦ indicator_of_notMem (s := Icc a b) (fun h ↦ h.2.not_gt hx) f

end OrderIntervals

section LatticeIntervals

variable {X ε : Type*} [MeasurableSpace X] [TopologicalSpace X] [Lattice X] [CompactIccSpace X]
  [TopologicalSpace ε] [ContinuousENorm ε] [PseudoMetrizableSpace ε] {μ : Measure X} {f : X → ε}
  {a b : X}

/-- A function locally integrable on `[a, ∞)` is integrable on `uIcc a b` for every `b ≥ a`. -/
theorem integrableOn_uIcc_of_Ici (hf : LocallyIntegrableOn f (Ici a) μ) (hab : a ≤ b) :
    IntegrableOn f (uIcc a b) μ :=
  uIcc_of_le hab ▸ hf.integrableOn_Icc_of_Ici b

end LatticeIntervals

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

section RelativeExtension

variable [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
  {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {f : X → F} {s t K : Set X}

/-- Extension by zero preserves local integrability on `t` when the function vanishes off a
closed set `K` and `t ∩ K` lies in its original domain `s`, which is null-measurable. The support
may meet the boundary of `t`; it need not be compact. -/
theorem indicator_of_isClosed (hf : LocallyIntegrableOn f s μ) (hs : NullMeasurableSet s μ)
    (ht : IsLocallyClosed t) (hK : IsClosed K) (hKs : t ∩ K ⊆ s)
    (hzero : ∀ᵐ x ∂μ.restrict s, x ∉ K → f x = 0) :
    LocallyIntegrableOn (s.indicator f) t μ := by
  apply (locallyIntegrableOn_iff ht).2
  intro C hCt hC
  have hCK : C ∩ K ⊆ s := fun x hx => hKs ⟨hCt hx.1, hx.2⟩
  have hi := (hf.integrableOn_compact_subset hCK (hC.inter_right hK)).integrable_indicator
    (hC.isClosed.measurableSet.inter hK.measurableSet)
  refine (hi.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem hC.isClosed.measurableSet,
    ((ae_restrict_iff'₀ hs).1 hzero).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hxC hx
  by_cases hxK : x ∈ K
  · simp [hxC, hxK, hCK ⟨hxC, hxK⟩]
  · by_cases hxs : x ∈ s
    · simp [hxC, hxK, hxs, hx hxs hxK]
    · simp [hxC, hxK, hxs]

end RelativeExtension

section ClosureCutoff

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f : X → ε} {s t : Set X}

/-- A function locally integrable on `s` up to the closure of a null-measurable set `t`, cut off
to `t`, is locally integrable on `s`. -/
theorem indicator_of_closure (hf : LocallyIntegrableOn f (s ∩ closure t) μ)
    (ht : NullMeasurableSet t μ) : LocallyIntegrableOn (t.indicator f) s μ := by
  intro x hx
  by_cases h : x ∈ closure t
  · obtain ⟨u, hu, hfu⟩ := hf x ⟨hx, h⟩
    rw [nhdsWithin_inter', Filter.mem_inf_principal] at hu
    refine ⟨_, hu, (integrableOn_indicator_iff ht).2 (hfu.mono_set ?_)⟩
    rintro z ⟨hz, hzu⟩
    exact hzu (subset_closure hz)
  · refine ⟨(closure t)ᶜ, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h),
      (integrableOn_indicator_iff ht).2 (integrableOn_empty.mono_set ?_)⟩
    rintro z ⟨hz, hz'⟩
    exact hz' (subset_closure hz)

end ClosureCutoff

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrable

variable {X 𝕜 E : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f : X → E}

/-- Pairing a locally integrable function with a fixed vector preserves local integrability, the
analogue of Mathlib's `MeasureTheory.Integrable.inner_const`. -/
theorem inner_const (hf : LocallyIntegrable f μ) (c : E) :
    LocallyIntegrable (fun x => inner 𝕜 (f x) c) μ := by
  simpa only [Function.comp_def, innerSLFlip_apply_apply] using
    locallyIntegrableOn_univ.1
      ((innerSLFlip 𝕜 c).locallyIntegrableOn_comp (hf.locallyIntegrableOn univ))

/-- Restricting a locally integrable function to a null-measurable set preserves local
integrability, the analogue of Mathlib's `MeasureTheory.Integrable.indicator₀`. -/
theorem indicator₀ {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] {g : X → F}
    (hg : LocallyIntegrable g μ) {s : Set X} (hs : NullMeasurableSet s μ) :
    LocallyIntegrable (s.indicator g) μ :=
  (hg.indicator (measurableSet_toMeasurable μ s)).congr
    (indicator_ae_eq_of_ae_eq_set hs.toMeasurable_ae_eq)

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.LocallyIntegrable

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

/-- The product of a locally integrable function with an almost everywhere strongly measurable,
almost everywhere bounded one is locally integrable, the analogue of Mathlib's
`MeasureTheory.Integrable.mul_bdd`. -/
theorem mul_bdd {𝕜 : Type*} [NormedRing 𝕜] {u v : X → 𝕜} {C : ℝ} (hu : LocallyIntegrable u μ)
    (hv : AEStronglyMeasurable v μ) (hvC : ∀ᵐ x ∂μ, ‖v x‖ ≤ C) :
    LocallyIntegrable (fun x => u x * v x) μ := fun x => by
  obtain ⟨s, hs, hus⟩ := hu x
  exact ⟨s, hs, hus.mul_bdd hv.restrict (ae_restrict_of_ae hvC)⟩

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.LocallyIntegrableOn

open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X} {s : Set X}

/-- The product of a function locally integrable on `s` with an almost everywhere strongly
measurable factor that is bounded almost everywhere on the support of the function is locally
integrable on `s`, a local form of Mathlib's `MeasureTheory.Integrable.bdd_mul` with the bound
needed only where the function does not vanish. -/
theorem bdd_mul_of_ne_zero {𝕜 : Type*} [NormedRing 𝕜] {u v : X → 𝕜} {C : ℝ}
    (hu : LocallyIntegrableOn u s μ) (hv : AEStronglyMeasurable v μ)
    (hvC : ∀ᵐ x ∂μ, u x ≠ 0 → ‖v x‖ ≤ C) : LocallyIntegrableOn (fun x ↦ v x * u x) s μ :=
  fun x hx ↦ by
  obtain ⟨t, ht, hint⟩ := hu x hx
  refine ⟨t, ht, hint.norm.const_mul C |>.mono' (hv.restrict.mul hint.aestronglyMeasurable)
    (ae_restrict_of_ae (hvC.mono fun y hy ↦ ?_))⟩
  by_cases h : u y = 0
  · simp [h]
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hy h) (norm_nonneg _))

open Filter in
open scoped Topology in
/-- If `Q * ‖ψ‖` is locally integrable on `s` and `F` is bounded almost everywhere in
a relative neighbourhood of each point of `s`, then `‖Q‖ * ‖ψ • F‖` is locally integrable
on `s` provided it is almost everywhere strongly measurable there. In particular, continuity
of `F` on `s` supplies the local bounds without any continuity assumptions on the weights. -/
theorem norm_mul_norm_smul_of_locally_ae_bounded {𝕜 E : Type*}
    [SeminormedAddGroup 𝕜] [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    {Q : X → ℝ} {ψ : X → 𝕜} {F : X → E}
    (hcoeff : LocallyIntegrableOn (fun v ↦ Q v * ‖ψ v‖) s μ)
    (hm : AEStronglyMeasurable (fun v ↦ ‖Q v‖ * ‖ψ v • F v‖) (μ.restrict s))
    (hF : ∀ x ∈ s, IsBoundedUnder (· ≤ ·) (𝓝[s] x ⊓ ae μ) (fun v ↦ ‖F v‖)) :
    LocallyIntegrableOn (fun v ↦ ‖Q v‖ * ‖ψ v • F v‖) s μ := by
  intro x hx
  obtain ⟨M, hM⟩ := hF x hx
  obtain ⟨w, hw, a, ha, hle⟩ := eventually_inf.1 (eventually_map.1 hM)
  obtain ⟨t, ht, hint⟩ := hcoeff.norm x hx
  let u := t ∩ s ∩ w
  have hu : u ∈ 𝓝[s] x := inter_mem (inter_mem ht self_mem_nhdsWithin) hw
  have hus : u ⊆ s := fun _ h ↦ h.1.2
  have hut : u ⊆ t := fun _ h ↦ h.1.1
  have hum := hm.mono_set hus
  have hB := (hint.mono_set hut).mul_const M
  refine ⟨u, hu, Integrable.mono' hB hum ?_⟩
  refine (ae_restrict_iff₀ (hum.norm.nullMeasurableSet_le hB.aestronglyMeasurable)).2 ?_
  filter_upwards [ha] with v hva hv
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_mul,
    Real.norm_of_nonneg (norm_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hle v ⟨hv.2, hva⟩) (norm_nonneg _))) (norm_nonneg _)

/-- An integer-valued function that is locally integrable on `s` as a real function has support of
finite measure in every compact subset of `s`, since its absolute value is at least one on its
support: a consequence of Mathlib's `MeasureTheory.Integrable.measure_norm_ge_lt_top`. -/
theorem measure_setOf_intCast_ne_zero_inter_ne_top {θ : X → ℤ}
    (hθ : LocallyIntegrableOn (fun x ↦ (θ x : ℝ)) s μ) {K : Set X}
    (hK : IsCompact K) (hKs : K ⊆ s) : μ ({x | θ x ≠ 0} ∩ K) ≠ ∞ := by
  refine ((Measure.le_restrict_apply _ _).trans (measure_mono ?_)).trans_lt
    ((hθ.integrableOn_compact_subset hKs hK).measure_norm_ge_lt_top one_pos) |>.ne
  intro x (hx : θ x ≠ 0)
  simpa [Real.norm_eq_abs] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs hx)

variable [OpensMeasurableSpace X] in
/-- For `f` locally integrable on a measurable set `s`, the measure `‖f‖ μ`, pulled back to the
subtype `s`, is locally finite. -/
theorem isLocallyFiniteMeasure_comap_withDensity {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {f : X → ε} (hf : LocallyIntegrableOn f s μ) (hs : MeasurableSet s) :
    IsLocallyFiniteMeasure ((μ.withDensity fun x ↦ ‖f x‖ₑ).comap ((↑) : s → X)) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨t, ht, hint⟩ := hf x x.property
  obtain ⟨u, hu, hxu, hut⟩ := mem_nhdsWithin.1 ht
  refine ⟨(↑) ⁻¹' u, (hu.preimage continuous_subtypeVal).mem_nhds hxu, ?_⟩
  rw [comap_subtypeVal_apply hs, Subtype.image_preimage_coe,
    withDensity_apply _ (hs.inter hu.measurableSet)]
  exact (lintegral_mono_set (s := s ∩ u) fun y hy ↦ hut ⟨hy.2, hy.1⟩).trans_lt hint.2

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.Lp

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {s : Set X} [IsLocallyFiniteMeasure (μ.restrict s)] [NormedAddCommGroup E]
  {p : ENNReal}

/-- An `Lᵖ` function on `s`, for `1 ≤ p` and a measure whose restriction to `s` is locally finite,
is locally integrable on `s`. -/
theorem locallyIntegrableOn (g : Lp E p (μ.restrict s)) (hp : 1 ≤ p) :
    LocallyIntegrableOn g s μ := by
  intro x _
  obtain ⟨U, hU, hgU⟩ := ((Lp.memLp g).locallyIntegrable hp) x
  refine ⟨s ∩ U, inter_mem_nhdsWithin s hU, ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (inter_subset_left (s := s) (t := U))]
  exact Integrable.mono_measure hgU (Measure.restrict_mono inter_subset_right le_rfl)

end MeasureTheory.Lp

section ContinuousOn

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E]

/-- A continuous function supported in a compact set is integrable for any measure finite on
compact sets. Neither closedness nor measurability of the compact set is required. -/
theorem Continuous.integrable_of_support_subset_isCompact {f : X → E} {K : Set X}
    (hf : Continuous f) (hK : IsCompact K) (hsupp : Function.support f ⊆ K) :
    Integrable f μ := by
  have hmeas := hf.stronglyMeasurable_of_support_subset_isCompact hK hsupp
  exact (hf.continuousOn.integrableOn_of_subset_isCompact hK hmeas.measurableSet_support
    hsupp ((measure_mono hsupp).trans_lt hK.measure_lt_top).ne).integrable_of_forall_notMem_eq_zero
    (fun _ hx ↦ Function.notMem_support.mp hx)

/-- A positive power of the norm of a continuous compactly supported function is integrable for
any measure finite on compact sets. -/
theorem Continuous.integrable_norm_pow_of_hasCompactSupport {F : Type*}
    [SeminormedAddCommGroup F] {f : X → F} (hf : Continuous f) (hcf : HasCompactSupport f)
    {n : ℕ} (hn : n ≠ 0) : Integrable (fun x ↦ ‖f x‖ ^ n) μ := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact hcf.comp_left (g := fun v ↦ ‖v‖ ^ n) (by simp [hn])

/-- The squared norm of a continuous compactly supported function is integrable for any measure
finite on compact sets. -/
theorem Continuous.integrable_norm_sq_of_hasCompactSupport {F : Type*}
    [SeminormedAddCommGroup F] {f : X → F}
    (hf : Continuous f) (hcf : HasCompactSupport f) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  hf.integrable_norm_pow_of_hasCompactSupport hcf two_ne_zero

/-- The square of a continuous compactly supported real function is integrable for any measure
finite on compact sets. -/
theorem Continuous.integrable_sq_of_hasCompactSupport {f : X → ℝ} (hf : Continuous f)
    (hcf : HasCompactSupport f) : Integrable (fun x ↦ f x ^ 2) μ := by
  simpa using hf.integrable_norm_sq_of_hasCompactSupport (μ := μ) hcf

/-- The square of the derivative of a `C¹` compactly supported function on `ℝ` is integrable for
any measure finite on compact sets. -/
theorem ContDiff.integrable_deriv_sq_of_hasCompactSupport {μ : Measure ℝ}
    [IsFiniteMeasureOnCompacts μ] {φ : ℝ → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ)
    (hφc : HasCompactSupport φ) (hn : 1 ≤ n) : Integrable (fun s ↦ deriv φ s ^ 2) μ :=
  (hφ.continuous_deriv hn).integrable_sq_of_hasCompactSupport hφc.deriv

/-- A continuous real weight squared, times the squared norm of a continuous compactly supported
function, is integrable for any measure finite on compact sets. The weight need not be compactly
supported. -/
theorem Continuous.integrable_sq_mul_norm_sq_of_hasCompactSupport {F : Type*}
    [SeminormedAddCommGroup F] {f : X → ℝ} {g : X → F} (hf : Continuous f) (hg : Continuous g)
    (hcg : HasCompactSupport g) : Integrable (fun x ↦ f x ^ 2 * ‖g x‖ ^ 2) μ :=
  ((hf.pow 2).mul (hg.norm.pow 2)).integrable_of_hasCompactSupport
    (hcg.mono fun x hx hzero ↦ hx (by simp [hzero]))

open scoped InnerProductSpace in
/-- The pairing of two continuous functions, the first of them compactly supported, is integrable
for any measure finite on compact sets. -/
theorem Continuous.integrable_inner_of_hasCompactSupport_left {𝕜 F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F] {f g : X → F} (hf : Continuous f)
    (hg : Continuous g) (hcf : HasCompactSupport f) :
    Integrable (fun x ↦ ⟪f x, g x⟫_𝕜) μ :=
  (hf.inner hg).integrable_of_hasCompactSupport (hcf.mono fun x hx hzero ↦ hx (by simp [hzero]))

open scoped InnerProductSpace in
/-- The pairing of two continuous functions, the second of them compactly supported, is integrable
for any measure finite on compact sets. -/
theorem Continuous.integrable_inner_of_hasCompactSupport_right {𝕜 F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F] {f g : X → F} (hf : Continuous f)
    (hg : Continuous g) (hcg : HasCompactSupport g) :
    Integrable (fun x ↦ ⟪f x, g x⟫_𝕜) μ :=
  (hf.inner hg).integrable_of_hasCompactSupport (hcg.mono fun x hx hzero ↦ hx (by simp [hzero]))

omit [IsFiniteMeasureOnCompacts μ] in
/-- On a compact space, an integrable function stays integrable after multiplication on the left
by a continuous function, which is bounded. This is the whole-space `Integrable` form of Mathlib's
`MeasureTheory.IntegrableOn.continuousOn_mul_of_subset`. -/
theorem MeasureTheory.Integrable.continuous_mul_of_compactSpace [CompactSpace X] {R : Type*}
    [NormedRing R] [SecondCountableTopologyEither X R] {g f : X → R} (hg : Continuous g)
    (hf : Integrable f μ) : Integrable (fun x ↦ g x * f x) μ :=
  integrableOn_univ.1 (hf.integrableOn.continuousOn_mul_of_subset hg.continuousOn isCompact_univ
    MeasurableSet.univ subset_rfl)

/-- The product of a continuous compactly supported function `f`, whose support lies in a set
`U`, with a function `g` continuous on `U` is integrable, for any measure finite on compact sets.
The function `g` need not be continuous, or even bounded, off `U`. -/
theorem Continuous.integrable_mul_of_continuousOn {R : Type*} [NormedRing R] {f g : X → R}
    {U : Set X} (hf : Continuous f) (hcf : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (hg : ContinuousOn g U) : Integrable (fun x ↦ f x * g x) μ := by
  have hK : ContinuousOn (fun x ↦ f x * g x) (tsupport f) :=
    hf.continuousOn.mul (hg.mono hfU)
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport f)
    ((Function.support_mul_subset_left f g).trans (subset_tsupport f))]
  exact hK.integrableOn_compact' hcf.isCompact (isClosed_tsupport f).measurableSet

/-- **Pairing a kernel with a function.** For continuous functions `K` on `Y × X` and `u` on `X`,
one of which has compact support, the function `x ↦ K(y, x) u(x)` is integrable for every `y`, for
any measure finite on compact sets. -/
theorem Continuous.integrable_kernel_mul {Y R : Type*} [TopologicalSpace Y] [NormedRing R]
    {K : Y × X → R} (hK : Continuous K) {u : X → R} (hu : Continuous u)
    (h : HasCompactSupport K ∨ HasCompactSupport u) (y : Y) :
    Integrable (fun x ↦ K (y, x) * u x) μ :=
  ((hK.comp (continuous_const.prodMk continuous_id)).mul hu).integrable_of_hasCompactSupport
    (h.elim (fun hK ↦ (hK.comp_prodMk_right y).mul_right) (·.mul_left))

/-- The scalar multiple of a continuous compactly supported function `b`, whose support lies in a
set `U`, by a function `a` continuous on `U` is integrable, for any measure finite on compact
sets. The function `a` need not be continuous, or even bounded, off `U`, and `U` need not be
open. -/
theorem Continuous.integrable_smul_of_continuousOn {𝕜 F : Type*} [TopologicalSpace 𝕜]
    [NormedAddCommGroup F] [SMulZeroClass 𝕜 F] [ContinuousSMul 𝕜 F] {a : X → 𝕜} {b : X → F}
    {U : Set X} (hb : Continuous b) (hbc : HasCompactSupport b) (hbU : tsupport b ⊆ U)
    (ha : ContinuousOn a U) : Integrable (fun x ↦ a x • b x) μ :=
  (hb.smul_of_continuousOn_of_tsupport_subset hbU ha).integrable_of_hasCompactSupport
    hbc.smul_left

/-- An operator family `L` continuous on a set `U`, applied to a continuous compactly supported
function `u` whose support lies in `U`, is integrable, for any measure finite on compact sets. The
family `L` need not be continuous, or even bounded, off `U`. -/
theorem Continuous.integrable_clm_apply_of_continuousOn {𝕜 V W : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] {L : X → V →L[𝕜] W} {u : X → V} {U : Set X} (hu : Continuous u)
    (huc : HasCompactSupport u) (huU : tsupport u ⊆ U) (hL : ContinuousOn L U) :
    Integrable (fun x ↦ L x (u x)) μ := by
  have hK : ContinuousOn (fun x ↦ L x (u x)) (tsupport u) :=
    (hL.mono huU).clm_apply hu.continuousOn
  have hsupp : Function.support (fun x ↦ L x (u x)) ⊆ Function.support u :=
    fun x hx h0 ↦ hx (by simp [h0])
  rw [← integrableOn_iff_integrable_of_support_subset (hsupp.trans (subset_tsupport u))]
  exact hK.integrableOn_compact' huc.isCompact (isClosed_tsupport u).measurableSet

/-- The coordinatewise pairing `x ↦ ∑ k ∈ s, g x k * f x k` of a continuous compactly supported
family of coordinate vectors `f`, whose support lies in a set `U`, with a family `g` continuous on
`U` is integrable, for any measure finite on compact sets. The family `g` need not be continuous
off `U`. -/
theorem Continuous.integrable_sum_mul_of_continuousOn {R κ : Type*} [NormedRing R]
    {s : Finset κ} {g f : X → κ → R} {U : Set X} (hf : Continuous f) (hcf : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (hg : ContinuousOn g U) :
    Integrable (fun x ↦ ∑ k ∈ s, g x k * f x k) μ :=
  integrable_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp hf).integrable_smul_of_continuousOn
      (hcf.comp_left (g := fun a : κ → R ↦ a k) rfl)
      ((tsupport_comp_subset (g := fun a : κ → R ↦ a k) rfl f).trans hfU)
      ((continuous_apply k).comp_continuousOn hg)

/-- The weighted squared length `x ↦ h x * ∑ k ∈ s, f x k ^ 2` of a continuous compactly supported
family of coordinate vectors `f`, whose support lies in a set `U`, with a weight `h` continuous on
`U` is integrable, for any measure finite on compact sets. The weight `h` need not be continuous
off `U`. -/
theorem Continuous.integrable_mul_sum_sq_of_continuousOn {R κ : Type*} [NormedRing R]
    {s : Finset κ} {h : X → R} {f : X → κ → R} {U : Set X} (hf : Continuous f)
    (hcf : HasCompactSupport f) (hfU : tsupport f ⊆ U) (hh : ContinuousOn h U) :
    Integrable (fun x ↦ h x * ∑ k ∈ s, f x k ^ 2) μ := by
  set q : (κ → R) → R := fun a ↦ ∑ k ∈ s, a k ^ 2
  have hq : q 0 = 0 := by simp [q]
  exact (continuous_finsetSum s fun k _ ↦ ((continuous_apply k).comp hf).pow 2
    ).integrable_smul_of_continuousOn (hcf.comp_left hq)
      ((tsupport_comp_subset hq f).trans hfU) hh

/-- A function continuous on a compact set `K` lies in every `Lᵖ` on each measurable subset of
`K`, for a measure that is finite on compact sets: it is bounded there, and the subset has finite
measure. -/
theorem ContinuousOn.memLp_restrict_of_subset_isCompact {f : X → E} {K s : Set X}
    (hf : ContinuousOn f K) (hK : IsCompact K) (hs : MeasurableSet s) (hsK : s ⊆ K)
    (p : ENNReal) : MemLp f p (μ.restrict s) := by
  have : IsFiniteMeasure (μ.restrict s) :=
    isFiniteMeasure_restrict.2 (measure_lt_top_of_subset hsK hK.measure_lt_top.ne).ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable_of_subset_isCompact hK hs hsK) C
    ((ae_restrict_iff' hs).2 (ae_of_all _ fun x hx => hC x (hsK hx)))

/-- A function continuous on `[a, b]` lies in every `Lᵖ` there for a measure finite on compact
sets in a space with compact closed intervals. -/
theorem ContinuousOn.memLp_restrict_Icc [Preorder X] [OrderClosedTopology X] [CompactIccSpace X]
    {f : X → E} {a b : X} (hf : ContinuousOn f (Icc a b)) (p : ENNReal) :
    MemLp f p (μ.restrict (Icc a b)) :=
  hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl p

/-- A continuous function lies in every `Lᵖ` on a bounded interval `(a, b]`, for a measure that
is finite on compact sets. -/
theorem Continuous.memLp_restrict_Ioc [LinearOrder X] [OrderClosedTopology X] [CompactIccSpace X]
    {f : X → E} (hf : Continuous f) {a b : X} (p : ENNReal) : MemLp f p (μ.restrict (Ioc a b)) :=
  hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
    Ioc_subset_Icc_self p

end ContinuousOn

/-- A continuous function on a proper metric space lies in every `Lᵖ` of a measure restricted to a
bounded set of finite measure, without requiring the bounded set to be measurable. -/
theorem Continuous.memLp_restrict_of_isBounded_of_measure_ne_top {X E : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) {Ω : Set X}
    (hΩ : Bornology.IsBounded Ω) (hμΩ : μ Ω ≠ ⊤) (p : ENNReal) : MemLp f p (μ.restrict Ω) := by
  have := isFiniteMeasure_restrict.2 hμΩ
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  -- The bound holds on the closure of `Ω`, which carries the restriction of `μ` to `Ω`.
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_mono (Measure.restrict_mono subset_closure
    le_rfl) ((ae_restrict_iff' isClosed_closure.measurableSet).2 (ae_of_all _ hC)))

/-- A continuous function on a proper metric space lies in every `Lᵖ` on each bounded set, for
any measure finite on compact sets, without requiring the bounded set to be measurable. -/
theorem Continuous.memLp_restrict_of_isBounded {X E : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E]
    {f : X → E} (hf : Continuous f) {Ω : Set X} (hΩ : Bornology.IsBounded Ω) (p : ENNReal) :
    MemLp f p (μ.restrict Ω) :=
  hf.memLp_restrict_of_isBounded_of_measure_ne_top hΩ hΩ.measure_lt_top.ne p

namespace MeasureTheory.LocallyIntegrableOn

variable {X A B : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [NormedAddCommGroup A] [NormedAddCommGroup B]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {s : Set X} {u : X → A}
  {g : A → B} {C : NNReal}

/-- For a locally finite measure, Lipschitz postcomposition preserves local integrability on any
set. No condition on the value of the outer map at zero is needed locally. -/
theorem comp_lipschitz (hu : LocallyIntegrableOn u s μ) (hg : LipschitzWith C g) :
    LocallyIntegrableOn (g ∘ u) s μ := by
  intro x hx
  obtain ⟨t, ht, hut⟩ := hu x hx
  obtain ⟨v, hv, hμv⟩ := μ.finiteAt_nhds x
  have huK := hut.mono_set (inter_subset_left (t := v))
  have : IsFiniteMeasure (μ.restrict (t ∩ v)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_right).trans_lt hμv).ne
  refine ⟨t ∩ v, Filter.inter_mem ht (mem_nhdsWithin_of_mem_nhds hv), ?_⟩
  refine ((huK.norm.const_mul (C : ℝ)).add (integrable_const ‖g 0‖)).mono'
    (hg.continuous.comp_aestronglyMeasurable huK.aestronglyMeasurable) (.of_forall fun x => ?_)
  calc ‖g (u x)‖ ≤ ‖g (u x) - g 0‖ + ‖g 0‖ := norm_le_norm_sub_add _ _
    _ ≤ C * ‖u x‖ + ‖g 0‖ := add_le_add (by simpa using hg.norm_sub_le (u x) 0) le_rfl

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {μ : Measure X} {s : Set X} {f : X → 𝕜} {g : X → E}

/-- If `f` is locally integrable on `s` and `g` has compact support contained in `s` and is
continuous on that support, then `f • g` is integrable. This is the relative form of Mathlib's
`LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`, which asks `g` to be continuous
everywhere. -/
theorem integrable_smul_right_of_hasCompactSupport (hf : LocallyIntegrableOn f s μ)
    (hg : ContinuousOn g (tsupport g)) (h'g : HasCompactSupport g) (hgs : tsupport g ⊆ s) :
    Integrable (fun x ↦ f x • g x) μ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport g) ?_
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  -- On its compact support, `g` is bounded and a.e. strongly measurable.
  have hm := (isClosed_tsupport g).measurableSet
  obtain ⟨C, hC⟩ := h'g.isCompact.exists_bound_of_continuousOn hg
  exact (hf.integrableOn_compact_subset hgs h'g).smul_bdd C
    (hg.aestronglyMeasurable_of_isCompact h'g.isCompact hm) (ae_restrict_of_forall_mem hm hC)

/-- If `f` is locally integrable on `s` and `g` has compact support contained in `s` and is
continuous on that support, then `g • f` is integrable. This is the relative form of Mathlib's
`LocallyIntegrable.integrable_smul_left_of_hasCompactSupport`, which asks `g` to be continuous
everywhere. -/
theorem integrable_smul_left_of_hasCompactSupport {f : X → E} {g : X → 𝕜}
    (hf : LocallyIntegrableOn f s μ) (hg : ContinuousOn g (tsupport g))
    (h'g : HasCompactSupport g) (hgs : tsupport g ⊆ s) : Integrable (fun x ↦ g x • f x) μ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport g) ?_
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  -- On its compact support, `g` is bounded and a.e. strongly measurable.
  have hm := (isClosed_tsupport g).measurableSet
  obtain ⟨C, hC⟩ := h'g.isCompact.exists_bound_of_continuousOn hg
  exact (hf.integrableOn_compact_subset hgs h'g).bdd_smul C
    (hg.aestronglyMeasurable_of_isCompact h'g.isCompact hm) (ae_restrict_of_forall_mem hm hC)

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.IntegrableOn

variable {X 𝕜 F G : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {μ : Measure X} {s K : Set X} {f : X → F} {A : X → F →L[𝕜] G}

/-- Applying a field of continuous linear maps integrable on a set `s` to a function continuous on
a compact set `K` of full measure for `μ.restrict s` (that is, `∀ᵐ x ∂μ.restrict s, x ∈ K`) gives
a function integrable on `s`. Neither `s` nor `K` needs to be measurable. This is the
operator-valued counterpart of Mathlib's `MeasureTheory.IntegrableOn.smul_continuousOn_of_subset`,
and the evaluation case of `ContinuousLinearMap.integrableOn_of_bilin_of_continuousOn_of_ae_mem`. -/
theorem clm_apply_continuousOn_of_ae_mem (hA : IntegrableOn A s μ) (hf : ContinuousOn f K)
    (hK : IsCompact K) (hsK : ∀ᵐ x ∂μ.restrict s, x ∈ K) :
    IntegrableOn (fun x ↦ A x (f x)) s μ := by
  simpa only [ContinuousLinearMap.id_apply] using
    (ContinuousLinearMap.id 𝕜 (F →L[𝕜] G)).integrableOn_of_bilin_of_continuousOn_of_ae_mem hA hf
      hK hsK

/-- In a Hausdorff space, applying a field of continuous linear maps integrable on a compact set
`K` to a function continuous on `K` gives a function integrable on `K`. This is the
operator-valued counterpart of Mathlib's `MeasureTheory.IntegrableOn.smul_continuousOn`. -/
theorem clm_apply_continuousOn [T2Space X] (hA : IntegrableOn A K μ) (hf : ContinuousOn f K)
    (hK : IsCompact K) : IntegrableOn (fun x ↦ A x (f x)) K μ :=
  hA.clm_apply_continuousOn_of_ae_mem hf hK (ae_restrict_mem hK.measurableSet)

/-- Applying a field of continuous linear maps continuous on a compact set `K` of full measure for
`μ.restrict s` (that is, `∀ᵐ x ∂μ.restrict s, x ∈ K`) to a function integrable on a set `s` gives
a function integrable on `s`. Neither `s` nor `K` needs to be measurable. This is the
operator-valued counterpart of Mathlib's `MeasureTheory.IntegrableOn.continuousOn_smul_of_subset`,
and the case of `ContinuousLinearMap.integrableOn_of_bilin_of_continuousOn_of_ae_mem` for the
evaluation pairing `ContinuousLinearMap.apply`. -/
theorem continuousOn_clm_apply_of_ae_mem (hf : IntegrableOn f s μ) (hA : ContinuousOn A K)
    (hK : IsCompact K) (hsK : ∀ᵐ x ∂μ.restrict s, x ∈ K) :
    IntegrableOn (fun x ↦ A x (f x)) s μ := by
  simpa only [ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply 𝕜 G).integrableOn_of_bilin_of_continuousOn_of_ae_mem hf hA hK hsK

/-- In a Hausdorff space, applying a field of continuous linear maps continuous on a compact set
`K` to a function integrable on `K` gives a function integrable on `K`. This is the
operator-valued counterpart of Mathlib's `MeasureTheory.IntegrableOn.continuousOn_smul`. -/
theorem continuousOn_clm_apply [T2Space X] (hf : IntegrableOn f K μ) (hA : ContinuousOn A K)
    (hK : IsCompact K) : IntegrableOn (fun x ↦ A x (f x)) K μ :=
  hf.continuousOn_clm_apply_of_ae_mem hA hK (ae_restrict_mem hK.measurableSet)

end MeasureTheory.IntegrableOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X 𝕜 E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {μ : Measure X} {s : Set X}

open scoped InnerProductSpace

/-- If `f` is locally integrable on `s` and `g` has compact support contained in `s` and is
continuous on that support, then `⟪g, f⟫` is integrable. This is the inner-product counterpart of
`MeasureTheory.LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport`. -/
theorem integrable_inner_left_of_hasCompactSupport {f g : X → E}
    (hf : LocallyIntegrableOn f s μ) (hg : ContinuousOn g (tsupport g))
    (h'g : HasCompactSupport g) (hgs : tsupport g ⊆ s) :
    Integrable (fun x ↦ ⟪g x, f x⟫_𝕜) μ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport g) ?_
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  -- Evaluate the field `x ↦ innerSL 𝕜 (g x)`, continuous on `tsupport g`, at the integrable `f`.
  simpa only [Function.comp_apply, innerSL_apply_apply] using
    (hf.integrableOn_compact_subset hgs h'g).continuousOn_clm_apply_of_ae_mem
      ((innerSL 𝕜).continuous.comp_continuousOn hg) h'g.isCompact
      (ae_restrict_mem (isClosed_tsupport g).measurableSet)

omit [OpensMeasurableSpace X] in
/-- If `f` is locally integrable on `s` and `g` is essentially bounded with compact support
contained in `s`, then `⟪g, f⟫` is integrable. In contrast to
`MeasureTheory.LocallyIntegrableOn.integrable_inner_left_of_hasCompactSupport`, the field `g` need
not be continuous. -/
theorem integrable_inner_left_of_memLp_top {f g : X → E} (hf : LocallyIntegrableOn f s μ)
    (hg : MemLp g ⊤ μ) (h'g : HasCompactSupport g) (hgs : tsupport g ⊆ s) :
    Integrable (fun x ↦ ⟪g x, f x⟫_𝕜) μ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport g) ?_
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hfK := hf.integrableOn_compact_subset hgs h'g
  have hgK := hg.restrict (tsupport g)
  exact (hgK.norm.integrable_mul (memLp_one_iff_integrable.2 hfK.norm)).mono'
    (hgK.aestronglyMeasurable.inner hfK.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ norm_inner_le_norm (g x) (f x))

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrable

variable {X 𝕜 E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {μ : Measure X}

open scoped InnerProductSpace

/-- The pairing `⟪f, g⟫` of a locally integrable function `f` with a continuous compactly supported
`g` is integrable. -/
theorem integrable_inner_right_of_hasCompactSupport {f g : X → E} (hf : LocallyIntegrable f μ)
    (hg : Continuous g) (h'g : HasCompactSupport g) : Integrable (fun x ↦ ⟪f x, g x⟫_𝕜) μ := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, RCLike.conjCLE_apply,
    inner_conj_symm] using
    (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp
      ((hf.locallyIntegrableOn univ).integrable_inner_left_of_hasCompactSupport hg.continuousOn h'g
        (subset_univ _))

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.LocallyIntegrableOn

variable {X 𝕜 F G : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {μ : Measure X} {s : Set X}

/-- If `f` is locally integrable on `s` and `A` is a field of continuous linear maps with compact
support contained in `s`, continuous on `tsupport A`, then `x ↦ A x (f x)` is integrable. -/
theorem integrable_clm_apply_of_hasCompactSupport {f : X → F} {A : X → F →L[𝕜] G}
    (hf : LocallyIntegrableOn f s μ) (hA : ContinuousOn A (tsupport A))
    (hAc : HasCompactSupport A) (hAs : tsupport A ⊆ s) :
    Integrable (fun x ↦ A x (f x)) μ :=
  IntegrableOn.integrable_of_forall_notMem_eq_zero
    ((hf.integrableOn_compact_subset hAs hAc).continuousOn_clm_apply_of_ae_mem hA hAc.isCompact
      (ae_restrict_mem (isClosed_tsupport A).measurableSet))
    fun _ hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]

/-- If `f` is locally integrable on `s`, `φ` has compact support in `s` and is continuous on
`tsupport φ`, and `A` is a field of continuous linear maps continuous on `tsupport φ`, then
`x ↦ φ x • A x (f x)` is integrable. -/
theorem integrable_smul_clm_apply_of_hasCompactSupport {f : X → F} {φ : X → 𝕜} {A : X → F →L[𝕜] G}
    (hf : LocallyIntegrableOn f s μ) (hφ : ContinuousOn φ (tsupport φ))
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ s) (hA : ContinuousOn A (tsupport φ)) :
    Integrable (fun x ↦ φ x • A x (f x)) μ := by
  have hsub : Function.support (fun x ↦ φ x • A x) ⊆ Function.support φ :=
    Function.support_subset_iff'.2 fun x hx ↦ by simp [Function.notMem_support.1 hx]
  have htsub : tsupport (fun x ↦ φ x • A x) ⊆ tsupport φ := closure_mono hsub
  simpa only [Pi.smul_apply, smul_apply] using hf.integrable_clm_apply_of_hasCompactSupport
    (A := fun x ↦ φ x • A x) ((hφ.mono htsub).smul (hA.mono htsub)) (hφc.mono hsub)
    (htsub.trans hφs)

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X 𝕜 F G : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] [LocallyCompactSpace X] [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {μ : Measure X} {s : Set X}

/-- Applying a field of continuous linear maps that is continuous on a locally closed set `s` to a
function locally integrable on `s` gives a function locally integrable on `s`. This is the
operator-valued counterpart of Mathlib's `LocallyIntegrableOn.continuousOn_smul`. -/
theorem continuousOn_clm_apply {f : X → F} {A : X → F →L[𝕜] G} (hs : IsLocallyClosed s)
    (hf : LocallyIntegrableOn f s μ) (hA : ContinuousOn A s) :
    LocallyIntegrableOn (fun x ↦ A x (f x)) s μ := by
  rw [locallyIntegrableOn_iff hs] at hf ⊢
  exact fun k hks hk ↦ (hf k hks hk).continuousOn_clm_apply (hA.mono hks) hk

/-- Applying a field of continuous linear maps that is locally integrable on a locally closed set
`s` to a function continuous on `s` gives a function locally integrable on `s`. This is the
counterpart of `MeasureTheory.LocallyIntegrableOn.continuousOn_clm_apply` with the roles of the
operator and the vector exchanged. -/
theorem clm_apply_continuousOn {f : X → F} {A : X → F →L[𝕜] G} (hs : IsLocallyClosed s)
    (hA : LocallyIntegrableOn A s μ) (hf : ContinuousOn f s) :
    LocallyIntegrableOn (fun x ↦ A x (f x)) s μ := by
  rw [locallyIntegrableOn_iff hs] at hA ⊢
  exact fun k hks hk ↦ (hA k hks hk).clm_apply_continuousOn (hf.mono hks) hk

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrable

variable {X 𝕜 F G : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] [LocallyCompactSpace X] [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {μ : Measure X}

/-- Applying a continuous field of continuous linear maps to a locally integrable function gives a
locally integrable function. This is the operator-valued counterpart of Mathlib's
`MeasureTheory.LocallyIntegrable.continuous_smul`. -/
theorem continuous_clm_apply {f : X → F} {A : X → F →L[𝕜] G} (hA : Continuous A)
    (hf : LocallyIntegrable f μ) : LocallyIntegrable (fun x ↦ A x (f x)) μ :=
  locallyIntegrableOn_univ.1 ((hf.locallyIntegrableOn univ).continuousOn_clm_apply
    isOpen_univ.isLocallyClosed hA.continuousOn)

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.LocallyIntegrableOn

variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [SecondCountableTopologyEither X 𝕜] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E] {μ : Measure X} {s : Set X} {f : X → E} {g : X → 𝕜}

/-- A function locally integrable on an open set stays locally integrable on it after
multiplication by a function continuous on the set. Unlike
`MeasureTheory.LocallyIntegrableOn.continuousOn_smul`, this needs no local compactness: near each
point the factor is bounded and measurable on a small open set. -/
theorem continuousOn_smul_of_isOpen (hs : IsOpen s) (hf : LocallyIntegrableOn f s μ)
    (hg : ContinuousOn g s) : LocallyIntegrableOn (fun x => g x • f x) s μ := by
  intro x hx
  obtain ⟨t, ht, hft⟩ := hf x hx
  rw [hs.nhdsWithin_eq hx] at ht
  have hgx : ∀ᶠ y in nhds x, ‖g y‖ ≤ ‖g x‖ + 1 :=
    ((hg.continuousAt (hs.mem_nhds hx)).norm.tendsto.eventually
      (gt_mem_nhds (lt_add_one ‖g x‖))).mono fun _ h => h.le
  obtain ⟨V, hVsub, hV, hxV⟩ := mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem ht hgx)
    (hs.mem_nhds hx))
  refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), ?_⟩
  exact ((hft.mono_set (fun y hy => (hVsub hy).1.1)).bdd_smul (‖g x‖ + 1)
    ((hg.mono fun y hy => (hVsub hy).2).aestronglyMeasurable hV.measurableSet)
    (ae_restrict_of_forall_mem hV.measurableSet fun y hy => (hVsub hy).1.2))

/-- **Dividing out a weight.** If `g • f` is locally integrable on `s`, then `f` is locally
integrable on every locally closed subset `t` of `s` on which the weight `g` is continuous and does
not vanish. -/
theorem of_continuousOn_smul [LocallyCompactSpace X] [T2Space X] {𝕜 : Type*}
    [NormedDivisionRing 𝕜] [SecondCountableTopologyEither X 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {g : X → 𝕜} {t : Set X} (hf : LocallyIntegrableOn (fun x ↦ g x • f x) s μ) (hts : t ⊆ s)
    (ht : IsLocallyClosed t) (hg : ContinuousOn g t) (hg0 : ∀ x ∈ t, g x ≠ 0) :
    LocallyIntegrableOn f t μ := by
  have h := (hf.mono_set hts).continuousOn_smul ht (hg.inv₀ hg0)
  rw [locallyIntegrableOn_iff ht] at h ⊢
  exact fun K hK hKc ↦ (h K hK hKc).congr_fun
    (fun x hx ↦ inv_smul_smul₀ (hg0 x (hK hx)) (f x)) hKc.measurableSet

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

section CompactlySupportedSmul

variable {E F 𝕜 : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [T2Space E] [NormedAddCommGroup F] [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  [SecondCountableTopologyEither E 𝕜] {μ : Measure E}

/-- A factor continuous on a compact set `s` keeps an integrable function integrable when the
function vanishes off `s`. -/
theorem integrable_continuousOn_smul_of_forall_notMem_eq_zero {s : Set E}
    (hs : IsCompact s) {w : E → F} (hw : Integrable w μ) (hw0 : ∀ x ∉ s, w x = 0)
    {f : E → 𝕜} (hf : ContinuousOn f s) : Integrable (fun x => f x • w x) μ :=
  (hw.integrableOn.continuousOn_smul hf hs).integrable_of_forall_notMem_eq_zero
    fun x hx => by simp [hw0 x hx]

end CompactlySupportedSmul

section RadonNikodym

variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `ν ≪ ρ` and `g` is locally integrable for `ν`, then `(dν/dρ) g` is locally integrable for
`ρ`. -/
theorem locallyIntegrable_toReal_rnDeriv_smul {ν ρ : Measure X} [SigmaFinite ν]
    [Measure.HaveLebesgueDecomposition ν ρ] (hνρ : ν ≪ ρ) {g : X → F} (hg : LocallyIntegrable g ν) :
    LocallyIntegrable (fun x => (ν.rnDeriv ρ x).toReal • g x) ρ := by
  intro x
  obtain ⟨s, hs, hgs⟩ := hg x
  refine ⟨interior s, interior_mem_nhds.2 hs, ?_⟩
  have hi := (integrable_rnDeriv_smul_iff hνρ).2
    ((integrable_indicator_iff isOpen_interior.measurableSet).2 (hgs.mono_set interior_subset))
  apply (integrable_indicator_iff isOpen_interior.measurableSet).1
  convert hi using 1
  ext y
  by_cases hy : y ∈ interior s <;> simp [hy]

end RadonNikodym

section NotLocallyIntegrable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [HasContDiffBump E] [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F]

/-- An almost everywhere strongly measurable function `g` that is not locally integrable has an
infinite weighted integral `∫⁻ ψ ‖g‖ₑ = ∞` against some nonnegative smooth compactly supported
weight `ψ`. -/
theorem exists_lintegral_ofReal_mul_enorm_eq_top_of_not_locallyIntegrable {μ : Measure E}
    {g : E → F} (hg : AEStronglyMeasurable g μ) (hgi : ¬LocallyIntegrable g μ) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      ∫⁻ x, ENNReal.ofReal (ψ x) * ‖g x‖ₑ ∂μ = ⊤ := by
  obtain ⟨K, hK, hKi⟩ : ∃ K, IsCompact K ∧ ¬IntegrableOn g K μ := by
    by_contra! h
    exact hgi (locallyIntegrable_iff.2 h)
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x ↦ b.nonneg, eq_top_iff.2 ?_⟩
  calc ⊤ = ∫⁻ x in K, ‖g x‖ₑ ∂μ := by
        by_contra h
        exact hKi ⟨hg.restrict, lt_top_iff_ne_top.2 (Ne.symm h)⟩
    _ = ∫⁻ x in K, ENNReal.ofReal (b x) * ‖g x‖ₑ ∂μ := by
      refine setLIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
      rw [b.one_of_mem_closedBall (hKR hx), ENNReal.ofReal_one, one_mul]
    _ ≤ ∫⁻ x, ENNReal.ofReal (b x) * ‖g x‖ₑ ∂μ := setLIntegral_le_lintegral _ _

end NotLocallyIntegrable

end MeasureTheory
