/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Map
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.L1AddLinfty
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Integral
import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Measurable
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.Disjoint
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# The Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`

For a compatible couple `(X₀, X₁)` and `1 ≤ p₀, p₁ ≤ ∞`, the Bochner spaces `L^{p₀}(μ; X₀)` and
`L^{p₁}(μ; X₁)` form a compatible couple, `TauCeti.CompatibleCouple.bochnerCouple`. Its ambient
space is `L¹ + L^∞` of the Banach sum `X₀ + X₁` (`TauCeti.L1AddLinfty`), into which a function is
embedded by composing it with `X₀ → X₀ + X₁` or `X₁ → X₀ + X₁`. Using the Banach sum rather than
the ambient space of `(X₀, X₁)` makes the construction work even when that ambient space is merely
a Hausdorff topological vector space. Two functions have the same image exactly when their values
agree almost everywhere in the ambient space of the fibre couple
(`TauCeti.CompatibleCouple.bochnerCouple_embed₀_eq_embed₁_iff`). Hence operators between Bochner
spaces that agree on common functions and preserve the upper endpoints form a map of Bochner couples
(`TauCeti.CompatibleCouple.bochnerCouple_fstToSum_eq_sndToSum_restrict`).

At the infinite exponent the upper endpoint is restricted to the classes of σ-finite support,
`TauCeti.bochnerUpperEndpoint`, which is all of `L^{p₁}` for `p₁ < ∞`
(`TauCeti.bochnerUpperEndpoint_eq_top`) and `TauCeti.linftySigma` for `p₁ = ∞`
(`TauCeti.bochnerUpperEndpoint_top`). This is the support convention for Bochner functions over
an arbitrary measure: the classes of `L^{p₁}` for `p₁ < ∞`, and the classes of σ-finite support
for `p₁ = ∞`, are approximated almost everywhere by simple functions supported on sets of finite
measure. The lower endpoint is not restricted, so for `p₀ = ∞` it also contains classes without
such an approximation. For every exponent, the upper endpoint consists of the classes that vanish
off a set on which `μ` is σ-finite (`TauCeti.mem_bochnerUpperEndpoint_iff_exists_sigmaFinite`),
and cutting off to such a set maps `Lᵖ` into it
(`TauCeti.bochnerUpperEndpoint.indicatorMultiplication`). Hence the splitting
`Lᵖ ⊆ L^{p₀} + L^{p₁}` for `p` between nonzero `p₀` and `p₁` restricts to the upper endpoints
(`TauCeti.bochnerUpperEndpoint.exists_add_ae_eq_of_mem_uIcc`). Two compatible additive maps `T₀`
and `T₁` on the upper endpoints for `p₀` and `p₁` define `T₀ f₀ + T₁ f₁` on the sums `f₀ + f₁`
(`TauCeti.bochnerUpperEndpoint.coeFn_add_ae_eq_of_ae_eq_add`).

Multiplying a vector by the indicator of a set `A` of finite measure,
`x ↦ 𝟙_A x`, is a map of couples from `(X₀, X₁)` to the Bochner couple. It induces
`TauCeti.CompatibleCouple.bochnerIndicator : X₀ + X₁ → L^{p₀}(μ; X₀) + L^{p₁}(μ; X₁)`, which lies
over `u ↦ 𝟙_A u` in `L¹ + L^∞` (`TauCeti.CompatibleCouple.sumSpaceEmbed_bochnerIndicator`), and
the map of intersections
`TauCeti.CompatibleCouple.bochnerInterIndicator : X₀ ∩ X₁ → L^{p₀}(μ; X₀) ∩ L^{p₁}(μ; X₁)`.
These maps build the simple functions with values in an interpolation space of `(X₀, X₁)`, and
they vanish on null sets (`TauCeti.CompatibleCouple.bochnerIndicator_eq_zero_of_measure_eq_zero`).

Conversely, integration over a set `A` of finite measure, `u ↦ ∫_A u`, is a map
`TauCeti.CompatibleCouple.bochnerSetIntegral : L^{p₀}(μ; X₀) + L^{p₁}(μ; X₁) → X₀ + X₁` over
real or complex scalars. It is the set integral of the function with values in `X₀ + X₁` that
represents `u` in `L¹ + L^∞` (`TauCeti.CompatibleCouple.bochnerSetIntegral_eq_setIntegral`). On a
simple function `∑ i, 𝟙_{A i} x i` over pairwise disjoint cells it gives `μ(A i) x i`
(`TauCeti.CompatibleCouple.bochnerSetIntegral_eq_measureReal_smul`).

Similarly, averaging over a set `s` of finite measure, `f ↦ ⨍_s f`, is a map of couples from the
Bochner couple to `(X₀, X₁)`, since the two components of an element of the intersection have the
same average in `X₀ + X₁` (`TauCeti.CompatibleCouple.fstToSum_setAverageLp_interFst`). It induces
`TauCeti.CompatibleCouple.bochnerSetAverage : L^{p₀}(μ; X₀) + L^{p₁}(μ; X₁) → X₀ + X₁`, which sends
`𝟙_t x` to `(μ (t ∩ s) / μ s) x` (`TauCeti.CompatibleCouple.bochnerSetAverage_bochnerIndicator`).
Hence on a cell of positive measure it recovers the value of a simple function of pairwise disjoint
cells (`TauCeti.CompatibleCouple.bochnerSetAverage_sum_bochnerIndicator`), which is how norms of
simple functions in an interpolation space of the Bochner couple are bounded below by the norms of
their values.

Finally, an element of the intersection of the Bochner couple has a strongly measurable
representative with values in `X₀ ∩ X₁`. Composing it with a continuous linear map on `X₀ ∩ X₁` that
satisfies an interpolation inequality `‖J x‖ ≤ c ‖x‖_{X₀} ^ (1 - θ) ‖x‖_{X₁} ^ θ` gives a function
in `Lᵖ` for the interpolated exponent `1 / p = (1 - θ) / p₀ + θ / p₁`
(`TauCeti.CompatibleCouple.exists_interFst_ae_eq_and_memLp_comp`), by Hölder's inequality.
A Bochner function with values in a space `S` mapped injectively into `X₀ + X₁` is such an element
of the intersection exactly when it agrees almost everywhere with the representative, mapped into
`S` (`TauCeti.CompatibleCouple.ofLp_compLp_eq_sumSpaceEmbed_fstToSum_iff`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Chapter 2 and Appendix C.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §5.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

section UpperEndpoint

variable (𝕜 X : Type*) {α : Type*} {mα : MeasurableSpace α} [NormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p : ℝ≥0∞) (μ : Measure α)

/-- The upper endpoint of the Bochner couple: the classes of `Lᵖ(μ; X)` that, when `p = ∞`, are
almost everywhere finitely strongly measurable, that is, vanish off a set on which `μ` is
σ-finite. For `p < ∞` this is all of `Lᵖ(μ; X)` (`TauCeti.bochnerUpperEndpoint_eq_top`), and for
`p = ∞` it is `TauCeti.linftySigma` (`TauCeti.bochnerUpperEndpoint_top`). -/
def bochnerUpperEndpoint : Submodule 𝕜 (Lp X p μ) where
  carrier := {f | p = ∞ → AEFinStronglyMeasurable f μ}
  zero_mem' _ := (aefinStronglyMeasurable_zero μ).congr (Lp.coeFn_zero X p μ).symm
  add_mem' hf hg hp := ((hf hp).add (hg hp)).congr (Lp.coeFn_add _ _).symm
  smul_mem' c _ hf hp := ((hf hp).const_smul c).congr (Lp.coeFn_smul c _).symm

variable {𝕜 X p μ}

@[simp]
theorem mem_bochnerUpperEndpoint_iff {f : Lp X p μ} :
    f ∈ bochnerUpperEndpoint 𝕜 X p μ ↔ (p = ∞ → AEFinStronglyMeasurable f μ) :=
  Iff.rfl

/-- For a finite exponent the upper endpoint of the Bochner couple is all of `Lᵖ`. -/
theorem bochnerUpperEndpoint_eq_top (hp : p ≠ ∞) : bochnerUpperEndpoint 𝕜 X p μ = ⊤ :=
  top_unique fun _ _ h => absurd h hp

/-- At the infinite exponent the upper endpoint of the Bochner couple is `TauCeti.linftySigma`. -/
theorem bochnerUpperEndpoint_top : bochnerUpperEndpoint 𝕜 X ∞ μ = linftySigma 𝕜 X μ := by
  ext f
  simp

/-- **σ-finite support.** For every exponent, a class of `Lᵖ` lies in the upper endpoint of the
Bochner couple exactly when it vanishes almost everywhere off a measurable set on which the measure
is σ-finite. -/
theorem mem_bochnerUpperEndpoint_iff_exists_sigmaFinite {f : Lp X p μ} :
    f ∈ bochnerUpperEndpoint 𝕜 X p μ ↔
      ∃ t, MeasurableSet t ∧ SigmaFinite (μ.restrict t) ∧ ∀ᵐ x ∂μ, x ∉ t → f x = 0 := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [bochnerUpperEndpoint_top, mem_linftySigma_iff_exists_sigmaFinite]
  · simp only [bochnerUpperEndpoint_eq_top hp, Submodule.mem_top, true_iff]
    obtain ⟨t, ht, h₀, hσ⟩ := ((Lp.memLp f).aefinStronglyMeasurable hp).exists_set_sigmaFinite
    exact ⟨t, ht, hσ, (ae_restrict_iff' ht.compl).1 h₀⟩

/-- Membership in the upper endpoint of the Bochner couple depends only on the function, not on the
exponent: if `f ∈ Lᵖ` lies in it and agrees almost everywhere with `g ∈ Lʳ`, so does `g`. -/
theorem mem_bochnerUpperEndpoint_of_ae_eq {r : ℝ≥0∞} {f : Lp X p μ} {g : Lp X r μ}
    (hf : f ∈ bochnerUpperEndpoint 𝕜 X p μ) (hfg : f =ᵐ[μ] g) :
    g ∈ bochnerUpperEndpoint 𝕜 X r μ := by
  obtain ⟨t, ht, hσ, hft⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 hf
  refine mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.2 ⟨t, ht, hσ, ?_⟩
  filter_upwards [hft, hfg] with x hx hxg hxt
  rw [← hxg, hx hxt]

/-- On a σ-finite measure space the upper endpoint of the Bochner couple is all of `Lᵖ`, also for
`p = ∞`. -/
@[simp]
theorem bochnerUpperEndpoint_eq_top_of_sigmaFinite [SigmaFinite μ] :
    bochnerUpperEndpoint 𝕜 X p μ = ⊤ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [bochnerUpperEndpoint_top, linftySigma_eq_top]
  · exact bochnerUpperEndpoint_eq_top hp

theorem isClosed_bochnerUpperEndpoint [Fact (1 ≤ p)] :
    IsClosed (bochnerUpperEndpoint 𝕜 X p μ : Set (Lp X p μ)) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [bochnerUpperEndpoint_top]
    exact isClosed_linftySigma
  · rw [bochnerUpperEndpoint_eq_top hp, Submodule.top_coe]
    exact isClosed_univ

instance [CompleteSpace X] [Fact (1 ≤ p)] : CompleteSpace (bochnerUpperEndpoint 𝕜 X p μ) :=
  isClosed_bochnerUpperEndpoint.isComplete.completeSpace_coe

/-- Two continuous semilinear maps on the upper endpoint for the exponent `p` that agree on its
elements in `Lʳ` are equal, for every `r` if `p < ∞` and for `r = ∞` if `p = ∞`. This is
`MeasureTheory.Lp.continuousLinearMap_ext_of_memLp` with σ-finite supports. -/
theorem bochnerUpperEndpoint.continuousLinearMap_ext_of_memLp [Fact (1 ≤ p)] {R G : Type*}
    [Semiring R] {σ : 𝕜 →+* R} [AddCommMonoid G] [Module R G] [TopologicalSpace G] [T2Space G]
    {r : ℝ≥0∞} (hr : p = ∞ → r = ∞) {S S' : bochnerUpperEndpoint 𝕜 X p μ →SL[σ] G}
    (h : ∀ f : bochnerUpperEndpoint 𝕜 X p μ, MemLp (f : Lp X p μ) r μ → S f = S' f) : S = S' := by
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain rfl := hr rfl
    exact ContinuousLinearMap.ext fun f ↦ h f (Lp.memLp _)
  · let e : bochnerUpperEndpoint 𝕜 X p μ ≃ₗᵢ[𝕜] Lp X p μ :=
      LinearIsometryEquiv.ofTop _ _ (bochnerUpperEndpoint_eq_top hp)
    let i : Lp X p μ →L[𝕜] bochnerUpperEndpoint 𝕜 X p μ := e.symm
    have key : S.comp i = S'.comp i :=
      Lp.continuousLinearMap_ext_of_memLp (absurd · hp) fun f hf ↦
        h (e.symm f) (by rwa [LinearIsometryEquiv.ofTop_symm_apply_coe])
    ext f
    simpa [i] using congr($key (e f))

/-- For additive maps `T₀` and `T₁` from the upper endpoints for `p₀` and `p₁` to `L^{q₀}` and
`L^{q₁}` that agree almost everywhere on functions agreeing almost everywhere, the sum
`T₀ f₀ + T₁ f₁` depends only on the sum `f₀ + f₁`. This is
`TauCeti.CompatibleCouple.lebesgue_coeFn_add_ae_eq_of_ae_eq_add` with σ-finite supports. -/
theorem bochnerUpperEndpoint.coeFn_add_ae_eq_of_ae_eq_add {β Y F₀ F₁ : Type*}
    {mβ : MeasurableSpace β} {ν : Measure β} [NormedAddCommGroup Y] {p₀ p₁ q₀ q₁ : ℝ≥0∞}
    [FunLike F₀ (bochnerUpperEndpoint 𝕜 X p₀ μ) (Lp Y q₀ ν)]
    [AddMonoidHomClass F₀ (bochnerUpperEndpoint 𝕜 X p₀ μ) (Lp Y q₀ ν)]
    [FunLike F₁ (bochnerUpperEndpoint 𝕜 X p₁ μ) (Lp Y q₁ ν)]
    [AddMonoidHomClass F₁ (bochnerUpperEndpoint 𝕜 X p₁ μ) (Lp Y q₁ ν)] (T₀ : F₀) (T₁ : F₁)
    (h : ∀ (f₀ : bochnerUpperEndpoint 𝕜 X p₀ μ) (f₁ : bochnerUpperEndpoint 𝕜 X p₁ μ),
      ⇑(f₀ : Lp X p₀ μ) =ᵐ[μ] ⇑(f₁ : Lp X p₁ μ) → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
    {f₀ g₀ : bochnerUpperEndpoint 𝕜 X p₀ μ} {f₁ g₁ : bochnerUpperEndpoint 𝕜 X p₁ μ}
    (hfg : ⇑(f₀ : Lp X p₀ μ) + ⇑(f₁ : Lp X p₁ μ) =ᵐ[μ] ⇑(g₀ : Lp X p₀ μ) + ⇑(g₁ : Lp X p₁ μ)) :
    ⇑(T₀ f₀) + ⇑(T₁ f₁) =ᵐ[ν] ⇑(T₀ g₀) + ⇑(T₁ g₁) := by
  have key := h (f₀ - g₀) (g₁ - f₁) (by
    filter_upwards [hfg, Lp.coeFn_sub (f₀ : Lp X p₀ μ) g₀, Lp.coeFn_sub (g₁ : Lp X p₁ μ) f₁] with
      x hx h₀ h₁
    rw [Submodule.coe_sub, Submodule.coe_sub, h₀, h₁, Pi.sub_apply, Pi.sub_apply,
      sub_eq_sub_iff_add_eq_add, add_comm (_ : X) ((g₀ : Lp X p₀ μ) x)]
    exact hx)
  rw [map_sub, map_sub] at key
  filter_upwards [key, Lp.coeFn_sub (T₀ f₀) (T₀ g₀), Lp.coeFn_sub (T₁ g₁) (T₁ f₁)] with x hx h₀ h₁
  rwa [h₀, h₁, Pi.sub_apply, Pi.sub_apply, sub_eq_sub_iff_add_eq_add,
    add_comm (T₁ g₁ x) (T₀ g₀ x)] at hx

/-- An element of the upper endpoint for the exponent `p` is the sum of elements of the upper
endpoints for `p₀` and `p₁` whenever `p` lies between nonzero `p₀` and `p₁`, in either order, each
of norm at most `‖f‖`. This is `MeasureTheory.Lp.exists_add_ae_eq_of_mem_uIcc` with σ-finite
supports. The norms are those of the `Lʳ` spaces, since the exponents may be less than one. -/
theorem bochnerUpperEndpoint.exists_add_ae_eq_of_mem_uIcc {p₀ p₁ : ℝ≥0∞}
    (f : bochnerUpperEndpoint 𝕜 X p μ) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (hp : p ∈ Set.uIcc p₀ p₁) :
    ∃ (g : bochnerUpperEndpoint 𝕜 X p₀ μ) (h : bochnerUpperEndpoint 𝕜 X p₁ μ),
      ⇑(g : Lp X p₀ μ) + ⇑(h : Lp X p₁ μ) =ᵐ[μ] ⇑(f : Lp X p μ) ∧
        ‖(g : Lp X p₀ μ)‖ ≤ ‖(f : Lp X p μ)‖ ∧ ‖(h : Lp X p₁ μ)‖ ≤ ‖(f : Lp X p μ)‖ := by
  obtain ⟨g, h, hgh, hg, hh⟩ := Lp.exists_add_ae_eq_of_mem_uIcc (f : Lp X p μ) hp₀ hp₁ hp
  obtain ⟨t, ht, hσ, hft⟩ := mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.1 f.property
  -- Cut both summands off to a set `t` on which `μ` is σ-finite and off which `f` vanishes.
  have cutoff {r : ℝ≥0∞} (u : Lp X r μ) : ∃ v : bochnerUpperEndpoint 𝕜 X r μ,
      ⇑(v : Lp X r μ) =ᵐ[μ] t.indicator u ∧ ‖(v : Lp X r μ)‖ ≤ ‖u‖ := by
    have hu := (Lp.memLp u).indicator ht.nullMeasurableSet
    refine ⟨⟨hu.toLp _, mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.2 ⟨t, ht, hσ, ?_⟩⟩,
      hu.coeFn_toLp, ?_⟩
    · filter_upwards [hu.coeFn_toLp] with x hx hxt
      rw [hx, Set.indicator_of_notMem hxt]
    · rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_indicator_le _ ht.nullMeasurableSet)
  obtain ⟨g', hg', hg'g⟩ := cutoff g
  obtain ⟨h', hh', hh'h⟩ := cutoff h
  refine ⟨g', h', ?_, hg'g.trans hg, hh'h.trans hh⟩
  filter_upwards [hg', hh', hgh, hft] with x hgx hhx hx hfx
  rw [Pi.add_apply, hgx, hhx]
  by_cases hxt : x ∈ t
  · rw [Set.indicator_of_mem hxt, Set.indicator_of_mem hxt]
    exact hx
  · rw [Set.indicator_of_notMem hxt, Set.indicator_of_notMem hxt, hfx hxt, add_zero]

/-- An indicator class of a set of finite measure lies in the upper endpoint of the Bochner
couple. -/
theorem indicatorConstLp_mem_bochnerUpperEndpoint {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : X) : indicatorConstLp p hs hμs x ∈ bochnerUpperEndpoint 𝕜 X p μ := by
  rintro rfl
  have : Fact (μ s < ∞) := ⟨hμs.lt_top⟩
  have h := (mem_linftySigma_iff_exists_sigmaFinite (𝕜 := 𝕜) (f := indicatorConstLp ∞ hs hμs x)).2
    ⟨s, hs, inferInstance, by
      filter_upwards [indicatorConstLp_coeFn (p := ∞) (hs := hs) (hμs := hμs) (c := x)] with a ha
      intro has
      rw [ha, Set.indicator_of_notMem has]⟩
  exact (mem_linftySigma_iff (𝕜 := 𝕜)).1 h

variable (𝕜 p) in
/-- `TauCeti.indicatorConstLpL`, `x ↦ 𝟙_s x`, with values in the upper endpoint of the Bochner
couple. -/
def bochnerUpperIndicatorL [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    X →L[𝕜] bochnerUpperEndpoint 𝕜 X p μ :=
  (indicatorConstLpL 𝕜 p hs hμs).codRestrict _ fun x => by
    rw [indicatorConstLpL_apply]
    exact indicatorConstLp_mem_bochnerUpperEndpoint hs hμs x

@[simp]
theorem coe_bochnerUpperIndicatorL_apply [Fact (1 ≤ p)] {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : X) :
    (bochnerUpperIndicatorL 𝕜 p hs hμs x : Lp X p μ) = indicatorConstLp p hs hμs x := by
  simp [bochnerUpperIndicatorL]

end UpperEndpoint

section Cutoff

variable {𝕜 X α : Type*} {mα : MeasurableSpace α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

/-- Cutting off to a measurable set on which `μ` is σ-finite maps `Lᵖ` into the upper endpoint of
the Bochner couple. -/
theorem indicatorMultiplication_mem_bochnerUpperEndpoint {s : Set α} (hs : MeasurableSet s)
    [SigmaFinite (μ.restrict s)] (f : Lp X p μ) :
    Lp.indicatorMultiplication 𝕜 p hs f ∈ bochnerUpperEndpoint 𝕜 X p μ :=
  mem_bochnerUpperEndpoint_iff_exists_sigmaFinite.2 ⟨s, hs, inferInstance, by
    filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := 𝕜) hs f] with x hx hxs
    rw [hx, Set.indicator_of_notMem hxs]⟩

variable (𝕜 p) in
/-- `MeasureTheory.Lp.indicatorMultiplication`, the multiplication by the indicator of a set `s`,
with values in the upper endpoint of the Bochner couple, for a set `s` on which `μ` is σ-finite. -/
def bochnerUpperEndpoint.indicatorMultiplication {s : Set α} (hs : MeasurableSet s)
    [SigmaFinite (μ.restrict s)] : Lp X p μ →L[𝕜] bochnerUpperEndpoint 𝕜 X p μ :=
  (Lp.indicatorMultiplication 𝕜 p hs).codRestrict _
    (indicatorMultiplication_mem_bochnerUpperEndpoint hs)

/-- In `Lᵖ`, `TauCeti.bochnerUpperEndpoint.indicatorMultiplication` has the same values as
`MeasureTheory.Lp.indicatorMultiplication`. -/
@[simp]
theorem bochnerUpperEndpoint.coe_indicatorMultiplication_apply {s : Set α} (hs : MeasurableSet s)
    [SigmaFinite (μ.restrict s)] (f : Lp X p μ) :
    (bochnerUpperEndpoint.indicatorMultiplication 𝕜 p hs f : Lp X p μ) =
      Lp.indicatorMultiplication 𝕜 p hs f := by
  rw [bochnerUpperEndpoint.indicatorMultiplication, ContinuousLinearMap.coe_codRestrict_apply]

/-- `TauCeti.bochnerUpperEndpoint.indicatorMultiplication` multiplies by the indicator of `s` almost
everywhere. -/
theorem bochnerUpperEndpoint.indicatorMultiplication_ae {s : Set α} (hs : MeasurableSet s)
    [SigmaFinite (μ.restrict s)] (f : Lp X p μ) :
    ⇑(bochnerUpperEndpoint.indicatorMultiplication 𝕜 p hs f : Lp X p μ) =ᵐ[μ] s.indicator f := by
  rw [bochnerUpperEndpoint.coe_indicatorMultiplication_apply]
  exact Lp.indicatorMultiplication_ae hs f

/-- Applying `TauCeti.bochnerUpperEndpoint.indicatorMultiplication` does not increase the norm. -/
theorem bochnerUpperEndpoint.norm_indicatorMultiplication_apply_le {s : Set α}
    (hs : MeasurableSet s) [SigmaFinite (μ.restrict s)] (f : Lp X p μ) :
    ‖bochnerUpperEndpoint.indicatorMultiplication 𝕜 p hs f‖ ≤ ‖f‖ := by
  rw [← Submodule.norm_coe, bochnerUpperEndpoint.coe_indicatorMultiplication_apply]
  exact Lp.norm_indicatorMultiplication_apply_le hs f

end Cutoff

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {α : Type*} {mα : MeasurableSpace α}

/-- The Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` of a compatible couple `(X₀, X₁)`, for
`1 ≤ p₀, p₁ ≤ ∞`. Both endpoints are embedded into `L¹ + L^∞` of the Banach sum `X₀ + X₁` by
composing with the inclusions `X₀ → X₀ + X₁` and `X₁ → X₀ + X₁`; at `p₁ = ∞` the upper endpoint
is restricted to the classes of σ-finite support (`TauCeti.bochnerUpperEndpoint`). -/
def bochnerCouple (C : CompatibleCouple 𝕜 X₀ X₁ V) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)]
    [Fact (1 ≤ p₁)] (μ : Measure α) :
    CompatibleCouple 𝕜 (Lp X₀ p₀ μ) (bochnerUpperEndpoint 𝕜 X₁ p₁ μ)
      (L1AddLinfty 𝕜 C.SumSpace μ) where
  embed₀ := L1AddLinfty.ofLp.comp (C.fstToSum.compLpL p₀ μ)
  embed₁ := L1AddLinfty.ofLp.comp ((C.sndToSum.compLpL p₁ μ).comp
    (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL)
  embed₀_injective :=
    L1AddLinfty.ofLp_injective.comp (C.fstToSum.compLp_injective C.fstToSum_injective)
  embed₁_injective :=
    L1AddLinfty.ofLp_injective.comp ((C.sndToSum.compLp_injective C.sndToSum_injective).comp
      Subtype.val_injective)

variable (C : CompatibleCouple 𝕜 X₀ X₁ V) {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  {μ : Measure α}

@[simp]
theorem bochnerCouple_embed₀_apply (f : Lp X₀ p₀ μ) :
    (C.bochnerCouple p₀ p₁ μ).embed₀ f = L1AddLinfty.ofLp (C.fstToSum.compLp f) :=
  (rfl)

@[simp]
theorem bochnerCouple_embed₁_apply (g : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    (C.bochnerCouple p₀ p₁ μ).embed₁ g = L1AddLinfty.ofLp (C.sndToSum.compLp (g : Lp X₁ p₁ μ)) :=
  (rfl)

/-- A class of `L^{p₀}(μ; X₀)` and a class of `L^{p₁}(μ; X₁)`, with values taken in `X₀ + X₁`, are
the same element of `L¹ + L^∞` exactly when their values agree almost everywhere in the ambient
space of the fibre couple. -/
theorem ofLp_fstToSum_compLp_eq_ofLp_sndToSum_compLp_iff (f : Lp X₀ p₀ μ) (g : Lp X₁ p₁ μ) :
    (L1AddLinfty.ofLp (C.fstToSum.compLp f) : L1AddLinfty 𝕜 C.SumSpace μ) =
        L1AddLinfty.ofLp (C.sndToSum.compLp g) ↔
      ∀ᵐ a ∂μ, C.embed₀ (f a) = C.embed₁ (g a) := by
  rw [L1AddLinfty.ofLp_eq_ofLp_iff]
  refine Filter.eventually_congr ?_
  filter_upwards [C.fstToSum.coeFn_compLp f, C.sndToSum.coeFn_compLp g] with a h₀ h₁
  rw [h₀, h₁, fstToSum_eq_sndToSum_iff]

/-- Two functions of the Bochner couple have the same image in `L¹ + L^∞` exactly when their
values agree almost everywhere in the ambient space of the fibre couple. -/
theorem bochnerCouple_embed₀_eq_embed₁_iff (f : Lp X₀ p₀ μ)
    (g : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    (C.bochnerCouple p₀ p₁ μ).embed₀ f = (C.bochnerCouple p₀ p₁ μ).embed₁ g ↔
      ∀ᵐ a ∂μ, C.embed₀ (f a) = C.embed₁ ((g : Lp X₁ p₁ μ) a) := by
  rw [bochnerCouple_embed₀_apply, bochnerCouple_embed₁_apply,
    ofLp_fstToSum_compLp_eq_ofLp_sndToSum_compLp_iff]

/-- A pair of functions lies in the intersection of the Bochner couple exactly when their values
agree almost everywhere in the ambient space of the fibre couple. -/
theorem mem_bochnerCouple_inter_iff {x : Lp X₀ p₀ μ × bochnerUpperEndpoint 𝕜 X₁ p₁ μ} :
    x ∈ (C.bochnerCouple p₀ p₁ μ).inter ↔
      ∀ᵐ a ∂μ, C.embed₀ (x.1 a) = C.embed₁ ((x.2 : Lp X₁ p₁ μ) a) := by
  rw [mem_inter_iff, bochnerCouple_embed₀_eq_embed₁_iff]

/-- A Bochner function `f` with values in a space `S` mapped into `X₀ + X₁`, and a class `g` of
`L^{p₀}(μ; X₀)`, are the same element of `L¹ + L^∞` exactly when their values agree almost
everywhere in `X₀ + X₁`. -/
theorem ofLp_compLp_eq_sumSpaceEmbed_fstToSum_iff_ae {S : Type*} [NormedAddCommGroup S]
    [NormedSpace 𝕜 S] (J : S →L[𝕜] C.SumSpace) {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp S p μ)
    (g : Lp X₀ p₀ μ) :
    L1AddLinfty.ofLp (J.compLp f) =
        (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed ((C.bochnerCouple p₀ p₁ μ).fstToSum g) ↔
      ∀ᵐ a ∂μ, J (f a) = C.fstToSum (g a) := by
  rw [sumSpaceEmbed_fstToSum, bochnerCouple_embed₀_apply, L1AddLinfty.ofLp_eq_ofLp_iff]
  refine Filter.eventually_congr ?_
  filter_upwards [J.coeFn_compLp f, C.fstToSum.coeFn_compLp g] with a h₀ h₁
  rw [h₀, h₁]

/-- **Maps of Bochner couples.** Let the operators `T₀ : L^{p₀}(μ; X₀) → L^{r₀}(ν; Y₀)` and
`T₁ : L^{p₁}(μ; X₁) → L^{r₁}(ν; Y₁)` agree on functions that agree almost everywhere in the ambient
space, and let `T₁` preserve the classes of σ-finite support. Then `T₀` and the restriction of `T₁`
agree on the intersection of the Bochner couple, so they induce maps of sums and of interpolation
spaces. -/
theorem bochnerCouple_fstToSum_eq_sndToSum_restrict {Y₀ Y₁ W β : Type*} [NormedAddCommGroup Y₀]
    [NormedSpace 𝕜 Y₀] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [AddCommGroup W] [Module 𝕜 W]
    [TopologicalSpace W] [ContinuousAdd W] [T1Space W] {mβ : MeasurableSpace β} {ν : Measure β}
    {r₀ r₁ : ℝ≥0∞} [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)] (D : CompatibleCouple 𝕜 Y₀ Y₁ W)
    (T₀ : Lp X₀ p₀ μ →L[𝕜] Lp Y₀ r₀ ν) (T₁ : Lp X₁ p₁ μ →L[𝕜] Lp Y₁ r₁ ν)
    (hT₁ : ∀ g ∈ bochnerUpperEndpoint 𝕜 X₁ p₁ μ, T₁ g ∈ bochnerUpperEndpoint 𝕜 Y₁ r₁ ν)
    (h : ∀ (f : Lp X₀ p₀ μ) (g : Lp X₁ p₁ μ), (∀ᵐ a ∂μ, C.embed₀ (f a) = C.embed₁ (g a)) →
      ∀ᵐ b ∂ν, D.embed₀ (T₀ f b) = D.embed₁ (T₁ g b))
    (u : (C.bochnerCouple p₀ p₁ μ).inter) :
    (D.bochnerCouple r₀ r₁ ν).fstToSum (T₀ ((C.bochnerCouple p₀ p₁ μ).interFst u)) =
      (D.bochnerCouple r₀ r₁ ν).sndToSum
        (T₁.restrict hT₁ ((C.bochnerCouple p₀ p₁ μ).interSnd u)) := by
  rw [fstToSum_eq_sndToSum_iff, bochnerCouple_embed₀_eq_embed₁_iff]
  exact h _ _ (by simpa using C.mem_bochnerCouple_inter_iff.1 u.property)

/-- The vectors `𝟙_A x₀` and `𝟙_A x₁` represent the same element of the sum of the Bochner couple
whenever `(x₀, x₁)` lies in the intersection of `(X₀, X₁)`: the endpoint indicator maps are
compatible. -/
theorem bochnerCouple_fstToSum_indicatorConstLpL_interFst {A : Set α} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) (x : C.inter) :
    (C.bochnerCouple p₀ p₁ μ).fstToSum (indicatorConstLpL 𝕜 p₀ hA hμA (C.interFst x)) =
      (C.bochnerCouple p₀ p₁ μ).sndToSum (bochnerUpperIndicatorL 𝕜 p₁ hA hμA (C.interSnd x)) := by
  refine sumSpace_ext _ ?_
  rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, bochnerCouple_embed₀_eq_embed₁_iff,
    indicatorConstLpL_apply, coe_bochnerUpperIndicatorL_apply]
  filter_upwards [indicatorConstLp_coeFn (p := p₀) (hs := hA) (hμs := hμA) (c := C.interFst x),
    indicatorConstLp_coeFn (p := p₁) (hs := hA) (hμs := hμA) (c := C.interSnd x)] with a h₀ h₁
  simp only [h₀, h₁]
  by_cases ha : a ∈ A
  · simp only [ha, Set.indicator_of_mem]
    exact C.embed₀_interFst x
  · simp [ha]

variable (p₀ p₁) in
/-- Multiplication by the indicator of a set `A` of finite measure, `u ↦ 𝟙_A u`, as a map from the
sum `X₀ + X₁` to the sum of the Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`. It is induced by
the map of couples `x ↦ 𝟙_A x` (`bochnerIndicator_fstToSum`, `bochnerIndicator_sndToSum`) and lies
over `u ↦ 𝟙_A u` in `L¹ + L^∞` (`sumSpaceEmbed_bochnerIndicator`). -/
def bochnerIndicator {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    C.SumSpace →L[𝕜] (C.bochnerCouple p₀ p₁ μ).SumSpace :=
  C.sumLift ((C.bochnerCouple p₀ p₁ μ).fstToSum.comp (indicatorConstLpL 𝕜 p₀ hA hμA))
    ((C.bochnerCouple p₀ p₁ μ).sndToSum.comp (bochnerUpperIndicatorL 𝕜 p₁ hA hμA))
    fun x => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact C.bochnerCouple_fstToSum_indicatorConstLpL_interFst hA hμA x

/-- `bochnerIndicator` is the map of sums induced by the endpoint indicator maps. -/
theorem bochnerIndicator_eq_sumLift {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    C.bochnerIndicator p₀ p₁ hA hμA =
      C.sumLift ((C.bochnerCouple p₀ p₁ μ).fstToSum.comp (indicatorConstLpL 𝕜 p₀ hA hμA))
        ((C.bochnerCouple p₀ p₁ μ).sndToSum.comp (bochnerUpperIndicatorL 𝕜 p₁ hA hμA))
        (C.bochnerCouple_fstToSum_indicatorConstLpL_interFst hA hμA) :=
  (rfl)

@[simp]
theorem bochnerIndicator_fstToSum {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (x : X₀) :
    C.bochnerIndicator p₀ p₁ hA hμA (C.fstToSum x) =
      (C.bochnerCouple p₀ p₁ μ).fstToSum (indicatorConstLp p₀ hA hμA x) := by
  simp [bochnerIndicator]

@[simp]
theorem bochnerIndicator_sndToSum {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (x : X₁) :
    C.bochnerIndicator p₀ p₁ hA hμA (C.sndToSum x) =
      (C.bochnerCouple p₀ p₁ μ).sndToSum (bochnerUpperIndicatorL 𝕜 p₁ hA hμA x) := by
  simp [bochnerIndicator]

/-- `bochnerIndicator` lies over multiplication by the indicator of `A` in `L¹ + L^∞`: the element
`𝟙_A u` of the sum of the Bochner couple is the function `𝟙_A u` with values in `X₀ + X₁`, taken
in any `Lq`. -/
theorem sumSpaceEmbed_bochnerIndicator (q : ℝ≥0∞) [Fact (1 ≤ q)] {A : Set α}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (u : C.SumSpace) :
    (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed (C.bochnerIndicator p₀ p₁ hA hμA u) =
      L1AddLinfty.ofLp (indicatorConstLp q hA hμA u) := by
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
  have h (r : ℝ≥0∞) [Fact (1 ≤ r)] (y : C.SumSpace) :
      (L1AddLinfty.ofLp (indicatorConstLp r hA hμA y) : L1AddLinfty 𝕜 C.SumSpace μ) =
        L1AddLinfty.ofLp (indicatorConstLp q hA hμA y) :=
    L1AddLinfty.ofLp_eq_ofLp_iff.2 (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm)
  simp only [map_add, bochnerIndicator_fstToSum, bochnerIndicator_sndToSum, sumSpaceEmbed_fstToSum,
    sumSpaceEmbed_sndToSum, bochnerCouple_embed₀_apply, bochnerCouple_embed₁_apply,
    coe_bochnerUpperIndicatorL_apply, ContinuousLinearMap.compLp_indicatorConstLp, h]
  rw [← map_add, indicatorConstLp_add]

variable (p₀ p₁) in
/-- Multiplication by the indicator of a set `A` of finite measure, `x ↦ 𝟙_A x`, as a map from the
intersection `X₀ ∩ X₁` to the intersection of the Bochner couple. It is the map of intersections
induced by the endpoint indicator maps (`bochnerInterIndicator_eq_interMap`), and the intersection
counterpart of `bochnerIndicator`. -/
def bochnerInterIndicator {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    C.inter →L[𝕜] (C.bochnerCouple p₀ p₁ μ).inter :=
  C.interMap (indicatorConstLpL 𝕜 p₀ hA hμA) (bochnerUpperIndicatorL 𝕜 p₁ hA hμA)
    (C.bochnerCouple_fstToSum_indicatorConstLpL_interFst hA hμA)

/-- `bochnerInterIndicator` is the map of intersections induced by the endpoint indicator maps. -/
theorem bochnerInterIndicator_eq_interMap {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    C.bochnerInterIndicator p₀ p₁ hA hμA =
      C.interMap (indicatorConstLpL 𝕜 p₀ hA hμA) (bochnerUpperIndicatorL 𝕜 p₁ hA hμA)
        (C.bochnerCouple_fstToSum_indicatorConstLpL_interFst hA hμA) :=
  (rfl)

@[simp]
theorem coe_bochnerInterIndicator_fst {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    (x : C.inter) :
    (C.bochnerInterIndicator p₀ p₁ hA hμA x : Lp X₀ p₀ μ × bochnerUpperEndpoint 𝕜 X₁ p₁ μ).1 =
      indicatorConstLp p₀ hA hμA (x : X₀ × X₁).1 := by
  simp [bochnerInterIndicator, indicatorConstLpL_apply]

@[simp]
theorem coe_bochnerInterIndicator_snd {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    (x : C.inter) :
    (C.bochnerInterIndicator p₀ p₁ hA hμA x : Lp X₀ p₀ μ × bochnerUpperEndpoint 𝕜 X₁ p₁ μ).2 =
      bochnerUpperIndicatorL 𝕜 p₁ hA hμA (x : X₀ × X₁).2 := by
  simp [bochnerInterIndicator]

/-- Multiplication by the indicator of a null set vanishes on the sum of the Bochner couple. -/
theorem bochnerIndicator_eq_zero_of_measure_eq_zero {A : Set α} (hA : MeasurableSet A)
    (hμA : μ A ≠ ∞) (h : μ A = 0) : C.bochnerIndicator p₀ p₁ hA hμA = 0 := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  refine ContinuousLinearMap.ext fun u ↦ sumSpace_ext _ ?_
  rw [C.sumSpaceEmbed_bochnerIndicator 1, indicatorConstLp_eq_zero_iff.2 (.inl h), zero_apply,
    map_zero, map_zero]

section InterValued

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {p : ℝ≥0∞} {θ : ℝ}

/-- Let `T : S → X₀ + X₁` be a continuous linear injection and `J : X₀ ∩ X₁ → S` a continuous linear
map lying over the inclusion of the intersection, as for an interpolation space `S` of the couple.
A Bochner function `f ∈ Lᵖ(μ; S)`, with values taken in `X₀ + X₁` through `T`, is the element `u`
of the intersection of the Bochner couple exactly when `f = J ∘ v` almost everywhere, for a
pointwise representative `v` of the first component of `u`. -/
theorem ofLp_compLp_eq_sumSpaceEmbed_fstToSum_iff {S : Type*} [NormedAddCommGroup S]
    [NormedSpace 𝕜 S] (T : S →L[𝕜] C.SumSpace) (hT : Function.Injective T) (J : C.inter →L[𝕜] S)
    (hTJ : ∀ x, T (J x) = C.fstToSum (C.interFst x)) [Fact (1 ≤ p)] (f : Lp S p μ)
    (u : (C.bochnerCouple p₀ p₁ μ).inter) {v : α → C.inter}
    (hv : ((C.bochnerCouple p₀ p₁ μ).interFst u : α → X₀) =ᵐ[μ] fun s ↦ C.interFst (v s)) :
    L1AddLinfty.ofLp (T.compLp f) = (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed
        ((C.bochnerCouple p₀ p₁ μ).fstToSum ((C.bochnerCouple p₀ p₁ μ).interFst u)) ↔
      (f : α → S) =ᵐ[μ] fun s ↦ J (v s) := by
  rw [ofLp_compLp_eq_sumSpaceEmbed_fstToSum_iff_ae]
  refine Filter.eventually_congr (hv.mono fun s hs ↦ ?_)
  rw [hs, ← hTJ, hT.eq_iff]

/-- Every element `u` of the intersection of the Bochner couple has a strongly measurable
representative `v` with values in `X₀ ∩ X₁`. If a continuous linear map `J` on `X₀ ∩ X₁` satisfies
`‖J x‖ ≤ c ‖x‖_{X₀} ^ (1 - θ) ‖x‖_{X₁} ^ θ` for some `0 ≤ θ ≤ 1`, then `s ↦ J (v s)` lies in `Lᵖ`
for `1 / p = (1 - θ) / p₀ + θ / p₁`, with `Lᵖ` seminorm at most
`c ‖u‖_{L^{p₀}(X₀)} ^ (1 - θ) ‖u‖_{L^{p₁}(X₁)} ^ θ`, by Hölder's inequality. -/
theorem exists_interFst_ae_eq_and_memLp_comp (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (J : C.inter →L[𝕜] Y)
    {c : ℝ}
    (hJ : ∀ x, ‖J x‖ₑ ≤ ENNReal.ofReal c * (‖C.interFst x‖ₑ ^ (1 - θ) * ‖C.interSnd x‖ₑ ^ θ))
    (u : (C.bochnerCouple p₀ p₁ μ).inter) :
    ∃ v : α → C.inter,
      ((C.bochnerCouple p₀ p₁ μ).interFst u : α → X₀) =ᵐ[μ] (fun s ↦ C.interFst (v s)) ∧
      MemLp (fun s ↦ J (v s)) p μ ∧
      eLpNorm (fun s ↦ J (v s)) p μ ≤
        ENNReal.ofReal c * (eLpNorm ((C.bochnerCouple p₀ p₁ μ).interFst u) p₀ μ ^ (1 - θ) *
          eLpNorm ((C.bochnerCouple p₀ p₁ μ).interSnd u).val p₁ μ ^ θ) := by
  obtain ⟨v, hv, hvu⟩ := C.exists_stronglyMeasurable_inter
    (Lp.aestronglyMeasurable ((C.bochnerCouple p₀ p₁ μ).interFst u))
    (Lp.aestronglyMeasurable ((C.bochnerCouple p₀ p₁ μ).interSnd u).val)
    (by simpa only [interFst_apply, interSnd_apply] using
      C.mem_bochnerCouple_inter_iff.1 u.property)
  have h₀ : (fun s ↦ C.interFst (v s)) =ᵐ[μ] (C.bochnerCouple p₀ p₁ μ).interFst u :=
    hvu.mono fun _ hs ↦ hs.1
  have h₁ : (fun s ↦ C.interSnd (v s)) =ᵐ[μ] ((C.bochnerCouple p₀ p₁ μ).interSnd u).val :=
    hvu.mono fun _ hs ↦ hs.2
  -- Hölder's inequality for the pointwise interpolation inequality
  have hvm : AEStronglyMeasurable v μ := hv.aestronglyMeasurable
  -- `ENNReal.ofReal c` is by definition the coercion of `c.toNNReal`, the form Hölder takes
  have hle := eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (C := c.toNNReal) hθ hp
    (J.continuous.comp_aestronglyMeasurable hvm)
    (C.interFst.continuous.comp_aestronglyMeasurable hvm)
    (C.interSnd.continuous.comp_aestronglyMeasurable hvm)
    (ae_of_all μ fun s ↦ (hJ (v s)).trans_eq (mul_assoc _ _ _).symm)
  rw [ENNReal.ofNNReal_toNNReal, mul_assoc, eLpNorm_congr_ae h₀, eLpNorm_congr_ae h₁] at hle
  refine ⟨v, h₀.symm, (memLp_iff_eLpNorm_of_ne_zero
    (zero_lt_one.trans_le (one_le_of_inv_eq Fact.out Fact.out hθ hp)).ne').2 (hle.trans_lt ?_),
    hle⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.2) (Lp.eLpNorm_ne_top _))
    (ENNReal.rpow_lt_top_of_nonneg hθ.1 (Lp.eLpNorm_ne_top _)))

end InterValued

section SetAverage

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [CompleteSpace X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [CompleteSpace X₁]

/-- The two components of an element of the intersection of the Bochner couple have the same
average over a set of finite measure, as elements of the sum `X₀ + X₁`: the endpoint averages are
compatible. -/
theorem fstToSum_setAverageLp_interFst {s : Set α} (hμs : μ s ≠ ∞)
    (x : (C.bochnerCouple p₀ p₁ μ).inter) :
    C.fstToSum (Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top ((C.bochnerCouple p₀ p₁ μ).interFst x)) =
      C.sndToSum (((Set.setAverageLp (𝕜 := 𝕜) s hμs.lt_top).comp
        (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL) ((C.bochnerCouple p₀ p₁ μ).interSnd x)) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Set.setAverageLp_apply,
    Set.setAverageLp_apply, average_eq', average_eq', fstToSum_eq_sndToSum_iff]
  refine C.embed₀_integral_eq_embed₁_integral
    (((Lp.memLp _).restrict s).integrable Fact.out).to_average
    (((Lp.memLp _).restrict s).integrable Fact.out).to_average
    (Measure.ae_smul_measure (ae_restrict_of_ae ?_) _)
  simpa only [interFst_apply, interSnd_apply] using C.mem_bochnerCouple_inter_iff.1 x.property

variable (p₀ p₁) in
/-- Averaging over a set `s` of finite measure, `f ↦ ⨍_s f`, as a map from the sum of the Bochner
couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))` to the sum `X₀ + X₁`. It is induced by the endpoint
averages (`bochnerSetAverage_fstToSum`, `bochnerSetAverage_sndToSum`), and on a set of positive
measure it is a left inverse of `bochnerIndicator` (`bochnerSetAverage_bochnerIndicator`). -/
def bochnerSetAverage {s : Set α} (hμs : μ s ≠ ∞) :
    (C.bochnerCouple p₀ p₁ μ).SumSpace →L[𝕜] C.SumSpace :=
  (C.bochnerCouple p₀ p₁ μ).sumLift (C.fstToSum.comp (Set.setAverageLp s hμs.lt_top))
    (C.sndToSum.comp
      ((Set.setAverageLp s hμs.lt_top).comp (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL))
    fun x ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact C.fstToSum_setAverageLp_interFst hμs x

/-- `bochnerSetAverage` is the map of sums induced by the endpoint averages. -/
theorem bochnerSetAverage_eq_sumLift {s : Set α} (hμs : μ s ≠ ∞) :
    C.bochnerSetAverage p₀ p₁ hμs =
      (C.bochnerCouple p₀ p₁ μ).sumLift (C.fstToSum.comp (Set.setAverageLp s hμs.lt_top))
        (C.sndToSum.comp
          ((Set.setAverageLp s hμs.lt_top).comp (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL))
        (C.fstToSum_setAverageLp_interFst hμs) :=
  (rfl)

@[simp]
theorem bochnerSetAverage_fstToSum {s : Set α} (hμs : μ s ≠ ∞) (f : Lp X₀ p₀ μ) :
    C.bochnerSetAverage p₀ p₁ hμs ((C.bochnerCouple p₀ p₁ μ).fstToSum f) =
      C.fstToSum (⨍ a in s, f a ∂μ) := by
  rw [bochnerSetAverage, sumLift_fstToSum]
  simp

@[simp]
theorem bochnerSetAverage_sndToSum {s : Set α} (hμs : μ s ≠ ∞)
    (g : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    C.bochnerSetAverage p₀ p₁ hμs ((C.bochnerCouple p₀ p₁ μ).sndToSum g) =
      C.sndToSum (⨍ a in s, (g : Lp X₁ p₁ μ) a ∂μ) := by
  rw [bochnerSetAverage, sumLift_sndToSum]
  simp

/-- Averaging `𝟙_t y` over `s` multiplies `y` by the proportion `μ (t ∩ s) / μ s` of `s` lying
in `t`. -/
@[simp]
theorem bochnerSetAverage_bochnerIndicator {s t : Set α} (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) (y : C.SumSpace) :
    C.bochnerSetAverage p₀ p₁ hμs (C.bochnerIndicator p₀ p₁ ht hμt y) =
      ((μ.real s)⁻¹ * μ.real (t ∩ s)) • y := by
  obtain ⟨y₀, y₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq y
  have h₀ := Set.setAverageLp_indicatorConstLp (𝕜 := 𝕜) (p := p₀) s hμs.lt_top ht hμt y₀
  have h₁ := Set.setAverageLp_indicatorConstLp (𝕜 := 𝕜) (p := p₁) s hμs.lt_top ht hμt y₁
  rw [Set.setAverageLp_apply] at h₀ h₁
  simp only [map_add, bochnerIndicator_fstToSum, bochnerIndicator_sndToSum,
    bochnerSetAverage_fstToSum, bochnerSetAverage_sndToSum, coe_bochnerUpperIndicatorL_apply, h₀,
    h₁, ContinuousLinearMap.map_smul_of_tower, smul_add]

/-- On a cell `A i` of positive measure, averaging the simple function `∑ j, 𝟙_{A j} x j` of
pairwise disjoint cells recovers its value `x i`. -/
theorem bochnerSetAverage_sum_bochnerIndicator {ι : Type*} [Fintype ι] {A : ι → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hμA : ∀ i, μ (A i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint A)) {i : ι} (hi : μ (A i) ≠ 0) (x : ι → C.SumSpace) :
    C.bochnerSetAverage p₀ p₁ (hμA i) (∑ j, C.bochnerIndicator p₀ p₁ (hA j) (hμA j) (x j)) =
      x i := by
  classical
  rw [map_sum, Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [bochnerSetAverage_bochnerIndicator, (hd hj).inter_eq, measureReal_empty,
        mul_zero, zero_smul]) (by simp),
    bochnerSetAverage_bochnerIndicator, Set.inter_self,
    inv_mul_cancel₀ ((measureReal_ne_zero_iff (hμA i)).2 hi), one_smul]

end SetAverage

end CompatibleCouple

/-! ### Cell integrals on the sum of the Bochner couple -/

namespace CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [RCLike 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [ContinuousAdd V] [T1Space V] (C : CompatibleCouple 𝕜 X₀ X₁ V) {α : Type*}
  {mα : MeasurableSpace α} {μ : Measure α} (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
  [CompleteSpace X₀] [CompleteSpace X₁]

/-- Integration over a set `A` of finite measure, `u ↦ ∫_A u`, as a map from the sum
`L^{p₀}(μ; X₀) + L^{p₁}(μ; X₁)` of the Bochner couple to the sum `X₀ + X₁`. It is induced by the
set integrals on the two endpoints (`bochnerSetIntegral_fstToSum`, `bochnerSetIntegral_sndToSum`)
and is the integral over `A` of the function `u` with values in `X₀ + X₁`
(`bochnerSetIntegral_eq_setIntegral`). -/
def bochnerSetIntegral {A : Set α} (hμA : μ A ≠ ∞) :
    (C.bochnerCouple p₀ p₁ μ).SumSpace →L[𝕜] C.SumSpace :=
  (C.bochnerCouple p₀ p₁ μ).sumLift (C.fstToSum.comp (Set.setIntegralLp A hμA.lt_top))
    (C.sndToSum.comp ((Set.setIntegralLp A hμA.lt_top).comp
      (bochnerUpperEndpoint 𝕜 X₁ p₁ μ).subtypeL)) fun x => by
    have hA : Fact (μ A < ∞) := ⟨hμA.lt_top⟩
    obtain ⟨⟨f, g⟩, hfg⟩ := x
    have hx := (C.mem_bochnerCouple_inter_iff).1 hfg
    simp only [ContinuousLinearMap.comp_apply, Set.setIntegralLp_apply,
      Submodule.subtypeL_apply, interFst_apply, interSnd_apply] at hx ⊢
    exact C.fstToSum_eq_sndToSum_iff.2 (C.embed₀_integral_eq_embed₁_integral
      (((Lp.memLp f).restrict A).integrable Fact.out)
      (((Lp.memLp (g : Lp X₁ p₁ μ)).restrict A).integrable Fact.out) (ae_restrict_of_ae hx))

variable {p₀ p₁}

@[simp]
theorem bochnerSetIntegral_fstToSum {A : Set α} (hμA : μ A ≠ ∞) (f : Lp X₀ p₀ μ) :
    C.bochnerSetIntegral p₀ p₁ hμA ((C.bochnerCouple p₀ p₁ μ).fstToSum f) =
      C.fstToSum (∫ a in A, f a ∂μ) := by
  simp [bochnerSetIntegral]

@[simp]
theorem bochnerSetIntegral_sndToSum {A : Set α} (hμA : μ A ≠ ∞)
    (g : bochnerUpperEndpoint 𝕜 X₁ p₁ μ) :
    C.bochnerSetIntegral p₀ p₁ hμA ((C.bochnerCouple p₀ p₁ μ).sndToSum g) =
      C.sndToSum (∫ a in A, (g : Lp X₁ p₁ μ) a ∂μ) := by
  simp [bochnerSetIntegral]

/-- `bochnerSetIntegral` lies over the set integral: if an element `u` of the sum of the Bochner
couple is, in `L¹ + L^∞`, the function `g` with values in `X₀ + X₁`, then the integral of `u` over
`A` is that of `g`. -/
theorem bochnerSetIntegral_eq_setIntegral {q : ℝ≥0∞} [Fact (1 ≤ q)] {A : Set α}
    (hμA : μ A ≠ ∞) {u : (C.bochnerCouple p₀ p₁ μ).SumSpace} {g : Lp C.SumSpace q μ}
    (hug : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed u = L1AddLinfty.ofLp g) :
    C.bochnerSetIntegral p₀ p₁ hμA u = ∫ a in A, g a ∂μ := by
  have hA : Fact (μ A < ∞) := ⟨hμA.lt_top⟩
  obtain ⟨f₀, f₁, rfl⟩ := (C.bochnerCouple p₀ p₁ μ).exists_fstToSum_add_sndToSum_eq u
  have hint {r : ℝ≥0∞} [Fact (1 ≤ r)] (f : Lp C.SumSpace r μ) : IntegrableOn f A μ :=
    (Lp.memLp f).restrict A |>.integrable Fact.out
  -- in `L¹ + L^∞` the element is the sum of the two endpoint functions
  have hg : ⇑(C.fstToSum.compLp f₀) + ⇑(C.sndToSum.compLp (f₁ : Lp X₁ p₁ μ)) =ᵐ[μ] ⇑g := by
    refine (L1AddLinfty.lpToAmbient_add_lpToAmbient_eq_iff 𝕜).1 ?_
    simpa only [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum,
      bochnerCouple_embed₀_apply, bochnerCouple_embed₁_apply,
      L1AddLinfty.sumSpaceEmbed_ofLp] using
      congrArg (CompatibleCouple.l1Linfty 𝕜 C.SumSpace μ).sumSpaceEmbed hug
  rw [map_add, bochnerSetIntegral_fstToSum, bochnerSetIntegral_sndToSum,
    integral_congr_ae (ae_restrict_of_ae hg.symm), integral_add' (hint _) (hint _),
    integral_congr_ae (ae_restrict_of_ae (C.fstToSum.coeFn_compLp f₀)),
    integral_congr_ae (ae_restrict_of_ae (C.sndToSum.coeFn_compLp (f₁ : Lp X₁ p₁ μ))),
    C.fstToSum.integral_comp_comm ((Lp.memLp f₀).restrict A |>.integrable Fact.out),
    C.sndToSum.integral_comp_comm ((Lp.memLp (f₁ : Lp X₁ p₁ μ)).restrict A |>.integrable Fact.out)]


/-! ### Simple functions -/

variable {ι : Type*} [Fintype ι] {A : ι → Set α} {hμA : ∀ i, μ (A i) ≠ ∞} {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The integral of `f = ∑ i, 𝟙_{A i} x i` over the cell `A i` is `μ(A i) x i`, for pairwise
disjoint measurable sets `A i` of finite measure. -/
theorem bochnerSetIntegral_eq_measureReal_smul (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x : ι → C.SumSpace)
    {u : (C.bochnerCouple p₀ p₁ μ).SumSpace}
    (hu : (C.bochnerCouple p₀ p₁ μ).sumSpaceEmbed u =
      L1AddLinfty.ofLp (∑ i, indicatorConstLp q (hA i) (hμA i) (x i))) (i : ι) :
    C.bochnerSetIntegral p₀ p₁ (hμA i) u = μ.real (A i) • x i := by
  rw [C.bochnerSetIntegral_eq_setIntegral (hμA i) hu, setIntegral_sum_indicatorConstLp hA hμA hd]

end CompatibleCouple

end TauCeti
